import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
def chunk16777238_0 : List Item := [
(33623017,10,0x1a,[]),
(67177449,10,0xec59c,[]),
(268504041,10,0x4ffa,[]),
(100666345,10,0x290,[]),
(301992937,10,0x1a,[]),
(335547369,10,0x230,[]),
(33637353,10,0x1a,[]),
(67191785,10,0xec69c,[]),
(100680681,10,0x290,[]),
(335561705,10,0x5e30,[]),
(34145257,10,0x1a,[]),
(67699689,10,0x759c,[]),
(269026281,10,0x1a,[]),
(37815273,10,0x1a,[]),
(71369705,10,0x459c,[]),
(100729833,10,0x319c,[]),
(2181104617,10,0x1a,[]),
(335610857,10,0x17b2dfeb3231b3d8e,[]),
(2214659049,10,0x6459c,[]),
(101188585,10,0x290,[]),
(302515177,10,0x1a,[]),
(336069609,10,0x230,[]),
(104858601,10,0x290,[]),
(339739625,10,0xdba30,[]),
(369099753,10,0x10,[]),
(2248147945,10,0x290,[]),
(2483028969,10,0x5e30,[]),
(100731625,8,0xc,[]),
(302058217,8,0x3ea,[]),
(335612649,8,0x158aa2c,[]),
(369101545,8,0x14c,[]),
(100745961,8,0x3ec,[]),
(335626985,8,0x138b22a,[]),
(369115881,8,0x18a,[]),
(101253865,8,0xc,[]),
(302580457,8,0xa,[]),
(336134889,8,0x7b1ea,[]),
(104923881,8,0xc,[]),
(339804905,8,0x7b1ea,[]),
(369165033,8,0xa,[]),
(2248213225,8,0xc,[]),
(2483094249,8,0x137b1ea,[]),
(369623785,8,0x18a,[]),
(373293801,8,0x18a,[]),
(2516583145,8,0x18a,[]),
(33631081,7,0xf6bdfa4b57,[]),
(67185513,7,0xa67bf8d397,[]),
(100674409,7,0x7394,[]),
(335555433,7,0x87e11,[]),
(33639273,7,0x19fa4b57,[]),
(67193705,7,0xa67bf8d397,[]),
(268520297,7,0x12ccf7f8cb57,[]),
(100682601,7,0x7394,[]),
(302009193,7,0x6b52,[]),
(335563625,7,0x87e11,[])]
def chunk16777238_1 : List Item := [
(34147177,7,0x33da,[]),
(67701609,7,0x759c,[]),
(269028201,7,0x1dfc55a,[]),
(35720041,7,0x325a,[]),
(69274473,7,0x319c,[]),
(270601065,7,0x465a,[]),
(37817193,7,0x315a,[]),
(71371625,7,0x1dfc59c,[]),
(272698217,7,0x4f7f8fd5a,[]),
(100731753,7,0x19f67f97,[]),
(302058345,7,0x25f97f57,[]),
(2181106537,7,0x325a,[]),
(335612777,7,0x76b56b2ac73ff7,[]),
(2214660969,7,0x6459c,[]),
(2415987561,7,0x9465a,[]),
(101190505,7,0x7394,[]),
(302517097,7,0x4a5a,[]),
(336071529,7,0x2108c2ad6460c75fef,[]),
(102763369,7,0x529c,[]),
(304089961,7,0x6b52,[]),
(337644393,7,0x2108c20d6460c75fef,[]),
(104860521,7,0x529c,[]),
(306187113,7,0x4a5a,[]),
(339741545,7,0x87e11,[]),
(369101673,7,0x2156b20c73ff7,[]),
(2248149865,7,0x7394,[]),
(2449476457,7,0x6b52,[]),
(2483030889,7,0x4211,[]),
(34161513,7,0x515a,[]),
(67715945,7,0x769c,[]),
(269042537,7,0x1bfc55a,[]),
(37831529,7,0x315a,[]),
(71385961,7,0x57bf8cfbc,[]),
(100746089,7,0x27f9ff97,[]),
(2181120873,7,0x525a,[]),
(335627113,7,0x8bff7,[]),
(2214675305,7,0x9c69c,[]),
(101204841,7,0x7394,[]),
(302531433,7,0x1f95e5a,[]),
(336085865,7,0x1084630bdfef,[]),
(104874857,7,0x529c,[]),
(339755881,7,0x87e11,[]),
(369116009,7,0x83ff7,[]),
(2248164201,7,0x7394,[]),
(2483045225,7,0x4211,[]),
(36242281,7,0x62b4f,[]),
(69796713,7,0x6338f,[]),
(38339433,7,0x62b4f,[]),
(71893865,7,0x15eb38f,[]),
(273220457,7,0x1552b4f,[]),
(101253993,7,0x38f,[]),
(302580585,7,0x97f4f,[]),
(2181628777,7,0x315a,[]),
(336135017,7,0x5a98a75fef,[]),
(2215183209,7,0x319c,[])]
def chunk16777238_2 : List Item := [
(2416509801,7,0x295a,[]),
(104924009,7,0x19f67f8f,[]),
(2185298793,7,0x315a,[]),
(339805033,7,0xb54d8a75fef,[]),
(2218853225,7,0x6459c,[]),
(2248213353,7,0x319c,[]),
(2483094377,7,0x5aaf6629cf,[]),
(103285609,7,0xa538f,[]),
(338166633,7,0x2105a98a75fef,[]),
(105382761,7,0x10a538f,[]),
(306709353,7,0x424efcb4f,[]),
(340263785,7,0x2105a98a75fef,[]),
(369623913,7,0x5a98a75fef,[]),
(2248672105,7,0x7394,[]),
(2449998697,7,0x4a5a,[]),
(2483553129,7,0x82d51629cf,[]),
(373293929,7,0x5a98a75fef,[]),
(2252342121,7,0x529c,[]),
(2487223145,7,0x85e11,[]),
(2516583273,7,0x16a629cf,[]),
(100739689,7,0xe319f63397,[16241687892774667414]),
(335620713,7,0xafe673b4eca73ff7,[16241687892539786390,14508914742172897430]),
(369109609,7,0x57e0a8420a73ff7,[16241687892506297494,14508914742139408534]),
(100747881,7,0x33ecfb397,[]),
(302074473,7,0x67d53fab57,[]),
(335628905,7,0x1fcce738bff7,[]),
(369117801,7,0xfc190ab25183ff7,[]),
(101255785,7,0x738c,[]),
(302582377,7,0x295a,[]),
(336136809,7,0x15ebd488bd0c,[]),
(102828649,7,0x738c,[]),
(304155241,7,0x53d5a,[]),
(337709673,7,0xebd488bd0c,[]),
(104925801,7,0x738c,[]),
(306252393,7,0x295a,[]),
(339806825,7,0x15ebd488bd0c,[]),
(369166953,7,0xb550e63ff7,[]),
(2248215145,7,0x738c,[]),
(2449541737,7,0x295a,[]),
(2483096169,7,0x2d17a9158bd0c,[]),
(369625705,7,0xa8450c,[]),
(371198569,7,0xa8490c,[]),
(373295721,7,0xa8450c,[]),
(2516585065,7,0xa8450c,[]),
(101270121,7,0x1f63d9c,[]),
(302596713,7,0x1f53d5a,[]),
(336151145,7,0xad33d8a295bdfef,[]),
(104940137,7,0x319c,[]),
(339821161,7,0x199ab3ddce71bdfef,[]),
(369181289,7,0x119bff7,[]),
(2248229481,7,0x319c,[]),
(2483110505,7,0x27355f31,[]),
(369640041,7,0x421653690bdfef,[]),
(373310057,7,0x1382a1354a30bdfef,[]),
(2516599401,7,0xc54a30,[])]
def chunk16777238_3 : List Item := [
(103350889,7,0x738c,[]),
(338231913,7,0x590e55fef,[]),
(105448041,7,0x738c,[]),
(306774633,7,0x6b4a,[]),
(340329065,7,0x1555fef,[]),
(369689193,7,0x7590e55fef,[]),
(2248737385,7,0x738c,[]),
(2450063977,7,0x6b4a,[]),
(2483618409,7,0x3d8863d0a,[]),
(373359209,7,0x4d0e55fef,[]),
(2252407401,7,0x738c,[]),
(2487288425,7,0x3d888bd0a,[]),
(2516648553,7,0x210a,[]),
(371720809,7,0x6410e55fef,[]),
(373817961,7,0x8410e55fef,[]),
(2517107305,7,0xc8510a,[]),
(2520777321,7,0xc8450a,[]),
(33655273,9,0x325a,[]),
(268536297,9,0x19,[]),
(100698601,9,0x5e90,[]),
(302025193,9,0x250,[]),
(34177513,9,0x315a,[]),
(269058537,9,0x19,[]),
(100762089,9,0x6499c,[]),
(2181136873,9,0x315a,[]),
(101220841,9,0x290,[1866205582136010262]),
(302547433,9,0x250,[]),
(369132009,9,0x250,[]),
(2248180201,9,0x290,[]),
(100763881,8,0xc,[]),
(302090473,8,0xa,[]),
(369133801,8,0x1554f6ec,[]),
(101286121,8,0xc,[]),
(302612713,8,0xa,[]),
(369197289,8,0x149,[]),
(2248245481,8,0xc,[]),
(369656041,8,0xbb149,[16217855977979255062]),
(2516615401,8,0x9b149,[]),
(33663337,7,0x525a,[]),
(67217769,7,0x5239,[]),
(100706665,7,0x7394,[]),
(335587689,7,0x331,[]),
(34179433,7,0x33da,[]),
(269060457,7,0x2939,[]),
(35752297,7,0x325a,[]),
(69306729,7,0x3139,[]),
(270633321,7,0x4939,[]),
(100764009,7,0xc,[]),
(302090601,7,0x12,[]),
(2181138793,7,0x325a,[]),
(2416019817,7,0x4a39,[]),
(101222761,7,0x7394,[]),
(302549353,7,0x4a5a,[]),
(102795625,7,0x529c,[]),
(304122217,7,0x6b52,[])]
def chunk16777238_4 : List Item := [
(337676649,7,0x4639,[]),
(369133929,7,0x271,[]),
(2248182121,7,0x7394,[]),
(2449508713,7,0x6b52,[]),
(36274537,7,0x315a,[]),
(69828969,7,0x3139,[]),
(101286249,7,0xc,[]),
(302612841,7,0xa,[]),
(2181661033,7,0x315a,[]),
(2416542057,7,0x2939,[]),
(2248245609,7,0xc,[]),
(103317865,7,0x529c,[]),
(338198889,7,0x4639,[]),
(369656169,7,0x2b4,[]),
(2248704361,7,0x7394,[]),
(2450030953,7,0x4a5a,[]),
(2516615529,7,0x271,[]),
(100771945,7,0x319c,[]),
(335652969,7,0x2539,[]),
(369141865,7,0x128b148,[]),
(101288041,7,0x738c,[]),
(302614633,7,0x295a,[]),
(102860905,7,0x738c,[]),
(304187497,7,0x295a,[]),
(337741929,7,0x2539,[]),
(369199209,7,0x2ac,[]),
(2248247401,7,0x738c,[]),
(2449573993,7,0x295a,[]),
(369657961,7,0x11a5588,[]),
(371230825,7,0xc95988,[]),
(2516617321,7,0x128d588,[]),
(103383145,7,0x738c,[]),
(338264169,7,0x329,[]),
(369721449,7,0x149,[]),
(2248769641,7,0x738c,[]),
(2450096233,7,0x6b4a,[]),
(2516680809,7,0x149,[]),
(371753065,7,0x4a928,[]),
(2517139561,7,0x9a2928,[]),
(167840233,9,0x499c,[]),
(402721257,9,0x3259,[]),
(234883561,9,0x290,[]),
(436210153,9,0x250,[]),
(167846377,9,0x2a9c,[]),
(201400809,9,0x19,[]),
(402727401,9,0x19,[]),
(234889705,9,0x290,[]),
(436216297,9,0x250,[]),
(469770729,9,0x19,[]),
(234947049,9,0x319c,[]),
(436273641,9,0xfa6b4a,[]),
(2315321833,9,0x299c,[]),
(2550202857,9,0x19,[]),
(235405801,9,0x290,[1289885567320942102]),
(436732393,9,0x250,[])]
def chunk16777238_5 : List Item := [
(236978665,9,0x290,[]),
(438305257,9,0x250,[]),
(471859689,9,0x1b9,[]),
(503316969,9,0x250,[]),
(2382365161,9,0x290,[]),
(2583691753,9,0x250,[]),
(503318761,8,0xaaa7ac,[115376251419889942]),
(503324905,8,0x626ea,[]),
(2650800361,8,0x2acbaae9,[]),
(167848297,7,0x3dee73df95397,[]),
(201402729,7,0x77bce73df8d397,[]),
(402729321,7,0x294ecfbf5ce637,[]),
(234891625,7,0x7394,[]),
(436218217,7,0x6b52,[]),
(469772649,7,0x6731,[]),
(168364393,7,0x799c,[]),
(403245417,7,0x663d6d2bffe5394b1af,[]),
(169937257,7,0x499c,[]),
(203491689,7,0x259c,[]),
(404818281,7,0xd6a5f965394b1af,[]),
(234948969,7,0x319ffb397,[]),
(436275561,7,0x12955ccb76ac6fdf7,[]),
(2315323753,7,0x499c,[]),
(2550204777,7,0x325964b31,[]),
(235407721,7,0x7394,[]),
(436734313,7,0x94a1f83992831af,[]),
(236980585,7,0x529c,[]),
(438307177,7,0x6b52,[]),
(471861609,7,0x23187f29831af,[]),
(503318889,7,0x946307320c6fdf7,[]),
(2382367081,7,0x7394,[]),
(2583693673,7,0x6b52,[]),
(167862633,7,0x1ef715f95397,[]),
(402743657,7,0x19cc53fce637,[]),
(234905961,7,0x7394,[]),
(436232553,7,0x6b52,[]),
(169943401,7,0x2bdc,[]),
(203497833,7,0x259c,[]),
(404824425,7,0x6b4a,[]),
(172040553,7,0x295c,[]),
(406921577,7,0x6b4a,[]),
(234955113,7,0x14a5397,[]),
(436281705,7,0xad6957,[]),
(2315329897,7,0x2a9c,[]),
(469836137,7,0x231b656a9faca77df7,[]),
(2348884329,7,0x469c,[]),
(2550210921,7,0x6b4a,[]),
(235413865,7,0x7394,[]),
(436740457,7,0x6b4a,[]),
(470294889,7,0x118c3f082d51829cf,[16223463487178968214]),
(236986729,7,0x529c,[]),
(438313321,7,0x6b52,[]),
(471867753,7,0x118c3f082d51829cf,[]),
(239083881,7,0x1d475e9c,[16223463487410179222]),
(440410473,7,0x6b4a,[])]
def chunk16777238_6 : List Item := [
(473964905,7,0x6731,[]),
(503325033,7,0x46305aa0a77df7,[]),
(2382373225,7,0x7394,[]),
(2583699817,7,0x6b52,[]),
(2617254249,7,0x6731,[]),
(2382430569,7,0x319c,[]),
(2583757161,7,0x6b4a,[]),
(237502825,7,0x294e729fa538f,[16217855978111408278]),
(438829417,7,0x35a56a5fd694f,[]),
(472383849,7,0xce53184bedce52f,[16217855977876527254]),
(503841129,7,0x2b45a5af,[]),
(2382889321,7,0x7394,[]),
(2584215913,7,0x6b4a,[]),
(241172841,7,0x529c947f46d38f,[]),
(442499433,7,0x1ad2a5fd694f,[]),
(505413993,7,0x2d25a5af,[]),
(2384462185,7,0x529c,[]),
(2585788777,7,0x6b52,[]),
(2619343209,7,0x6729,[]),
(2650800489,7,0x2b15a5af,[]),
(503326825,7,0x2a2c5218857e51b2917,[16241687892372080278]),
(503842921,7,0x3634aa588,[]),
(505415785,7,0x399252588,[]),
(2650802281,7,0xa4a2aaa588,[]),
(503341161,7,0x2514a149fce51aa517,[]),
(505421929,7,0x2e3262548,[]),
(507519081,7,0x2d5162548,[]),
(2650808425,7,0x525162548,[]),
(33627561,6,0x0,[]),
(67181993,6,0x0,[]),
(268508585,6,0x0,[]),
(100670889,6,0x0,[]),
(301997481,6,0x0,[]),
(335551913,6,0x0,[]),
(33641897,6,0x0,[]),
(67196329,6,0x0,[]),
(100685225,6,0x0,[]),
(335566249,6,0x0,[]),
(34149801,6,0x0,[]),
(67704233,6,0x0,[]),
(269030825,6,0x0,[]),
(37819817,6,0x1a,[]),
(71374249,6,0xf4ffbc,[14101968996417579094]),
(100734377,6,0x0,[]),
(2181109161,6,0x0,[]),
(335615401,6,0x0,[]),
(2214663593,6,0x0,[]),
(101193129,6,0x0,[]),
(302519721,6,0x0,[]),
(336074153,6,0x0,[]),
(104863145,6,0x0,[]),
(339744169,6,0x1f1,[]),
(369104297,6,0x0,[]),
(2248152489,6,0x0,[]),
(2483033513,6,0x0,[])]
def chunk16777238_7 : List Item := [
(100736169,6,0x0,[]),
(302062761,6,0x0,[]),
(335617193,6,0x0,[]),
(369106089,6,0x0,[]),
(100750505,6,0x0,[]),
(335631529,6,0x0,[]),
(369120425,6,0x0,[]),
(101258409,6,0x0,[]),
(302585001,6,0x0,[]),
(336139433,6,0x0,[]),
(104928425,6,0x1d7fd3c,[13957854907853350998]),
(339809449,6,0x6729,[]),
(369169577,6,0x0,[]),
(2248217769,6,0x0,[]),
(2483098793,6,0x0,[]),
(369628329,6,0x0,[]),
(373298345,6,0x1f1,[]),
(2516587689,6,0x0,[]),
(33635625,6,0x0,[]),
(67190057,6,0x0,[]),
(100678953,6,0x0,[]),
(335559977,6,0x0,[]),
(33643817,6,0x0,[]),
(67198249,6,0x0,[]),
(268524841,6,0x0,[]),
(100687145,6,0x0,[]),
(302013737,6,0x0,[]),
(335568169,6,0x0,[]),
(34151721,6,0x0,[]),
(67706153,6,0x0,[]),
(269032745,6,0x0,[]),
(35724585,6,0x0,[]),
(69279017,6,0x0,[]),
(270605609,6,0x0,[]),
(37821737,6,0x1a,[]),
(71376169,6,0x7fbc,[]),
(272702761,6,0x7e3a,[]),
(100736297,6,0x0,[]),
(302062889,6,0x0,[]),
(2181111081,6,0x0,[]),
(335617321,6,0x0,[]),
(2214665513,6,0x0,[]),
(2415992105,6,0x0,[]),
(101195049,6,0x0,[]),
(302521641,6,0x0,[]),
(336076073,6,0x0,[]),
(102767913,6,0x0,[]),
(304094505,6,0x0,[]),
(337648937,6,0x0,[]),
(104865065,6,0x0,[]),
(306191657,6,0x0,[]),
(339746089,6,0x11,[]),
(369106217,6,0x0,[]),
(2248154409,6,0x0,[]),
(2449481001,6,0x0,[])]
def chunk16777238_8 : List Item := [
(2483035433,6,0x0,[]),
(34166057,6,0x0,[]),
(67720489,6,0x0,[]),
(269047081,6,0x0,[]),
(37836073,6,0x7ffa,[]),
(71390505,6,0x3bc,[]),
(100750633,6,0x0,[]),
(2181125417,6,0x0,[]),
(335631657,6,0x0,[]),
(2214679849,6,0x0,[]),
(101209385,6,0x0,[]),
(302535977,6,0x0,[]),
(336090409,6,0x0,[]),
(104879401,6,0x0,[]),
(339760425,6,0x11,[]),
(369120553,6,0x0,[]),
(2248168745,6,0x0,[]),
(2483049769,6,0x0,[]),
(36246825,6,0x0,[]),
(69801257,6,0x0,[]),
(38343977,6,0xf,[]),
(71898409,6,0xf,[]),
(273225001,6,0xf,[]),
(101258537,6,0x0,[]),
(302585129,6,0x0,[]),
(2181633321,6,0x0,[]),
(336139561,6,0x0,[]),
(2215187753,6,0x0,[]),
(2416514345,6,0x0,[]),
(104928553,6,0xf,[]),
(2185303337,6,0x1a,[]),
(339809577,6,0xf,[]),
(2218857769,6,0x13c,[]),
(2248217897,6,0x0,[]),
(2483098921,6,0x0,[]),
(103290153,6,0x0,[]),
(338171177,6,0x0,[]),
(105387305,6,0x0,[]),
(306713897,6,0x0,[]),
(340268329,6,0x0,[]),
(369628457,6,0x0,[]),
(2248676649,6,0x0,[]),
(2450003241,6,0x0,[]),
(2483557673,6,0x0,[]),
(373298473,6,0x0,[]),
(2252346665,6,0x0,[]),
(2487227689,6,0x11,[]),
(2516587817,6,0x0,[]),
(100744233,6,0x0,[]),
(335625257,6,0x0,[]),
(369114153,6,0x0,[]),
(100752425,6,0x0,[]),
(302079017,6,0x0,[]),
(335633449,6,0x0,[]),
(369122345,6,0x0,[])]
def chunk16777238_9 : List Item := [
(101260329,6,0x0,[]),
(302586921,6,0x0,[]),
(336141353,6,0x0,[]),
(102833193,6,0x0,[]),
(304159785,6,0x0,[]),
(337714217,6,0x0,[]),
(104930345,6,0x3d3c,[]),
(306256937,6,0x3d3a,[]),
(339811369,6,0x12f,[]),
(369171497,6,0x0,[]),
(2248219689,6,0x0,[]),
(2449546281,6,0x0,[]),
(2483100713,6,0x0,[]),
(369630249,6,0x0,[]),
(371203113,6,0x0,[]),
(373300265,6,0x11,[]),
(2516589609,6,0x0,[]),
(101274665,6,0x0,[]),
(302601257,6,0x0,[]),
(336155689,6,0x0,[]),
(104944681,6,0x3d3c,[]),
(339825705,6,0x6729,[]),
(369185833,6,0x0,[]),
(2248234025,6,0x0,[]),
(2483115049,6,0x0,[]),
(369644585,6,0x0,[]),
(373314601,6,0x11,[]),
(2516603945,6,0x0,[]),
(103355433,6,0x0,[]),
(338236457,6,0x0,[]),
(105452585,6,0xf,[]),
(306779177,6,0xf,[]),
(340333609,6,0xf,[]),
(369693737,6,0x0,[]),
(2248741929,6,0x0,[]),
(2450068521,6,0x0,[]),
(2483622953,6,0x0,[]),
(373363753,6,0xf,[]),
(2252411945,6,0x3d3c,[]),
(2487292969,6,0xf,[]),
(2516653097,6,0x0,[]),
(371725353,6,0x0,[]),
(373822505,6,0x0,[]),
(2517111849,6,0x0,[]),
(2520781865,6,0x11,[]),
(34672041,6,0x0,[]),
(68226473,6,0x1d,[]),
(269553065,6,0x11,[]),
(101715369,6,0x0,[]),
(303041961,6,0x0,[]),
(336596393,6,0x0,[]),
(34678185,6,0x0,[]),
(68232617,6,0x11,[]),
(269559209,6,0x1b,[]),
(101721513,6,0x0,[])]
def chunk16777238_10 : List Item := [
(303048105,6,0x0,[]),
(336602537,6,0x0,[]),
(34686377,6,0x1f,[]),
(68240809,6,0x331,[14071127695268776534]),
(269567401,6,0x1b,[14071101306788389462]),
(101729705,6,0x0,[]),
(303056297,6,0x0,[]),
(336610729,6,0x0,[14071127695000406614]),
(101778857,6,0x1e,[]),
(2182153641,6,0x0,[]),
(336659881,6,0x9,[]),
(2215708073,6,0x9,[]),
(102237609,6,0x0,[]),
(303564201,6,0x0,[]),
(337118633,6,0x9,[]),
(103810473,6,0x0,[]),
(305137065,6,0x0,[]),
(338691497,6,0x0,[]),
(105907625,6,0x1d,[13953649275877107798]),
(307234217,6,0x3eb7ee09,[]),
(340788649,6,0x329,[]),
(370148777,6,0x0,[]),
(2249196969,6,0x0,[]),
(2450523561,6,0x0,[]),
(2484077993,6,0x0,[]),
(370150569,6,0x0,[]),
(370156713,6,0x0,[]),
(370164905,6,0x0,[]),
(2517632169,6,0x0,[]),
(34680105,6,0x0,[]),
(68234537,6,0x11,[]),
(269561129,6,0x11,[]),
(101723433,6,0x0,[]),
(303050025,6,0x0,[]),
(336604457,6,0x0,[]),
(34688297,6,0x0,[]),
(68242729,6,0x237,[]),
(269569321,6,0x11,[14071093060451181142]),
(101731625,6,0x0,[]),
(303058217,6,0x0,[]),
(336612649,6,0x0,[]),
(35196201,6,0x0,[]),
(68750633,6,0x1d,[]),
(270077225,6,0x9,[]),
(36769065,6,0x0,[]),
(70323497,6,0x1d,[]),
(38866217,6,0x1f,[]),
(72420649,6,0x1d,[]),
(273747241,6,0x34f,[]),
(101780777,6,0x17,[]),
(303107369,6,0x17,[]),
(2182155561,6,0x0,[]),
(336661801,6,0x17,[]),
(2215709993,6,0x11,[]),
(2417036585,6,0x11,[])]
def chunk16777238_11 : List Item := [
(102239529,6,0x0,[]),
(303566121,6,0x0,[]),
(337120553,6,0x11,[]),
(103812393,6,0x0,[]),
(305138985,6,0x0,[]),
(338693417,6,0x0,[]),
(105909545,6,0x0,[]),
(307236137,6,0x34f,[]),
(340790569,6,0x77af,[]),
(370150697,6,0x0,[]),
(2249198889,6,0x0,[]),
(2450525481,6,0x0,[]),
(2484079913,6,0x0,[]),
(34694441,6,0x1f,[]),
(68248873,6,0x17,[14071093060652501590]),
(269575465,6,0x1b,[]),
(101737769,6,0x0,[]),
(303064361,6,0x0,[]),
(336618793,6,0x0,[]),
(35202345,6,0x0,[]),
(68756777,6,0x1e,[]),
(38872361,6,0x1f,[]),
(72426793,6,0x11,[]),
(273753385,6,0x37a,[]),
(101786921,6,0x17,[]),
(303113513,6,0x17,[]),
(2182161705,6,0x0,[]),
(336667945,6,0x17,[]),
(2215716137,6,0x11,[]),
(2417042729,6,0x11,[]),
(102245673,6,0x0,[]),
(303572265,6,0x0,[]),
(337126697,6,0x11,[]),
(103818537,6,0x0,[]),
(305145129,6,0x0,[]),
(338699561,6,0x0,[]),
(105915689,6,0x1f7,[]),
(307242281,6,0x2fa,[]),
(340796713,6,0x6f6f,[]),
(370156841,6,0x0,[]),
(2249205033,6,0x0,[]),
(2450531625,6,0x0,[]),
(2484086057,6,0x0,[]),
(38880553,6,0x7ffa,[]),
(72434985,6,0x3bc,[]),
(101795113,6,0x17,[]),
(303121705,6,0x17,[]),
(2182169897,6,0x0,[]),
(336676137,6,0x17,[]),
(2215724329,6,0x17,[4847756208169814614]),
(2417050921,6,0x11,[]),
(102253865,6,0x0,[]),
(303580457,6,0x0,[]),
(337134889,6,0x11,[]),
(103826729,6,0x0,[])]
def chunk16777238_12 : List Item := [
(305153321,6,0x0,[]),
(338707753,6,0x0,[]),
(105923881,6,0x76fc,[]),
(307250473,6,0x2fa,[]),
(340804905,6,0x230,[]),
(370165033,6,0x0,[]),
(2249213225,6,0x0,[]),
(2450539817,6,0x0,[]),
(2484094249,6,0x0,[]),
(2249262377,6,0xf,[]),
(2484143401,6,0xf,[]),
(104334633,6,0x0,[]),
(305661225,6,0x0,[]),
(339215657,6,0x1e9,[]),
(106431785,6,0xf,[]),
(307758377,6,0x3ef,[13944642626178426966]),
(341312809,6,0x3ef,[]),
(370672937,6,0x0,[]),
(2249721129,6,0x0,[]),
(2451047721,6,0x0,[]),
(2484602153,6,0x9,[]),
(108004649,6,0x3ef,[13944642626378180694]),
(309331241,6,0x3ef,[]),
(342885673,6,0x3ef,[]),
(372245801,6,0x0,[]),
(2251293993,6,0x0,[]),
(2452620585,6,0x0,[]),
(2486175017,6,0x0,[]),
(374342953,6,0xf,[]),
(2253391145,6,0xf,[]),
(2454717737,6,0xf,[]),
(2488272169,6,0xf,[]),
(2517632297,6,0x0,[]),
(370158633,6,0x0,[]),
(370166825,6,0x0,[]),
(370674729,6,0x0,[]),
(372247593,6,0x0,[]),
(374344745,6,0x0,[]),
(2517634089,6,0x0,[]),
(370172969,6,0x0,[]),
(370680873,6,0x0,[]),
(374350889,6,0x0,[]),
(2517640233,6,0x0,[]),
(374359081,6,0x8,[]),
(2517648425,6,0x0,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def rows16777238 := chunk16777238_0 ++ chunk16777238_1 ++ chunk16777238_2 ++ chunk16777238_3 ++ chunk16777238_4 ++ chunk16777238_5 ++ chunk16777238_6 ++ chunk16777238_7 ++ chunk16777238_8 ++ chunk16777238_9 ++ chunk16777238_10 ++ chunk16777238_11 ++ chunk16777238_12
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok16777238_0 : chunk16777238_0.all (routeTest 16777238) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok16777238_1 : chunk16777238_1.all (routeTest 16777238) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok16777238_2 : chunk16777238_2.all (routeTest 16777238) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok16777238_3 : chunk16777238_3.all (routeTest 16777238) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok16777238_4 : chunk16777238_4.all (routeTest 16777238) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok16777238_5 : chunk16777238_5.all (routeTest 16777238) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok16777238_6 : chunk16777238_6.all (routeTest 16777238) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok16777238_7 : chunk16777238_7.all (routeTest 16777238) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok16777238_8 : chunk16777238_8.all (routeTest 16777238) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok16777238_9 : chunk16777238_9.all (routeTest 16777238) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok16777238_10 : chunk16777238_10.all (routeTest 16777238) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok16777238_11 : chunk16777238_11.all (routeTest 16777238) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok16777238_12 : chunk16777238_12.all (routeTest 16777238) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem pass16777238 : rows16777238.all (routeTest 16777238) := by
  simp only [rows16777238,List.all_append,ok16777238_0,ok16777238_1,ok16777238_2,ok16777238_3,ok16777238_4,ok16777238_5,ok16777238_6,ok16777238_7,ok16777238_8,ok16777238_9,ok16777238_10,ok16777238_11,ok16777238_12,Bool.and_self]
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
namespace Q6TwoAxis.Mid25.D16777238
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def iso16777238 : List Nat := [1530900852477891055175872160316646010690936063784440064, 1530900852477531365737186836795318132733217603450245376, 1530804487568174846533248043246226578850134311142214144, 1530804487567815157094562719724898700892415850808019456, 1529451041471011278576686140956149044131415009773801504, 1529451041470651589138000817434821166173696549439606816, 1529306494106436965612749965350519896370212380810463296, 1529306494106077276174064641829192018412493920476268608, 1526455054547535516735689985164735679171571149110297120, 1526455054547175827297004661643407801213852688776102432, 1526406872092677412414377926629525963251170272789184832, 1526406872092317722975692603108198085293451812454990144]
def leftIds := rows16777238.map Prod.fst
def rightK : List (List N) := [[7, 8, 11, 16, 25], [7, 8, 11, 16, 26], [7, 8, 11, 16, 28], [7, 8, 11, 25, 26], [7, 8, 11, 25, 28], [7, 8, 11, 26, 28], [7, 8, 13, 16, 25], [7, 8, 13, 16, 26], [7, 8, 13, 16, 28], [7, 8, 13, 25, 26], [7, 8, 13, 25, 28], [7, 8, 13, 26, 28], [7, 8, 14, 16, 25], [7, 8, 14, 16, 26], [7, 8, 14, 16, 28], [7, 8, 14, 25, 26], [7, 8, 14, 25, 28], [7, 8, 14, 26, 28], [7, 8, 16, 19, 25], [7, 8, 16, 19, 26], [7, 8, 16, 19, 28], [7, 8, 16, 21, 25], [7, 8, 16, 21, 26], [7, 8, 16, 21, 28], [7, 8, 16, 22, 25], [7, 8, 16, 22, 26], [7, 8, 16, 22, 28], [7, 8, 16, 25, 26], [7, 8, 16, 25, 28], [7, 8, 16, 25, 31], [7, 8, 16, 26, 28], [7, 8, 16, 26, 31], [7, 8, 16, 28, 31], [7, 8, 19, 25, 26], [7, 8, 19, 25, 28], [7, 8, 19, 26, 28], [7, 8, 21, 25, 26], [7, 8, 21, 25, 28], [7, 8, 21, 26, 28], [7, 8, 22, 25, 26], [7, 8, 22, 25, 28], [7, 8, 22, 26, 28], [7, 8, 25, 26, 28], [7, 8, 25, 26, 31], [7, 8, 25, 28, 31], [7, 8, 26, 28, 31], [7, 11, 16, 25, 26], [7, 11, 16, 25, 28], [7, 11, 16, 26, 28], [7, 11, 25, 26, 28], [7, 13, 16, 25, 26], [7, 13, 16, 25, 28], [7, 13, 16, 26, 28], [7, 13, 25, 26, 28], [7, 14, 16, 25, 26], [7, 14, 16, 25, 28], [7, 14, 16, 26, 28], [7, 14, 25, 26, 28], [7, 16, 19, 25, 26], [7, 16, 19, 25, 28], [7, 16, 19, 26, 28], [7, 16, 21, 25, 26], [7, 16, 21, 25, 28], [7, 16, 21, 26, 28], [7, 16, 22, 25, 26], [7, 16, 22, 25, 28], [7, 16, 22, 26, 28], [7, 16, 25, 26, 28], [7, 16, 25, 26, 31], [7, 16, 25, 28, 31], [7, 16, 26, 28, 31], [7, 19, 25, 26, 28], [7, 21, 25, 26, 28], [7, 22, 25, 26, 28], [7, 25, 26, 28, 31], [8, 11, 13, 16, 25], [8, 11, 13, 16, 26], [8, 11, 13, 16, 28], [8, 11, 13, 25, 26], [8, 11, 13, 25, 28], [8, 11, 13, 26, 28], [8, 11, 14, 16, 25], [8, 11, 14, 16, 26], [8, 11, 14, 16, 28], [8, 11, 14, 25, 26], [8, 11, 14, 25, 28], [8, 11, 14, 26, 28], [8, 11, 16, 19, 25], [8, 11, 16, 19, 26], [8, 11, 16, 19, 28], [8, 11, 16, 21, 25], [8, 11, 16, 21, 26], [8, 11, 16, 21, 28], [8, 11, 16, 22, 25], [8, 11, 16, 22, 26], [8, 11, 16, 22, 28], [8, 11, 16, 25, 26], [8, 11, 16, 25, 28], [8, 11, 16, 25, 31], [8, 11, 16, 26, 28], [8, 11, 16, 26, 31], [8, 11, 16, 28, 31], [8, 11, 19, 25, 26], [8, 11, 19, 25, 28], [8, 11, 19, 26, 28], [8, 11, 21, 25, 26], [8, 11, 21, 25, 28], [8, 11, 21, 26, 28], [8, 11, 22, 25, 26], [8, 11, 22, 25, 28], [8, 11, 22, 26, 28], [8, 11, 25, 26, 28], [8, 11, 25, 26, 31], [8, 11, 25, 28, 31], [8, 11, 26, 28, 31], [8, 13, 14, 16, 25], [8, 13, 14, 16, 26], [8, 13, 14, 16, 28], [8, 13, 14, 25, 26], [8, 13, 14, 25, 28], [8, 13, 14, 26, 28], [8, 13, 16, 19, 25], [8, 13, 16, 19, 26], [8, 13, 16, 19, 28], [8, 13, 16, 21, 25], [8, 13, 16, 21, 26], [8, 13, 16, 21, 28], [8, 13, 16, 22, 25], [8, 13, 16, 22, 26], [8, 13, 16, 22, 28], [8, 13, 16, 25, 26], [8, 13, 16, 25, 28], [8, 13, 16, 25, 31], [8, 13, 16, 26, 28], [8, 13, 16, 26, 31], [8, 13, 16, 28, 31], [8, 13, 19, 25, 26], [8, 13, 19, 25, 28], [8, 13, 19, 26, 28], [8, 13, 21, 25, 26], [8, 13, 21, 25, 28], [8, 13, 21, 26, 28], [8, 13, 22, 25, 26], [8, 13, 22, 25, 28], [8, 13, 22, 26, 28], [8, 13, 25, 26, 28], [8, 13, 25, 26, 31], [8, 13, 25, 28, 31], [8, 13, 26, 28, 31], [8, 14, 16, 19, 25], [8, 14, 16, 19, 26], [8, 14, 16, 19, 28], [8, 14, 16, 21, 25], [8, 14, 16, 21, 26], [8, 14, 16, 21, 28], [8, 14, 16, 22, 25], [8, 14, 16, 22, 26], [8, 14, 16, 22, 28], [8, 14, 16, 25, 26], [8, 14, 16, 25, 28], [8, 14, 16, 25, 31], [8, 14, 16, 26, 28], [8, 14, 16, 26, 31], [8, 14, 16, 28, 31], [8, 14, 19, 25, 26], [8, 14, 19, 25, 28], [8, 14, 19, 26, 28], [8, 14, 21, 25, 26], [8, 14, 21, 25, 28], [8, 14, 21, 26, 28], [8, 14, 22, 25, 26], [8, 14, 22, 25, 28], [8, 14, 22, 26, 28], [8, 14, 25, 26, 28], [8, 14, 25, 26, 31], [8, 14, 25, 28, 31], [8, 14, 26, 28, 31], [8, 16, 19, 21, 25], [8, 16, 19, 21, 26], [8, 16, 19, 21, 28], [8, 16, 19, 22, 25], [8, 16, 19, 22, 26], [8, 16, 19, 22, 28], [8, 16, 19, 25, 26], [8, 16, 19, 25, 28], [8, 16, 19, 25, 31], [8, 16, 19, 26, 28], [8, 16, 19, 26, 31], [8, 16, 19, 28, 31], [8, 16, 21, 22, 25], [8, 16, 21, 22, 26], [8, 16, 21, 22, 28], [8, 16, 21, 25, 26], [8, 16, 21, 25, 28], [8, 16, 21, 25, 31], [8, 16, 21, 26, 28], [8, 16, 21, 26, 31], [8, 16, 21, 28, 31], [8, 16, 22, 25, 26], [8, 16, 22, 25, 28], [8, 16, 22, 25, 31], [8, 16, 22, 26, 28], [8, 16, 22, 26, 31], [8, 16, 22, 28, 31], [8, 16, 25, 26, 31], [8, 16, 25, 28, 31], [8, 16, 26, 28, 31], [8, 19, 21, 25, 26], [8, 19, 21, 25, 28], [8, 19, 21, 26, 28], [8, 19, 22, 25, 26], [8, 19, 22, 25, 28], [8, 19, 22, 26, 28], [8, 19, 25, 26, 28], [8, 19, 25, 26, 31], [8, 19, 25, 28, 31], [8, 19, 26, 28, 31], [8, 21, 22, 25, 26], [8, 21, 22, 25, 28], [8, 21, 22, 26, 28], [8, 21, 25, 26, 28], [8, 21, 25, 26, 31], [8, 21, 25, 28, 31], [8, 21, 26, 28, 31], [8, 22, 25, 26, 28], [8, 22, 25, 26, 31], [8, 22, 25, 28, 31], [8, 22, 26, 28, 31], [8, 25, 26, 28, 31], [11, 13, 16, 25, 26], [11, 13, 16, 25, 28], [11, 13, 16, 26, 28], [11, 13, 25, 26, 28], [11, 14, 16, 25, 26], [11, 14, 16, 25, 28], [11, 14, 16, 26, 28], [11, 14, 25, 26, 28], [11, 16, 19, 25, 26], [11, 16, 19, 25, 28], [11, 16, 19, 26, 28], [11, 16, 21, 25, 26], [11, 16, 21, 25, 28], [11, 16, 21, 26, 28], [11, 16, 22, 25, 26], [11, 16, 22, 25, 28], [11, 16, 22, 26, 28], [11, 16, 25, 26, 28], [11, 16, 25, 26, 31], [11, 16, 25, 28, 31], [11, 16, 26, 28, 31], [11, 19, 25, 26, 28], [11, 21, 25, 26, 28], [11, 22, 25, 26, 28], [11, 25, 26, 28, 31], [13, 14, 16, 25, 26], [13, 14, 16, 25, 28], [13, 14, 16, 26, 28], [13, 14, 25, 26, 28], [13, 16, 19, 25, 26], [13, 16, 19, 25, 28], [13, 16, 19, 26, 28], [13, 16, 21, 25, 26], [13, 16, 21, 25, 28], [13, 16, 21, 26, 28], [13, 16, 22, 25, 26], [13, 16, 22, 25, 28], [13, 16, 22, 26, 28], [13, 16, 25, 26, 28], [13, 16, 25, 26, 31], [13, 16, 25, 28, 31], [13, 16, 26, 28, 31], [13, 19, 25, 26, 28], [13, 21, 25, 26, 28], [13, 22, 25, 26, 28], [13, 25, 26, 28, 31], [14, 16, 19, 25, 26], [14, 16, 19, 25, 28], [14, 16, 19, 26, 28], [14, 16, 21, 25, 26], [14, 16, 21, 25, 28], [14, 16, 21, 26, 28], [14, 16, 22, 25, 26], [14, 16, 22, 25, 28], [14, 16, 22, 26, 28], [14, 16, 25, 26, 28], [14, 16, 25, 26, 31], [14, 16, 25, 28, 31], [14, 16, 26, 28, 31], [14, 19, 25, 26, 28], [14, 21, 25, 26, 28], [14, 22, 25, 26, 28], [14, 25, 26, 28, 31], [16, 19, 21, 25, 26], [16, 19, 21, 25, 28], [16, 19, 21, 26, 28], [16, 19, 22, 25, 26], [16, 19, 22, 25, 28], [16, 19, 22, 26, 28], [16, 19, 25, 26, 28], [16, 19, 25, 26, 31], [16, 19, 25, 28, 31], [16, 19, 26, 28, 31], [16, 21, 22, 25, 26], [16, 21, 22, 25, 28], [16, 21, 22, 26, 28], [16, 21, 25, 26, 28], [16, 21, 25, 26, 31], [16, 21, 25, 28, 31], [16, 21, 26, 28, 31], [16, 22, 25, 26, 28], [16, 22, 25, 26, 31], [16, 22, 25, 28, 31], [16, 22, 26, 28, 31], [16, 25, 26, 28, 31], [19, 21, 25, 26, 28], [19, 22, 25, 26, 28], [19, 25, 26, 28, 31], [21, 22, 25, 26, 28], [21, 25, 26, 28, 31], [22, 25, 26, 28, 31]]
def leftK0 : List (List N) := [[0, 3, 5, 6, 9]]
def leftK1 : List (List N) := [[0, 3, 5, 6, 10]]
def leftK2 : List (List N) := [[0, 3, 5, 6, 12]]
def leftK3 : List (List N) := [[0, 3, 5, 6, 15]]
def leftK4 : List (List N) := [[0, 3, 5, 6, 17]]
def leftK5 : List (List N) := [[0, 3, 5, 6, 18]]
def leftK6 : List (List N) := [[0, 3, 5, 6, 20]]
def leftK7 : List (List N) := [[0, 3, 5, 6, 23]]
def leftK8 : List (List N) := [[0, 3, 5, 6, 27]]
def leftK9 : List (List N) := [[0, 3, 5, 6, 29]]
def leftK10 : List (List N) := [[0, 3, 5, 6, 30]]
def leftK11 : List (List N) := [[0, 3, 5, 10, 12]]
def leftK12 : List (List N) := [[0, 3, 5, 10, 20]]
def leftK13 : List (List N) := [[0, 3, 5, 12, 18]]
def leftK14 : List (List N) := [[0, 3, 5, 18, 20]]
def leftK15 : List (List N) := [[0, 3, 6, 9, 12]]
def leftK16 : List (List N) := [[0, 3, 6, 9, 20]]
def leftK17 : List (List N) := [[0, 3, 6, 12, 17]]
def leftK18 : List (List N) := [[0, 3, 6, 17, 20]]
def leftK19 : List (List N) := [[0, 5, 6, 9, 10]]
def leftK20 : List (List N) := [[0, 5, 6, 9, 18]]
def leftK21 : List (List N) := [[0, 5, 6, 10, 17]]
def leftK22 : List (List N) := [[0, 5, 6, 17, 18]]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem leftOK : pool 16777238 false 5 = (leftK0 ++ leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9 ++ leftK10 ++ leftK11 ++ leftK12 ++ leftK13 ++ leftK14 ++ leftK15 ++ leftK16 ++ leftK17 ++ leftK18 ++ leftK19 ++ leftK20 ++ leftK21 ++ leftK22) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem rightOK : pool 16777238 true 5 = rightK := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem groupOK : iso16777238.all (fun t => decide (Rule 16777238 t)) := by decide +kernel
def clues0 := refs25 320 29 0xc908000384003745001f21401110700ca870010c1002261a00cf2300668b8020410001a0a00cb09002c8300194380126120400004488001843800020e00430e000083000dc18004a0a000504001182000641400220c000404000000000004000004040404040f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece0 : Segment leftIds iso16777238 (grid leftK0 rightK) clues0 := by decide +kernel
def clues1 := refs25 320 29 0x7f0b00498e803f42802ce28002d09008886003bc4c01de2200dd0b007286003144000a616008707004f84001ec5c00da0e0001070007820000420009a0c002b05040800800041800020800190804000005410000a0a1008100808080810101010100b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece1 : Segment leftIds iso16777238 (grid leftK1 rightK) clues1 := by decide +kernel
def clues2 := refs25 320 29 0x3905002a8d000543802762a00c711060a008025c2c01661800f10f00618e002fc4c01960e007109005083801f458010a12005509003783800041c0002080c0c0c0c0c040000830000410282802000105000a820300000120c140c0c0c140c0c141414140c0b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece2 : Segment leftIds iso16777238 (grid leftK2 rightK) clues2 := by decide +kernel
def clues3 := refs25 320 42 0x1860a020105008982800bc1402b2080c08100003000d858083410081808080601cb04020400010040c10000001070402000200000008030049c10001000201008001305005182803f420018608140c0c0c1404007b86803643400220c1000000583003342000b20c1008080200348205030000801160a0c00004d82810000400f62e0000081008080000040800018202000000020201400ea0810040c00080000101410100c040404140c0c080000001008080004001010141010141010101410141414101010040c04040c0404040c0c0c0c04040404040c140c40
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece3 : Segment leftIds iso16777238 (grid leftK3 rightK) clues3 := by decide +kernel
def clues4 := refs25 320 33 0x9708000384003745001f21401110700c987803bc1800021c00910b004184000043801a62000a1070006828032c2400ae0e001d0d00498481800011220006d080034848014c2400060a003f090005820181804004a0a000504001182000641400220c020606020202020206020206060606060f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece4 : Segment leftIds iso16777238 (grid leftK4 rightK) clues4 := by decide +kernel
def clues5 := refs25 320 32 0x3f85802348002ca2a00010c00b483004443401fa1000bf060077888036c3000260a0007090066840023c2400b610006506001183001ec5c00d6100067070005828001c14001e0e002b05050900800b41c004e0a001d0605000005410000a0a120a120a0a0a0a12121212120b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece5 : Segment leftIds iso16777238 (grid leftK5 rightK) clues5 := by decide +kernel
def clues6 := refs25 320 32 0x1c828015468002a1c013b15006a85006141c1c0000970b005986002a41401ee1a00db0c0071860000424004e0e00ad08003685800941400fa2c0085090025870014c18005a10002f040b0b0b01000ac18004e08000304000a820380000120c160e0e0e160e0e161616160e0b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece6 : Segment leftIds iso16777238 (grid leftK6 rightK) clues6 := by decide +kernel
def clues7 := refs25 320 39 0x828080800620a060601008883000bc1402b2080e0a120203000b868011c100c14040424242c240c1c1201030401000041c100c040c040404240c012704010501090502000541001420c00ff070060828583838385810001a10007304006c8680044182c2402000d050066840016418005e0c060e0606060e160e020a09004c83018080400f62e12120606060a02020a120a0a0202060e002f820585838181808080838583838084818083c00860812060e020a0202121612120e060606160e0e0a020202120a0a02060212120e0a121612121216120e0e0e0a0a0a0616060230
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece7 : Segment leftIds iso16777238 (grid leftK7 rightK) clues7 := by decide +kernel
def clues8 := refs25 320 43 0xe41400e61602290800378680224181400014f0b00db858017c1c01120a00f7070003828000001661800a905010101010008410000212000104000000000002004241010100404000109000082020202008019e1600d507004a8402000000800220a0a0202080a0a0a00020202000808080800000000080000080000001a002a8480808002808080020000024009e0a0043040505050000000103000ac18004e08020202080804000a820080000120c0a0202020a02020a0a0a0a020b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece8 : Segment leftIds iso16777238 (grid leftK8 rightK) clues8 := by decide +kernel
def clues9 := refs25 320 44 0x4284003041c007a1200a91200b083005d43401aa0a0e000016848039c10021a080404040e04040000838004c1001920e00030d003f8380224181c1c1c180c0c0a000107000083001841001a61200cd0a004a83001f410000208040000008281030303030301010102000360806040e0603000f82001e4181c1c1c08080c080c003706001f830103010100c005a0e0027050303030303060607038005410000a0a0e060e060606060e0e0e0e0e0b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece9 : Segment leftIds iso16777238 (grid leftK9 rightK) clues9 := by decide +kernel
def clues10 := refs25 320 45 0x950500cb84000b414045e0a00dd1400c58304048580803361601a304004b82000242c2c00012b040800000041c01621a161616141414141212080000820000418010a1010000040820002c1800b20a004104090b0909080a028031c34012a101000000c82840505050505050504040404040403400e20c1012121210040010820015c1c2c2c202420200a001307001e83850585008004a0a000d0408080a08090b028006c1000220c121616121212121216121216161616160f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece10 : Segment leftIds iso16777238 (grid leftK10 rightK) clues10 := by decide +kernel
def clues11 := refs25 320 29 0xc908000384003745001f21401110700ca870010c1002261a00cf2300668b8020410001a0a00cb09002c8300194380126120400004488001843800020e00430e000083000dc18004a0a000504001182000641400220c000404000000000004000004040404040f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece11 : Segment leftIds iso16777238 (grid leftK11 rightK) clues11 := by decide +kernel
def clues12 := refs25 320 30 0xe22201470d0300001ec3c027a28004313003784802846400e22c005506001d89002943c00ca20000000008480004100000002506001082000cc380042080000000586818000002200000010000838000424000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece12 : Segment leftIds iso16777238 (grid leftK12 rightK) clues12 := by decide +kernel
def clues13 := refs25 320 28 0x4a88807cc34015a20013d14000088001cc1c000a3200350700018d0010444014e1c008911020200800042400020804040402001382801244800420804000004870100000022004000000838000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece13 : Segment leftIds iso16777238 (grid leftK13 rightK) clues13 := by decide +kernel
def clues14 := refs25 320 33 0x9708000384003745001f21401110700c987803bc1800021c00910b004184000043801a62000a1070006828032c2400ae0e001d0d00498481800011220006d080034848014c2400060a003f090005820181804004a0a000504001182000641400220c020606020202020206020206060606060f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece14 : Segment leftIds iso16777238 (grid leftK14 rightK) clues14 := by decide +kernel
def clues15 := refs25 320 29 0x7f0b00498e803f42802ce28002d09008886003bc4c01de2200dd0b007286003144000a616008707004f84001ec5c00da0e0001070007820000420009a0c002b05040800800041800020800190804000005410000a0a1008100808080810101010100b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece15 : Segment leftIds iso16777238 (grid leftK15 rightK) clues15 := by decide +kernel
def clues16 := refs25 320 27 0x1c44400961201ff04003b87804f450006e3800a718002d82801c454004608003d120042870021c40100000010900008202000003e12002b100909040401800943c00061e08120808030000838000424000208121212121204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece16 : Segment leftIds iso16777238 (grid leftK16 rightK) clues16 := by decide +kernel
def clues17 := refs25 320 25 0x9b1100cf86804f46001962200270e00198f0045c20001e28101001001e8b0020c3c010a200001090000820404040400c0052080027120010820008c40000a1c1010100200008380004240002080a0a0a0a0a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece17 : Segment leftIds iso16777238 (grid leftK17 rightK) clues17 := by decide +kernel
def clues18 := refs25 320 32 0x3f85802348002ca2a00010c00b483004443401fa1000bf060077888036c3000260a0007090066840023c2400b610006506001183001ec5c00d6100067070005828001c14001e0e002b05050900800b41c004e0a001d0605000005410000a0a120a120a0a0a0a12121212120b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece18 : Segment leftIds iso16777238 (grid leftK18 rightK) clues18 := by decide +kernel
def clues19 := refs25 320 29 0x3905002a8d000543802762a00c711060a008025c2c01661800f10f00618e002fc4c01960e007109005083801f458010a12005509003783800041c0002080c0c0c0c0c040000830000410282802000105000a820300000120c140c0c0c140c0c141414140c0b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece19 : Segment leftIds iso16777238 (grid leftK19 rightK) clues19 := by decide +kernel
def clues20 := refs25 320 29 0x1091a000b820039440028224000513008c83000d418000e2e006b18008283001044c000218008710060000004240002080c000029820002440000a0800430400018783000000e1a0c160c0c030000838000424000208161616161604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece20 : Segment leftIds iso16777238 (grid leftK20 rightK) clues20 := by decide +kernel
def clues21 := refs25 320 28 0x4e88800fc341c00007d0f00a089000144802320e003706001b8c80004602800003b15002e86800f4402828020001090000820505050505010002a1400050f00008803800000e1a14140e140300008380004240002080e0e0e0e0e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece21 : Segment leftIds iso16777238 (grid leftK21 rightK) clues21 := by decide +kernel
def clues22 := refs25 320 32 0x1c828015468002a1c013b15006a85006141c1c0000970b005986002a41401ee1a00db0c0071860000424004e0e00ad08003685800941400fa2c0085090025870014c18005a10002f040b0b0b01000ac18004e08000304000a820380000120c160e0e0e160e0e161616160e0b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece22 : Segment leftIds iso16777238 (grid leftK22 rightK) clues22 := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem gridOK : certified 16777238 4 leftIds iso16777238 (clues0 ++ clues1 ++ clues2 ++ clues3 ++ clues4 ++ clues5 ++ clues6 ++ clues7 ++ clues8 ++ clues9 ++ clues10 ++ clues11 ++ clues12 ++ clues13 ++ clues14 ++ clues15 ++ clues16 ++ clues17 ++ clues18 ++ clues19 ++ clues20 ++ clues21 ++ clues22) := by
  refine ⟨groupOK,?_⟩
  have eq : menu 16777238 4 = grid (leftK0 ++ leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9 ++ leftK10 ++ leftK11 ++ leftK12 ++ leftK13 ++ leftK14 ++ leftK15 ++ leftK16 ++ leftK17 ++ leftK18 ++ leftK19 ++ leftK20 ++ leftK21 ++ leftK22) rightK := by
    rw [menu,if_neg (by decide),if_neg (by decide),if_neg (by decide),options,leftOK,rightOK]
    rfl
  rw [eq]
  exact (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together piece0 piece1) piece2) piece3) piece4) piece5) piece6) piece7) piece8) piece9) piece10) piece11) piece12) piece13) piece14) piece15) piece16) piece17) piece18) piece19) piece20) piece21) piece22)

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem route16777238 : RoutedChart 16777238 4 :=
  completeChart _ _ _ _ _ (by decide) pass16777238 gridOK
end Q6TwoAxis.Mid25.D16777238
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
def chunk134217750_0 : List Item := [
(34081769,10,0x1a,[]),
(34082785,3,0x57da,[]),
(34085353,9,0x84a14,[]),
(34086313,6,0x0,[]),
(34089705,8,0x34a,[]),
(34089833,7,0x1ad7b9ad7b94,[]),
(34090721,3,0x3da,[]),
(34090849,3,0x3da,[]),
(34093289,8,0x34a,[]),
(34093417,7,0x12bcb54,[]),
(34094249,6,0x0,[]),
(34094377,6,0x0,[]),
(34097897,8,0x2b8c,[]),
(34098025,7,0x1eff79eebf94,[]),
(34102441,6,0x0,[]),
(34102569,6,0x0,[]),
(34105961,7,0x7b58e2b94,[]),
(34106977,3,0x3da,[]),
(34109545,7,0x12bcb54,[]),
(34110505,6,0x0,[]),
(34114025,9,0x1cd7b94,[]),
(34121961,8,0x34a,[]),
(34122089,7,0x25f,[]),
(34138217,7,0x725f,[]),
(34147049,8,0x294c,[]),
(34147177,7,0x1f4e57da,[]),
(34148065,3,0x15673da,[]),
(34148193,3,0x3da,[])]
def chunk134217750_1 : List Item := [
(34150633,8,0x34a,[]),
(34150761,7,0xf557da,[]),
(34151593,6,0x0,[]),
(34151721,6,0x0,[]),
(34155113,7,0x5d5a,[]),
(34156129,3,0x673da,[]),
(34158697,7,0x5d5a,[]),
(34159657,6,0x0,[]),
(34163305,7,0xbf15a,[]),
(34167849,6,0x0,[]),
(34179305,8,0xd294c,[]),
(34179433,7,0x14e57df,[]),
(34187369,7,0x15f,[]),
(34343905,3,0x15a73da,[11079721594798530590]),
(34351841,3,0xa73da,[]),
(34351969,3,0xa73da,[]),
(34360033,3,0x14a73da,[]),
(34360161,3,0x3da,[]),
(34368097,3,0xa73da,[]),
(34409313,3,0x3da,[]),
(35130793,6,0x0,[]),
(35138729,6,0x0,[]),
(35138857,6,0x0,[]),
(35146921,6,0x1e,[]),
(35147049,6,0x0,[]),
(35154985,6,0x0,[]),
(35196073,6,0x0,[]),
(35196201,6,0x0,[])]
def chunk134217750_2 : List Item := [
(35204137,6,0x0,[]),
(35212329,6,0x0,[]),
(36178665,8,0x14c,[]),
(36178793,7,0x3e5a,[]),
(36179681,3,0x3da,[]),
(36179809,3,0x3da,[]),
(36182249,8,0x34a,[]),
(36182377,7,0x3e5a,[]),
(36183209,6,0x0,[]),
(36183337,6,0x0,[]),
(36186729,7,0x795a,[]),
(36187745,3,0x3da,[]),
(36190313,7,0x795a,[]),
(36191273,6,0x0,[]),
(36194921,7,0xf6725a,[]),
(36199465,6,0x0,[]),
(36210921,8,0x694c,[]),
(36211049,7,0x25f,[]),
(36218985,7,0x15f,[]),
(36244073,7,0x1ad7b9ad7b8c,[]),
(36245089,3,0x1a,[]),
(36247657,7,0x3d5a,[]),
(36248617,6,0x0,[]),
(36276329,7,0x15f,[]),
(36440929,3,0x673da,[]),
(36448865,3,0x673da,[]),
(36457057,3,0x19c673da,[]),
(37227689,6,0x0,[])]
def chunk134217750_3 : List Item := [
(37227817,6,0x0,[]),
(37235753,6,0x0,[]),
(37243945,6,0x0,[]),
(37293097,6,0x0,[]),
(38275817,8,0x14c,[]),
(38275945,7,0x7f15a,[]),
(38280361,6,0x3da,[]),
(38280489,6,0x1a,[]),
(38283881,7,0xaa715a,[]),
(38284897,3,0x3da,[]),
(38287465,7,0xaa715a,[]),
(38288425,6,0x1a,[]),
(38292073,7,0xfe715a,[]),
(38296617,6,0x21a,[]),
(38316137,7,0x715f,[]),
(38341225,7,0xf7fbcedf8c,[]),
(38345769,6,0x1a,[]),
(38538081,3,0x673da,[11061707746044862494]),
(38546017,3,0x673da,[]),
(39324841,6,0x0,[]),
(39324969,6,0xf,[]),
(39332905,6,0x18,[]),
(39341097,6,0xdef3da,[]),
(39390249,6,0x0,[]),
(40372841,7,0xf6b1cd4b8c,[]),
(40373857,3,0x3da,[]),
(40376425,7,0x3d5a,[]),
(40377385,6,0x1a,[])]
def chunk134217750_4 : List Item := [
(40405097,7,0x15f,[]),
(41421865,6,0x0,[]),
(50858473,9,0xd955b4,[]),
(50866409,8,0x34a,[]),
(50866537,7,0x1fffb9fffb94,[]),
(50882665,7,0xae2b94,[]),
(50923881,7,0x156f9ff,[]),
(52955497,7,0x49ff,[]),
(52963433,7,0x2bdf,[]),
(55060585,7,0xc7295f,[]),
(67636201,10,0xeff794,[]),
(67640745,6,0x0,[]),
(67644137,8,0x38c,[]),
(67644265,7,0xeffdcebf94,[]),
(67645153,3,0x3b9,[]),
(67645281,3,0x3b9,[]),
(67647721,8,0x329,[]),
(67647849,7,0x11bc734,[]),
(67648681,6,0x0,[]),
(67648809,6,0x0,[]),
(67652329,8,0xff78c,[]),
(67652457,7,0x7fbcff794,[]),
(67656873,6,0x0,[]),
(67657001,6,0x0,[]),
(67660393,7,0x1dce39986394,[]),
(67664937,6,0x0,[]),
(67676393,8,0x38c,[]),
(67676521,7,0x23f,[])]
def chunk134217750_5 : List Item := [
(67701481,8,0x1fef3ac,[]),
(67701609,7,0x16775ff,[]),
(67706025,6,0x0,[]),
(67706153,6,0x0,[]),
(67709545,7,0xec6ff,[]),
(67710561,3,0x673b9,[]),
(67713129,7,0xbd539,[]),
(67714089,6,0x0,[]),
(67717737,7,0xb76ff,[]),
(67722281,6,0x0,[]),
(67741801,7,0x13f,[]),
(67898337,3,0xea73b9,[]),
(67906273,3,0xa73b9,[]),
(67906401,3,0xa73b9,[]),
(67914465,3,0xa73b9,[]),
(67914593,3,0x3b9,[]),
(67922529,3,0xa73b9,[]),
(68685225,6,0x7fbe,[]),
(68693161,6,0x0,[]),
(68693289,6,0x3fe,[]),
(68701353,6,0x11,[]),
(68701481,6,0x11,[]),
(68709417,6,0x11,[]),
(68750505,6,0x0,[]),
(68750633,6,0xf,[]),
(68758569,6,0x3fe,[]),
(68766761,6,0x17,[]),
(69733097,8,0x38c,[])]
def chunk134217750_6 : List Item := [
(69733225,7,0x2d48bdff,[]),
(69734113,3,0x3b9,[]),
(69734241,3,0x3b9,[]),
(69736681,8,0x329,[]),
(69736809,7,0x7f139,[]),
(69737641,6,0x0,[]),
(69737769,6,0x0,[]),
(69741161,7,0x16a45ff,[]),
(69742177,3,0x219,[]),
(69744745,7,0xfe7139,[]),
(69745705,6,0x0,[]),
(69749353,7,0x16a45ff,[]),
(69753897,6,0x0,[]),
(69765353,8,0x652c,[]),
(69765481,7,0x13f,[]),
(69773417,7,0x13f,[]),
(69798505,7,0xeffdcedf8c,[]),
(69799521,3,0x19,[]),
(69802089,7,0x7f139,[]),
(69803049,6,0x0,[]),
(69830761,7,0x13f,[]),
(69995361,3,0x673b9,[11061707746013405214]),
(70003297,3,0x673b9,[]),
(70782121,6,0x0,[]),
(70782249,6,0xf,[]),
(70790185,6,0x0,[]),
(70798377,6,0x11,[]),
(70847529,6,0x0,[])]
def chunk134217750_7 : List Item := [
(71830249,8,0x38c,[]),
(71830377,7,0x1cec5ff,[]),
(71834793,6,0x10,[]),
(71834921,6,0x3af,[]),
(71838313,7,0x294ac5ff,[]),
(71839329,3,0x3b9,[]),
(71841897,7,0xfe5639,[]),
(71842857,6,0x10,[]),
(71846505,7,0x2bd8c3bf,[]),
(71851049,6,0x10,[]),
(71870569,7,0x723f,[]),
(71895657,7,0x1fff79fff78c,[]),
(71900201,6,0xf,[]),
(72092513,3,0x673b9,[]),
(72879273,6,0x0,[]),
(72879401,6,0xf,[]),
(72887337,6,0x18,[]),
(72895529,6,0x7539,[]),
(72944681,6,0x0,[]),
(73927273,7,0xee71cc478c,[]),
(73931817,6,0x12f,[]),
(74976297,6,0x0,[]),
(84420841,8,0x12c,[]),
(84420969,7,0x1dfffdcebf94,[]),
(86509929,7,0xd625ff,[]),
(86517865,7,0xe725ff,[]),
(100666345,10,0x5633,[]),
(100667361,3,0x0,[])]
def chunk134217750_8 : List Item := [
(100669929,9,0x14ade53,[]),
(100670889,6,0x0,[]),
(100674281,8,0x38c,[]),
(100674409,7,0xbffdcbbf94,[]),
(100675297,3,0x0,[]),
(100675425,3,0x0,[]),
(100677865,8,0x119c66a,[]),
(100677993,7,0xffef4,[]),
(100678825,6,0x0,[]),
(100678953,6,0x0,[]),
(100682473,8,0x11ff78c,[]),
(100682601,7,0xbffbcbbf94,[]),
(100687017,6,0x0,[]),
(100687145,6,0x0,[]),
(100690537,7,0x431c82b94,[]),
(100691553,3,0x0,[]),
(100694121,7,0x7ef4,[]),
(100695081,6,0x0,[]),
(100698601,9,0x2b4ade53,[]),
(100706537,8,0x38c,[]),
(100706665,7,0x13,[]),
(100722793,7,0x13,[]),
(100731625,8,0x5714c,[]),
(100731753,7,0xfbbf7,[]),
(100732641,3,0x0,[]),
(100732769,3,0x0,[]),
(100735209,8,0xa9cd49,[]),
(100735337,7,0x7ff7,[])]
def chunk134217750_9 : List Item := [
(100736169,6,0x0,[]),
(100736297,6,0x0,[]),
(100739689,7,0xfbbf7,[]),
(100740705,3,0x0,[]),
(100743273,7,0x7ff7,[]),
(100744233,6,0x0,[]),
(100747881,7,0x1fef3f7,[]),
(100752425,6,0x0,[]),
(100763881,8,0x134f12c,[]),
(100764009,7,0x7793,[]),
(100771945,7,0x113,[]),
(100928481,3,0x0,[]),
(100936417,3,0x0,[]),
(100936545,3,0x0,[]),
(100944609,3,0x0,[]),
(100944737,3,0x0,[]),
(100952673,3,0x0,[]),
(100993889,3,0x0,[]),
(101188585,10,0x38c73d8b,[]),
(101189601,3,0x520f,[]),
(101190377,8,0x38c,[]),
(101190505,7,0x7f394,[]),
(101191393,3,0x290,[]),
(101191521,3,0x290,[]),
(101192169,9,0xeb5eb,[]),
(101193129,6,0x0,[]),
(101193961,8,0x14a4154a4149,[]),
(101194089,7,0x2b4,[])]
def chunk134217750_10 : List Item := [
(101194921,6,0x0,[]),
(101195049,6,0x0,[]),
(101196521,8,0x318a,[]),
(101196649,7,0xffbefe3f94,[]),
(101197537,3,0x520f,[]),
(101197665,3,0x3cf,[]),
(101198441,7,0x7394,[]),
(101199457,3,0x290,[]),
(101200105,8,0x252a,[]),
(101200233,7,0x7bff4,[]),
(101201065,6,0x0,[]),
(101201193,6,0x0,[]),
(101202025,7,0x154,[]),
(101202985,6,0x0,[]),
(101204713,8,0xeab8c,[]),
(101204841,7,0xfe3f94,[]),
(101206633,7,0x3fde3f94,[]),
(101209257,6,0x0,[]),
(101209385,6,0x0,[]),
(101211177,6,0x0,[]),
(101212777,7,0x83d5c7ab94,[]),
(101213793,3,0x14856ef,[]),
(101216361,7,0x7bff4,[]),
(101217321,6,0x0,[]),
(101220841,9,0x19d8298b,[]),
(101222633,8,0x38c,[]),
(101222761,7,0x72b4,[]),
(101228777,8,0x168318a,[])]
def chunk134217750_11 : List Item := [
(101228905,7,0x595f,[]),
(101230697,7,0x72b4,[]),
(101245033,7,0x295a593f,[]),
(101253865,8,0x294c,[]),
(101253993,7,0x3ef,[]),
(101254881,3,0x1de718f,[]),
(101255009,3,0xf,[]),
(101255785,7,0x1fbf38c,[]),
(101256801,3,0x738c,[]),
(101257449,8,0x2949,[]),
(101257577,7,0x1fadfef,[]),
(101258409,6,0x0,[]),
(101258537,6,0x0,[]),
(101259369,7,0xf76bf,[]),
(101260329,6,0x0,[]),
(101261929,7,0x63dff,[]),
(101262945,3,0x18f,[]),
(101265513,7,0x3dff,[]),
(101266473,6,0x0,[]),
(101270121,7,0x63dff,[]),
(101274665,6,0x0,[]),
(101286121,8,0x5252c,[]),
(101286249,7,0x13f,[]),
(101288041,7,0x578c,[]),
(101294185,7,0x15f,[]),
(101450721,3,0x0,[]),
(101452513,3,0x738c,[]),
(101452641,3,0x7394,[])]
def chunk134217750_12 : List Item := [
(101458785,3,0x0,[]),
(101460577,3,0x7394,[]),
(101466977,3,0x0,[]),
(101468769,3,0xef394,[]),
(101715369,6,0x0,[]),
(101723305,6,0x0,[]),
(101723433,6,0x0,[]),
(101731497,6,0x0,[]),
(101731625,6,0x0,[]),
(101739561,6,0x0,[]),
(101780649,6,0x0,[]),
(101780777,6,0x0,[]),
(101788713,6,0x0,[]),
(101796905,6,0x0,[]),
(102237609,6,0x3fe,[]),
(102239401,6,0x0,[]),
(102239529,6,0xf,[]),
(102245545,6,0x0,[]),
(102245673,6,0x3fe,[]),
(102247465,6,0x0,[]),
(102253737,6,0x2171,[]),
(102253865,6,0x11,[]),
(102255657,6,0x11,[]),
(102261801,6,0x11,[]),
(102302889,6,0x0,[]),
(102303017,6,0xf,[]),
(102304809,6,0x0,[]),
(102310953,6,0x3fe,[])]
def chunk134217750_13 : List Item := [
(102319145,6,0x17,[]),
(102763241,8,0x38c,[]),
(102763369,7,0x5eff,[]),
(102764257,3,0x0,[]),
(102764385,3,0x0,[]),
(102766825,8,0xa9cd49,[]),
(102766953,7,0x5eff,[]),
(102767785,6,0x0,[]),
(102767913,6,0x0,[]),
(102771305,7,0x5eff,[]),
(102772321,3,0x0,[]),
(102774889,7,0x5eff,[]),
(102775849,6,0x0,[]),
(102779497,7,0x5eff,[]),
(102784041,6,0x0,[]),
(102795497,8,0x638c,[]),
(102795625,7,0x13,[]),
(102803561,7,0x13,[]),
(102828649,7,0x3f7e5f8c,[]),
(102829665,3,0x0,[]),
(102832233,7,0x5eff,[]),
(102833193,6,0x0,[]),
(102860905,7,0x13,[]),
(103025377,3,0x0,[]),
(103025505,3,0x0,[]),
(103033441,3,0x0,[]),
(103041633,3,0x0,[]),
(103285481,8,0x14c,[])]
def chunk134217750_14 : List Item := [
(103285609,7,0x7fef,[]),
(103286497,3,0x20f,[]),
(103286625,3,0xf,[]),
(103287401,7,0x738c,[]),
(103288417,3,0x10,[]),
(103289065,8,0x2949,[]),
(103289193,7,0xfc3ef,[]),
(103290025,6,0x0,[]),
(103290153,6,0x0,[]),
(103290985,7,0x25f,[]),
(103291945,6,0x0,[]),
(103293545,7,0x63dff,[]),
(103294561,3,0x18f,[]),
(103297129,7,0x3dff,[]),
(103298089,6,0x0,[]),
(103301737,7,0x63dff,[]),
(103306281,6,0x0,[]),
(103317737,8,0x292c,[]),
(103317865,7,0x13f,[]),
(103319657,7,0x394,[]),
(103325801,7,0x15f,[]),
(103350889,7,0x7ffdc7df8c,[]),
(103351905,3,0xf,[]),
(103354473,7,0x7fef,[]),
(103355433,6,0x0,[]),
(103383145,7,0x13f,[]),
(103547745,3,0x0,[]),
(103812265,6,0x0,[])]
def chunk134217750_15 : List Item := [
(103812393,6,0x0,[]),
(103820329,6,0x0,[]),
(103828521,6,0x0,[]),
(103877673,6,0x0,[]),
(104334505,6,0x0,[]),
(104334633,6,0xf,[]),
(104336425,6,0x0,[]),
(104342569,6,0x0,[]),
(104350761,6,0x171,[]),
(104399913,6,0x0,[]),
(104860393,8,0x38c,[]),
(104860521,7,0x5eff,[]),
(104864937,6,0x233,[]),
(104865065,6,0x13,[]),
(104868457,7,0x5eff,[]),
(104869473,3,0x0,[]),
(104872041,7,0x5eff,[]),
(104873001,6,0x13,[]),
(104876649,7,0x5eff,[]),
(104881193,6,0x2f3,[]),
(104900713,7,0x13,[]),
(104925801,7,0x3f7e5f8c,[]),
(104930345,6,0x13,[]),
(105122529,3,0x0,[]),
(105122657,3,0x0,[]),
(105130593,3,0x0,[]),
(105138785,3,0x0,[]),
(105382633,8,0x14c,[])]
def chunk134217750_16 : List Item := [
(105382761,7,0x7fef,[]),
(105384553,7,0x738c,[]),
(105387177,6,0x7fb0,[]),
(105387305,6,0xf,[]),
(105389097,6,0xf,[]),
(105390697,7,0x63dff,[]),
(105391713,3,0x18f,[]),
(105394281,7,0x3dff,[]),
(105395241,6,0xf,[]),
(105398889,7,0x63dff,[]),
(105403433,6,0x7fb0,[]),
(105422953,7,0x15f,[]),
(105448041,7,0x7ffbc7df8c,[]),
(105452585,6,0xf,[]),
(105644897,3,0x0,[]),
(105909417,6,0x0,[]),
(105909545,6,0xf,[]),
(105917481,6,0x13,[]),
(105925673,6,0x2f3,[]),
(105974825,6,0x0,[]),
(106431657,6,0x0,[]),
(106431785,6,0xf,[]),
(106433577,6,0x0,[]),
(106439721,6,0x9,[]),
(106447913,6,0x3dff,[]),
(106497065,6,0x0,[]),
(106957417,7,0x23c9478c,[]),
(106958433,3,0x0,[])]
def chunk134217750_17 : List Item := [
(106961001,7,0x45eff,[]),
(106961961,6,0x13,[]),
(106989673,7,0x13,[]),
(107219553,3,0x0,[]),
(107479657,7,0x231c9478c,[]),
(107480673,3,0xf,[]),
(107483241,7,0x3ef,[]),
(107484201,6,0xf,[]),
(107511913,7,0x13f,[]),
(108006441,6,0x0,[]),
(108528681,6,0x0,[]),
(117443049,9,0xade53,[]),
(117450985,8,0x14c,[]),
(117451113,7,0x17fffdcbbf94,[]),
(117467241,7,0x179a7979a794,[]),
(117508457,7,0x39bf7b7f7,[]),
(117965289,9,0x18e635eb,[]),
(117967081,8,0x12c,[]),
(117967209,7,0x1f7f394,[]),
(117973353,7,0xfd7efe3f94,[]),
(117975145,7,0x7394,[]),
(119539945,8,0x12c,[]),
(119540073,7,0x95eff,[]),
(119548009,7,0x5eff,[]),
(120062313,7,0x16fc3ef,[]),
(121645161,7,0x5eff,[]),
(123734121,7,0x8947979478c,[]),
(302516969,8,0x34a,[])]
def chunk134217750_18 : List Item := [
(302517097,7,0x3e5a,[]),
(302517985,3,0x57da,[]),
(302518113,3,0x3da,[]),
(302520553,8,0x34a,[]),
(302520681,7,0x3e5a,[]),
(302521513,6,0x0,[]),
(302521641,6,0x0,[]),
(302525033,7,0x5d5a,[]),
(302526049,3,0x3da,[]),
(302528617,7,0x5d5a,[]),
(302529577,6,0x0,[]),
(302533225,7,0xbda5a,[]),
(302537769,6,0x0,[]),
(302549225,8,0x34a,[]),
(302549353,7,0x25f,[]),
(302557289,7,0x15f,[]),
(302582377,7,0x3d5a,[]),
(302583393,3,0x3da,[]),
(302585961,7,0x3d5a,[]),
(302586921,6,0x0,[]),
(302614633,7,0x15f,[]),
(302779105,3,0x1563bda,[]),
(302779233,3,0x3da,[]),
(302787169,3,0x3bda,[]),
(302795361,3,0x2fa,[]),
(303565993,6,0x0,[]),
(303566121,6,0x0,[]),
(303574057,6,0x0,[])]
def chunk134217750_19 : List Item := [
(303582249,6,0x0,[]),
(303631401,6,0x0,[]),
(304613993,7,0x3d5a,[]),
(304615009,3,0x3da,[]),
(304617577,7,0x3d5a,[]),
(304618537,6,0x0,[]),
(304646249,7,0x15f,[]),
(305663017,6,0x0,[]),
(306711145,7,0x7b95a,[]),
(306715689,6,0x1a,[]),
(307760169,6,0x0,[]),
(319293673,8,0x34a,[]),
(319293801,7,0x49ff,[]),
(319301737,7,0x2aff,[]),
(336071401,8,0x460a8c14c,[]),
(336071529,7,0x14ac5ff,[]),
(336075945,6,0x0,[]),
(336076073,6,0x0,[]),
(336079465,7,0x14ac6ff,[]),
(336080481,3,0x5219,[]),
(336083049,7,0xbd639,[]),
(336084009,6,0x0,[]),
(336087657,7,0x14ac6ff,[]),
(336092201,6,0x0,[]),
(336111721,7,0x23f,[]),
(336136809,7,0x1d8bdff,[]),
(336141353,6,0x0,[]),
(336333665,3,0x3b9,[])]
def chunk134217750_20 : List Item := [
(336341601,3,0x2f9,[]),
(336349793,3,0x57b9,[]),
(337120425,6,0x0,[]),
(337120553,6,0xf,[]),
(337128489,6,0x11,[]),
(337136681,6,0x11,[]),
(337185833,6,0x0,[]),
(338168425,7,0x2d28bdff,[]),
(338169441,3,0x1f9,[]),
(338172009,7,0x7b539,[]),
(338172969,6,0x0,[]),
(338200681,7,0x13f,[]),
(339217449,6,0x0,[]),
(340265577,7,0x29dac5ff,[]),
(340270121,6,0x12f,[]),
(341314601,6,0x0,[]),
(352856169,7,0xac6ff,[]),
(369101545,8,0x20a7cd4c,[]),
(369101673,7,0x7ff7,[]),
(369102561,3,0x0,[]),
(369102689,3,0x0,[]),
(369105129,8,0xa9cd49,[]),
(369105257,7,0x7ff7,[]),
(369106089,6,0x0,[]),
(369106217,6,0x0,[]),
(369109609,7,0xfbbf7,[]),
(369110625,3,0x0,[]),
(369113193,7,0x7ff7,[])]
def chunk134217750_21 : List Item := [
(369114153,6,0x0,[]),
(369117801,7,0xfa3f7,[]),
(369122345,6,0x0,[]),
(369133801,8,0x4e098292c,[]),
(369133929,7,0x13,[]),
(369141865,7,0x13,[]),
(369166953,7,0x7ff7,[]),
(369167969,3,0x0,[]),
(369170537,7,0x7ff7,[]),
(369171497,6,0x0,[]),
(369199209,7,0x13,[]),
(369363681,3,0x0,[]),
(369363809,3,0x0,[]),
(369371745,3,0x0,[]),
(369379937,3,0x0,[]),
(369623785,8,0x63d8a,[]),
(369623913,7,0x7fef,[]),
(369624801,3,0xbd20f,[]),
(369624929,3,0xf,[]),
(369625705,7,0x2bf,[]),
(369626721,3,0x290,[]),
(369627369,8,0x2949,[]),
(369627497,7,0x1fa43ef,[]),
(369628329,6,0x0,[]),
(369628457,6,0x0,[]),
(369629289,7,0x2bf,[]),
(369630249,6,0x0,[]),
(369631849,7,0x1063dff,[])]
def chunk134217750_22 : List Item := [
(369632865,3,0x18f,[]),
(369635433,7,0x3dff,[]),
(369636393,6,0x0,[]),
(369640041,7,0x296bbdff,[]),
(369644585,6,0x0,[]),
(369656041,8,0x2949,[]),
(369656169,7,0x13f,[]),
(369657961,7,0x56ac,[]),
(369664105,7,0x15f,[]),
(369689193,7,0x3ef,[]),
(369690209,3,0xf,[]),
(369692777,7,0x7fef,[]),
(369693737,6,0x0,[]),
(369721449,7,0x13f,[]),
(369886049,3,0x0,[]),
(369887841,3,0x75dff,[]),
(370150569,6,0x0,[]),
(370150697,6,0x0,[]),
(370158633,6,0x0,[]),
(370166825,6,0x0,[]),
(370215977,6,0x0,[]),
(370672809,6,0x0,[]),
(370672937,6,0xf,[]),
(370674729,6,0x0,[]),
(370680873,6,0x9,[]),
(370689065,6,0x11,[]),
(370738217,6,0x0,[]),
(371198569,7,0x5eff,[])]
def chunk134217750_23 : List Item := [
(371199585,3,0x0,[]),
(371202153,7,0x5eff,[]),
(371203113,6,0x0,[]),
(371230825,7,0x13,[]),
(371460705,3,0x0,[]),
(371720809,7,0x7fef,[]),
(371721825,3,0xf,[]),
(371724393,7,0x7fef,[]),
(371725353,6,0x0,[]),
(371753065,7,0x13f,[]),
(372247593,6,0x0,[]),
(372769833,6,0x0,[]),
(373295721,7,0x5eff,[]),
(373300265,6,0x13,[]),
(373557857,3,0x0,[]),
(373817961,7,0x7fef,[]),
(373822505,6,0xf,[]),
(374344745,6,0x0,[]),
(374866985,6,0x0,[]),
(385878249,8,0x261354d2c,[]),
(385878377,7,0xdfb7f7,[]),
(385886313,7,0xfbbf7,[]),
(386400617,7,0xaffef,[]),
(386402409,7,0x2ad65dff,[]),
(387975273,7,0x5eff,[]),
(570952169,9,0xdd4a14,[]),
(570960105,8,0x34a,[]),
(570960233,7,0x1ad7b9ad7b94,[])]
def chunk134217750_24 : List Item := [
(570968297,8,0x5412c,[]),
(570968425,7,0x1fcf3f94,[]),
(570976361,7,0x1ed6b1cd2b94,[]),
(571017577,7,0x7abda,[]),
(573049193,7,0x3e5a,[]),
(573057129,7,0x795a,[]),
(575146345,7,0x7b95a,[]),
(575154281,7,0xa6395a,[]),
(575162473,7,0xfa315a,[]),
(604506601,9,0x199,[]),
(604514537,8,0x652c,[]),
(604514665,7,0xffffdcf3f94,[]),
(604522729,8,0x329,[]),
(604522857,7,0x9e2794,[]),
(604530793,7,0x9ce71cca794,[]),
(604572009,7,0x17e3f8c,[]),
(606603625,7,0xe3f8c,[]),
(606611561,7,0x738c,[]),
(608700777,7,0xe3f8c,[]),
(608708713,7,0x738c,[]),
(608716905,7,0x6729,[]),
(637536745,9,0x14b5e53,[]),
(637544681,8,0x9c14c,[]),
(637544809,7,0xbffdcbbf94,[]),
(637552873,8,0x9c12c,[]),
(637553001,7,0x1fcbbf94,[]),
(637560937,7,0x108c31c82794,[]),
(637602153,7,0xc77e77,[])]
def chunk134217750_25 : List Item := [
(638058985,9,0x320c735eb,[]),
(638060777,8,0x5412c,[]),
(638060905,7,0x7f394,[]),
(638067049,7,0xfc16fe3f94,[]),
(638068841,7,0x7394,[]),
(638075241,7,0x3efe3f94,[]),
(638077033,7,0x7394,[]),
(639633641,8,0x9c12c,[]),
(639633769,7,0x27c73f8c,[]),
(639641705,7,0x27cc238c,[]),
(639649897,7,0x13e238c,[]),
(640156009,7,0xb7d6f,[]),
(641730793,8,0x9c12c,[]),
(641730921,7,0xe3f8c,[]),
(641738857,7,0x738c,[]),
(641747049,7,0x738c,[]),
(642253161,7,0x4fd6f,[]),
(643827817,7,0x2538f3089478c,[]),
(839387369,8,0x34a,[]),
(839387497,7,0x3e5a,[]),
(839395433,7,0x5d5a,[]),
(839403625,7,0xbda5a,[]),
(872941801,8,0x329,[]),
(872941929,7,0x11fc7ef,[]),
(872949865,7,0x157cc331,[]),
(872958057,7,0x6729,[]),
(905971945,8,0x4e098292c,[]),
(905972073,7,0x77e77,[])]
def chunk134217750_26 : List Item := [
(905980009,7,0x77e77,[]),
(905988201,7,0x7e77,[]),
(906494313,7,0xb7d6f,[]),
(906496105,7,0x1df7b5305250c,[]),
(908068969,7,0x7eff7b52f5250c,[]),
(910166121,7,0x7eff7b52f5250c,[]),
(2148010985,10,0x339a,[]),
(2148012001,3,0x19,[]),
(2148014569,9,0x19,[]),
(2148015529,6,0x0,[]),
(2148018921,8,0x34a,[]),
(2148019049,7,0xc6bdcd2b94,[]),
(2148019937,3,0x19,[]),
(2148020065,3,0x19,[]),
(2148022505,8,0x34a,[]),
(2148022633,7,0x1594734,[]),
(2148023465,6,0x0,[]),
(2148023593,6,0x0,[]),
(2148027113,8,0xd638c,[]),
(2148027241,7,0x18cf799af794,[]),
(2148031657,6,0x0,[]),
(2148031785,6,0x0,[]),
(2148035177,7,0x6b1cd6394,[]),
(2148036193,3,0x19,[]),
(2148038761,7,0x1594734,[]),
(2148039721,6,0x0,[]),
(2148043241,9,0x19,[]),
(2148051177,8,0x34a,[])]
def chunk134217750_27 : List Item := [
(2148051305,7,0x15e5ab4,[]),
(2148067433,7,0x338e5ab4,[]),
(2148076265,8,0x294c,[]),
(2148076393,7,0x16a455a,[]),
(2148077281,3,0x14e5399,[]),
(2148077409,3,0x7399,[]),
(2148079849,8,0x329,[]),
(2148079977,7,0x2939,[]),
(2148080809,6,0x0,[]),
(2148080937,6,0x0,[]),
(2148084329,7,0x295a,[]),
(2148085345,3,0xe5399,[]),
(2148087913,7,0x2939,[]),
(2148088873,6,0x0,[]),
(2148092521,7,0x16a455a,[]),
(2148097065,6,0x0,[]),
(2148108521,8,0xca52c,[]),
(2148108649,7,0x2939,[]),
(2148116585,7,0x2939,[]),
(2148273121,3,0x3399,[]),
(2148281057,3,0x19,[]),
(2148281185,3,0x83399,[]),
(2148289249,3,0x19,[]),
(2148289377,3,0x399,[]),
(2148297313,3,0x19,[]),
(2148338529,3,0x7399,[]),
(2149060009,6,0x0,[]),
(2149067945,6,0x0,[])]
def chunk134217750_28 : List Item := [
(2149068073,6,0x0,[]),
(2149076137,6,0x18,[]),
(2149076265,6,0x11,[]),
(2149084201,6,0x18,[]),
(2149125289,6,0x0,[]),
(2149125417,6,0x1e,[]),
(2149133353,6,0x0,[]),
(2149141545,6,0x9,[]),
(2150107881,8,0x14c,[]),
(2150108009,7,0x465a,[]),
(2150108897,3,0x19,[]),
(2150109025,3,0x19,[]),
(2150111465,8,0x329,[]),
(2150111593,7,0x4939,[]),
(2150112425,6,0x0,[]),
(2150112553,6,0x0,[]),
(2150115945,7,0x615a,[]),
(2150116961,3,0x19,[]),
(2150119529,7,0x2b19,[]),
(2150120489,6,0x0,[]),
(2150124137,7,0x625a,[]),
(2150128681,6,0x0,[]),
(2150140137,8,0x652c,[]),
(2150140265,7,0x4939,[]),
(2150148201,7,0x2b19,[]),
(2150173289,7,0xc6bdcd4b8c,[]),
(2150174305,3,0x399,[]),
(2150176873,7,0x2939,[])]
def chunk134217750_29 : List Item := [
(2150177833,6,0x0,[]),
(2150205545,7,0xb4b8c,[]),
(2150370145,3,0x3399,[]),
(2150378081,3,0x19,[]),
(2150386273,3,0x19,[]),
(2151156905,6,0x0,[]),
(2151157033,6,0x0,[]),
(2151164969,6,0x0,[]),
(2151173161,6,0x18,[]),
(2151222313,6,0x0,[]),
(2152205033,8,0x14c,[]),
(2152205161,7,0x2958f15a,[]),
(2152209577,6,0x431a,[]),
(2152209705,6,0x423a,[]),
(2152213097,7,0xc455a,[]),
(2152214113,3,0x19,[]),
(2152216681,7,0x2a39,[]),
(2152217641,6,0x431a,[]),
(2152221289,7,0x2b88d71a,[]),
(2152225833,6,0x31a,[]),
(2152245353,7,0x2a39,[]),
(2152270441,7,0xc67bcc478c,[]),
(2152274985,6,0x13a,[]),
(2152467297,3,0x399,[]),
(2152475233,3,0x19,[]),
(2153254057,6,0x0,[]),
(2153254185,6,0x34f,[]),
(2153262121,6,0x18,[])]
def chunk134217750_30 : List Item := [
(2153270313,6,0x31a,[]),
(2153319465,6,0x0,[]),
(2154302057,7,0x1ad639ad638c,[]),
(2154303073,3,0x19,[]),
(2154305641,7,0x2939,[]),
(2154306601,6,0x431a,[]),
(2154334313,7,0x671cce38c,[]),
(2155351081,6,0x0,[]),
(2164787689,9,0x199,[]),
(2164795625,8,0x34a,[]),
(2164795753,7,0xad6bdcd2b94,[]),
(2164811881,7,0x9e2794,[]),
(2164853097,7,0x7badbf3ddabf8c,[]),
(2166884713,7,0x392b3f8c,[]),
(2166892649,7,0x6b4a,[]),
(2168989801,7,0x6b4a,[]),
(2181041129,10,0x1a,[]),
(2181042145,3,0x0,[]),
(2181044713,9,0x253,[]),
(2181045673,6,0x0,[]),
(2181049065,8,0x34a,[]),
(2181049193,7,0x6b52,[]),
(2181050081,3,0x0,[]),
(2181050209,3,0x0,[]),
(2181052649,8,0x34a,[]),
(2181052777,7,0x6b52,[]),
(2181053609,6,0x0,[]),
(2181053737,6,0x0,[])]
def chunk134217750_31 : List Item := [
(2181057257,8,0x2b8c,[]),
(2181057385,7,0x6b52,[]),
(2181061801,6,0x0,[]),
(2181061929,6,0x0,[]),
(2181065321,7,0x6b52,[]),
(2181066337,3,0x0,[]),
(2181068905,7,0x6b52,[]),
(2181069865,6,0x0,[]),
(2181073385,9,0x253,[]),
(2181081321,8,0x34a,[]),
(2181081449,7,0x253,[]),
(2181097577,7,0x253,[]),
(2181106409,8,0x294c,[]),
(2181106537,7,0x4a5a,[]),
(2181107425,3,0x0,[]),
(2181107553,3,0x0,[]),
(2181109993,8,0x734a,[]),
(2181110121,7,0x4a5a,[]),
(2181110953,6,0x0,[]),
(2181111081,6,0x0,[]),
(2181114473,7,0x12a5e5a,[]),
(2181115489,3,0x0,[]),
(2181118057,7,0x12a5e5a,[]),
(2181119017,6,0x0,[]),
(2181122665,7,0x12a5e5a,[]),
(2181127209,6,0x0,[]),
(2181138665,8,0xd294c,[]),
(2181138793,7,0x253,[])]
def chunk134217750_32 : List Item := [
(2181146729,7,0x253,[]),
(2181303265,3,0x0,[]),
(2181311201,3,0x0,[]),
(2181311329,3,0x0,[]),
(2181319393,3,0x0,[]),
(2181319521,3,0x0,[]),
(2181327457,3,0x0,[]),
(2181368673,3,0xe,[1808974350693445662]),
(2181563369,10,0x19a,[]),
(2181564385,3,0x7a90,[]),
(2181565161,8,0x14c,[]),
(2181565289,7,0x7f394,[]),
(2181566177,3,0x21a,[]),
(2181566305,3,0x21a,[]),
(2181566953,9,0x14b,[]),
(2181567913,6,0x0,[]),
(2181568745,8,0x34a,[]),
(2181568873,7,0x4a54,[]),
(2181569705,6,0x0,[]),
(2181569833,6,0x0,[]),
(2181571305,8,0x34a,[]),
(2181571433,7,0x695cd2b94,[]),
(2181572321,3,0x290,[]),
(2181572449,3,0x290,[]),
(2181573225,7,0x7394,[]),
(2181574241,3,0x21a,[]),
(2181574889,8,0x34a,[]),
(2181575017,7,0x14b52b54,[])]
def chunk134217750_33 : List Item := [
(2181575849,6,0x0,[]),
(2181575977,6,0x0,[]),
(2181576809,7,0x154,[]),
(2181577769,6,0x0,[]),
(2181579497,8,0x734a,[]),
(2181579625,7,0x1fc53f94,[]),
(2181581417,7,0x358e2b94,[]),
(2181584041,6,0x0,[]),
(2181584169,6,0x0,[]),
(2181585961,6,0x0,[]),
(2181587561,7,0xae2b94,[]),
(2181588577,3,0x290,[]),
(2181591145,7,0x14b52b54,[]),
(2181592105,6,0x0,[]),
(2181595625,9,0x298b,[]),
(2181597417,8,0x694c,[]),
(2181597545,7,0x12,[]),
(2181603561,8,0x34a,[]),
(2181603689,7,0xae5ab4,[]),
(2181605481,7,0xa,[]),
(2181619817,7,0x34ae5ab4,[]),
(2181628649,8,0x34a,[]),
(2181628777,7,0x295a,[]),
(2181629665,3,0xf738c,[]),
(2181629793,3,0xf,[]),
(2181630569,7,0xbf38c,[]),
(2181631585,3,0x1a,[]),
(2181632233,8,0x34a,[])]
def chunk134217750_34 : List Item := [
(2181632361,7,0x295a,[]),
(2181633193,6,0x0,[]),
(2181633321,6,0x0,[]),
(2181634153,7,0x295a,[]),
(2181635113,6,0x0,[]),
(2181636713,7,0x6b4a,[]),
(2181637729,3,0x18f,[]),
(2181640297,7,0x6b4a,[]),
(2181641257,6,0x0,[]),
(2181644905,7,0x1c5315a,[]),
(2181649449,6,0x0,[]),
(2181660905,8,0x34a,[]),
(2181661033,7,0x295a,[]),
(2181662825,7,0xa,[]),
(2181668969,7,0x6b4a,[]),
(2181825505,3,0xafb8c,[1856358354036776990,6404712501645271070]),
(2181827297,3,0xe719a,[]),
(2181827425,3,0x719a,[]),
(2181833569,3,0x0,[]),
(2181835361,3,0xe729a,[]),
(2181841761,3,0x0,[]),
(2181843553,3,0xc719a,[]),
(2182090153,6,0x0,[]),
(2182098089,6,0x0,[]),
(2182098217,6,0x0,[]),
(2182106281,6,0x0,[]),
(2182106409,6,0x0,[]),
(2182114345,6,0x0,[])]
def chunk134217750_35 : List Item := [
(2182155433,6,0x0,[]),
(2182155561,6,0x0,[]),
(2182163497,6,0x0,[]),
(2182171689,6,0x0,[]),
(2182612393,6,0x0,[]),
(2182614185,6,0x0,[]),
(2182614313,6,0x0,[]),
(2182620329,6,0x0,[]),
(2182620457,6,0x0,[]),
(2182622249,6,0x0,[]),
(2182628521,6,0x18,[]),
(2182628649,6,0x11,[]),
(2182630441,6,0x0,[]),
(2182636585,6,0x18,[]),
(2182677673,6,0x0,[]),
(2182677801,6,0x0,[]),
(2182679593,6,0x0,[]),
(2182685737,6,0x0,[]),
(2182693929,6,0x61a9,[]),
(2183138025,8,0x14c,[]),
(2183138153,7,0x6b52,[]),
(2183139041,3,0x0,[]),
(2183139169,3,0x0,[]),
(2183141609,8,0x34a,[]),
(2183141737,7,0x6b52,[]),
(2183142569,6,0x0,[]),
(2183142697,6,0x0,[]),
(2183146089,7,0x6b52,[])]
def chunk134217750_36 : List Item := [
(2183147105,3,0x0,[]),
(2183149673,7,0x6b52,[]),
(2183150633,6,0x0,[]),
(2183154281,7,0x6b52,[]),
(2183158825,6,0x0,[]),
(2183170281,8,0x694c,[]),
(2183170409,7,0x253,[]),
(2183178345,7,0x253,[]),
(2183203433,7,0x6a5cd4b8c,[]),
(2183204449,3,0x0,[]),
(2183207017,7,0x95e5a,[]),
(2183207977,6,0x0,[]),
(2183235689,7,0x253,[]),
(2183400161,3,0x0,[]),
(2183400289,3,0x0,[]),
(2183408225,3,0x0,[]),
(2183416417,3,0x0,[]),
(2183660265,8,0x34a,[]),
(2183660393,7,0x53d5a,[]),
(2183661281,3,0x10,[]),
(2183661409,3,0xf,[]),
(2183662185,7,0x1ae6b8c,[]),
(2183663201,3,0x1a,[]),
(2183663849,8,0x34a,[]),
(2183663977,7,0x53d5a,[]),
(2183664809,6,0x0,[]),
(2183664937,6,0x0,[]),
(2183665769,7,0x25a,[])]
def chunk134217750_37 : List Item := [
(2183666729,6,0x0,[]),
(2183668329,7,0x6b4a,[]),
(2183669345,3,0x10,[]),
(2183671913,7,0x6b4a,[]),
(2183672873,6,0x0,[]),
(2183676521,7,0x1c5315a,[]),
(2183681065,6,0x0,[]),
(2183692521,8,0x34a,[]),
(2183692649,7,0x295a,[]),
(2183694441,7,0x12,[]),
(2183700585,7,0x6b4a,[]),
(2183725673,7,0x6b4a,[]),
(2183726689,3,0x1e,[]),
(2183729257,7,0x6b4a,[]),
(2183730217,6,0x0,[]),
(2183757929,7,0x6b4a,[]),
(2183922529,3,0x3dc,[]),
(2184187049,6,0x0,[]),
(2184187177,6,0x0,[]),
(2184195113,6,0x0,[]),
(2184203305,6,0x0,[]),
(2184252457,6,0x0,[]),
(2184709289,6,0x0,[]),
(2184709417,6,0x0,[]),
(2184711209,6,0x0,[]),
(2184717353,6,0x0,[]),
(2184725545,6,0x18,[]),
(2184774697,6,0x0,[])]
def chunk134217750_38 : List Item := [
(2185235177,8,0x14c,[]),
(2185235305,7,0x4a5a,[]),
(2185239721,6,0x13,[]),
(2185239849,6,0x13,[]),
(2185243241,7,0x4a5a,[]),
(2185244257,3,0x0,[]),
(2185246825,7,0x4a5a,[]),
(2185247785,6,0x13,[]),
(2185251433,7,0x4a5a,[]),
(2185255977,6,0x13,[]),
(2185275497,7,0x253,[]),
(2185300585,7,0x23c9478c,[]),
(2185305129,6,0x13,[]),
(2185497313,3,0x0,[]),
(2185497441,3,0x0,[]),
(2185505377,3,0x0,[]),
(2185513569,3,0x0,[]),
(2185757417,8,0x34a,[]),
(2185757545,7,0x53d5a,[]),
(2185759337,7,0x738c,[]),
(2185761961,6,0x13a,[]),
(2185762089,6,0x1a,[]),
(2185763881,6,0x1a,[]),
(2185765481,7,0x6b4a,[]),
(2185766497,3,0x10,[]),
(2185769065,7,0x6b4a,[]),
(2185770025,6,0x1a,[]),
(2185773673,7,0x295a,[])]
def chunk134217750_39 : List Item := [
(2185778217,6,0x13a,[]),
(2185797737,7,0x6b4a,[]),
(2185822825,7,0x6b4a,[]),
(2185827369,6,0x1a,[]),
(2186019681,3,0x15,[1838344505283108894]),
(2186284201,6,0x0,[]),
(2186284329,6,0x34f,[]),
(2186292265,6,0x18,[]),
(2186300457,6,0x13,[]),
(2186349609,6,0x0,[]),
(2186806441,6,0x0,[]),
(2186806569,6,0xf,[]),
(2186808361,6,0x0,[]),
(2186814505,6,0x18,[]),
(2186822697,6,0xc353a,[]),
(2186871849,6,0x0,[]),
(2187332201,7,0x6a5cd4b8c,[]),
(2187333217,3,0x0,[]),
(2187335785,7,0x4a5a,[]),
(2187336745,6,0x13,[]),
(2187364457,7,0x253,[]),
(2187594337,3,0x0,[]),
(2187854441,7,0x6b4a,[]),
(2187855457,3,0xf,[]),
(2187858025,7,0x6b4a,[]),
(2187858985,6,0x1a,[]),
(2187886697,7,0x6b4a,[]),
(2188381225,6,0x0,[])]
def chunk134217750_40 : List Item := [
(2188903465,6,0x0,[]),
(2197817833,9,0x253,[]),
(2197825769,8,0x34a,[]),
(2197825897,7,0x6b52,[]),
(2197842025,7,0x6b52,[]),
(2197883241,7,0x9df929bf8c,[]),
(2198340073,9,0x314b,[]),
(2198341865,8,0x14c,[]),
(2198341993,7,0x7f394,[]),
(2198348137,7,0x695cd2b94,[]),
(2198349929,7,0x7394,[]),
(2199914729,8,0x14c,[]),
(2199914857,7,0x6b52,[]),
(2199922793,7,0x6b52,[]),
(2200437097,7,0x1a63f4a,[]),
(2202019945,7,0x6b4a,[]),
(2204108905,7,0x12e4b8c,[]),
(2214595561,10,0x233,[]),
(2214600105,6,0x0,[]),
(2214603497,8,0x38c,[]),
(2214603625,7,0x4e71,[]),
(2214604513,3,0x0,[]),
(2214604641,3,0x0,[]),
(2214607081,8,0x329,[]),
(2214607209,7,0x6731,[]),
(2214608041,6,0x0,[]),
(2214608169,6,0x0,[]),
(2214611689,8,0x118638c,[])]
def chunk134217750_41 : List Item := [
(2214611817,7,0x4e71,[]),
(2214616233,6,0x0,[]),
(2214616361,6,0x0,[]),
(2214619753,7,0x4e71,[]),
(2214624297,6,0x0,[]),
(2214635753,8,0x38c,[]),
(2214635881,7,0x233,[]),
(2214660841,8,0x5714c,[]),
(2214660969,7,0x277e3f8c,[]),
(2214665385,6,0x0,[]),
(2214665513,6,0x0,[]),
(2214668905,7,0x13bf38c,[]),
(2214669921,3,0x0,[]),
(2214672489,7,0x11a5e39,[]),
(2214673449,6,0x0,[]),
(2214677097,7,0x66bd9df91cf78c,[]),
(2214681641,6,0x0,[]),
(2214701161,7,0x233,[]),
(2214857697,3,0x0,[]),
(2214865633,3,0x0,[]),
(2214865761,3,0x0,[]),
(2214873825,3,0x0,[]),
(2214873953,3,0x0,[]),
(2214881889,3,0x0,[]),
(2214923105,3,0xe,[]),
(2215117801,10,0x211ef18b,[]),
(2215119593,8,0x38c,[]),
(2215119721,7,0x7f394,[])]
def chunk134217750_42 : List Item := [
(2215122345,6,0x0,[]),
(2215124137,6,0x0,[]),
(2215124265,6,0x0,[]),
(2215125737,8,0x318a,[]),
(2215125865,7,0x41eb572d07ab94,[]),
(2215126753,3,0x290,[]),
(2215126881,3,0x290,[]),
(2215127657,7,0x7394,[]),
(2215128673,3,0x219,[]),
(2215129321,8,0x329,[]),
(2215129449,7,0x256982734,[]),
(2215130281,6,0x0,[]),
(2215130409,6,0x0,[]),
(2215131241,7,0x2a34,[]),
(2215132201,6,0x0,[]),
(2215133929,8,0xc2b8c,[]),
(2215134057,7,0x7e7bcebf94,[]),
(2215135849,7,0xce39986394,[]),
(2215138473,6,0x0,[]),
(2215138601,6,0x0,[]),
(2215140393,6,0x0,[]),
(2215141993,7,0x671cc2b94,[]),
(2215146537,6,0x0,[]),
(2215157993,8,0x329,[]),
(2215158121,7,0x15e5ab4,[]),
(2215159913,7,0x11,[]),
(2215183081,8,0x294c,[]),
(2215183209,7,0x17e3f8c,[])]
def chunk134217750_43 : List Item := [
(2215185001,7,0xbf38c,[]),
(2215187625,6,0x0,[]),
(2215187753,6,0x0,[]),
(2215189545,6,0x0,[]),
(2215191145,7,0x18f5c56a,[]),
(2215192161,3,0x18f,[]),
(2215194729,7,0x2539,[]),
(2215195689,6,0x0,[]),
(2215199337,7,0xeaafccf78c,[]),
(2215203881,6,0x0,[]),
(2215223401,7,0x2539,[]),
(2215379937,3,0x778c,[]),
(2215381857,3,0x7199,[]),
(2215388001,3,0x0,[]),
(2215389793,3,0xe7299,[]),
(2215396193,3,0x0,[]),
(2215397985,3,0xc7199,[]),
(2215644585,6,0x0,[]),
(2215652521,6,0x0,[]),
(2215652649,6,0x0,[]),
(2215660713,6,0xd,[]),
(2215660841,6,0x0,[]),
(2215668777,6,0x0,[]),
(2215709865,6,0x0,[]),
(2215709993,6,0x11,[]),
(2215717929,6,0x11,[]),
(2215726121,6,0x2f1,[5352159366435308374]),
(2216166825,6,0x13e,[])]
def chunk134217750_44 : List Item := [
(2216168617,6,0x0,[]),
(2216168745,6,0xf,[]),
(2216174761,6,0x0,[]),
(2216174889,6,0x1e,[]),
(2216176681,6,0x0,[]),
(2216182953,6,0x11,[]),
(2216183081,6,0x11,[]),
(2216184873,6,0x11,[]),
(2216191017,6,0x11,[]),
(2216232105,6,0x0,[]),
(2216232233,6,0xf,[]),
(2216234025,6,0x0,[]),
(2216240169,6,0x1e,[]),
(2216248361,6,0x3b7,[]),
(2216692457,8,0x38c,[]),
(2216692585,7,0x27c73f8c,[]),
(2216693473,3,0x0,[]),
(2216693601,3,0x0,[]),
(2216696041,8,0x329,[]),
(2216696169,7,0x148d239,[]),
(2216697001,6,0x0,[]),
(2216697129,6,0x0,[]),
(2216700521,7,0x27cf3b8c,[]),
(2216701537,3,0x0,[]),
(2216704105,7,0x4639,[]),
(2216705065,6,0x0,[]),
(2216708713,7,0x66189f231ce38c,[6504904399156520342]),
(2216713257,6,0x0,[])]
def chunk134217750_45 : List Item := [
(2216724713,8,0x652c,[]),
(2216724841,7,0x233,[]),
(2216732777,7,0x233,[]),
(2216757865,7,0x233973ce8cb8c,[]),
(2216758881,3,0x0,[]),
(2216761449,7,0x722f44a39,[]),
(2216762409,6,0x0,[]),
(2216790121,7,0x233,[]),
(2216954593,3,0x0,[]),
(2216954721,3,0x0,[]),
(2216962657,3,0x0,[]),
(2216970849,3,0x0,[]),
(2217214697,8,0x14c,[]),
(2217214825,7,0xe3f8c,[]),
(2217215713,3,0x10,[]),
(2217215841,3,0xf,[]),
(2217216617,7,0x738c,[]),
(2217217633,3,0x19,[]),
(2217218281,8,0x329,[]),
(2217218409,7,0x4bd39,[]),
(2217219241,6,0x0,[]),
(2217219369,6,0x0,[]),
(2217220201,7,0x139,[]),
(2217221161,6,0x0,[]),
(2217222761,7,0x18f5c56a,[]),
(2217223777,3,0x10,[]),
(2217226345,7,0x2539,[]),
(2217227305,6,0x0,[])]
def chunk134217750_46 : List Item := [
(2217230953,7,0x615cce38c,[]),
(2217235497,6,0x0,[]),
(2217246953,8,0x329,[]),
(2217247081,7,0x2539,[]),
(2217248873,7,0x394,[]),
(2217255017,7,0x2539,[]),
(2217280105,7,0x3bdc74b8c,[]),
(2217281121,3,0xf,[]),
(2217283689,7,0x6729,[]),
(2217284649,6,0x0,[]),
(2217312361,7,0x329,[]),
(2217476961,3,0x3bc,[1838344505251651614]),
(2217741481,6,0x0,[]),
(2217741609,6,0x0,[]),
(2217749545,6,0x0,[]),
(2217757737,6,0x0,[]),
(2217806889,6,0x0,[]),
(2218263721,6,0x0,[]),
(2218263849,6,0xf,[]),
(2218265641,6,0x0,[]),
(2218271785,6,0x0,[]),
(2218279977,6,0x11,[]),
(2218329129,6,0x0,[]),
(2218789609,8,0x38c,[]),
(2218789737,7,0x4e71,[]),
(2218794153,6,0x233,[]),
(2218794281,6,0x233,[]),
(2218797673,7,0x4e71,[])]
def chunk134217750_47 : List Item := [
(2218798689,3,0x0,[]),
(2218801257,7,0x6731,[]),
(2218802217,6,0x233,[]),
(2218805865,7,0x4e71,[]),
(2218810409,6,0x233,[]),
(2218829929,7,0x233,[]),
(2218855017,7,0x11e478c,[]),
(2218859561,6,0x233,[]),
(2219051745,3,0x0,[]),
(2219051873,3,0x0,[]),
(2219059809,3,0x0,[]),
(2219068001,3,0x0,[]),
(2219311849,8,0x14c,[]),
(2219311977,7,0xe3f8c,[]),
(2219313769,7,0x738c,[]),
(2219316393,6,0x10,[]),
(2219316521,6,0xf,[]),
(2219318313,6,0x10,[]),
(2219319913,7,0x18f5c56a,[6490324874972993942]),
(2219320929,3,0x10,[]),
(2219323497,7,0x2539,[]),
(2219324457,6,0x10,[]),
(2219328105,7,0x615cce38c,[]),
(2219332649,6,0x10,[]),
(2219352169,7,0x2539,[]),
(2219377257,7,0x8e7bcec78c,[]),
(2219381801,6,0xf,[]),
(2219574113,3,0x15,[])]
def chunk134217750_48 : List Item := [
(2219838633,6,0x0,[]),
(2219838761,6,0x22f,[]),
(2219846697,6,0x18,[]),
(2219854889,6,0x233,[]),
(2219904041,6,0x0,[]),
(2220360873,6,0x0,[]),
(2220361001,6,0xf,[]),
(2220362793,6,0x0,[]),
(2220368937,6,0x9,[]),
(2220377129,6,0x6729,[]),
(2220426281,6,0x0,[]),
(2220886633,7,0x11e478c,[]),
(2220891177,6,0x233,[]),
(2221148769,3,0x0,[]),
(2221408873,7,0x8e71cc478c,[]),
(2221413417,6,0xf,[]),
(2221935657,6,0x0,[]),
(2222457897,6,0x0,[]),
(2231380201,8,0x12c,[]),
(2231380329,7,0x6731,[]),
(2231902569,7,0x552b573d64ab94,[]),
(2231904361,7,0x7394,[]),
(2233469161,8,0x12c,[]),
(2233469289,7,0x3919bf8c,[]),
(2233477225,7,0x738c,[]),
(2233991529,7,0x1963f29,[]),
(2235574377,7,0x6731,[]),
(2248147945,10,0x562b,[])]
def chunk134217750_49 : List Item := [
(2248148961,3,0x0,[]),
(2248149737,8,0x38c,[]),
(2248149865,7,0x7f394,[]),
(2248150753,3,0x0,[]),
(2248150881,3,0x0,[]),
(2248151529,9,0xa424b,[]),
(2248152489,6,0x0,[]),
(2248153321,8,0x9cd49,[]),
(2248153449,7,0x234,[]),
(2248154281,6,0x0,[]),
(2248154409,6,0x0,[]),
(2248155881,8,0x318a,[]),
(2248156009,7,0x41eb572707ab94,[]),
(2248156897,3,0x0,[]),
(2248157025,3,0x0,[]),
(2248157801,7,0x7394,[]),
(2248158817,3,0x0,[]),
(2248159465,8,0x4d2a,[]),
(2248159593,7,0x17182974,[]),
(2248160425,6,0x0,[]),
(2248160553,6,0x0,[]),
(2248161385,7,0x154,[]),
(2248162345,6,0x0,[]),
(2248164073,8,0x8ab8c,[]),
(2248164201,7,0x1fc8bf94,[]),
(2248165993,7,0x431c82b94,[]),
(2248168617,6,0x0,[]),
(2248168745,6,0x0,[])]
def chunk134217750_50 : List Item := [
(2248170537,6,0x0,[]),
(2248172137,7,0x415c8ab94,[]),
(2248173153,3,0x0,[]),
(2248175721,7,0x2d5182574,[]),
(2248176681,6,0x0,[]),
(2248180201,9,0xbc24b,[]),
(2248181993,8,0x38c,[]),
(2248182121,7,0x11,[]),
(2248188137,8,0x138318a,[]),
(2248188265,7,0x153,[]),
(2248190057,7,0x11,[]),
(2248204393,7,0x133,[]),
(2248213225,8,0x115454c,[]),
(2248213353,7,0x277e3f8c,[]),
(2248214241,3,0x0,[]),
(2248214369,3,0x0,[]),
(2248215145,7,0x13bf38c,[]),
(2248216161,3,0x0,[]),
(2248216809,8,0x2949,[]),
(2248216937,7,0x2374ddeb,[]),
(2248217769,6,0x0,[]),
(2248217897,6,0x0,[]),
(2248218729,7,0x2b3,[]),
(2248219689,6,0x0,[]),
(2248221289,7,0x18f9dd6a,[]),
(2248222305,3,0x0,[]),
(2248224873,7,0x1e99dd6a,[]),
(2248225833,6,0x0,[])]
def chunk134217750_51 : List Item := [
(2248229481,7,0xf54efc7ab8c,[]),
(2248234025,6,0x0,[]),
(2248245481,8,0x5252c,[]),
(2248245609,7,0x133,[]),
(2248247401,7,0x11,[]),
(2248253545,7,0x153,[]),
(2248410081,3,0x0,[]),
(2248411873,3,0x0,[]),
(2248412001,3,0x0,[]),
(2248418017,3,0x0,[]),
(2248418145,3,0x0,[]),
(2248419937,3,0x0,[]),
(2248426209,3,0x0,[]),
(2248426337,3,0x0,[]),
(2248428129,3,0x0,[]),
(2248434273,3,0x0,[]),
(2248475489,3,0x0,[]),
(2248671977,8,0x14c,[]),
(2248672105,7,0x7f394,[]),
(2248672993,3,0x290,[]),
(2248673121,3,0x0,[]),
(2248675561,8,0x149,[]),
(2248675689,7,0x2b4,[]),
(2248676521,6,0x0,[]),
(2248676649,6,0x0,[]),
(2248680041,7,0x7394,[]),
(2248681057,3,0x2cc,[]),
(2248683625,7,0x154,[])]
def chunk134217750_52 : List Item := [
(2248684585,6,0x0,[]),
(2248688233,7,0xae2b94,[]),
(2248692777,6,0x0,[]),
(2248704233,8,0x292c,[]),
(2248704361,7,0x9,[]),
(2248712297,7,0xa,[]),
(2248737385,7,0xbf38c,[]),
(2248738401,3,0x0,[]),
(2248740969,7,0x2d69,[]),
(2248741929,6,0x0,[]),
(2248769641,7,0x9,[]),
(2248934241,3,0x0,[]),
(2249196969,6,0x0,[]),
(2249198761,6,0x0,[]),
(2249198889,6,0x0,[]),
(2249204905,6,0x0,[]),
(2249205033,6,0x0,[]),
(2249206825,6,0x0,[]),
(2249213097,6,0x0,[]),
(2249213225,6,0x0,[]),
(2249215017,6,0x0,[]),
(2249221161,6,0x0,[]),
(2249262249,6,0x0,[]),
(2249262377,6,0x0,[]),
(2249264169,6,0x0,[]),
(2249270313,6,0x0,[]),
(2249278505,6,0x17,[]),
(2249721001,6,0x0,[])]
def chunk134217750_53 : List Item := [
(2249721129,6,0xf,[]),
(2249729065,6,0x0,[]),
(2249737257,6,0x11,[]),
(2249786409,6,0x0,[]),
(2250244841,8,0x14c,[]),
(2250244969,7,0x4f9e73f8c,[]),
(2250245857,3,0x0,[]),
(2250245985,3,0x0,[]),
(2250246761,7,0x27cf3b8c,[]),
(2250247777,3,0x0,[]),
(2250248425,8,0x2949,[]),
(2250248553,7,0x1cf941eb,[]),
(2250249385,6,0x0,[]),
(2250249513,6,0x0,[]),
(2250250345,7,0x4e72,[]),
(2250251305,6,0x0,[]),
(2250252905,7,0x18f9c56a,[]),
(2250253921,3,0x0,[]),
(2250256489,7,0x41334456a,[]),
(2250257449,6,0x0,[]),
(2250261097,7,0xf54f887ab8c,[]),
(2250265641,6,0x0,[]),
(2250277097,8,0x292c,[]),
(2250277225,7,0x133,[]),
(2250279017,7,0x12,[]),
(2250285161,7,0x153,[]),
(2250310249,7,0x2f3973cebcb8c,[]),
(2250311265,3,0x0,[])]
def chunk134217750_54 : List Item := [
(2250313833,7,0x4d69,[]),
(2250314793,6,0x0,[]),
(2250342505,7,0x133,[]),
(2250507105,3,0x0,[]),
(2250508897,3,0x0,[]),
(2250515041,3,0x0,[]),
(2250523233,3,0x0,[]),
(2250769001,7,0x738c,[]),
(2250770017,3,0x0,[]),
(2250772585,7,0x2d69,[]),
(2250773545,6,0x0,[]),
(2250801257,7,0x394,[]),
(2251293865,6,0x0,[]),
(2251293993,6,0x0,[]),
(2251295785,6,0x0,[]),
(2251301929,6,0x0,[]),
(2251310121,6,0x0,[]),
(2251359273,6,0x0,[]),
(2251818025,6,0x0,[]),
(2252341993,8,0x14c,[]),
(2252342121,7,0xe3f8c,[]),
(2252343913,7,0x738c,[]),
(2252346537,6,0x233,[]),
(2252346665,6,0x13,[]),
(2252348457,6,0x13,[]),
(2252350057,7,0x18f9c56a,[6348461486710823318]),
(2252351073,3,0x0,[]),
(2252353641,7,0x41334456a,[])]
def chunk134217750_55 : List Item := [
(2252354601,6,0x13,[]),
(2252358249,7,0x3d5c7ab8c,[]),
(2252362793,6,0x233,[]),
(2252382313,7,0x153,[]),
(2252407401,7,0x23cbc78c,[]),
(2252411945,6,0x13,[]),
(2252604257,3,0x0,[]),
(2252606049,3,0x0,[]),
(2252612193,3,0x0,[]),
(2252866153,7,0x738c,[]),
(2252870697,6,0xf,[]),
(2253391017,6,0x0,[]),
(2253391145,6,0xf,[]),
(2253392937,6,0x0,[]),
(2253399081,6,0x9,[]),
(2253407273,6,0x1d7b633,[]),
(2253456425,6,0x0,[]),
(2253915177,6,0x0,[]),
(2254439017,7,0x23c9478c,[]),
(2254440033,3,0x0,[]),
(2254442601,7,0x3d5342969,[]),
(2254443561,6,0x13,[]),
(2254471273,7,0x133,[]),
(2255488041,6,0x0,[]),
(2264924649,9,0x424b,[]),
(2264926441,8,0x12c,[]),
(2264926569,7,0x117f394,[]),
(2264932585,8,0x318a,[])]
def chunk134217750_56 : List Item := [
(2264932713,7,0xf5ab937ab94,[]),
(2264934505,7,0x7394,[]),
(2264948841,7,0x105279052794,[]),
(2264990057,7,0x117b6e9bd5eb,[]),
(2265448809,7,0x2ab7f394,[]),
(2267021673,7,0x73e49bc1eb,[]),
(2267023465,7,0x738c,[]),
(2267029609,7,0x3d334456a,[]),
(2269126761,7,0x3d334456a,[]),
(2416446185,8,0x34a,[]),
(2416446313,7,0x9465a,[]),
(2416447201,3,0x19,[]),
(2416447329,3,0x19,[]),
(2416449769,8,0x329,[]),
(2416449897,7,0x4a39,[]),
(2416450729,6,0x0,[]),
(2416450857,6,0x0,[]),
(2416454249,7,0x5455a,[]),
(2416455265,3,0x19,[]),
(2416457833,7,0x2a39,[]),
(2416458793,6,0x0,[]),
(2416462441,7,0x9465a,[]),
(2416466985,6,0x0,[]),
(2416478441,8,0x329,[]),
(2416478569,7,0x4a39,[]),
(2416486505,7,0x2a39,[]),
(2416511593,7,0x295a,[]),
(2416512609,3,0x5299,[])]
def chunk134217750_57 : List Item := [
(2416515177,7,0x2939,[]),
(2416516137,6,0x0,[]),
(2416543849,7,0x2939,[]),
(2416708321,3,0x19,[]),
(2416708449,3,0x4199,[]),
(2416716385,3,0x19,[]),
(2416724577,3,0x19,[]),
(2417495209,6,0x0,[]),
(2417495337,6,0x11,[]),
(2417503273,6,0x0,[]),
(2417511465,6,0x11,[]),
(2417560617,6,0x0,[]),
(2418543209,7,0x295a,[]),
(2418544225,3,0x19,[]),
(2418546793,7,0x2939,[]),
(2418547753,6,0x0,[]),
(2418575465,7,0x2939,[]),
(2419592233,6,0x0,[]),
(2420640361,7,0x5455a,[]),
(2420644905,6,0x13a,[]),
(2421689385,6,0x0,[]),
(2433222889,8,0x329,[]),
(2433223017,7,0x325964b31,[]),
(2433230953,7,0x6b4a,[]),
(2449476329,8,0x34a,[]),
(2449476457,7,0x6b52,[]),
(2449477345,3,0x0,[]),
(2449477473,3,0x0,[])]
def chunk134217750_58 : List Item := [
(2449479913,8,0x34a,[]),
(2449480041,7,0x6b52,[]),
(2449480873,6,0x0,[]),
(2449481001,6,0x0,[]),
(2449484393,7,0x6b52,[]),
(2449485409,3,0x0,[]),
(2449487977,7,0x6b52,[]),
(2449488937,6,0x0,[]),
(2449492585,7,0x6b52,[]),
(2449497129,6,0x0,[]),
(2449508585,8,0x34a,[]),
(2449508713,7,0x253,[]),
(2449516649,7,0x253,[]),
(2449541737,7,0x4a5a,[]),
(2449542753,3,0x0,[]),
(2449545321,7,0x4a5a,[]),
(2449546281,6,0x0,[]),
(2449573993,7,0x253,[]),
(2449738465,3,0x0,[]),
(2449738593,3,0x0,[]),
(2449746529,3,0x0,[]),
(2449754721,3,0x0,[]),
(2449998569,8,0x34a,[]),
(2449998697,7,0x295a,[]),
(2449999585,3,0x6290,[]),
(2449999713,3,0xf,[]),
(2450000489,7,0x295a,[]),
(2450001505,3,0x21a,[])]
def chunk134217750_59 : List Item := [
(2450002153,8,0x34a,[]),
(2450002281,7,0x295a,[]),
(2450003113,6,0x0,[]),
(2450003241,6,0x0,[]),
(2450004073,7,0x295a,[]),
(2450005033,6,0x0,[]),
(2450006633,7,0x6b4a,[]),
(2450007649,3,0x290,[]),
(2450010217,7,0x6b4a,[]),
(2450011177,6,0x0,[]),
(2450014825,7,0x295a,[]),
(2450019369,6,0x0,[]),
(2450030825,8,0x34a,[]),
(2450030953,7,0x295a,[]),
(2450032745,7,0xa,[]),
(2450038889,7,0x6b4a,[]),
(2450063977,7,0x6b4a,[]),
(2450064993,3,0xf,[]),
(2450067561,7,0x6b4a,[]),
(2450068521,6,0x0,[]),
(2450096233,7,0x6b4a,[]),
(2450260833,3,0x0,[]),
(2450262625,3,0x36f57b99a,[]),
(2450525353,6,0x0,[]),
(2450525481,6,0x0,[]),
(2450533417,6,0x0,[]),
(2450541609,6,0x0,[]),
(2450590761,6,0x0,[])]
def chunk134217750_60 : List Item := [
(2451047593,6,0x0,[]),
(2451047721,6,0x0,[]),
(2451049513,6,0x0,[]),
(2451055657,6,0x0,[]),
(2451063849,6,0x9,[]),
(2451113001,6,0x0,[]),
(2451573353,7,0x6b52,[]),
(2451574369,3,0x0,[]),
(2451576937,7,0x6b52,[]),
(2451577897,6,0x0,[]),
(2451605609,7,0x253,[]),
(2451835489,3,0x0,[]),
(2452095593,7,0x6b4a,[]),
(2452096609,3,0xf,[]),
(2452099177,7,0x6b4a,[]),
(2452100137,6,0x0,[]),
(2452127849,7,0x6b4a,[]),
(2452622377,6,0x0,[]),
(2453144617,6,0x0,[]),
(2453670505,7,0x4a5a,[]),
(2453675049,6,0x13,[]),
(2453932641,3,0x0,[]),
(2454192745,7,0x6b4a,[]),
(2454197289,6,0x1a,[]),
(2454719529,6,0x0,[]),
(2455241769,6,0x0,[]),
(2466253033,8,0x34a,[]),
(2466253161,7,0x6b52,[])]
def chunk134217750_61 : List Item := [
(2466261097,7,0x6b52,[]),
(2466775401,7,0x6a0c4bf4a,[]),
(2466777193,7,0x6b4a,[]),
(2468350057,7,0x6b52,[]),
(2483030761,8,0x20a8cd4c,[]),
(2483030889,7,0x4e71,[]),
(2483035305,6,0x0,[]),
(2483035433,6,0x0,[]),
(2483038825,7,0x4e71,[]),
(2483039841,3,0x0,[]),
(2483042409,7,0x6731,[]),
(2483043369,6,0x0,[]),
(2483047017,7,0x4e71,[]),
(2483051561,6,0x0,[]),
(2483071081,7,0x233,[]),
(2483096169,7,0x2738bd0a7a9cc,[]),
(2483100713,6,0x0,[]),
(2483292897,3,0x0,[]),
(2483293025,3,0x0,[]),
(2483300961,3,0x0,[]),
(2483309153,3,0x0,[]),
(2483553001,8,0xf63d8a,[]),
(2483553129,7,0x2b4ac56f,[]),
(2483554921,7,0x23183d0a7a9cc,[]),
(2483557545,6,0x0,[]),
(2483557673,6,0x0,[]),
(2483559465,6,0x0,[]),
(2483561065,7,0x418f5c56a,[5355417768875628950])]
def chunk134217750_62 : List Item := [
(2483562081,3,0x290,[]),
(2483564649,7,0x2539,[]),
(2483565609,6,0x0,[]),
(2483569257,7,0x52ab82b31,[]),
(2483573801,6,0x0,[]),
(2483593321,7,0x2539,[]),
(2483618409,7,0xf5bd6a,[]),
(2483622953,6,0x0,[]),
(2483815265,3,0x0,[]),
(2484079785,6,0x0,[]),
(2484079913,6,0x0,[]),
(2484087849,6,0x0,[]),
(2484096041,6,0x0,[]),
(2484145193,6,0x0,[]),
(2484602025,6,0x0,[]),
(2484602153,6,0xf,[]),
(2484603945,6,0x0,[]),
(2484610089,6,0x9,[]),
(2484618281,6,0x11,[]),
(2484667433,6,0x0,[]),
(2485127785,7,0x23283d0a7a9cc,[5352053263293851030]),
(2485128801,3,0x0,[]),
(2485131369,7,0x4639,[]),
(2485132329,6,0x0,[]),
(2485160041,7,0x233,[]),
(2485389921,3,0x0,[]),
(2485650025,7,0xf5bd6a,[]),
(2485651041,3,0xf,[])]
def chunk134217750_63 : List Item := [
(2485653609,7,0x6729,[]),
(2485654569,6,0x0,[]),
(2485682281,7,0x6729,[]),
(2486176809,6,0x0,[]),
(2486699049,6,0x0,[]),
(2487224937,7,0x4e71,[]),
(2487229481,6,0x233,[]),
(2487487073,3,0x0,[]),
(2487747177,7,0xf5c56a,[]),
(2487751721,6,0xf,[]),
(2488273961,6,0x0,[]),
(2488796201,6,0x0,[]),
(2499815529,7,0x6731,[]),
(2501904489,7,0x6729,[]),
(2516583145,8,0xf63d8a,[]),
(2516583273,7,0x456f,[]),
(2516584161,3,0x0,[]),
(2516584289,3,0x0,[]),
(2516585065,7,0x23183d0a7a9cc,[]),
(2516586081,3,0x0,[]),
(2516586729,8,0x2949,[]),
(2516586857,7,0xbca29a41eb,[]),
(2516587689,6,0x0,[]),
(2516587817,6,0x0,[]),
(2516588649,7,0x4e71,[]),
(2516589609,6,0x0,[]),
(2516591209,7,0x418f9c56a,[5213554380613458326]),
(2516592225,3,0x0,[])]
def chunk134217750_64 : List Item := [
(2516594793,7,0x7c133bc56a,[]),
(2516595753,6,0x0,[]),
(2516599401,7,0x9aa71,[]),
(2516603945,6,0x0,[]),
(2516615401,8,0x2949,[]),
(2516615529,7,0x133,[]),
(2516617321,7,0x11,[]),
(2516623465,7,0x153,[]),
(2516648553,7,0xf9dd6a,[]),
(2516649569,3,0x0,[]),
(2516652137,7,0x1ea9dd69,[]),
(2516653097,6,0x0,[]),
(2516680809,7,0x133,[]),
(2516845281,3,0x0,[]),
(2516845409,3,0x0,[]),
(2516847201,3,0x0,[]),
(2516853345,3,0x0,[]),
(2516861537,3,0x0,[]),
(2517107305,7,0x2d6a,[]),
(2517108321,3,0x0,[]),
(2517110889,7,0x2d69,[]),
(2517111849,6,0x0,[]),
(2517139561,7,0x9,[]),
(2517632169,6,0x0,[]),
(2517632297,6,0x0,[]),
(2517634089,6,0x0,[]),
(2517640233,6,0x0,[]),
(2517648425,6,0x0,[])]
def chunk134217750_65 : List Item := [
(2517697577,6,0x0,[]),
(2518156329,6,0x0,[]),
(2518680169,7,0xf9bd6a,[]),
(2518681185,3,0x0,[]),
(2518683753,7,0x3d5344969,[]),
(2518684713,6,0x0,[]),
(2518712425,7,0x133,[]),
(2519729193,6,0x0,[]),
(2520777321,7,0xf9c56a,[]),
(2520781865,6,0x13,[]),
(2521826345,6,0x0,[]),
(2533359849,8,0x2949,[]),
(2533359977,7,0x2f28a5eb,[]),
(2533361769,7,0x36b38cd53425ac,[]),
(2533367913,7,0x3d33bc56a,[]),
(2684881385,9,0x19,[]),
(2684889321,8,0x34a,[]),
(2684889449,7,0x18d6bdcd2b94,[]),
(2684897513,8,0x329,[]),
(2684897641,7,0x9e2794,[]),
(2684905577,7,0x1ad639ad6394,[]),
(2684946793,7,0x255a,[]),
(2686978409,7,0x265a,[]),
(2686986345,7,0x615a,[]),
(2689075561,7,0x455a,[]),
(2689083497,7,0x455a,[]),
(2689091689,7,0x271a,[]),
(2717911529,9,0x253,[])]
def chunk134217750_66 : List Item := [
(2717919465,8,0x34a,[]),
(2717919593,7,0x6b52,[]),
(2717927657,8,0x9412c,[]),
(2717927785,7,0x6b52,[]),
(2717935721,7,0x6b52,[]),
(2717976937,7,0x4a5a,[]),
(2718433769,9,0x14b,[]),
(2718435561,8,0x694c,[]),
(2718435689,7,0x7f394,[]),
(2718441833,7,0x695cd2b94,[]),
(2718443625,7,0x1ae6b94,[]),
(2718450025,7,0x293c52794,[]),
(2718451817,7,0x7394,[]),
(2720008425,8,0x694c,[]),
(2720008553,7,0x6b52,[]),
(2720016489,7,0x6b52,[]),
(2720024681,7,0x6b52,[]),
(2720530793,7,0xa63d5a,[]),
(2722105577,8,0x694c,[]),
(2722105705,7,0xe9525a,[]),
(2722113641,7,0x4a5a,[]),
(2722121833,7,0x4a5a,[]),
(2722627945,7,0xa63d5a,[]),
(2724202601,7,0x6a5cd4b8c,[]),
(2751465961,9,0x19,[]),
(2751473897,8,0x652c,[]),
(2751474025,7,0x6731,[]),
(2751482089,8,0x329,[])]
def chunk134217750_67 : List Item := [
(2751482217,7,0x6731,[]),
(2751490153,7,0x6731,[]),
(2751531369,7,0x5f919bf8c,[]),
(2751988201,9,0x199,[]),
(2751989993,8,0x652c,[]),
(2751990121,7,0x7f394,[]),
(2751996265,7,0x12b572d04ab94,[]),
(2751998057,7,0x7394,[]),
(2752004457,7,0x9e2794,[]),
(2752006249,7,0x7394,[]),
(2753562857,8,0x652c,[]),
(2753562985,7,0x9f1d19bf8c,[]),
(2753570921,7,0x27cc238c,[]),
(2753579113,7,0x6729,[]),
(2754085225,7,0xcbf29,[]),
(2755660009,8,0x652c,[]),
(2755660137,7,0x6731,[]),
(2755668073,7,0x6731,[]),
(2755676265,7,0x6731,[]),
(2756182377,7,0xcbf29,[]),
(2757757033,7,0x663ccc78c,[]),
(2785018345,9,0xfa424b,[]),
(2785020137,8,0x9c12c,[]),
(2785020265,7,0x7f394,[]),
(2785026281,8,0x138318a,[]),
(2785026409,7,0x1eb572707ab94,[]),
(2785028201,7,0x7394,[]),
(2785034473,8,0x1383189,[])]
def chunk134217750_68 : List Item := [
(2785034601,7,0x7a7927a794,[]),
(2785036393,7,0x7394,[]),
(2785042537,7,0x14b4f31052794,[]),
(2785083753,7,0x11ba5eb,[]),
(2785542505,7,0x7f394,[]),
(2787115369,7,0x1cf925eb,[]),
(2787117161,7,0x27cc238c,[]),
(2787123305,7,0x41334456a,[]),
(2789212521,7,0x1af8a5eb,[]),
(2789214313,7,0x738c,[]),
(2789220457,7,0x41334456a,[]),
(2789228649,7,0x415344969,[]),
(2953316585,8,0x329,[]),
(2953316713,7,0x465a,[]),
(2953324649,7,0x455a,[]),
(2953332841,7,0x265a,[]),
(2986346729,8,0x34a,[]),
(2986346857,7,0x6b52,[]),
(2986354793,7,0x6b52,[]),
(2986362985,7,0x6b52,[]),
(2986869097,7,0x295a,[]),
(2986870889,7,0x295a,[]),
(2988443753,7,0x6b52,[]),
(2990540905,7,0x4a5a,[]),
(3019901161,8,0x329,[]),
(3019901289,7,0x6731,[]),
(3019909225,7,0x6731,[]),
(3019917417,7,0x6731,[])]
def chunk134217750_69 : List Item := [
(3020423529,7,0x6729,[]),
(3020425321,7,0x6729,[]),
(3021998185,7,0x6729,[]),
(3024095337,7,0x6731,[]),
(3053453545,8,0x2f062949,[]),
(3053453673,7,0x17945eb,[]),
(3053455465,7,0x2718c1a95250c,[]),
(3053461609,7,0x7c1334456a,[]),
(3053469801,7,0x7c15344969,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def rows134217750 := chunk134217750_0 ++ chunk134217750_1 ++ chunk134217750_2 ++ chunk134217750_3 ++ chunk134217750_4 ++ chunk134217750_5 ++ chunk134217750_6 ++ chunk134217750_7 ++ chunk134217750_8 ++ chunk134217750_9 ++ chunk134217750_10 ++ chunk134217750_11 ++ chunk134217750_12 ++ chunk134217750_13 ++ chunk134217750_14 ++ chunk134217750_15 ++ chunk134217750_16 ++ chunk134217750_17 ++ chunk134217750_18 ++ chunk134217750_19 ++ chunk134217750_20 ++ chunk134217750_21 ++ chunk134217750_22 ++ chunk134217750_23 ++ chunk134217750_24 ++ chunk134217750_25 ++ chunk134217750_26 ++ chunk134217750_27 ++ chunk134217750_28 ++ chunk134217750_29 ++ chunk134217750_30 ++ chunk134217750_31 ++ chunk134217750_32 ++ chunk134217750_33 ++ chunk134217750_34 ++ chunk134217750_35 ++ chunk134217750_36 ++ chunk134217750_37 ++ chunk134217750_38 ++ chunk134217750_39 ++ chunk134217750_40 ++ chunk134217750_41 ++ chunk134217750_42 ++ chunk134217750_43 ++ chunk134217750_44 ++ chunk134217750_45 ++ chunk134217750_46 ++ chunk134217750_47 ++ chunk134217750_48 ++ chunk134217750_49 ++ chunk134217750_50 ++ chunk134217750_51 ++ chunk134217750_52 ++ chunk134217750_53 ++ chunk134217750_54 ++ chunk134217750_55 ++ chunk134217750_56 ++ chunk134217750_57 ++ chunk134217750_58 ++ chunk134217750_59 ++ chunk134217750_60 ++ chunk134217750_61 ++ chunk134217750_62 ++ chunk134217750_63 ++ chunk134217750_64 ++ chunk134217750_65 ++ chunk134217750_66 ++ chunk134217750_67 ++ chunk134217750_68 ++ chunk134217750_69
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_0 : chunk134217750_0.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_1 : chunk134217750_1.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_2 : chunk134217750_2.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_3 : chunk134217750_3.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_4 : chunk134217750_4.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_5 : chunk134217750_5.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_6 : chunk134217750_6.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_7 : chunk134217750_7.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_8 : chunk134217750_8.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_9 : chunk134217750_9.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_10 : chunk134217750_10.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_11 : chunk134217750_11.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_12 : chunk134217750_12.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_13 : chunk134217750_13.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_14 : chunk134217750_14.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_15 : chunk134217750_15.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_16 : chunk134217750_16.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_17 : chunk134217750_17.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_18 : chunk134217750_18.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_19 : chunk134217750_19.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_20 : chunk134217750_20.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_21 : chunk134217750_21.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_22 : chunk134217750_22.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_23 : chunk134217750_23.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_24 : chunk134217750_24.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_25 : chunk134217750_25.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_26 : chunk134217750_26.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_27 : chunk134217750_27.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_28 : chunk134217750_28.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_29 : chunk134217750_29.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_30 : chunk134217750_30.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_31 : chunk134217750_31.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_32 : chunk134217750_32.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_33 : chunk134217750_33.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_34 : chunk134217750_34.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_35 : chunk134217750_35.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_36 : chunk134217750_36.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_37 : chunk134217750_37.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_38 : chunk134217750_38.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_39 : chunk134217750_39.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_40 : chunk134217750_40.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_41 : chunk134217750_41.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_42 : chunk134217750_42.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_43 : chunk134217750_43.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_44 : chunk134217750_44.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_45 : chunk134217750_45.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_46 : chunk134217750_46.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_47 : chunk134217750_47.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_48 : chunk134217750_48.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_49 : chunk134217750_49.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_50 : chunk134217750_50.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_51 : chunk134217750_51.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_52 : chunk134217750_52.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_53 : chunk134217750_53.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_54 : chunk134217750_54.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_55 : chunk134217750_55.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_56 : chunk134217750_56.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_57 : chunk134217750_57.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_58 : chunk134217750_58.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_59 : chunk134217750_59.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_60 : chunk134217750_60.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_61 : chunk134217750_61.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_62 : chunk134217750_62.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_63 : chunk134217750_63.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_64 : chunk134217750_64.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_65 : chunk134217750_65.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_66 : chunk134217750_66.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_67 : chunk134217750_67.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_68 : chunk134217750_68.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok134217750_69 : chunk134217750_69.all (routeTest 134217750) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
private theorem joinRows134217750 {l r : List Item}
    (a : l.all (routeTest 134217750)) (b : r.all (routeTest 134217750)) :
    (l ++ r).all (routeTest 134217750) := by
  rw [List.all_append, a, b]
  rfl

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem pass134217750 : rows134217750.all (routeTest 134217750) :=
  (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 (joinRows134217750 ok134217750_0 ok134217750_1) ok134217750_2) ok134217750_3) ok134217750_4) ok134217750_5) ok134217750_6) ok134217750_7) ok134217750_8) ok134217750_9) ok134217750_10) ok134217750_11) ok134217750_12) ok134217750_13) ok134217750_14) ok134217750_15) ok134217750_16) ok134217750_17) ok134217750_18) ok134217750_19) ok134217750_20) ok134217750_21) ok134217750_22) ok134217750_23) ok134217750_24) ok134217750_25) ok134217750_26) ok134217750_27) ok134217750_28) ok134217750_29) ok134217750_30) ok134217750_31) ok134217750_32) ok134217750_33) ok134217750_34) ok134217750_35) ok134217750_36) ok134217750_37) ok134217750_38) ok134217750_39) ok134217750_40) ok134217750_41) ok134217750_42) ok134217750_43) ok134217750_44) ok134217750_45) ok134217750_46) ok134217750_47) ok134217750_48) ok134217750_49) ok134217750_50) ok134217750_51) ok134217750_52) ok134217750_53) ok134217750_54) ok134217750_55) ok134217750_56) ok134217750_57) ok134217750_58) ok134217750_59) ok134217750_60) ok134217750_61) ok134217750_62) ok134217750_63) ok134217750_64) ok134217750_65) ok134217750_66) ok134217750_67) ok134217750_68) ok134217750_69)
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
namespace Q6TwoAxis.Mid25.D134217750
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def iso134217750 : List Nat := [1530900852477891055175872160316646010690936063784440064, 1530900852477531365737186836795318132733217603450245376, 1529451041471011278576686140956149044131415009773801504, 1529451041470651589138000817434821166173696549439606816]
def leftIds := rows134217750.map Prod.fst
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def tree : Keys := (.fork 2181833569 (.fork 108006441 (.fork 100698601 (.fork 55060585 (.fork 36179681 (.fork 34151593 (.fork 34102569 (.fork 34090849 (.fork 34086313 (.fork 34082785 (.tip 34081769) (.fork 34085353 (.tip 34082785) (.tip 34085353))) (.fork 34089833 (.fork 34089705 (.tip 34086313) (.tip 34089705)) (.fork 34090721 (.tip 34089833) (.tip 34090721)))) (.fork 34094377 (.fork 34093417 (.fork 34093289 (.tip 34090849) (.tip 34093289)) (.fork 34094249 (.tip 34093417) (.tip 34094249))) (.fork 34098025 (.fork 34097897 (.tip 34094377) (.tip 34097897)) (.fork 34102441 (.tip 34098025) (.tip 34102441))))) (.fork 34122089 (.fork 34109545 (.fork 34105961 (.tip 34102569) (.fork 34106977 (.tip 34105961) (.tip 34106977))) (.fork 34114025 (.fork 34110505 (.tip 34109545) (.tip 34110505)) (.fork 34121961 (.tip 34114025) (.tip 34121961)))) (.fork 34148065 (.fork 34147049 (.fork 34138217 (.tip 34122089) (.tip 34138217)) (.fork 34147177 (.tip 34147049) (.tip 34147177))) (.fork 34150633 (.fork 34148193 (.tip 34148065) (.tip 34148193)) (.fork 34150761 (.tip 34150633) (.tip 34150761)))))) (.fork 34360161 (.fork 34167849 (.fork 34156129 (.fork 34151721 (.tip 34151593) (.fork 34155113 (.tip 34151721) (.tip 34155113))) (.fork 34159657 (.fork 34158697 (.tip 34156129) (.tip 34158697)) (.fork 34163305 (.tip 34159657) (.tip 34163305)))) (.fork 34343905 (.fork 34179433 (.fork 34179305 (.tip 34167849) (.tip 34179305)) (.fork 34187369 (.tip 34179433) (.tip 34187369))) (.fork 34351969 (.fork 34351841 (.tip 34343905) (.tip 34351841)) (.fork 34360033 (.tip 34351969) (.tip 34360033))))) (.fork 35147049 (.fork 35130793 (.fork 34368097 (.tip 34360161) (.fork 34409313 (.tip 34368097) (.tip 34409313))) (.fork 35138857 (.fork 35138729 (.tip 35130793) (.tip 35138729)) (.fork 35146921 (.tip 35138857) (.tip 35146921)))) (.fork 35204137 (.fork 35196073 (.fork 35154985 (.tip 35147049) (.tip 35154985)) (.fork 35196201 (.tip 35196073) (.tip 35196201))) (.fork 36178665 (.fork 35212329 (.tip 35204137) (.tip 35212329)) (.fork 36178793 (.tip 36178665) (.tip 36178793))))))) (.fork 38280361 (.fork 36244073 (.fork 36187745 (.fork 36182377 (.fork 36179809 (.tip 36179681) (.fork 36182249 (.tip 36179809) (.tip 36182249))) (.fork 36183337 (.fork 36183209 (.tip 36182377) (.tip 36183209)) (.fork 36186729 (.tip 36183337) (.tip 36186729)))) (.fork 36199465 (.fork 36191273 (.fork 36190313 (.tip 36187745) (.tip 36190313)) (.fork 36194921 (.tip 36191273) (.tip 36194921))) (.fork 36211049 (.fork 36210921 (.tip 36199465) (.tip 36210921)) (.fork 36218985 (.tip 36211049) (.tip 36218985))))) (.fork 36457057 (.fork 36248617 (.fork 36245089 (.tip 36244073) (.fork 36247657 (.tip 36245089) (.tip 36247657))) (.fork 36440929 (.fork 36276329 (.tip 36248617) (.tip 36276329)) (.fork 36448865 (.tip 36440929) (.tip 36448865)))) (.fork 37243945 (.fork 37227817 (.fork 37227689 (.tip 36457057) (.tip 37227689)) (.fork 37235753 (.tip 37227817) (.tip 37235753))) (.fork 38275817 (.fork 37293097 (.tip 37243945) (.tip 37293097)) (.fork 38275945 (.tip 38275817) (.tip 38275945)))))) (.fork 39332905 (.fork 38296617 (.fork 38284897 (.fork 38280489 (.tip 38280361) (.fork 38283881 (.tip 38280489) (.tip 38283881))) (.fork 38288425 (.fork 38287465 (.tip 38284897) (.tip 38287465)) (.fork 38292073 (.tip 38288425) (.tip 38292073)))) (.fork 38538081 (.fork 38341225 (.fork 38316137 (.tip 38296617) (.tip 38316137)) (.fork 38345769 (.tip 38341225) (.tip 38345769))) (.fork 39324841 (.fork 38546017 (.tip 38538081) (.tip 38546017)) (.fork 39324969 (.tip 39324841) (.tip 39324969))))) (.fork 41421865 (.fork 40373857 (.fork 39390249 (.fork 39341097 (.tip 39332905) (.tip 39341097)) (.fork 40372841 (.tip 39390249) (.tip 40372841))) (.fork 40377385 (.fork 40376425 (.tip 40373857) (.tip 40376425)) (.fork 40405097 (.tip 40377385) (.tip 40405097)))) (.fork 50882665 (.fork 50866409 (.fork 50858473 (.tip 41421865) (.tip 50858473)) (.fork 50866537 (.tip 50866409) (.tip 50866537))) (.fork 52955497 (.fork 50923881 (.tip 50882665) (.tip 50923881)) (.fork 52963433 (.tip 52955497) (.tip 52963433)))))))) (.fork 69765353 (.fork 67898337 (.fork 67660393 (.fork 67647721 (.fork 67644137 (.fork 67636201 (.tip 55060585) (.fork 67640745 (.tip 67636201) (.tip 67640745))) (.fork 67645153 (.fork 67644265 (.tip 67644137) (.tip 67644265)) (.fork 67645281 (.tip 67645153) (.tip 67645281)))) (.fork 67652329 (.fork 67648681 (.fork 67647849 (.tip 67647721) (.tip 67647849)) (.fork 67648809 (.tip 67648681) (.tip 67648809))) (.fork 67656873 (.fork 67652457 (.tip 67652329) (.tip 67652457)) (.fork 67657001 (.tip 67656873) (.tip 67657001))))) (.fork 67706153 (.fork 67676521 (.fork 67664937 (.tip 67660393) (.fork 67676393 (.tip 67664937) (.tip 67676393))) (.fork 67701609 (.fork 67701481 (.tip 67676521) (.tip 67701481)) (.fork 67706025 (.tip 67701609) (.tip 67706025)))) (.fork 67714089 (.fork 67710561 (.fork 67709545 (.tip 67706153) (.tip 67709545)) (.fork 67713129 (.tip 67710561) (.tip 67713129))) (.fork 67722281 (.fork 67717737 (.tip 67714089) (.tip 67717737)) (.fork 67741801 (.tip 67722281) (.tip 67741801)))))) (.fork 68766761 (.fork 68693161 (.fork 67914465 (.fork 67906273 (.tip 67898337) (.fork 67906401 (.tip 67906273) (.tip 67906401))) (.fork 67922529 (.fork 67914593 (.tip 67914465) (.tip 67914593)) (.fork 68685225 (.tip 67922529) (.tip 68685225)))) (.fork 68709417 (.fork 68701353 (.fork 68693289 (.tip 68693161) (.tip 68693289)) (.fork 68701481 (.tip 68701353) (.tip 68701481))) (.fork 68750633 (.fork 68750505 (.tip 68709417) (.tip 68750505)) (.fork 68758569 (.tip 68750633) (.tip 68758569))))) (.fork 69737641 (.fork 69734113 (.fork 69733097 (.tip 68766761) (.fork 69733225 (.tip 69733097) (.tip 69733225))) (.fork 69736681 (.fork 69734241 (.tip 69734113) (.tip 69734241)) (.fork 69736809 (.tip 69736681) (.tip 69736809)))) (.fork 69744745 (.fork 69741161 (.fork 69737769 (.tip 69737641) (.tip 69737769)) (.fork 69742177 (.tip 69741161) (.tip 69742177))) (.fork 69749353 (.fork 69745705 (.tip 69744745) (.tip 69745705)) (.fork 69753897 (.tip 69749353) (.tip 69753897))))))) (.fork 72879401 (.fork 71830249 (.fork 69830761 (.fork 69798505 (.fork 69765481 (.tip 69765353) (.fork 69773417 (.tip 69765481) (.tip 69773417))) (.fork 69802089 (.fork 69799521 (.tip 69798505) (.tip 69799521)) (.fork 69803049 (.tip 69802089) (.tip 69803049)))) (.fork 70782249 (.fork 70003297 (.fork 69995361 (.tip 69830761) (.tip 69995361)) (.fork 70782121 (.tip 70003297) (.tip 70782121))) (.fork 70798377 (.fork 70790185 (.tip 70782249) (.tip 70790185)) (.fork 70847529 (.tip 70798377) (.tip 70847529))))) (.fork 71842857 (.fork 71834921 (.fork 71830377 (.tip 71830249) (.fork 71834793 (.tip 71830377) (.tip 71834793))) (.fork 71839329 (.fork 71838313 (.tip 71834921) (.tip 71838313)) (.fork 71841897 (.tip 71839329) (.tip 71841897)))) (.fork 71895657 (.fork 71851049 (.fork 71846505 (.tip 71842857) (.tip 71846505)) (.fork 71870569 (.tip 71851049) (.tip 71870569))) (.fork 72092513 (.fork 71900201 (.tip 71895657) (.tip 71900201)) (.fork 72879273 (.tip 72092513) (.tip 72879273)))))) (.fork 100674281 (.fork 84420841 (.fork 72944681 (.fork 72887337 (.tip 72879401) (.fork 72895529 (.tip 72887337) (.tip 72895529))) (.fork 73931817 (.fork 73927273 (.tip 72944681) (.tip 73927273)) (.fork 74976297 (.tip 73931817) (.tip 74976297)))) (.fork 100666345 (.fork 86509929 (.fork 84420969 (.tip 84420841) (.tip 84420969)) (.fork 86517865 (.tip 86509929) (.tip 86517865))) (.fork 100669929 (.fork 100667361 (.tip 100666345) (.tip 100667361)) (.fork 100670889 (.tip 100669929) (.tip 100670889))))) (.fork 100682473 (.fork 100677865 (.fork 100675297 (.fork 100674409 (.tip 100674281) (.tip 100674409)) (.fork 100675425 (.tip 100675297) (.tip 100675425))) (.fork 100678825 (.fork 100677993 (.tip 100677865) (.tip 100677993)) (.fork 100678953 (.tip 100678825) (.tip 100678953)))) (.fork 100690537 (.fork 100687017 (.fork 100682601 (.tip 100682473) (.tip 100682601)) (.fork 100687145 (.tip 100687017) (.tip 100687145))) (.fork 100694121 (.fork 100691553 (.tip 100690537) (.tip 100691553)) (.fork 100695081 (.tip 100694121) (.tip 100695081))))))))) (.fork 102310953 (.fork 101216361 (.fork 101190377 (.fork 100744233 (.fork 100732769 (.fork 100722793 (.fork 100706537 (.tip 100698601) (.fork 100706665 (.tip 100706537) (.tip 100706665))) (.fork 100731753 (.fork 100731625 (.tip 100722793) (.tip 100731625)) (.fork 100732641 (.tip 100731753) (.tip 100732641)))) (.fork 100736297 (.fork 100735337 (.fork 100735209 (.tip 100732769) (.tip 100735209)) (.fork 100736169 (.tip 100735337) (.tip 100736169))) (.fork 100740705 (.fork 100739689 (.tip 100736297) (.tip 100739689)) (.fork 100743273 (.tip 100740705) (.tip 100743273))))) (.fork 100936417 (.fork 100763881 (.fork 100747881 (.tip 100744233) (.fork 100752425 (.tip 100747881) (.tip 100752425))) (.fork 100771945 (.fork 100764009 (.tip 100763881) (.tip 100764009)) (.fork 100928481 (.tip 100771945) (.tip 100928481)))) (.fork 100952673 (.fork 100944609 (.fork 100936545 (.tip 100936417) (.tip 100936545)) (.fork 100944737 (.tip 100944609) (.tip 100944737))) (.fork 101188585 (.fork 100993889 (.tip 100952673) (.tip 100993889)) (.fork 101189601 (.tip 101188585) (.tip 101189601)))))) (.fork 101199457 (.fork 101194089 (.fork 101191521 (.fork 101190505 (.tip 101190377) (.fork 101191393 (.tip 101190505) (.tip 101191393))) (.fork 101193129 (.fork 101192169 (.tip 101191521) (.tip 101192169)) (.fork 101193961 (.tip 101193129) (.tip 101193961)))) (.fork 101196649 (.fork 101195049 (.fork 101194921 (.tip 101194089) (.tip 101194921)) (.fork 101196521 (.tip 101195049) (.tip 101196521))) (.fork 101197665 (.fork 101197537 (.tip 101196649) (.tip 101197537)) (.fork 101198441 (.tip 101197665) (.tip 101198441))))) (.fork 101204713 (.fork 101201065 (.fork 101200105 (.tip 101199457) (.fork 101200233 (.tip 101200105) (.tip 101200233))) (.fork 101202025 (.fork 101201193 (.tip 101201065) (.tip 101201193)) (.fork 101202985 (.tip 101202025) (.tip 101202985)))) (.fork 101209385 (.fork 101206633 (.fork 101204841 (.tip 101204713) (.tip 101204841)) (.fork 101209257 (.tip 101206633) (.tip 101209257))) (.fork 101212777 (.fork 101211177 (.tip 101209385) (.tip 101211177)) (.fork 101213793 (.tip 101212777) (.tip 101213793))))))) (.fork 101294185 (.fork 101257449 (.fork 101230697 (.fork 101222633 (.fork 101217321 (.tip 101216361) (.fork 101220841 (.tip 101217321) (.tip 101220841))) (.fork 101228777 (.fork 101222761 (.tip 101222633) (.tip 101222761)) (.fork 101228905 (.tip 101228777) (.tip 101228905)))) (.fork 101254881 (.fork 101253865 (.fork 101245033 (.tip 101230697) (.tip 101245033)) (.fork 101253993 (.tip 101253865) (.tip 101253993))) (.fork 101255785 (.fork 101255009 (.tip 101254881) (.tip 101255009)) (.fork 101256801 (.tip 101255785) (.tip 101256801))))) (.fork 101262945 (.fork 101258537 (.fork 101257577 (.tip 101257449) (.fork 101258409 (.tip 101257577) (.tip 101258409))) (.fork 101260329 (.fork 101259369 (.tip 101258537) (.tip 101259369)) (.fork 101261929 (.tip 101260329) (.tip 101261929)))) (.fork 101274665 (.fork 101266473 (.fork 101265513 (.tip 101262945) (.tip 101265513)) (.fork 101270121 (.tip 101266473) (.tip 101270121))) (.fork 101286249 (.fork 101286121 (.tip 101274665) (.tip 101286121)) (.fork 101288041 (.tip 101286249) (.tip 101288041)))))) (.fork 101780777 (.fork 101468769 (.fork 101452641 (.fork 101450721 (.tip 101294185) (.fork 101452513 (.tip 101450721) (.tip 101452513))) (.fork 101460577 (.fork 101458785 (.tip 101452641) (.tip 101458785)) (.fork 101466977 (.tip 101460577) (.tip 101466977)))) (.fork 101731497 (.fork 101723305 (.fork 101715369 (.tip 101468769) (.tip 101715369)) (.fork 101723433 (.tip 101723305) (.tip 101723433))) (.fork 101739561 (.fork 101731625 (.tip 101731497) (.tip 101731625)) (.fork 101780649 (.tip 101739561) (.tip 101780649))))) (.fork 102247465 (.fork 102239401 (.fork 101796905 (.fork 101788713 (.tip 101780777) (.tip 101788713)) (.fork 102237609 (.tip 101796905) (.tip 102237609))) (.fork 102245545 (.fork 102239529 (.tip 102239401) (.tip 102239529)) (.fork 102245673 (.tip 102245545) (.tip 102245673)))) (.fork 102261801 (.fork 102253865 (.fork 102253737 (.tip 102247465) (.tip 102253737)) (.fork 102255657 (.tip 102253865) (.tip 102255657))) (.fork 102303017 (.fork 102302889 (.tip 102261801) (.tip 102302889)) (.fork 102304809 (.tip 102303017) (.tip 102304809)))))))) (.fork 104334505 (.fork 103286497 (.fork 102784041 (.fork 102766953 (.fork 102763369 (.fork 102319145 (.tip 102310953) (.fork 102763241 (.tip 102319145) (.tip 102763241))) (.fork 102764385 (.fork 102764257 (.tip 102763369) (.tip 102764257)) (.fork 102766825 (.tip 102764385) (.tip 102766825)))) (.fork 102772321 (.fork 102767913 (.fork 102767785 (.tip 102766953) (.tip 102767785)) (.fork 102771305 (.tip 102767913) (.tip 102771305))) (.fork 102775849 (.fork 102774889 (.tip 102772321) (.tip 102774889)) (.fork 102779497 (.tip 102775849) (.tip 102779497))))) (.fork 102833193 (.fork 102803561 (.fork 102795497 (.tip 102784041) (.fork 102795625 (.tip 102795497) (.tip 102795625))) (.fork 102829665 (.fork 102828649 (.tip 102803561) (.tip 102828649)) (.fork 102832233 (.tip 102829665) (.tip 102832233)))) (.fork 103033441 (.fork 103025377 (.fork 102860905 (.tip 102833193) (.tip 102860905)) (.fork 103025505 (.tip 103025377) (.tip 103025505))) (.fork 103285481 (.fork 103041633 (.tip 103033441) (.tip 103041633)) (.fork 103285609 (.tip 103285481) (.tip 103285609)))))) (.fork 103306281 (.fork 103290153 (.fork 103288417 (.fork 103286625 (.tip 103286497) (.fork 103287401 (.tip 103286625) (.tip 103287401))) (.fork 103289193 (.fork 103289065 (.tip 103288417) (.tip 103289065)) (.fork 103290025 (.tip 103289193) (.tip 103290025)))) (.fork 103294561 (.fork 103291945 (.fork 103290985 (.tip 103290153) (.tip 103290985)) (.fork 103293545 (.tip 103291945) (.tip 103293545))) (.fork 103298089 (.fork 103297129 (.tip 103294561) (.tip 103297129)) (.fork 103301737 (.tip 103298089) (.tip 103301737))))) (.fork 103355433 (.fork 103325801 (.fork 103317865 (.fork 103317737 (.tip 103306281) (.tip 103317737)) (.fork 103319657 (.tip 103317865) (.tip 103319657))) (.fork 103351905 (.fork 103350889 (.tip 103325801) (.tip 103350889)) (.fork 103354473 (.tip 103351905) (.tip 103354473)))) (.fork 103812393 (.fork 103547745 (.fork 103383145 (.tip 103355433) (.tip 103383145)) (.fork 103812265 (.tip 103547745) (.tip 103812265))) (.fork 103828521 (.fork 103820329 (.tip 103812393) (.tip 103820329)) (.fork 103877673 (.tip 103828521) (.tip 103877673))))))) (.fork 105391713 (.fork 104881193 (.fork 104860521 (.fork 104342569 (.fork 104334633 (.tip 104334505) (.fork 104336425 (.tip 104334633) (.tip 104336425))) (.fork 104399913 (.fork 104350761 (.tip 104342569) (.tip 104350761)) (.fork 104860393 (.tip 104399913) (.tip 104860393)))) (.fork 104869473 (.fork 104865065 (.fork 104864937 (.tip 104860521) (.tip 104864937)) (.fork 104868457 (.tip 104865065) (.tip 104868457))) (.fork 104873001 (.fork 104872041 (.tip 104869473) (.tip 104872041)) (.fork 104876649 (.tip 104873001) (.tip 104876649))))) (.fork 105138785 (.fork 104930345 (.fork 104900713 (.tip 104881193) (.fork 104925801 (.tip 104900713) (.tip 104925801))) (.fork 105122657 (.fork 105122529 (.tip 104930345) (.tip 105122529)) (.fork 105130593 (.tip 105122657) (.tip 105130593)))) (.fork 105387177 (.fork 105382761 (.fork 105382633 (.tip 105138785) (.tip 105382633)) (.fork 105384553 (.tip 105382761) (.tip 105384553))) (.fork 105389097 (.fork 105387305 (.tip 105387177) (.tip 105387305)) (.fork 105390697 (.tip 105389097) (.tip 105390697)))))) (.fork 106431785 (.fork 105452585 (.fork 105398889 (.fork 105394281 (.tip 105391713) (.fork 105395241 (.tip 105394281) (.tip 105395241))) (.fork 105422953 (.fork 105403433 (.tip 105398889) (.tip 105403433)) (.fork 105448041 (.tip 105422953) (.tip 105448041)))) (.fork 105917481 (.fork 105909417 (.fork 105644897 (.tip 105452585) (.tip 105644897)) (.fork 105909545 (.tip 105909417) (.tip 105909545))) (.fork 105974825 (.fork 105925673 (.tip 105917481) (.tip 105925673)) (.fork 106431657 (.tip 105974825) (.tip 106431657))))) (.fork 106961961 (.fork 106497065 (.fork 106439721 (.fork 106433577 (.tip 106431785) (.tip 106433577)) (.fork 106447913 (.tip 106439721) (.tip 106447913))) (.fork 106958433 (.fork 106957417 (.tip 106497065) (.tip 106957417)) (.fork 106961001 (.tip 106958433) (.tip 106961001)))) (.fork 107480673 (.fork 107219553 (.fork 106989673 (.tip 106961961) (.tip 106989673)) (.fork 107479657 (.tip 107219553) (.tip 107479657))) (.fork 107484201 (.fork 107483241 (.tip 107480673) (.tip 107483241)) (.fork 107511913 (.tip 107484201) (.tip 107511913)))))))))) (.fork 905972073 (.fork 369624929 (.fork 319301737 (.fork 302533225 (.fork 120062313 (.fork 117965289 (.fork 117450985 (.fork 108528681 (.tip 108006441) (.fork 117443049 (.tip 108528681) (.tip 117443049))) (.fork 117467241 (.fork 117451113 (.tip 117450985) (.tip 117451113)) (.fork 117508457 (.tip 117467241) (.tip 117508457)))) (.fork 117975145 (.fork 117967209 (.fork 117967081 (.tip 117965289) (.tip 117967081)) (.fork 117973353 (.tip 117967209) (.tip 117973353))) (.fork 119540073 (.fork 119539945 (.tip 117975145) (.tip 119539945)) (.fork 119548009 (.tip 119540073) (.tip 119548009))))) (.fork 302520553 (.fork 302516969 (.fork 121645161 (.tip 120062313) (.fork 123734121 (.tip 121645161) (.tip 123734121))) (.fork 302517985 (.fork 302517097 (.tip 302516969) (.tip 302517097)) (.fork 302518113 (.tip 302517985) (.tip 302518113)))) (.fork 302525033 (.fork 302521513 (.fork 302520681 (.tip 302520553) (.tip 302520681)) (.fork 302521641 (.tip 302521513) (.tip 302521641))) (.fork 302528617 (.fork 302526049 (.tip 302525033) (.tip 302526049)) (.fork 302529577 (.tip 302528617) (.tip 302529577)))))) (.fork 303566121 (.fork 302585961 (.fork 302549353 (.fork 302537769 (.tip 302533225) (.fork 302549225 (.tip 302537769) (.tip 302549225))) (.fork 302582377 (.fork 302557289 (.tip 302549353) (.tip 302557289)) (.fork 302583393 (.tip 302582377) (.tip 302583393)))) (.fork 302779233 (.fork 302614633 (.fork 302586921 (.tip 302585961) (.tip 302586921)) (.fork 302779105 (.tip 302614633) (.tip 302779105))) (.fork 302795361 (.fork 302787169 (.tip 302779233) (.tip 302787169)) (.fork 303565993 (.tip 302795361) (.tip 303565993))))) (.fork 304618537 (.fork 303631401 (.fork 303574057 (.tip 303566121) (.fork 303582249 (.tip 303574057) (.tip 303582249))) (.fork 304615009 (.fork 304613993 (.tip 303631401) (.tip 304613993)) (.fork 304617577 (.tip 304615009) (.tip 304617577)))) (.fork 306715689 (.fork 305663017 (.fork 304646249 (.tip 304618537) (.tip 304646249)) (.fork 306711145 (.tip 305663017) (.tip 306711145))) (.fork 319293673 (.fork 307760169 (.tip 306715689) (.tip 307760169)) (.fork 319293801 (.tip 319293673) (.tip 319293801))))))) (.fork 341314601 (.fork 336341601 (.fork 336083049 (.fork 336075945 (.fork 336071401 (.tip 319301737) (.fork 336071529 (.tip 336071401) (.tip 336071529))) (.fork 336079465 (.fork 336076073 (.tip 336075945) (.tip 336076073)) (.fork 336080481 (.tip 336079465) (.tip 336080481)))) (.fork 336111721 (.fork 336087657 (.fork 336084009 (.tip 336083049) (.tip 336084009)) (.fork 336092201 (.tip 336087657) (.tip 336092201))) (.fork 336141353 (.fork 336136809 (.tip 336111721) (.tip 336136809)) (.fork 336333665 (.tip 336141353) (.tip 336333665))))) (.fork 338168425 (.fork 337120553 (.fork 336349793 (.tip 336341601) (.fork 337120425 (.tip 336349793) (.tip 337120425))) (.fork 337136681 (.fork 337128489 (.tip 337120553) (.tip 337128489)) (.fork 337185833 (.tip 337136681) (.tip 337185833)))) (.fork 338200681 (.fork 338172009 (.fork 338169441 (.tip 338168425) (.tip 338169441)) (.fork 338172969 (.tip 338172009) (.tip 338172969))) (.fork 340265577 (.fork 339217449 (.tip 338200681) (.tip 339217449)) (.fork 340270121 (.tip 340265577) (.tip 340270121)))))) (.fork 369122345 (.fork 369105257 (.fork 369101673 (.fork 352856169 (.tip 341314601) (.fork 369101545 (.tip 352856169) (.tip 369101545))) (.fork 369102689 (.fork 369102561 (.tip 369101673) (.tip 369102561)) (.fork 369105129 (.tip 369102689) (.tip 369105129)))) (.fork 369110625 (.fork 369106217 (.fork 369106089 (.tip 369105257) (.tip 369106089)) (.fork 369109609 (.tip 369106217) (.tip 369109609))) (.fork 369114153 (.fork 369113193 (.tip 369110625) (.tip 369113193)) (.fork 369117801 (.tip 369114153) (.tip 369117801))))) (.fork 369199209 (.fork 369166953 (.fork 369133929 (.fork 369133801 (.tip 369122345) (.tip 369133801)) (.fork 369141865 (.tip 369133929) (.tip 369141865))) (.fork 369170537 (.fork 369167969 (.tip 369166953) (.tip 369167969)) (.fork 369171497 (.tip 369170537) (.tip 369171497)))) (.fork 369379937 (.fork 369363809 (.fork 369363681 (.tip 369199209) (.tip 369363681)) (.fork 369371745 (.tip 369363809) (.tip 369371745))) (.fork 369623913 (.fork 369623785 (.tip 369379937) (.tip 369623785)) (.fork 369624801 (.tip 369623913) (.tip 369624801)))))))) (.fork 386400617 (.fork 370215977 (.fork 369656041 (.fork 369629289 (.fork 369627369 (.fork 369625705 (.tip 369624929) (.fork 369626721 (.tip 369625705) (.tip 369626721))) (.fork 369628329 (.fork 369627497 (.tip 369627369) (.tip 369627497)) (.fork 369628457 (.tip 369628329) (.tip 369628457)))) (.fork 369635433 (.fork 369631849 (.fork 369630249 (.tip 369629289) (.tip 369630249)) (.fork 369632865 (.tip 369631849) (.tip 369632865))) (.fork 369640041 (.fork 369636393 (.tip 369635433) (.tip 369636393)) (.fork 369644585 (.tip 369640041) (.tip 369644585))))) (.fork 369693737 (.fork 369664105 (.fork 369656169 (.tip 369656041) (.fork 369657961 (.tip 369656169) (.tip 369657961))) (.fork 369690209 (.fork 369689193 (.tip 369664105) (.tip 369689193)) (.fork 369692777 (.tip 369690209) (.tip 369692777)))) (.fork 370150569 (.fork 369886049 (.fork 369721449 (.tip 369693737) (.tip 369721449)) (.fork 369887841 (.tip 369886049) (.tip 369887841))) (.fork 370158633 (.fork 370150697 (.tip 370150569) (.tip 370150697)) (.fork 370166825 (.tip 370158633) (.tip 370166825)))))) (.fork 371724393 (.fork 371198569 (.fork 370674729 (.fork 370672809 (.tip 370215977) (.fork 370672937 (.tip 370672809) (.tip 370672937))) (.fork 370689065 (.fork 370680873 (.tip 370674729) (.tip 370680873)) (.fork 370738217 (.tip 370689065) (.tip 370738217)))) (.fork 371230825 (.fork 371202153 (.fork 371199585 (.tip 371198569) (.tip 371199585)) (.fork 371203113 (.tip 371202153) (.tip 371203113))) (.fork 371720809 (.fork 371460705 (.tip 371230825) (.tip 371460705)) (.fork 371721825 (.tip 371720809) (.tip 371721825))))) (.fork 373557857 (.fork 372247593 (.fork 371725353 (.tip 371724393) (.fork 371753065 (.tip 371725353) (.tip 371753065))) (.fork 373295721 (.fork 372769833 (.tip 372247593) (.tip 372769833)) (.fork 373300265 (.tip 373295721) (.tip 373300265)))) (.fork 374866985 (.fork 373822505 (.fork 373817961 (.tip 373557857) (.tip 373817961)) (.fork 374344745 (.tip 373822505) (.tip 374344745))) (.fork 385878377 (.fork 385878249 (.tip 374866985) (.tip 385878249)) (.fork 385886313 (.tip 385878377) (.tip 385886313))))))) (.fork 637552873 (.fork 604506601 (.fork 570968425 (.fork 570952169 (.fork 386402409 (.tip 386400617) (.fork 387975273 (.tip 386402409) (.tip 387975273))) (.fork 570960233 (.fork 570960105 (.tip 570952169) (.tip 570960105)) (.fork 570968297 (.tip 570960233) (.tip 570968297)))) (.fork 573057129 (.fork 571017577 (.fork 570976361 (.tip 570968425) (.tip 570976361)) (.fork 573049193 (.tip 571017577) (.tip 573049193))) (.fork 575154281 (.fork 575146345 (.tip 573057129) (.tip 575146345)) (.fork 575162473 (.tip 575154281) (.tip 575162473))))) (.fork 606603625 (.fork 604522729 (.fork 604514537 (.tip 604506601) (.fork 604514665 (.tip 604514537) (.tip 604514665))) (.fork 604530793 (.fork 604522857 (.tip 604522729) (.tip 604522857)) (.fork 604572009 (.tip 604530793) (.tip 604572009)))) (.fork 608716905 (.fork 608700777 (.fork 606611561 (.tip 606603625) (.tip 606611561)) (.fork 608708713 (.tip 608700777) (.tip 608708713))) (.fork 637544681 (.fork 637536745 (.tip 608716905) (.tip 637536745)) (.fork 637544809 (.tip 637544681) (.tip 637544809)))))) (.fork 640156009 (.fork 638067049 (.fork 637602153 (.fork 637553001 (.tip 637552873) (.fork 637560937 (.tip 637553001) (.tip 637560937))) (.fork 638060777 (.fork 638058985 (.tip 637602153) (.tip 638058985)) (.fork 638060905 (.tip 638060777) (.tip 638060905)))) (.fork 639633641 (.fork 638075241 (.fork 638068841 (.tip 638067049) (.tip 638068841)) (.fork 638077033 (.tip 638075241) (.tip 638077033))) (.fork 639641705 (.fork 639633769 (.tip 639633641) (.tip 639633769)) (.fork 639649897 (.tip 639641705) (.tip 639649897))))) (.fork 839387497 (.fork 641747049 (.fork 641730921 (.fork 641730793 (.tip 640156009) (.tip 641730793)) (.fork 641738857 (.tip 641730921) (.tip 641738857))) (.fork 643827817 (.fork 642253161 (.tip 641747049) (.tip 642253161)) (.fork 839387369 (.tip 643827817) (.tip 839387369)))) (.fork 872941929 (.fork 839403625 (.fork 839395433 (.tip 839387497) (.tip 839395433)) (.fork 872941801 (.tip 839403625) (.tip 872941801))) (.fork 872958057 (.fork 872949865 (.tip 872941929) (.tip 872949865)) (.fork 905971945 (.tip 872958057) (.tip 905971945))))))))) (.fork 2164787689 (.fork 2149084201 (.fork 2148067433 (.fork 2148022505 (.fork 2148010985 (.fork 906494313 (.fork 905980009 (.tip 905972073) (.fork 905988201 (.tip 905980009) (.tip 905988201))) (.fork 908068969 (.fork 906496105 (.tip 906494313) (.tip 906496105)) (.fork 910166121 (.tip 908068969) (.tip 910166121)))) (.fork 2148018921 (.fork 2148014569 (.fork 2148012001 (.tip 2148010985) (.tip 2148012001)) (.fork 2148015529 (.tip 2148014569) (.tip 2148015529))) (.fork 2148019937 (.fork 2148019049 (.tip 2148018921) (.tip 2148019049)) (.fork 2148020065 (.tip 2148019937) (.tip 2148020065))))) (.fork 2148031785 (.fork 2148023593 (.fork 2148022633 (.tip 2148022505) (.fork 2148023465 (.tip 2148022633) (.tip 2148023465))) (.fork 2148027241 (.fork 2148027113 (.tip 2148023593) (.tip 2148027113)) (.fork 2148031657 (.tip 2148027241) (.tip 2148031657)))) (.fork 2148039721 (.fork 2148036193 (.fork 2148035177 (.tip 2148031785) (.tip 2148035177)) (.fork 2148038761 (.tip 2148036193) (.tip 2148038761))) (.fork 2148051177 (.fork 2148043241 (.tip 2148039721) (.tip 2148043241)) (.fork 2148051305 (.tip 2148051177) (.tip 2148051305)))))) (.fork 2148108521 (.fork 2148080809 (.fork 2148077281 (.fork 2148076265 (.tip 2148067433) (.fork 2148076393 (.tip 2148076265) (.tip 2148076393))) (.fork 2148079849 (.fork 2148077409 (.tip 2148077281) (.tip 2148077409)) (.fork 2148079977 (.tip 2148079849) (.tip 2148079977)))) (.fork 2148087913 (.fork 2148084329 (.fork 2148080937 (.tip 2148080809) (.tip 2148080937)) (.fork 2148085345 (.tip 2148084329) (.tip 2148085345))) (.fork 2148092521 (.fork 2148088873 (.tip 2148087913) (.tip 2148088873)) (.fork 2148097065 (.tip 2148092521) (.tip 2148097065))))) (.fork 2148289377 (.fork 2148273121 (.fork 2148108649 (.tip 2148108521) (.fork 2148116585 (.tip 2148108649) (.tip 2148116585))) (.fork 2148281185 (.fork 2148281057 (.tip 2148273121) (.tip 2148281057)) (.fork 2148289249 (.tip 2148281185) (.tip 2148289249)))) (.fork 2149067945 (.fork 2148338529 (.fork 2148297313 (.tip 2148289377) (.tip 2148297313)) (.fork 2149060009 (.tip 2148338529) (.tip 2149060009))) (.fork 2149076137 (.fork 2149068073 (.tip 2149067945) (.tip 2149068073)) (.fork 2149076265 (.tip 2149076137) (.tip 2149076265))))))) (.fork 2151156905 (.fork 2150119529 (.fork 2150108897 (.fork 2149133353 (.fork 2149125289 (.tip 2149084201) (.fork 2149125417 (.tip 2149125289) (.tip 2149125417))) (.fork 2150107881 (.fork 2149141545 (.tip 2149133353) (.tip 2149141545)) (.fork 2150108009 (.tip 2150107881) (.tip 2150108009)))) (.fork 2150112425 (.fork 2150111465 (.fork 2150109025 (.tip 2150108897) (.tip 2150109025)) (.fork 2150111593 (.tip 2150111465) (.tip 2150111593))) (.fork 2150115945 (.fork 2150112553 (.tip 2150112425) (.tip 2150112553)) (.fork 2150116961 (.tip 2150115945) (.tip 2150116961))))) (.fork 2150173289 (.fork 2150128681 (.fork 2150120489 (.tip 2150119529) (.fork 2150124137 (.tip 2150120489) (.tip 2150124137))) (.fork 2150140265 (.fork 2150140137 (.tip 2150128681) (.tip 2150140137)) (.fork 2150148201 (.tip 2150140265) (.tip 2150148201)))) (.fork 2150205545 (.fork 2150176873 (.fork 2150174305 (.tip 2150173289) (.tip 2150174305)) (.fork 2150177833 (.tip 2150176873) (.tip 2150177833))) (.fork 2150378081 (.fork 2150370145 (.tip 2150205545) (.tip 2150370145)) (.fork 2150386273 (.tip 2150378081) (.tip 2150386273)))))) (.fork 2152245353 (.fork 2152209577 (.fork 2151173161 (.fork 2151157033 (.tip 2151156905) (.fork 2151164969 (.tip 2151157033) (.tip 2151164969))) (.fork 2152205033 (.fork 2151222313 (.tip 2151173161) (.tip 2151222313)) (.fork 2152205161 (.tip 2152205033) (.tip 2152205161)))) (.fork 2152216681 (.fork 2152213097 (.fork 2152209705 (.tip 2152209577) (.tip 2152209705)) (.fork 2152214113 (.tip 2152213097) (.tip 2152214113))) (.fork 2152221289 (.fork 2152217641 (.tip 2152216681) (.tip 2152217641)) (.fork 2152225833 (.tip 2152221289) (.tip 2152225833))))) (.fork 2153270313 (.fork 2152475233 (.fork 2152274985 (.fork 2152270441 (.tip 2152245353) (.tip 2152270441)) (.fork 2152467297 (.tip 2152274985) (.tip 2152467297))) (.fork 2153254185 (.fork 2153254057 (.tip 2152475233) (.tip 2153254057)) (.fork 2153262121 (.tip 2153254185) (.tip 2153262121)))) (.fork 2154305641 (.fork 2154302057 (.fork 2153319465 (.tip 2153270313) (.tip 2153319465)) (.fork 2154303073 (.tip 2154302057) (.tip 2154303073))) (.fork 2154334313 (.fork 2154306601 (.tip 2154305641) (.tip 2154306601)) (.fork 2155351081 (.tip 2154334313) (.tip 2155351081)))))))) (.fork 2181566305 (.fork 2181081449 (.fork 2181050209 (.fork 2168989801 (.fork 2164811881 (.fork 2164795625 (.tip 2164787689) (.fork 2164795753 (.tip 2164795625) (.tip 2164795753))) (.fork 2166884713 (.fork 2164853097 (.tip 2164811881) (.tip 2164853097)) (.fork 2166892649 (.tip 2166884713) (.tip 2166892649)))) (.fork 2181045673 (.fork 2181042145 (.fork 2181041129 (.tip 2168989801) (.tip 2181041129)) (.fork 2181044713 (.tip 2181042145) (.tip 2181044713))) (.fork 2181049193 (.fork 2181049065 (.tip 2181045673) (.tip 2181049065)) (.fork 2181050081 (.tip 2181049193) (.tip 2181050081))))) (.fork 2181061801 (.fork 2181053609 (.fork 2181052649 (.tip 2181050209) (.fork 2181052777 (.tip 2181052649) (.tip 2181052777))) (.fork 2181057257 (.fork 2181053737 (.tip 2181053609) (.tip 2181053737)) (.fork 2181057385 (.tip 2181057257) (.tip 2181057385)))) (.fork 2181068905 (.fork 2181065321 (.fork 2181061929 (.tip 2181061801) (.tip 2181061929)) (.fork 2181066337 (.tip 2181065321) (.tip 2181066337))) (.fork 2181073385 (.fork 2181069865 (.tip 2181068905) (.tip 2181069865)) (.fork 2181081321 (.tip 2181073385) (.tip 2181081321)))))) (.fork 2181127209 (.fork 2181110121 (.fork 2181106537 (.fork 2181097577 (.tip 2181081449) (.fork 2181106409 (.tip 2181097577) (.tip 2181106409))) (.fork 2181107553 (.fork 2181107425 (.tip 2181106537) (.tip 2181107425)) (.fork 2181109993 (.tip 2181107553) (.tip 2181109993)))) (.fork 2181115489 (.fork 2181111081 (.fork 2181110953 (.tip 2181110121) (.tip 2181110953)) (.fork 2181114473 (.tip 2181111081) (.tip 2181114473))) (.fork 2181119017 (.fork 2181118057 (.tip 2181115489) (.tip 2181118057)) (.fork 2181122665 (.tip 2181119017) (.tip 2181122665))))) (.fork 2181319521 (.fork 2181303265 (.fork 2181138793 (.fork 2181138665 (.tip 2181127209) (.tip 2181138665)) (.fork 2181146729 (.tip 2181138793) (.tip 2181146729))) (.fork 2181311329 (.fork 2181311201 (.tip 2181303265) (.tip 2181311201)) (.fork 2181319393 (.tip 2181311329) (.tip 2181319393)))) (.fork 2181564385 (.fork 2181368673 (.fork 2181327457 (.tip 2181319521) (.tip 2181327457)) (.fork 2181563369 (.tip 2181368673) (.tip 2181563369))) (.fork 2181565289 (.fork 2181565161 (.tip 2181564385) (.tip 2181565161)) (.fork 2181566177 (.tip 2181565289) (.tip 2181566177))))))) (.fork 2181597417 (.fork 2181575849 (.fork 2181571305 (.fork 2181568745 (.fork 2181566953 (.tip 2181566305) (.fork 2181567913 (.tip 2181566953) (.tip 2181567913))) (.fork 2181569705 (.fork 2181568873 (.tip 2181568745) (.tip 2181568873)) (.fork 2181569833 (.tip 2181569705) (.tip 2181569833)))) (.fork 2181573225 (.fork 2181572321 (.fork 2181571433 (.tip 2181571305) (.tip 2181571433)) (.fork 2181572449 (.tip 2181572321) (.tip 2181572449))) (.fork 2181574889 (.fork 2181574241 (.tip 2181573225) (.tip 2181574241)) (.fork 2181575017 (.tip 2181574889) (.tip 2181575017))))) (.fork 2181584041 (.fork 2181577769 (.fork 2181575977 (.tip 2181575849) (.fork 2181576809 (.tip 2181575977) (.tip 2181576809))) (.fork 2181579625 (.fork 2181579497 (.tip 2181577769) (.tip 2181579497)) (.fork 2181581417 (.tip 2181579625) (.tip 2181581417)))) (.fork 2181588577 (.fork 2181585961 (.fork 2181584169 (.tip 2181584041) (.tip 2181584169)) (.fork 2181587561 (.tip 2181585961) (.tip 2181587561))) (.fork 2181592105 (.fork 2181591145 (.tip 2181588577) (.tip 2181591145)) (.fork 2181595625 (.tip 2181592105) (.tip 2181595625)))))) (.fork 2181633321 (.fork 2181628777 (.fork 2181603689 (.fork 2181597545 (.tip 2181597417) (.fork 2181603561 (.tip 2181597545) (.tip 2181603561))) (.fork 2181619817 (.fork 2181605481 (.tip 2181603689) (.tip 2181605481)) (.fork 2181628649 (.tip 2181619817) (.tip 2181628649)))) (.fork 2181631585 (.fork 2181629793 (.fork 2181629665 (.tip 2181628777) (.tip 2181629665)) (.fork 2181630569 (.tip 2181629793) (.tip 2181630569))) (.fork 2181632361 (.fork 2181632233 (.tip 2181631585) (.tip 2181632233)) (.fork 2181633193 (.tip 2181632361) (.tip 2181633193))))) (.fork 2181649449 (.fork 2181637729 (.fork 2181635113 (.fork 2181634153 (.tip 2181633321) (.tip 2181634153)) (.fork 2181636713 (.tip 2181635113) (.tip 2181636713))) (.fork 2181641257 (.fork 2181640297 (.tip 2181637729) (.tip 2181640297)) (.fork 2181644905 (.tip 2181641257) (.tip 2181644905)))) (.fork 2181668969 (.fork 2181661033 (.fork 2181660905 (.tip 2181649449) (.tip 2181660905)) (.fork 2181662825 (.tip 2181661033) (.tip 2181662825))) (.fork 2181827297 (.fork 2181825505 (.tip 2181668969) (.tip 2181825505)) (.fork 2181827425 (.tip 2181827297) (.tip 2181827425))))))))))) (.fork 2248683625 (.fork 2215199337 (.fork 2185773673 (.fork 2183663201 (.fork 2183138153 (.fork 2182614185 (.fork 2182106281 (.fork 2181843553 (.fork 2181835361 (.tip 2181833569) (.fork 2181841761 (.tip 2181835361) (.tip 2181841761))) (.fork 2182098089 (.fork 2182090153 (.tip 2181843553) (.tip 2182090153)) (.fork 2182098217 (.tip 2182098089) (.tip 2182098217)))) (.fork 2182155561 (.fork 2182114345 (.fork 2182106409 (.tip 2182106281) (.tip 2182106409)) (.fork 2182155433 (.tip 2182114345) (.tip 2182155433))) (.fork 2182171689 (.fork 2182163497 (.tip 2182155561) (.tip 2182163497)) (.fork 2182612393 (.tip 2182171689) (.tip 2182612393))))) (.fork 2182630441 (.fork 2182620457 (.fork 2182614313 (.tip 2182614185) (.fork 2182620329 (.tip 2182614313) (.tip 2182620329))) (.fork 2182628521 (.fork 2182622249 (.tip 2182620457) (.tip 2182622249)) (.fork 2182628649 (.tip 2182628521) (.tip 2182628649)))) (.fork 2182679593 (.fork 2182677673 (.fork 2182636585 (.tip 2182630441) (.tip 2182636585)) (.fork 2182677801 (.tip 2182677673) (.tip 2182677801))) (.fork 2182693929 (.fork 2182685737 (.tip 2182679593) (.tip 2182685737)) (.fork 2183138025 (.tip 2182693929) (.tip 2183138025)))))) (.fork 2183178345 (.fork 2183146089 (.fork 2183141609 (.fork 2183139041 (.tip 2183138153) (.fork 2183139169 (.tip 2183139041) (.tip 2183139169))) (.fork 2183142569 (.fork 2183141737 (.tip 2183141609) (.tip 2183141737)) (.fork 2183142697 (.tip 2183142569) (.tip 2183142697)))) (.fork 2183154281 (.fork 2183149673 (.fork 2183147105 (.tip 2183146089) (.tip 2183147105)) (.fork 2183150633 (.tip 2183149673) (.tip 2183150633))) (.fork 2183170281 (.fork 2183158825 (.tip 2183154281) (.tip 2183158825)) (.fork 2183170409 (.tip 2183170281) (.tip 2183170409))))) (.fork 2183400289 (.fork 2183207017 (.fork 2183203433 (.tip 2183178345) (.fork 2183204449 (.tip 2183203433) (.tip 2183204449))) (.fork 2183235689 (.fork 2183207977 (.tip 2183207017) (.tip 2183207977)) (.fork 2183400161 (.tip 2183235689) (.tip 2183400161)))) (.fork 2183660393 (.fork 2183416417 (.fork 2183408225 (.tip 2183400289) (.tip 2183408225)) (.fork 2183660265 (.tip 2183416417) (.tip 2183660265))) (.fork 2183661409 (.fork 2183661281 (.tip 2183660393) (.tip 2183661281)) (.fork 2183662185 (.tip 2183661409) (.tip 2183662185))))))) (.fork 2184711209 (.fork 2183694441 (.fork 2183668329 (.fork 2183664809 (.fork 2183663849 (.tip 2183663201) (.fork 2183663977 (.tip 2183663849) (.tip 2183663977))) (.fork 2183665769 (.fork 2183664937 (.tip 2183664809) (.tip 2183664937)) (.fork 2183666729 (.tip 2183665769) (.tip 2183666729)))) (.fork 2183676521 (.fork 2183671913 (.fork 2183669345 (.tip 2183668329) (.tip 2183669345)) (.fork 2183672873 (.tip 2183671913) (.tip 2183672873))) (.fork 2183692521 (.fork 2183681065 (.tip 2183676521) (.tip 2183681065)) (.fork 2183692649 (.tip 2183692521) (.tip 2183692649))))) (.fork 2183922529 (.fork 2183726689 (.fork 2183700585 (.tip 2183694441) (.fork 2183725673 (.tip 2183700585) (.tip 2183725673))) (.fork 2183730217 (.fork 2183729257 (.tip 2183726689) (.tip 2183729257)) (.fork 2183757929 (.tip 2183730217) (.tip 2183757929)))) (.fork 2184203305 (.fork 2184187177 (.fork 2184187049 (.tip 2183922529) (.tip 2184187049)) (.fork 2184195113 (.tip 2184187177) (.tip 2184195113))) (.fork 2184709289 (.fork 2184252457 (.tip 2184203305) (.tip 2184252457)) (.fork 2184709417 (.tip 2184709289) (.tip 2184709417)))))) (.fork 2185300585 (.fork 2185239849 (.fork 2184774697 (.fork 2184717353 (.tip 2184711209) (.fork 2184725545 (.tip 2184717353) (.tip 2184725545))) (.fork 2185235305 (.fork 2185235177 (.tip 2184774697) (.tip 2185235177)) (.fork 2185239721 (.tip 2185235305) (.tip 2185239721)))) (.fork 2185247785 (.fork 2185244257 (.fork 2185243241 (.tip 2185239849) (.tip 2185243241)) (.fork 2185246825 (.tip 2185244257) (.tip 2185246825))) (.fork 2185255977 (.fork 2185251433 (.tip 2185247785) (.tip 2185251433)) (.fork 2185275497 (.tip 2185255977) (.tip 2185275497))))) (.fork 2185759337 (.fork 2185505377 (.fork 2185497313 (.fork 2185305129 (.tip 2185300585) (.tip 2185305129)) (.fork 2185497441 (.tip 2185497313) (.tip 2185497441))) (.fork 2185757417 (.fork 2185513569 (.tip 2185505377) (.tip 2185513569)) (.fork 2185757545 (.tip 2185757417) (.tip 2185757545)))) (.fork 2185765481 (.fork 2185762089 (.fork 2185761961 (.tip 2185759337) (.tip 2185761961)) (.fork 2185763881 (.tip 2185762089) (.tip 2185763881))) (.fork 2185769065 (.fork 2185766497 (.tip 2185765481) (.tip 2185766497)) (.fork 2185770025 (.tip 2185769065) (.tip 2185770025)))))))) (.fork 2214619753 (.fork 2197817833 (.fork 2186822697 (.fork 2186284329 (.fork 2185822825 (.fork 2185778217 (.tip 2185773673) (.fork 2185797737 (.tip 2185778217) (.tip 2185797737))) (.fork 2186019681 (.fork 2185827369 (.tip 2185822825) (.tip 2185827369)) (.fork 2186284201 (.tip 2186019681) (.tip 2186284201)))) (.fork 2186806441 (.fork 2186300457 (.fork 2186292265 (.tip 2186284329) (.tip 2186292265)) (.fork 2186349609 (.tip 2186300457) (.tip 2186349609))) (.fork 2186808361 (.fork 2186806569 (.tip 2186806441) (.tip 2186806569)) (.fork 2186814505 (.tip 2186808361) (.tip 2186814505))))) (.fork 2187594337 (.fork 2187333217 (.fork 2186871849 (.tip 2186822697) (.fork 2187332201 (.tip 2186871849) (.tip 2187332201))) (.fork 2187336745 (.fork 2187335785 (.tip 2187333217) (.tip 2187335785)) (.fork 2187364457 (.tip 2187336745) (.tip 2187364457)))) (.fork 2187858985 (.fork 2187855457 (.fork 2187854441 (.tip 2187594337) (.tip 2187854441)) (.fork 2187858025 (.tip 2187855457) (.tip 2187858025))) (.fork 2188381225 (.fork 2187886697 (.tip 2187858985) (.tip 2187886697)) (.fork 2188903465 (.tip 2188381225) (.tip 2188903465)))))) (.fork 2204108905 (.fork 2198341993 (.fork 2197842025 (.fork 2197825769 (.tip 2197817833) (.fork 2197825897 (.tip 2197825769) (.tip 2197825897))) (.fork 2198340073 (.fork 2197883241 (.tip 2197842025) (.tip 2197883241)) (.fork 2198341865 (.tip 2198340073) (.tip 2198341865)))) (.fork 2199914857 (.fork 2198349929 (.fork 2198348137 (.tip 2198341993) (.tip 2198348137)) (.fork 2199914729 (.tip 2198349929) (.tip 2199914729))) (.fork 2200437097 (.fork 2199922793 (.tip 2199914857) (.tip 2199922793)) (.fork 2202019945 (.tip 2200437097) (.tip 2202019945))))) (.fork 2214607081 (.fork 2214603497 (.fork 2214595561 (.tip 2204108905) (.fork 2214600105 (.tip 2214595561) (.tip 2214600105))) (.fork 2214604513 (.fork 2214603625 (.tip 2214603497) (.tip 2214603625)) (.fork 2214604641 (.tip 2214604513) (.tip 2214604641)))) (.fork 2214611689 (.fork 2214608041 (.fork 2214607209 (.tip 2214607081) (.tip 2214607209)) (.fork 2214608169 (.tip 2214608041) (.tip 2214608169))) (.fork 2214616233 (.fork 2214611817 (.tip 2214611689) (.tip 2214611817)) (.fork 2214616361 (.tip 2214616233) (.tip 2214616361))))))) (.fork 2215126753 (.fork 2214857697 (.fork 2214665513 (.fork 2214635881 (.fork 2214624297 (.tip 2214619753) (.fork 2214635753 (.tip 2214624297) (.tip 2214635753))) (.fork 2214660969 (.fork 2214660841 (.tip 2214635881) (.tip 2214660841)) (.fork 2214665385 (.tip 2214660969) (.tip 2214665385)))) (.fork 2214673449 (.fork 2214669921 (.fork 2214668905 (.tip 2214665513) (.tip 2214668905)) (.fork 2214672489 (.tip 2214669921) (.tip 2214672489))) (.fork 2214681641 (.fork 2214677097 (.tip 2214673449) (.tip 2214677097)) (.fork 2214701161 (.tip 2214681641) (.tip 2214701161))))) (.fork 2215117801 (.fork 2214873825 (.fork 2214865633 (.tip 2214857697) (.fork 2214865761 (.tip 2214865633) (.tip 2214865761))) (.fork 2214881889 (.fork 2214873953 (.tip 2214873825) (.tip 2214873953)) (.fork 2214923105 (.tip 2214881889) (.tip 2214923105)))) (.fork 2215124137 (.fork 2215119721 (.fork 2215119593 (.tip 2215117801) (.tip 2215119593)) (.fork 2215122345 (.tip 2215119721) (.tip 2215122345))) (.fork 2215125737 (.fork 2215124265 (.tip 2215124137) (.tip 2215124265)) (.fork 2215125865 (.tip 2215125737) (.tip 2215125865)))))) (.fork 2215140393 (.fork 2215130409 (.fork 2215128673 (.fork 2215126881 (.tip 2215126753) (.fork 2215127657 (.tip 2215126881) (.tip 2215127657))) (.fork 2215129449 (.fork 2215129321 (.tip 2215128673) (.tip 2215129321)) (.fork 2215130281 (.tip 2215129449) (.tip 2215130281)))) (.fork 2215134057 (.fork 2215132201 (.fork 2215131241 (.tip 2215130409) (.tip 2215131241)) (.fork 2215133929 (.tip 2215132201) (.tip 2215133929))) (.fork 2215138473 (.fork 2215135849 (.tip 2215134057) (.tip 2215135849)) (.fork 2215138601 (.tip 2215138473) (.tip 2215138601))))) (.fork 2215185001 (.fork 2215158121 (.fork 2215146537 (.fork 2215141993 (.tip 2215140393) (.tip 2215141993)) (.fork 2215157993 (.tip 2215146537) (.tip 2215157993))) (.fork 2215183081 (.fork 2215159913 (.tip 2215158121) (.tip 2215159913)) (.fork 2215183209 (.tip 2215183081) (.tip 2215183209)))) (.fork 2215191145 (.fork 2215187753 (.fork 2215187625 (.tip 2215185001) (.tip 2215187625)) (.fork 2215189545 (.tip 2215187753) (.tip 2215189545))) (.fork 2215194729 (.fork 2215192161 (.tip 2215191145) (.tip 2215192161)) (.fork 2215195689 (.tip 2215194729) (.tip 2215195689))))))))) (.fork 2219318313 (.fork 2217214697 (.fork 2216232233 (.fork 2215709865 (.fork 2215396193 (.fork 2215379937 (.fork 2215203881 (.tip 2215199337) (.fork 2215223401 (.tip 2215203881) (.tip 2215223401))) (.fork 2215388001 (.fork 2215381857 (.tip 2215379937) (.tip 2215381857)) (.fork 2215389793 (.tip 2215388001) (.tip 2215389793)))) (.fork 2215652649 (.fork 2215644585 (.fork 2215397985 (.tip 2215396193) (.tip 2215397985)) (.fork 2215652521 (.tip 2215644585) (.tip 2215652521))) (.fork 2215660841 (.fork 2215660713 (.tip 2215652649) (.tip 2215660713)) (.fork 2215668777 (.tip 2215660841) (.tip 2215668777))))) (.fork 2216174761 (.fork 2215726121 (.fork 2215709993 (.tip 2215709865) (.fork 2215717929 (.tip 2215709993) (.tip 2215717929))) (.fork 2216168617 (.fork 2216166825 (.tip 2215726121) (.tip 2216166825)) (.fork 2216168745 (.tip 2216168617) (.tip 2216168745)))) (.fork 2216183081 (.fork 2216176681 (.fork 2216174889 (.tip 2216174761) (.tip 2216174889)) (.fork 2216182953 (.tip 2216176681) (.tip 2216182953))) (.fork 2216191017 (.fork 2216184873 (.tip 2216183081) (.tip 2216184873)) (.fork 2216232105 (.tip 2216191017) (.tip 2216232105)))))) (.fork 2216705065 (.fork 2216693601 (.fork 2216248361 (.fork 2216234025 (.tip 2216232233) (.fork 2216240169 (.tip 2216234025) (.tip 2216240169))) (.fork 2216692585 (.fork 2216692457 (.tip 2216248361) (.tip 2216692457)) (.fork 2216693473 (.tip 2216692585) (.tip 2216693473)))) (.fork 2216697129 (.fork 2216696169 (.fork 2216696041 (.tip 2216693601) (.tip 2216696041)) (.fork 2216697001 (.tip 2216696169) (.tip 2216697001))) (.fork 2216701537 (.fork 2216700521 (.tip 2216697129) (.tip 2216700521)) (.fork 2216704105 (.tip 2216701537) (.tip 2216704105))))) (.fork 2216758881 (.fork 2216724713 (.fork 2216708713 (.tip 2216705065) (.fork 2216713257 (.tip 2216708713) (.tip 2216713257))) (.fork 2216732777 (.fork 2216724841 (.tip 2216724713) (.tip 2216724841)) (.fork 2216757865 (.tip 2216732777) (.tip 2216757865)))) (.fork 2216954593 (.fork 2216762409 (.fork 2216761449 (.tip 2216758881) (.tip 2216761449)) (.fork 2216790121 (.tip 2216762409) (.tip 2216790121))) (.fork 2216962657 (.fork 2216954721 (.tip 2216954593) (.tip 2216954721)) (.fork 2216970849 (.tip 2216962657) (.tip 2216970849))))))) (.fork 2217749545 (.fork 2217227305 (.fork 2217218409 (.fork 2217215841 (.fork 2217214825 (.tip 2217214697) (.fork 2217215713 (.tip 2217214825) (.tip 2217215713))) (.fork 2217217633 (.fork 2217216617 (.tip 2217215841) (.tip 2217216617)) (.fork 2217218281 (.tip 2217217633) (.tip 2217218281)))) (.fork 2217221161 (.fork 2217219369 (.fork 2217219241 (.tip 2217218409) (.tip 2217219241)) (.fork 2217220201 (.tip 2217219369) (.tip 2217220201))) (.fork 2217223777 (.fork 2217222761 (.tip 2217221161) (.tip 2217222761)) (.fork 2217226345 (.tip 2217223777) (.tip 2217226345))))) (.fork 2217280105 (.fork 2217246953 (.fork 2217230953 (.tip 2217227305) (.fork 2217235497 (.tip 2217230953) (.tip 2217235497))) (.fork 2217248873 (.fork 2217247081 (.tip 2217246953) (.tip 2217247081)) (.fork 2217255017 (.tip 2217248873) (.tip 2217255017)))) (.fork 2217312361 (.fork 2217283689 (.fork 2217281121 (.tip 2217280105) (.tip 2217281121)) (.fork 2217284649 (.tip 2217283689) (.tip 2217284649))) (.fork 2217741481 (.fork 2217476961 (.tip 2217312361) (.tip 2217476961)) (.fork 2217741609 (.tip 2217741481) (.tip 2217741609)))))) (.fork 2218801257 (.fork 2218279977 (.fork 2218263721 (.fork 2217757737 (.tip 2217749545) (.fork 2217806889 (.tip 2217757737) (.tip 2217806889))) (.fork 2218265641 (.fork 2218263849 (.tip 2218263721) (.tip 2218263849)) (.fork 2218271785 (.tip 2218265641) (.tip 2218271785)))) (.fork 2218794153 (.fork 2218789609 (.fork 2218329129 (.tip 2218279977) (.tip 2218329129)) (.fork 2218789737 (.tip 2218789609) (.tip 2218789737))) (.fork 2218797673 (.fork 2218794281 (.tip 2218794153) (.tip 2218794281)) (.fork 2218798689 (.tip 2218797673) (.tip 2218798689))))) (.fork 2219051873 (.fork 2218829929 (.fork 2218805865 (.fork 2218802217 (.tip 2218801257) (.tip 2218802217)) (.fork 2218810409 (.tip 2218805865) (.tip 2218810409))) (.fork 2218859561 (.fork 2218855017 (.tip 2218829929) (.tip 2218855017)) (.fork 2219051745 (.tip 2218859561) (.tip 2219051745)))) (.fork 2219311977 (.fork 2219068001 (.fork 2219059809 (.tip 2219051873) (.tip 2219059809)) (.fork 2219311849 (.tip 2219068001) (.tip 2219311849))) (.fork 2219316393 (.fork 2219313769 (.tip 2219311977) (.tip 2219313769)) (.fork 2219316521 (.tip 2219316393) (.tip 2219316521)))))))) (.fork 2248162345 (.fork 2231380329 (.fork 2219904041 (.fork 2219352169 (.fork 2219323497 (.fork 2219319913 (.tip 2219318313) (.fork 2219320929 (.tip 2219319913) (.tip 2219320929))) (.fork 2219328105 (.fork 2219324457 (.tip 2219323497) (.tip 2219324457)) (.fork 2219332649 (.tip 2219328105) (.tip 2219332649)))) (.fork 2219838633 (.fork 2219381801 (.fork 2219377257 (.tip 2219352169) (.tip 2219377257)) (.fork 2219574113 (.tip 2219381801) (.tip 2219574113))) (.fork 2219846697 (.fork 2219838761 (.tip 2219838633) (.tip 2219838761)) (.fork 2219854889 (.tip 2219846697) (.tip 2219854889))))) (.fork 2220886633 (.fork 2220362793 (.fork 2220360873 (.tip 2219904041) (.fork 2220361001 (.tip 2220360873) (.tip 2220361001))) (.fork 2220377129 (.fork 2220368937 (.tip 2220362793) (.tip 2220368937)) (.fork 2220426281 (.tip 2220377129) (.tip 2220426281)))) (.fork 2221413417 (.fork 2221148769 (.fork 2220891177 (.tip 2220886633) (.tip 2220891177)) (.fork 2221408873 (.tip 2221148769) (.tip 2221408873))) (.fork 2222457897 (.fork 2221935657 (.tip 2221413417) (.tip 2221935657)) (.fork 2231380201 (.tip 2222457897) (.tip 2231380201)))))) (.fork 2248152489 (.fork 2235574377 (.fork 2233469161 (.fork 2231902569 (.tip 2231380329) (.fork 2231904361 (.tip 2231902569) (.tip 2231904361))) (.fork 2233477225 (.fork 2233469289 (.tip 2233469161) (.tip 2233469289)) (.fork 2233991529 (.tip 2233477225) (.tip 2233991529)))) (.fork 2248149865 (.fork 2248148961 (.fork 2248147945 (.tip 2235574377) (.tip 2248147945)) (.fork 2248149737 (.tip 2248148961) (.tip 2248149737))) (.fork 2248150881 (.fork 2248150753 (.tip 2248149865) (.tip 2248150753)) (.fork 2248151529 (.tip 2248150881) (.tip 2248151529))))) (.fork 2248157025 (.fork 2248154409 (.fork 2248153449 (.fork 2248153321 (.tip 2248152489) (.tip 2248153321)) (.fork 2248154281 (.tip 2248153449) (.tip 2248154281))) (.fork 2248156009 (.fork 2248155881 (.tip 2248154409) (.tip 2248155881)) (.fork 2248156897 (.tip 2248156009) (.tip 2248156897)))) (.fork 2248159593 (.fork 2248158817 (.fork 2248157801 (.tip 2248157025) (.tip 2248157801)) (.fork 2248159465 (.tip 2248158817) (.tip 2248159465))) (.fork 2248160553 (.fork 2248160425 (.tip 2248159593) (.tip 2248160425)) (.fork 2248161385 (.tip 2248160553) (.tip 2248161385))))))) (.fork 2248221289 (.fork 2248188265 (.fork 2248172137 (.fork 2248165993 (.fork 2248164073 (.tip 2248162345) (.fork 2248164201 (.tip 2248164073) (.tip 2248164201))) (.fork 2248168745 (.fork 2248168617 (.tip 2248165993) (.tip 2248168617)) (.fork 2248170537 (.tip 2248168745) (.tip 2248170537)))) (.fork 2248180201 (.fork 2248175721 (.fork 2248173153 (.tip 2248172137) (.tip 2248173153)) (.fork 2248176681 (.tip 2248175721) (.tip 2248176681))) (.fork 2248182121 (.fork 2248181993 (.tip 2248180201) (.tip 2248181993)) (.fork 2248188137 (.tip 2248182121) (.tip 2248188137))))) (.fork 2248215145 (.fork 2248213225 (.fork 2248190057 (.tip 2248188265) (.fork 2248204393 (.tip 2248190057) (.tip 2248204393))) (.fork 2248214241 (.fork 2248213353 (.tip 2248213225) (.tip 2248213353)) (.fork 2248214369 (.tip 2248214241) (.tip 2248214369)))) (.fork 2248217769 (.fork 2248216809 (.fork 2248216161 (.tip 2248215145) (.tip 2248216161)) (.fork 2248216937 (.tip 2248216809) (.tip 2248216937))) (.fork 2248218729 (.fork 2248217897 (.tip 2248217769) (.tip 2248217897)) (.fork 2248219689 (.tip 2248218729) (.tip 2248219689)))))) (.fork 2248419937 (.fork 2248245609 (.fork 2248225833 (.fork 2248222305 (.tip 2248221289) (.fork 2248224873 (.tip 2248222305) (.tip 2248224873))) (.fork 2248234025 (.fork 2248229481 (.tip 2248225833) (.tip 2248229481)) (.fork 2248245481 (.tip 2248234025) (.tip 2248245481)))) (.fork 2248411873 (.fork 2248253545 (.fork 2248247401 (.tip 2248245609) (.tip 2248247401)) (.fork 2248410081 (.tip 2248253545) (.tip 2248410081))) (.fork 2248418017 (.fork 2248412001 (.tip 2248411873) (.tip 2248412001)) (.fork 2248418145 (.tip 2248418017) (.tip 2248418145))))) (.fork 2248672993 (.fork 2248434273 (.fork 2248426337 (.fork 2248426209 (.tip 2248419937) (.tip 2248426209)) (.fork 2248428129 (.tip 2248426337) (.tip 2248428129))) (.fork 2248671977 (.fork 2248475489 (.tip 2248434273) (.tip 2248475489)) (.fork 2248672105 (.tip 2248671977) (.tip 2248672105)))) (.fork 2248676521 (.fork 2248675561 (.fork 2248673121 (.tip 2248672993) (.tip 2248673121)) (.fork 2248675689 (.tip 2248675561) (.tip 2248675689))) (.fork 2248680041 (.fork 2248676649 (.tip 2248676521) (.tip 2248676649)) (.fork 2248681057 (.tip 2248680041) (.tip 2248681057)))))))))) (.fork 2453144617 (.fork 2269126761 (.fork 2250507105 (.fork 2249729065 (.fork 2249198889 (.fork 2248737385 (.fork 2248692777 (.fork 2248684585 (.tip 2248683625) (.fork 2248688233 (.tip 2248684585) (.tip 2248688233))) (.fork 2248704361 (.fork 2248704233 (.tip 2248692777) (.tip 2248704233)) (.fork 2248712297 (.tip 2248704361) (.tip 2248712297)))) (.fork 2248769641 (.fork 2248740969 (.fork 2248738401 (.tip 2248737385) (.tip 2248738401)) (.fork 2248741929 (.tip 2248740969) (.tip 2248741929))) (.fork 2249196969 (.fork 2248934241 (.tip 2248769641) (.tip 2248934241)) (.fork 2249198761 (.tip 2249196969) (.tip 2249198761))))) (.fork 2249221161 (.fork 2249206825 (.fork 2249204905 (.tip 2249198889) (.fork 2249205033 (.tip 2249204905) (.tip 2249205033))) (.fork 2249213225 (.fork 2249213097 (.tip 2249206825) (.tip 2249213097)) (.fork 2249215017 (.tip 2249213225) (.tip 2249215017)))) (.fork 2249270313 (.fork 2249262377 (.fork 2249262249 (.tip 2249221161) (.tip 2249262249)) (.fork 2249264169 (.tip 2249262377) (.tip 2249264169))) (.fork 2249721001 (.fork 2249278505 (.tip 2249270313) (.tip 2249278505)) (.fork 2249721129 (.tip 2249721001) (.tip 2249721129)))))) (.fork 2250252905 (.fork 2250246761 (.fork 2250244841 (.fork 2249737257 (.tip 2249729065) (.fork 2249786409 (.tip 2249737257) (.tip 2249786409))) (.fork 2250245857 (.fork 2250244969 (.tip 2250244841) (.tip 2250244969)) (.fork 2250245985 (.tip 2250245857) (.tip 2250245985)))) (.fork 2250249385 (.fork 2250248425 (.fork 2250247777 (.tip 2250246761) (.tip 2250247777)) (.fork 2250248553 (.tip 2250248425) (.tip 2250248553))) (.fork 2250250345 (.fork 2250249513 (.tip 2250249385) (.tip 2250249513)) (.fork 2250251305 (.tip 2250250345) (.tip 2250251305))))) (.fork 2250277225 (.fork 2250257449 (.fork 2250253921 (.tip 2250252905) (.fork 2250256489 (.tip 2250253921) (.tip 2250256489))) (.fork 2250265641 (.fork 2250261097 (.tip 2250257449) (.tip 2250261097)) (.fork 2250277097 (.tip 2250265641) (.tip 2250277097)))) (.fork 2250311265 (.fork 2250285161 (.fork 2250279017 (.tip 2250277225) (.tip 2250279017)) (.fork 2250310249 (.tip 2250285161) (.tip 2250310249))) (.fork 2250314793 (.fork 2250313833 (.tip 2250311265) (.tip 2250313833)) (.fork 2250342505 (.tip 2250314793) (.tip 2250342505))))))) (.fork 2252411945 (.fork 2251818025 (.fork 2250773545 (.fork 2250523233 (.fork 2250508897 (.tip 2250507105) (.fork 2250515041 (.tip 2250508897) (.tip 2250515041))) (.fork 2250770017 (.fork 2250769001 (.tip 2250523233) (.tip 2250769001)) (.fork 2250772585 (.tip 2250770017) (.tip 2250772585)))) (.fork 2251295785 (.fork 2251293865 (.fork 2250801257 (.tip 2250773545) (.tip 2250801257)) (.fork 2251293993 (.tip 2251293865) (.tip 2251293993))) (.fork 2251310121 (.fork 2251301929 (.tip 2251295785) (.tip 2251301929)) (.fork 2251359273 (.tip 2251310121) (.tip 2251359273))))) (.fork 2252350057 (.fork 2252343913 (.fork 2252341993 (.tip 2251818025) (.fork 2252342121 (.tip 2252341993) (.tip 2252342121))) (.fork 2252346665 (.fork 2252346537 (.tip 2252343913) (.tip 2252346537)) (.fork 2252348457 (.tip 2252346665) (.tip 2252348457)))) (.fork 2252358249 (.fork 2252353641 (.fork 2252351073 (.tip 2252350057) (.tip 2252351073)) (.fork 2252354601 (.tip 2252353641) (.tip 2252354601))) (.fork 2252382313 (.fork 2252362793 (.tip 2252358249) (.tip 2252362793)) (.fork 2252407401 (.tip 2252382313) (.tip 2252407401)))))) (.fork 2254442601 (.fork 2253391145 (.fork 2252612193 (.fork 2252604257 (.tip 2252411945) (.fork 2252606049 (.tip 2252604257) (.tip 2252606049))) (.fork 2252870697 (.fork 2252866153 (.tip 2252612193) (.tip 2252866153)) (.fork 2253391017 (.tip 2252870697) (.tip 2253391017)))) (.fork 2253456425 (.fork 2253399081 (.fork 2253392937 (.tip 2253391145) (.tip 2253392937)) (.fork 2253407273 (.tip 2253399081) (.tip 2253407273))) (.fork 2254439017 (.fork 2253915177 (.tip 2253456425) (.tip 2253915177)) (.fork 2254440033 (.tip 2254439017) (.tip 2254440033))))) (.fork 2264932713 (.fork 2264924649 (.fork 2254471273 (.fork 2254443561 (.tip 2254442601) (.tip 2254443561)) (.fork 2255488041 (.tip 2254471273) (.tip 2255488041))) (.fork 2264926569 (.fork 2264926441 (.tip 2264924649) (.tip 2264926441)) (.fork 2264932585 (.tip 2264926569) (.tip 2264932585)))) (.fork 2265448809 (.fork 2264948841 (.fork 2264934505 (.tip 2264932713) (.tip 2264934505)) (.fork 2264990057 (.tip 2264948841) (.tip 2264990057))) (.fork 2267023465 (.fork 2267021673 (.tip 2265448809) (.tip 2267021673)) (.fork 2267029609 (.tip 2267023465) (.tip 2267029609)))))))) (.fork 2449541737 (.fork 2417511465 (.fork 2416478441 (.fork 2416450729 (.fork 2416447201 (.fork 2416446185 (.tip 2269126761) (.fork 2416446313 (.tip 2416446185) (.tip 2416446313))) (.fork 2416449769 (.fork 2416447329 (.tip 2416447201) (.tip 2416447329)) (.fork 2416449897 (.tip 2416449769) (.tip 2416449897)))) (.fork 2416457833 (.fork 2416454249 (.fork 2416450857 (.tip 2416450729) (.tip 2416450857)) (.fork 2416455265 (.tip 2416454249) (.tip 2416455265))) (.fork 2416462441 (.fork 2416458793 (.tip 2416457833) (.tip 2416458793)) (.fork 2416466985 (.tip 2416462441) (.tip 2416466985))))) (.fork 2416543849 (.fork 2416511593 (.fork 2416478569 (.tip 2416478441) (.fork 2416486505 (.tip 2416478569) (.tip 2416486505))) (.fork 2416515177 (.fork 2416512609 (.tip 2416511593) (.tip 2416512609)) (.fork 2416516137 (.tip 2416515177) (.tip 2416516137)))) (.fork 2416724577 (.fork 2416708449 (.fork 2416708321 (.tip 2416543849) (.tip 2416708321)) (.fork 2416716385 (.tip 2416708449) (.tip 2416716385))) (.fork 2417495337 (.fork 2417495209 (.tip 2416724577) (.tip 2417495209)) (.fork 2417503273 (.tip 2417495337) (.tip 2417503273)))))) (.fork 2449476457 (.fork 2419592233 (.fork 2418544225 (.fork 2417560617 (.tip 2417511465) (.fork 2418543209 (.tip 2417560617) (.tip 2418543209))) (.fork 2418547753 (.fork 2418546793 (.tip 2418544225) (.tip 2418546793)) (.fork 2418575465 (.tip 2418547753) (.tip 2418575465)))) (.fork 2433222889 (.fork 2420644905 (.fork 2420640361 (.tip 2419592233) (.tip 2420640361)) (.fork 2421689385 (.tip 2420644905) (.tip 2421689385))) (.fork 2433230953 (.fork 2433223017 (.tip 2433222889) (.tip 2433223017)) (.fork 2449476329 (.tip 2433230953) (.tip 2449476329))))) (.fork 2449485409 (.fork 2449480041 (.fork 2449477473 (.fork 2449477345 (.tip 2449476457) (.tip 2449477345)) (.fork 2449479913 (.tip 2449477473) (.tip 2449479913))) (.fork 2449481001 (.fork 2449480873 (.tip 2449480041) (.tip 2449480873)) (.fork 2449484393 (.tip 2449481001) (.tip 2449484393)))) (.fork 2449497129 (.fork 2449488937 (.fork 2449487977 (.tip 2449485409) (.tip 2449487977)) (.fork 2449492585 (.tip 2449488937) (.tip 2449492585))) (.fork 2449508713 (.fork 2449508585 (.tip 2449497129) (.tip 2449508585)) (.fork 2449516649 (.tip 2449508713) (.tip 2449516649))))))) (.fork 2450038889 (.fork 2450002153 (.fork 2449746529 (.fork 2449546281 (.fork 2449542753 (.tip 2449541737) (.fork 2449545321 (.tip 2449542753) (.tip 2449545321))) (.fork 2449738465 (.fork 2449573993 (.tip 2449546281) (.tip 2449573993)) (.fork 2449738593 (.tip 2449738465) (.tip 2449738593)))) (.fork 2449999585 (.fork 2449998569 (.fork 2449754721 (.tip 2449746529) (.tip 2449754721)) (.fork 2449998697 (.tip 2449998569) (.tip 2449998697))) (.fork 2450000489 (.fork 2449999713 (.tip 2449999585) (.tip 2449999713)) (.fork 2450001505 (.tip 2450000489) (.tip 2450001505))))) (.fork 2450007649 (.fork 2450003241 (.fork 2450002281 (.tip 2450002153) (.fork 2450003113 (.tip 2450002281) (.tip 2450003113))) (.fork 2450005033 (.fork 2450004073 (.tip 2450003241) (.tip 2450004073)) (.fork 2450006633 (.tip 2450005033) (.tip 2450006633)))) (.fork 2450019369 (.fork 2450011177 (.fork 2450010217 (.tip 2450007649) (.tip 2450010217)) (.fork 2450014825 (.tip 2450011177) (.tip 2450014825))) (.fork 2450030953 (.fork 2450030825 (.tip 2450019369) (.tip 2450030825)) (.fork 2450032745 (.tip 2450030953) (.tip 2450032745)))))) (.fork 2451049513 (.fork 2450262625 (.fork 2450067561 (.fork 2450063977 (.tip 2450038889) (.fork 2450064993 (.tip 2450063977) (.tip 2450064993))) (.fork 2450096233 (.fork 2450068521 (.tip 2450067561) (.tip 2450068521)) (.fork 2450260833 (.tip 2450096233) (.tip 2450260833)))) (.fork 2450541609 (.fork 2450525481 (.fork 2450525353 (.tip 2450262625) (.tip 2450525353)) (.fork 2450533417 (.tip 2450525481) (.tip 2450533417))) (.fork 2451047593 (.fork 2450590761 (.tip 2450541609) (.tip 2450590761)) (.fork 2451047721 (.tip 2451047593) (.tip 2451047721))))) (.fork 2451605609 (.fork 2451573353 (.fork 2451063849 (.fork 2451055657 (.tip 2451049513) (.tip 2451055657)) (.fork 2451113001 (.tip 2451063849) (.tip 2451113001))) (.fork 2451576937 (.fork 2451574369 (.tip 2451573353) (.tip 2451574369)) (.fork 2451577897 (.tip 2451576937) (.tip 2451577897)))) (.fork 2452099177 (.fork 2452095593 (.fork 2451835489 (.tip 2451605609) (.tip 2451835489)) (.fork 2452096609 (.tip 2452095593) (.tip 2452096609))) (.fork 2452127849 (.fork 2452100137 (.tip 2452099177) (.tip 2452100137)) (.fork 2452622377 (.tip 2452127849) (.tip 2452622377))))))))) (.fork 2517648425 (.fork 2485131369 (.fork 2483309153 (.fork 2483030889 (.fork 2455241769 (.fork 2453932641 (.fork 2453670505 (.tip 2453144617) (.fork 2453675049 (.tip 2453670505) (.tip 2453675049))) (.fork 2454197289 (.fork 2454192745 (.tip 2453932641) (.tip 2454192745)) (.fork 2454719529 (.tip 2454197289) (.tip 2454719529)))) (.fork 2466775401 (.fork 2466253161 (.fork 2466253033 (.tip 2455241769) (.tip 2466253033)) (.fork 2466261097 (.tip 2466253161) (.tip 2466261097))) (.fork 2468350057 (.fork 2466777193 (.tip 2466775401) (.tip 2466777193)) (.fork 2483030761 (.tip 2468350057) (.tip 2483030761))))) (.fork 2483047017 (.fork 2483038825 (.fork 2483035305 (.tip 2483030889) (.fork 2483035433 (.tip 2483035305) (.tip 2483035433))) (.fork 2483042409 (.fork 2483039841 (.tip 2483038825) (.tip 2483039841)) (.fork 2483043369 (.tip 2483042409) (.tip 2483043369)))) (.fork 2483100713 (.fork 2483071081 (.fork 2483051561 (.tip 2483047017) (.tip 2483051561)) (.fork 2483096169 (.tip 2483071081) (.tip 2483096169))) (.fork 2483293025 (.fork 2483292897 (.tip 2483100713) (.tip 2483292897)) (.fork 2483300961 (.tip 2483293025) (.tip 2483300961)))))) (.fork 2483622953 (.fork 2483561065 (.fork 2483554921 (.fork 2483553001 (.tip 2483309153) (.fork 2483553129 (.tip 2483553001) (.tip 2483553129))) (.fork 2483557673 (.fork 2483557545 (.tip 2483554921) (.tip 2483557545)) (.fork 2483559465 (.tip 2483557673) (.tip 2483559465)))) (.fork 2483569257 (.fork 2483564649 (.fork 2483562081 (.tip 2483561065) (.tip 2483562081)) (.fork 2483565609 (.tip 2483564649) (.tip 2483565609))) (.fork 2483593321 (.fork 2483573801 (.tip 2483569257) (.tip 2483573801)) (.fork 2483618409 (.tip 2483593321) (.tip 2483618409))))) (.fork 2484602025 (.fork 2484079913 (.fork 2483815265 (.tip 2483622953) (.fork 2484079785 (.tip 2483815265) (.tip 2484079785))) (.fork 2484096041 (.fork 2484087849 (.tip 2484079913) (.tip 2484087849)) (.fork 2484145193 (.tip 2484096041) (.tip 2484145193)))) (.fork 2484618281 (.fork 2484603945 (.fork 2484602153 (.tip 2484602025) (.tip 2484602153)) (.fork 2484610089 (.tip 2484603945) (.tip 2484610089))) (.fork 2485127785 (.fork 2484667433 (.tip 2484618281) (.tip 2484667433)) (.fork 2485128801 (.tip 2485127785) (.tip 2485128801))))))) (.fork 2516588649 (.fork 2487751721 (.fork 2485654569 (.fork 2485389921 (.fork 2485132329 (.tip 2485131369) (.fork 2485160041 (.tip 2485132329) (.tip 2485160041))) (.fork 2485651041 (.fork 2485650025 (.tip 2485389921) (.tip 2485650025)) (.fork 2485653609 (.tip 2485651041) (.tip 2485653609)))) (.fork 2487224937 (.fork 2486176809 (.fork 2485682281 (.tip 2485654569) (.tip 2485682281)) (.fork 2486699049 (.tip 2486176809) (.tip 2486699049))) (.fork 2487487073 (.fork 2487229481 (.tip 2487224937) (.tip 2487229481)) (.fork 2487747177 (.tip 2487487073) (.tip 2487747177))))) (.fork 2516584161 (.fork 2499815529 (.fork 2488273961 (.tip 2487751721) (.fork 2488796201 (.tip 2488273961) (.tip 2488796201))) (.fork 2516583145 (.fork 2501904489 (.tip 2499815529) (.tip 2501904489)) (.fork 2516583273 (.tip 2516583145) (.tip 2516583273)))) (.fork 2516586729 (.fork 2516585065 (.fork 2516584289 (.tip 2516584161) (.tip 2516584289)) (.fork 2516586081 (.tip 2516585065) (.tip 2516586081))) (.fork 2516587689 (.fork 2516586857 (.tip 2516586729) (.tip 2516586857)) (.fork 2516587817 (.tip 2516587689) (.tip 2516587817)))))) (.fork 2516653097 (.fork 2516603945 (.fork 2516592225 (.fork 2516589609 (.tip 2516588649) (.fork 2516591209 (.tip 2516589609) (.tip 2516591209))) (.fork 2516595753 (.fork 2516594793 (.tip 2516592225) (.tip 2516594793)) (.fork 2516599401 (.tip 2516595753) (.tip 2516599401)))) (.fork 2516623465 (.fork 2516615529 (.fork 2516615401 (.tip 2516603945) (.tip 2516615401)) (.fork 2516617321 (.tip 2516615529) (.tip 2516617321))) (.fork 2516649569 (.fork 2516648553 (.tip 2516623465) (.tip 2516648553)) (.fork 2516652137 (.tip 2516649569) (.tip 2516652137))))) (.fork 2517108321 (.fork 2516847201 (.fork 2516845281 (.fork 2516680809 (.tip 2516653097) (.tip 2516680809)) (.fork 2516845409 (.tip 2516845281) (.tip 2516845409))) (.fork 2516861537 (.fork 2516853345 (.tip 2516847201) (.tip 2516853345)) (.fork 2517107305 (.tip 2516861537) (.tip 2517107305)))) (.fork 2517632169 (.fork 2517111849 (.fork 2517110889 (.tip 2517108321) (.tip 2517110889)) (.fork 2517139561 (.tip 2517111849) (.tip 2517139561))) (.fork 2517634089 (.fork 2517632297 (.tip 2517632169) (.tip 2517632297)) (.fork 2517640233 (.tip 2517634089) (.tip 2517640233)))))))) (.fork 2751989993 (.fork 2717919593 (.fork 2533367913 (.fork 2518712425 (.fork 2518680169 (.fork 2517697577 (.tip 2517648425) (.fork 2518156329 (.tip 2517697577) (.tip 2518156329))) (.fork 2518683753 (.fork 2518681185 (.tip 2518680169) (.tip 2518681185)) (.fork 2518684713 (.tip 2518683753) (.tip 2518684713)))) (.fork 2521826345 (.fork 2520777321 (.fork 2519729193 (.tip 2518712425) (.tip 2519729193)) (.fork 2520781865 (.tip 2520777321) (.tip 2520781865))) (.fork 2533359977 (.fork 2533359849 (.tip 2521826345) (.tip 2533359849)) (.fork 2533361769 (.tip 2533359977) (.tip 2533361769))))) (.fork 2684946793 (.fork 2684889449 (.fork 2684881385 (.tip 2533367913) (.fork 2684889321 (.tip 2684881385) (.tip 2684889321))) (.fork 2684897641 (.fork 2684897513 (.tip 2684889449) (.tip 2684897513)) (.fork 2684905577 (.tip 2684897641) (.tip 2684905577)))) (.fork 2689083497 (.fork 2686986345 (.fork 2686978409 (.tip 2684946793) (.tip 2686978409)) (.fork 2689075561 (.tip 2686986345) (.tip 2689075561))) (.fork 2717911529 (.fork 2689091689 (.tip 2689083497) (.tip 2689091689)) (.fork 2717919465 (.tip 2717911529) (.tip 2717919465)))))) (.fork 2720024681 (.fork 2718435689 (.fork 2717935721 (.fork 2717927657 (.tip 2717919593) (.fork 2717927785 (.tip 2717927657) (.tip 2717927785))) (.fork 2718433769 (.fork 2717976937 (.tip 2717935721) (.tip 2717976937)) (.fork 2718435561 (.tip 2718433769) (.tip 2718435561)))) (.fork 2718451817 (.fork 2718443625 (.fork 2718441833 (.tip 2718435689) (.tip 2718441833)) (.fork 2718450025 (.tip 2718443625) (.tip 2718450025))) (.fork 2720008553 (.fork 2720008425 (.tip 2718451817) (.tip 2720008425)) (.fork 2720016489 (.tip 2720008553) (.tip 2720016489))))) (.fork 2751465961 (.fork 2722113641 (.fork 2722105577 (.fork 2720530793 (.tip 2720024681) (.tip 2720530793)) (.fork 2722105705 (.tip 2722105577) (.tip 2722105705))) (.fork 2722627945 (.fork 2722121833 (.tip 2722113641) (.tip 2722121833)) (.fork 2724202601 (.tip 2722627945) (.tip 2724202601)))) (.fork 2751482217 (.fork 2751474025 (.fork 2751473897 (.tip 2751465961) (.tip 2751473897)) (.fork 2751482089 (.tip 2751474025) (.tip 2751482089))) (.fork 2751531369 (.fork 2751490153 (.tip 2751482217) (.tip 2751490153)) (.fork 2751988201 (.tip 2751531369) (.tip 2751988201))))))) (.fork 2787117161 (.fork 2756182377 (.fork 2753562985 (.fork 2751998057 (.fork 2751990121 (.tip 2751989993) (.fork 2751996265 (.tip 2751990121) (.tip 2751996265))) (.fork 2752006249 (.fork 2752004457 (.tip 2751998057) (.tip 2752004457)) (.fork 2753562857 (.tip 2752006249) (.tip 2753562857)))) (.fork 2755660009 (.fork 2753579113 (.fork 2753570921 (.tip 2753562985) (.tip 2753570921)) (.fork 2754085225 (.tip 2753579113) (.tip 2754085225))) (.fork 2755668073 (.fork 2755660137 (.tip 2755660009) (.tip 2755660137)) (.fork 2755676265 (.tip 2755668073) (.tip 2755676265))))) (.fork 2785028201 (.fork 2785020137 (.fork 2757757033 (.tip 2756182377) (.fork 2785018345 (.tip 2757757033) (.tip 2785018345))) (.fork 2785026281 (.fork 2785020265 (.tip 2785020137) (.tip 2785020265)) (.fork 2785026409 (.tip 2785026281) (.tip 2785026409)))) (.fork 2785042537 (.fork 2785034601 (.fork 2785034473 (.tip 2785028201) (.tip 2785034473)) (.fork 2785036393 (.tip 2785034601) (.tip 2785036393))) (.fork 2785542505 (.fork 2785083753 (.tip 2785042537) (.tip 2785083753)) (.fork 2787115369 (.tip 2785542505) (.tip 2787115369)))))) (.fork 2986870889 (.fork 2953316713 (.fork 2789214313 (.fork 2787123305 (.tip 2787117161) (.fork 2789212521 (.tip 2787123305) (.tip 2789212521))) (.fork 2789228649 (.fork 2789220457 (.tip 2789214313) (.tip 2789220457)) (.fork 2953316585 (.tip 2789228649) (.tip 2953316585)))) (.fork 2986346857 (.fork 2953332841 (.fork 2953324649 (.tip 2953316713) (.tip 2953324649)) (.fork 2986346729 (.tip 2953332841) (.tip 2986346729))) (.fork 2986362985 (.fork 2986354793 (.tip 2986346857) (.tip 2986354793)) (.fork 2986869097 (.tip 2986362985) (.tip 2986869097))))) (.fork 3020425321 (.fork 3019901289 (.fork 2990540905 (.fork 2988443753 (.tip 2986870889) (.tip 2988443753)) (.fork 3019901161 (.tip 2990540905) (.tip 3019901161))) (.fork 3019917417 (.fork 3019909225 (.tip 3019901289) (.tip 3019909225)) (.fork 3020423529 (.tip 3019917417) (.tip 3020423529)))) (.fork 3053453673 (.fork 3024095337 (.fork 3021998185 (.tip 3020425321) (.tip 3021998185)) (.fork 3053453545 (.tip 3024095337) (.tip 3053453545))) (.fork 3053461609 (.fork 3053455465 (.tip 3053453673) (.tip 3053455465)) (.fork 3053469801 (.tip 3053461609) (.tip 3053469801))))))))))))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem treeOK : tree.vals = leftIds := by decide +kernel
def rightK : List (List N) := [[7, 8, 11, 19, 25], [7, 8, 11, 19, 26], [7, 8, 11, 19, 31], [7, 8, 11, 25, 26], [7, 8, 11, 25, 31], [7, 8, 11, 26, 31], [7, 8, 19, 25, 26], [7, 8, 19, 25, 31], [7, 8, 19, 26, 31], [7, 8, 25, 26, 31], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26], [7, 11, 13, 19, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 31], [7, 11, 13, 26, 31], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 31], [7, 11, 14, 26, 31], [7, 11, 16, 19, 25], [7, 11, 16, 19, 26], [7, 11, 16, 19, 31], [7, 11, 16, 25, 26], [7, 11, 16, 25, 31], [7, 11, 16, 26, 31], [7, 11, 19, 21, 25], [7, 11, 19, 21, 26], [7, 11, 19, 21, 31], [7, 11, 19, 22, 25], [7, 11, 19, 22, 26], [7, 11, 19, 22, 31], [7, 11, 19, 25, 26], [7, 11, 19, 25, 28], [7, 11, 19, 25, 31], [7, 11, 19, 26, 28], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 25, 26], [7, 11, 21, 25, 31], [7, 11, 21, 26, 31], [7, 11, 22, 25, 26], [7, 11, 22, 25, 31], [7, 11, 22, 26, 31], [7, 11, 25, 26, 28], [7, 11, 25, 26, 31], [7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 19, 25, 26], [7, 13, 19, 25, 31], [7, 13, 19, 26, 31], [7, 13, 25, 26, 31], [7, 14, 19, 25, 26], [7, 14, 19, 25, 31], [7, 14, 19, 26, 31], [7, 14, 25, 26, 31], [7, 16, 19, 25, 26], [7, 16, 19, 25, 31], [7, 16, 19, 26, 31], [7, 16, 25, 26, 31], [7, 19, 21, 25, 26], [7, 19, 21, 25, 31], [7, 19, 21, 26, 31], [7, 19, 22, 25, 26], [7, 19, 22, 25, 31], [7, 19, 22, 26, 31], [7, 19, 25, 26, 28], [7, 19, 25, 26, 31], [7, 19, 25, 28, 31], [7, 19, 26, 28, 31], [7, 21, 25, 26, 31], [7, 22, 25, 26, 31], [7, 25, 26, 28, 31], [8, 11, 13, 19, 25], [8, 11, 13, 19, 26], [8, 11, 13, 19, 31], [8, 11, 13, 25, 26], [8, 11, 13, 25, 31], [8, 11, 13, 26, 31], [8, 11, 14, 19, 25], [8, 11, 14, 19, 26], [8, 11, 14, 19, 31], [8, 11, 14, 25, 26], [8, 11, 14, 25, 31], [8, 11, 14, 26, 31], [8, 11, 16, 19, 25], [8, 11, 16, 19, 26], [8, 11, 16, 19, 31], [8, 11, 16, 25, 26], [8, 11, 16, 25, 31], [8, 11, 16, 26, 31], [8, 11, 19, 21, 25], [8, 11, 19, 21, 26], [8, 11, 19, 21, 31], [8, 11, 19, 22, 25], [8, 11, 19, 22, 26], [8, 11, 19, 22, 31], [8, 11, 19, 25, 26], [8, 11, 19, 25, 28], [8, 11, 19, 25, 31], [8, 11, 19, 26, 28], [8, 11, 19, 26, 31], [8, 11, 19, 28, 31], [8, 11, 21, 25, 26], [8, 11, 21, 25, 31], [8, 11, 21, 26, 31], [8, 11, 22, 25, 26], [8, 11, 22, 25, 31], [8, 11, 22, 26, 31], [8, 11, 25, 26, 28], [8, 11, 25, 26, 31], [8, 11, 25, 28, 31], [8, 11, 26, 28, 31], [8, 13, 19, 25, 26], [8, 13, 19, 25, 31], [8, 13, 19, 26, 31], [8, 13, 25, 26, 31], [8, 14, 19, 25, 26], [8, 14, 19, 25, 31], [8, 14, 19, 26, 31], [8, 14, 25, 26, 31], [8, 16, 19, 25, 26], [8, 16, 19, 25, 31], [8, 16, 19, 26, 31], [8, 16, 25, 26, 31], [8, 19, 21, 25, 26], [8, 19, 21, 25, 31], [8, 19, 21, 26, 31], [8, 19, 22, 25, 26], [8, 19, 22, 25, 31], [8, 19, 22, 26, 31], [8, 19, 25, 26, 28], [8, 19, 25, 26, 31], [8, 19, 25, 28, 31], [8, 19, 26, 28, 31], [8, 21, 25, 26, 31], [8, 22, 25, 26, 31], [8, 25, 26, 28, 31], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 31], [11, 13, 14, 26, 31], [11, 13, 16, 19, 25], [11, 13, 16, 19, 26], [11, 13, 16, 19, 31], [11, 13, 16, 25, 26], [11, 13, 16, 25, 31], [11, 13, 16, 26, 31], [11, 13, 19, 21, 25], [11, 13, 19, 21, 26], [11, 13, 19, 21, 31], [11, 13, 19, 22, 25], [11, 13, 19, 22, 26], [11, 13, 19, 22, 31], [11, 13, 19, 25, 26], [11, 13, 19, 25, 28], [11, 13, 19, 25, 31], [11, 13, 19, 26, 28], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 25, 26], [11, 13, 21, 25, 31], [11, 13, 21, 26, 31], [11, 13, 22, 25, 26], [11, 13, 22, 25, 31], [11, 13, 22, 26, 31], [11, 13, 25, 26, 28], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 25], [11, 14, 16, 19, 26], [11, 14, 16, 19, 31], [11, 14, 16, 25, 26], [11, 14, 16, 25, 31], [11, 14, 16, 26, 31], [11, 14, 19, 21, 25], [11, 14, 19, 21, 26], [11, 14, 19, 21, 31], [11, 14, 19, 22, 25], [11, 14, 19, 22, 26], [11, 14, 19, 22, 31], [11, 14, 19, 25, 26], [11, 14, 19, 25, 28], [11, 14, 19, 25, 31], [11, 14, 19, 26, 28], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 25, 26], [11, 14, 21, 25, 31], [11, 14, 21, 26, 31], [11, 14, 22, 25, 26], [11, 14, 22, 25, 31], [11, 14, 22, 26, 31], [11, 14, 25, 26, 28], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [11, 16, 19, 21, 25], [11, 16, 19, 21, 26], [11, 16, 19, 21, 31], [11, 16, 19, 22, 25], [11, 16, 19, 22, 26], [11, 16, 19, 22, 31], [11, 16, 19, 25, 26], [11, 16, 19, 25, 28], [11, 16, 19, 25, 31], [11, 16, 19, 26, 28], [11, 16, 19, 26, 31], [11, 16, 19, 28, 31], [11, 16, 21, 25, 26], [11, 16, 21, 25, 31], [11, 16, 21, 26, 31], [11, 16, 22, 25, 26], [11, 16, 22, 25, 31], [11, 16, 22, 26, 31], [11, 16, 25, 26, 28], [11, 16, 25, 26, 31], [11, 16, 25, 28, 31], [11, 16, 26, 28, 31], [11, 19, 21, 22, 25], [11, 19, 21, 22, 26], [11, 19, 21, 22, 31], [11, 19, 21, 25, 26], [11, 19, 21, 25, 28], [11, 19, 21, 25, 31], [11, 19, 21, 26, 28], [11, 19, 21, 26, 31], [11, 19, 21, 28, 31], [11, 19, 22, 25, 26], [11, 19, 22, 25, 28], [11, 19, 22, 25, 31], [11, 19, 22, 26, 28], [11, 19, 22, 26, 31], [11, 19, 22, 28, 31], [11, 19, 25, 26, 28], [11, 19, 25, 28, 31], [11, 19, 26, 28, 31], [11, 21, 22, 25, 26], [11, 21, 22, 25, 31], [11, 21, 22, 26, 31], [11, 21, 25, 26, 28], [11, 21, 25, 26, 31], [11, 21, 25, 28, 31], [11, 21, 26, 28, 31], [11, 22, 25, 26, 28], [11, 22, 25, 26, 31], [11, 22, 25, 28, 31], [11, 22, 26, 28, 31], [11, 25, 26, 28, 31], [13, 14, 19, 25, 26], [13, 14, 19, 25, 31], [13, 14, 19, 26, 31], [13, 14, 25, 26, 31], [13, 16, 19, 25, 26], [13, 16, 19, 25, 31], [13, 16, 19, 26, 31], [13, 16, 25, 26, 31], [13, 19, 21, 25, 26], [13, 19, 21, 25, 31], [13, 19, 21, 26, 31], [13, 19, 22, 25, 26], [13, 19, 22, 25, 31], [13, 19, 22, 26, 31], [13, 19, 25, 26, 28], [13, 19, 25, 26, 31], [13, 19, 25, 28, 31], [13, 19, 26, 28, 31], [13, 21, 25, 26, 31], [13, 22, 25, 26, 31], [13, 25, 26, 28, 31], [14, 16, 19, 25, 26], [14, 16, 19, 25, 31], [14, 16, 19, 26, 31], [14, 16, 25, 26, 31], [14, 19, 21, 25, 26], [14, 19, 21, 25, 31], [14, 19, 21, 26, 31], [14, 19, 22, 25, 26], [14, 19, 22, 25, 31], [14, 19, 22, 26, 31], [14, 19, 25, 26, 28], [14, 19, 25, 26, 31], [14, 19, 25, 28, 31], [14, 19, 26, 28, 31], [14, 21, 25, 26, 31], [14, 22, 25, 26, 31], [14, 25, 26, 28, 31], [16, 19, 21, 25, 26], [16, 19, 21, 25, 31], [16, 19, 21, 26, 31], [16, 19, 22, 25, 26], [16, 19, 22, 25, 31], [16, 19, 22, 26, 31], [16, 19, 25, 26, 28], [16, 19, 25, 26, 31], [16, 19, 25, 28, 31], [16, 19, 26, 28, 31], [16, 21, 25, 26, 31], [16, 22, 25, 26, 31], [16, 25, 26, 28, 31], [19, 21, 22, 25, 26], [19, 21, 22, 25, 31], [19, 21, 22, 26, 31], [19, 21, 25, 26, 28], [19, 21, 25, 26, 31], [19, 21, 25, 28, 31], [19, 21, 26, 28, 31], [19, 22, 25, 26, 28], [19, 22, 25, 26, 31], [19, 22, 25, 28, 31], [19, 22, 26, 28, 31], [19, 25, 26, 28, 31], [21, 22, 25, 26, 31], [21, 25, 26, 28, 31], [22, 25, 26, 28, 31]]
def leftK0 : List (List N) := [[0, 3, 5, 6, 9]]
def leftK1 : List (List N) := [[0, 3, 5, 6, 10]]
def leftK2 : List (List N) := [[0, 3, 5, 6, 12]]
def leftK3 : List (List N) := [[0, 3, 5, 6, 15]]
def leftK4 : List (List N) := [[0, 3, 5, 6, 17]]
def leftK5 : List (List N) := [[0, 3, 5, 6, 18]]
def leftK6 : List (List N) := [[0, 3, 5, 6, 20]]
def leftK7 : List (List N) := [[0, 3, 5, 6, 23]]
def leftK8 : List (List N) := [[0, 3, 5, 6, 24]]
def leftK9 : List (List N) := [[0, 3, 5, 6, 29]]
def leftK10 : List (List N) := [[0, 3, 5, 6, 30]]
def leftK11 : List (List N) := [[0, 3, 5, 10, 12]]
def leftK12 : List (List N) := [[0, 3, 5, 10, 20]]
def leftK13 : List (List N) := [[0, 3, 5, 12, 18]]
def leftK14 : List (List N) := [[0, 3, 5, 18, 20]]
def leftK15 : List (List N) := [[0, 3, 6, 9, 12]]
def leftK16 : List (List N) := [[0, 3, 6, 9, 20]]
def leftK17 : List (List N) := [[0, 3, 6, 12, 17]]
def leftK18 : List (List N) := [[0, 3, 6, 17, 20]]
def leftK19 : List (List N) := [[0, 5, 6, 9, 10]]
def leftK20 : List (List N) := [[0, 5, 6, 9, 18]]
def leftK21 : List (List N) := [[0, 5, 6, 10, 17]]
def leftK22 : List (List N) := [[0, 5, 6, 17, 18]]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem leftOK : pool 134217750 false 5 = (leftK0 ++ leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9 ++ leftK10 ++ leftK11 ++ leftK12 ++ leftK13 ++ leftK14 ++ leftK15 ++ leftK16 ++ leftK17 ++ leftK18 ++ leftK19 ++ leftK20 ++ leftK21 ++ leftK22) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem rightOK : pool 134217750 true 5 = rightK := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem groupOK : iso134217750.all (fun t => decide (Rule 134217750 t)) := by decide +kernel
def clues0 := refs25 320 10 0x25e00012f00009780004bc00025e0001270000898000424000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece0 : Segment leftIds iso134217750 (grid leftK0 rightK) clues0 := fromIndex treeOK (by decide +kernel)
def clues1 := refs25 320 10 0x25e00012f00009780004bc00025e0001270000898000424000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece1 : Segment leftIds iso134217750 (grid leftK1 rightK) clues1 := fromIndex treeOK (by decide +kernel)
def clues2 := refs25 320 27 0x7c1800326800fd19008382802dc4402ca1c008f0f0060870024470011a2600990700000022424005a10005b070200001843800020e0001040000000000020000418000208040404040404000c820000414001e080400000004040404000000000b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece2 : Segment leftIds iso134217750 (grid leftK2 rightK) clues2 := fromIndex treeOK (by decide +kernel)
def clues3 := refs25 320 27 0x7c1800326800fd19008382802dc4402ca1c008f0f0060870024470011a2600990700000022424005a10005b070200001843800020e0001040000000000020000418000208040404040404000c820000414001e080400000004040404000000000b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece3 : Segment leftIds iso134217750 (grid leftK3 rightK) clues3 := fromIndex treeOK (by decide +kernel)
def clues4 := refs25 320 10 0x25e00012f00009780004bc00025e0001270000898000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece4 : Segment leftIds iso134217750 (grid leftK4 rightK) clues4 := fromIndex treeOK (by decide +kernel)
def clues5 := refs25 320 10 0x25e00012f00009780004bc00025e0001270000898000424000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece5 : Segment leftIds iso134217750 (grid leftK5 rightK) clues5 := fromIndex treeOK (by decide +kernel)
def clues6 := refs25 320 32 0xf8300064d001fa32010705005b88805943801221c013706000085802cc20008e0e00010b000084801641800fe0e0200004285800bc2000220a06000031868002c14005a0e002d0503000002c1c005a08060601000c820000414001e080602020206060606020202020b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece6 : Segment leftIds iso134217750 (grid leftK6 rightK) clues6 := fromIndex treeOK (by decide +kernel)
def clues7 := refs25 320 32 0xf8300064d001fa32010705005b88805943801221c013706000085802cc20008e0e00010b000084801641800fe0e0200004285800bc2000220a06000031868002c14005a0e002d0503000002c1c005a08060601000c820000414001e080602020206060606020202020b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece7 : Segment leftIds iso134217750 (grid leftK7 rightK) clues7 := fromIndex treeOK (by decide +kernel)
def clues8 := refs25 320 49 0x4000200e682801a43000820801e906003685002c41c0404080c0c0c000c01170c004b83803041400be0a000d05000182000741c01ee0c00930503000038c1400120800bf0702000025414003608000106000082000000000001001960e020000008400004100808080400ab04003f83808000112120099050028840080808001808080010101010000000001000001000005400a60a00470403030303000000030003c14005a08040401000c820000414001e080602020206060606020202020b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece8 : Segment leftIds iso134217750 (grid leftK8 rightK) clues8 := fromIndex treeOK (by decide +kernel)
def clues9 := refs25 320 26 0xd22a00370c00b68a804143400b20e000115001d8a8001c58005a10001312002e84801443800f616006b1b0000820000410000002001f0500000001c380002200000010000838000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece9 : Segment leftIds iso134217750 (grid leftK9 rightK) clues9 := fromIndex treeOK (by decide +kernel)
def clues10 := refs25 320 25 0x12b1e00668a8020410024a24000116000689800b424000e30000712002f85801343800ba12006b1b000082000041008080200430400008801800000a1c040404020000838000424000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece10 : Segment leftIds iso134217750 (grid leftK10 rightK) clues10 := fromIndex treeOK (by decide +kernel)
def clues11 := refs25 320 10 0x25e00012f00009780004bc00025e0001270000898000424000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece11 : Segment leftIds iso134217750 (grid leftK11 rightK) clues11 := fromIndex treeOK (by decide +kernel)
def clues12 := refs25 320 10 0x25e00012f00009780004bc00025e0001270000898000424000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece12 : Segment leftIds iso134217750 (grid leftK12 rightK) clues12 := fromIndex treeOK (by decide +kernel)
def clues13 := refs25 320 10 0x25e00012f00009780004bc00025e0001270000898000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece13 : Segment leftIds iso134217750 (grid leftK13 rightK) clues13 := fromIndex treeOK (by decide +kernel)
def clues14 := refs25 320 10 0x25e00012f00009780004bc00025e0001270000898000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece14 : Segment leftIds iso134217750 (grid leftK14 rightK) clues14 := fromIndex treeOK (by decide +kernel)
def clues15 := refs25 320 10 0x25e00012f00009780004bc00025e0001270000898000424000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece15 : Segment leftIds iso134217750 (grid leftK15 rightK) clues15 := fromIndex treeOK (by decide +kernel)
def clues16 := refs25 320 10 0x25e00012f00009780004bc00025e0001270000898000424000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece16 : Segment leftIds iso134217750 (grid leftK16 rightK) clues16 := fromIndex treeOK (by decide +kernel)
def clues17 := refs25 320 10 0x25e00012f00009780004bc00025e0001270000898000424000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece17 : Segment leftIds iso134217750 (grid leftK17 rightK) clues17 := fromIndex treeOK (by decide +kernel)
def clues18 := refs25 320 10 0x25e00012f00009780004bc00025e0001270000898000424000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece18 : Segment leftIds iso134217750 (grid leftK18 rightK) clues18 := fromIndex treeOK (by decide +kernel)
def clues19 := refs25 320 27 0x7c1800326800fd19008382802dc4402ca1c008f0f0060870024470011a2600990700000022424005a10005b070200001843800020e0001040000000000020000418000208040404040404000c820000414001e080400000004040404000000000b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece19 : Segment leftIds iso134217750 (grid leftK19 rightK) clues19 := fromIndex treeOK (by decide +kernel)
def clues20 := refs25 320 30 0x10e2a01bb1000ba888041434008e20002f0d000489801ac1800162c001b040000000643c01960e008504002b85801f428010e1c00230f000003010000410000002001f0500018780000000a1c000600020000838000424000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece20 : Segment leftIds iso134217750 (grid leftK20 rightK) clues20 := fromIndex treeOK (by decide +kernel)
def clues21 := refs25 320 26 0x1162801d51200bb88004143400921e00671000018a8010c58000230006907003482801443000be1000410f00208801000000208040404020021820008c4000061e0404010000838000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece21 : Segment leftIds iso134217750 (grid leftK21 rightK) clues21 := fromIndex treeOK (by decide +kernel)
def clues22 := refs25 320 32 0xf8300064d001fa32010705005b88805943801221c013706000085802cc20008e0e00010b000084801641800fe0e0200004285800bc2000220a06000031868002c14005a0e002d0503000002c1c005a08060601000c820000414001e080602020206060606020202020b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece22 : Segment leftIds iso134217750 (grid leftK22 rightK) clues22 := fromIndex treeOK (by decide +kernel)
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem gridOK : certified 134217750 4 leftIds iso134217750 (clues0 ++ clues1 ++ clues2 ++ clues3 ++ clues4 ++ clues5 ++ clues6 ++ clues7 ++ clues8 ++ clues9 ++ clues10 ++ clues11 ++ clues12 ++ clues13 ++ clues14 ++ clues15 ++ clues16 ++ clues17 ++ clues18 ++ clues19 ++ clues20 ++ clues21 ++ clues22) := by
  refine ⟨groupOK,?_⟩
  have eq : menu 134217750 4 = grid (leftK0 ++ leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9 ++ leftK10 ++ leftK11 ++ leftK12 ++ leftK13 ++ leftK14 ++ leftK15 ++ leftK16 ++ leftK17 ++ leftK18 ++ leftK19 ++ leftK20 ++ leftK21 ++ leftK22) rightK := by
    rw [menu,if_neg (by decide),if_neg (by decide),if_neg (by decide),options,leftOK,rightOK]
    rfl
  rw [eq]
  exact (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together piece0 piece1) piece2) piece3) piece4) piece5) piece6) piece7) piece8) piece9) piece10) piece11) piece12) piece13) piece14) piece15) piece16) piece17) piece18) piece19) piece20) piece21) piece22)

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem route134217750 : RoutedChart 134217750 4 :=
  completeChart _ _ _ _ _ (by decide) pass134217750 gridOK
end Q6TwoAxis.Mid25.D134217750
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
def chunk24585_0 : List Item := [
(6134,11,0x0,[]),
(7926,8,0x1f8,[]),
(71414,8,0xf,[]),
(530166,8,0xf,[]),
(2103030,8,0xf,[]),
(33560310,8,0xf,[]),
(268441334,8,0xf,[]),
(2147489526,8,0x71f8,[]),
(530294,7,0x0,[]),
(73334,7,0x0,[]),
(532086,7,0x0,[]),
(2104950,7,0x0,[]),
(33562230,7,0x0,[]),
(268443254,7,0x0,[]),
(2147491446,7,0xb56fc,[]),
(595574,7,0x0,[]),
(2627190,7,0x0,[]),
(34084470,7,0x0,[]),
(268965494,7,0x0,[]),
(2148013686,7,0x0,[]),
(73446,4,0xf,[]),
(595686,4,0xf,[]),
(2168550,4,0xf,[]),
(33625830,4,0xf,[]),
(268506854,4,0xf,[]),
(2147555046,4,0x669c8e76f,[]),
(2692710,4,0xf,[]),
(269031014,4,0xf,[]),
(2148079206,4,0xf,[]),
(8178,2,0x0,[]),
(530418,2,0x0,[]),
(73458,2,0x1f,[]),
(595698,2,0x0,[]),
(597618,2,0x0,[]),
(37878,10,0x84b7a,[]),
(103158,8,0xa,[]),
(2134774,8,0x6b0a,[]),
(4231926,8,0x6b0a,[]),
(33592054,8,0x34a,[]),
(67146486,8,0xef30a,[]),
(268473078,8,0x634a,[]),
(39798,7,0xad617,[]),
(562038,7,0x1dfef4a,[]),
(105078,7,0xad7b7,[]),
(563830,7,0x315,[]),
(2136694,7,0x6b12d6217,[]),
(4233846,7,0x6b12d6217,[]),
(33593974,7,0x1654a17,[]),
(67148406,7,0xc4617,[]),
(268474998,7,0x1654617,[]),
(2147523190,7,0x6b12d6217,[]),
(627318,7,0x34a,[]),
(2658934,7,0x9634a,[]),
(4756086,7,0x12de34a,[]),
(34116214,7,0x9634a,[])]
def chunk24585_1 : List Item := [
(67670646,7,0x7d0a,[]),
(268997238,7,0x9634a,[]),
(2148045430,7,0x2149634a,[]),
(105318,4,0x15,[]),
(2136934,4,0xb5f36d4a74,[]),
(4234086,4,0xadf5dac674,[]),
(33594214,4,0xadeba95e74,[]),
(67148646,4,0xaded58de74,[]),
(268475238,4,0xadf558de74,[]),
(627558,4,0x395,[]),
(2659174,4,0x2dad5bd4,[]),
(4756326,4,0x1ead7b4,[]),
(34116454,4,0x2dad5bd4,[]),
(67670886,4,0xad7b4,[]),
(268997478,4,0x47b9bf6b4,[]),
(2148045670,4,0x31d8f6b4,[]),
(2724454,4,0x3b9de34a,[]),
(4821606,4,0x3b9de34a,[]),
(34181734,4,0x1cde34a,[]),
(67736166,4,0xe7d6a,[]),
(269062758,4,0x76f9c6f4a,[]),
(562162,2,0x0,[]),
(627442,2,0x0,[]),
(564082,2,0x0,[]),
(629362,2,0x0,[]),
(629602,2,0x33a,[]),
(562164,1,0x1a,[]),
(627444,1,0x6f1a,[]),
(564084,1,0x1a,[]),
(629364,1,0xce34a,[]),
(629604,1,0x1d,[]),
(1073812214,8,0xa,[]),
(1074270966,8,0xa,[]),
(1075843830,8,0xa,[]),
(1077940982,8,0xa,[]),
(1107301110,8,0xa,[]),
(1140855542,8,0xf,[]),
(1342182134,8,0xa,[]),
(3221230326,8,0xa,[]),
(1074271094,7,0x0,[]),
(1073814134,7,0x0,[]),
(1074272886,7,0x0,[]),
(1075845750,7,0x17,[]),
(1077942902,7,0x0,[]),
(1107303030,7,0x17,[]),
(1140857462,7,0x0,[]),
(1342184054,7,0x0,[]),
(3221232246,7,0x4708,[]),
(1074336374,7,0x0,[]),
(1076367990,7,0x0,[]),
(1078465142,7,0x0,[]),
(1107825270,7,0x0,[]),
(1141379702,7,0x0,[]),
(1342706294,7,0x0,[]),
(3221754486,7,0x0,[])]
def chunk24585_2 : List Item := [
(1073812454,4,0xf,[]),
(1074271206,4,0xf,[]),
(1075844070,4,0xf,[]),
(1077941222,4,0xf,[]),
(1107301350,4,0xf,[]),
(1140855782,4,0xf,[]),
(1342182374,4,0xf,[]),
(3221230566,4,0x1f4,[]),
(1073814246,4,0xf,[]),
(1074336486,4,0xf,[]),
(1075909350,4,0xf,[]),
(1078006502,4,0xf,[]),
(1107366630,4,0xf,[]),
(1140921062,4,0xf,[]),
(1342247654,4,0xf,[]),
(3221295846,4,0xa,[]),
(1073814374,4,0xf,[]),
(1074273126,4,0xf,[]),
(1075845990,4,0x28f,[]),
(1077943142,4,0xf,[]),
(1107303270,4,0xf,[]),
(1140857702,4,0xf,[]),
(1342184294,4,0xf,[]),
(3221232486,4,0xac5f4,[]),
(1074336614,4,0xf,[]),
(1076368230,4,0xf,[]),
(1078465382,4,0xf,[]),
(1107825510,4,0xf,[]),
(1141379942,4,0xf,[]),
(1342706534,4,0xf,[]),
(3221754726,4,0xf,[]),
(1074338406,4,0xf,[]),
(1075911270,4,0xf,[]),
(1078008422,4,0xf,[]),
(1107368550,4,0x2ef,[]),
(1140922982,4,0xf,[]),
(1342249574,4,0xf,[]),
(3221297766,4,0x6ad4ade4f,[]),
(1076433510,4,0xf,[]),
(1078530662,4,0xf,[]),
(1107890790,4,0xf,[]),
(1141445222,4,0xf,[]),
(1342771814,4,0xf,[]),
(3221820006,4,0xf,[]),
(1074271218,2,0x0,[]),
(1073814258,2,0x0,[]),
(1074336498,2,0x0,[]),
(1074273138,2,0x0,[]),
(1074338418,2,0x0,[]),
(1073814498,2,0x0,[]),
(1074336738,2,0x0,[]),
(1074338658,2,0x14,[]),
(1073814260,1,0x1a,[]),
(1074336500,1,0x0,[]),
(1074338420,1,0x0,[])]
def chunk24585_3 : List Item := [
(1073814500,1,0x1a,[]),
(1074336740,1,0x0,[]),
(1074338660,1,0x0,[]),
(233718,8,0x149,[]),
(2265334,8,0x6149,[]),
(4362486,8,0x6149,[]),
(33722614,8,0x34a,[]),
(67277046,8,0x149,[]),
(268603638,8,0x6949,[]),
(692598,7,0xd6f29,[]),
(235638,7,0x308f7fb7,[]),
(694390,7,0x1847bfd,[]),
(2267254,7,0x86b08d5bd7,[7155200601894250121]),
(4364406,7,0xd611847fb7,[]),
(33724534,7,0xd4b48d5bd7,[]),
(67278966,7,0x8611547fb7,[]),
(268605558,7,0x86b38d6a4afa517,[]),
(2147653750,7,0x35ac6117,[]),
(757878,7,0x109,[]),
(2789494,7,0x6109,[]),
(4886646,7,0x6109,[]),
(34246774,7,0x10a,[]),
(67801206,7,0x109,[]),
(269127798,7,0x19c6909,[]),
(2148175990,7,0x6109,[]),
(235878,4,0x1ccfb9d,[]),
(2267494,4,0x5a7ae4e5ad5bd4,[]),
(4364646,4,0x35cf7319af3b4,[]),
(33724774,4,0xd4e5ad5bd4,[]),
(67279206,4,0x4f99af3b4,[]),
(268605798,4,0x356b5ed695e74,[]),
(758118,4,0x155fb9d,[]),
(2789734,4,0x1ac5b4bd5bd4,[7657641131786659481]),
(4886886,4,0x1bc656a5f3b4,[]),
(34247014,4,0xd5b4bd5bd4,[]),
(67801446,4,0xe65755f3b4,[]),
(269128038,4,0x6b5bca75652574,[]),
(2148176230,4,0x6b9ac652ae2574,[]),
(2855014,4,0xc6969,[]),
(4952166,4,0xc6969,[]),
(34312294,4,0x16a,[]),
(67866726,4,0x169,[]),
(269193318,4,0x1bce969,[]),
(758002,2,0x0,[]),
(759922,2,0x0,[]),
(760162,2,0x33a,[]),
(758004,1,0x0,[]),
(759924,1,0x0,[]),
(760164,1,0x39ae6bd9,[]),
(1151222,8,0x149,[]),
(1609974,8,0x149,[]),
(3182838,8,0x6149,[]),
(34640118,8,0x34a,[]),
(1610102,7,0x6f29,[]),
(1153142,7,0x308fe7b7,[])]
def chunk24585_4 : List Item := [
(1611894,7,0x184633d,[]),
(3184758,7,0x1846bd7,[]),
(34642038,7,0x25a46bd7,[]),
(269523062,7,0x331ca517,[]),
(2148571254,7,0x338ce117,[]),
(1675382,7,0x109,[]),
(3706998,7,0x6109,[]),
(35164278,7,0x10a,[]),
(270045302,7,0x37ac6509,[]),
(2149093494,7,0x6109,[]),
(1151462,4,0x0,[]),
(1610214,4,0x309,[]),
(3183078,4,0x6f73,[]),
(34640358,4,0x2a53,[]),
(269521382,4,0xcef73,[]),
(2148569574,4,0x2633,[]),
(1153254,4,0x309,[]),
(1675494,4,0x0,[]),
(3248358,4,0xde569,[]),
(34705638,4,0x16a,[]),
(269586662,4,0xde569,[]),
(2148634854,4,0xde569,[]),
(1153382,4,0x0,[]),
(1612134,4,0x63fd,[]),
(3184998,4,0x1696653,[]),
(34642278,4,0x1694af3,[]),
(1675622,4,0x0,[]),
(3707238,4,0x31a5a75e,[]),
(35164518,4,0x3fa5a75e,[]),
(270045542,4,0x3794a92b,[]),
(2149093734,4,0x3194a92b,[]),
(1677414,4,0x309,[]),
(3250278,4,0x6329,[]),
(34707558,4,0x634a,[]),
(269588582,4,0x18d2b29,[]),
(2148636774,4,0x6329,[]),
(3772518,4,0x7d69,[]),
(35229798,4,0x16a,[]),
(270110822,4,0x7d69,[]),
(2149159014,4,0x18d6569,[]),
(1675506,2,0x0,[]),
(1677426,2,0x0,[]),
(1675746,2,0x0,[]),
(1677666,2,0x1a,[]),
(16879862,8,0x9,[]),
(17338614,8,0x149,[]),
(50368758,8,0x12a,[]),
(17338742,7,0x86f29,[]),
(16881782,7,0x11efd7b7,[]),
(17340534,7,0x2a8f7ebd,[]),
(18913398,7,0x248fdbd7,[]),
(50370678,7,0x491afdbd7,[]),
(285251702,7,0x3354d6d6ac617,[]),
(2164299894,7,0xcd53aadb36ac617,[]),
(17404022,7,0x109,[])]
def chunk24585_5 : List Item := [
(19435638,7,0x109,[]),
(50892918,7,0x10a,[]),
(285773942,7,0x109,[]),
(2164822134,7,0x109,[]),
(16880102,4,0x6f73,[]),
(17338854,4,0x2ab5d7b4,[]),
(18911718,4,0xdee74,[]),
(50368998,4,0x1654a74,[]),
(285250022,4,0x2bbdee74,[]),
(2164298214,4,0x1354c674,[]),
(16881894,4,0x2b29,[]),
(17404134,4,0x169,[]),
(18976998,4,0x169,[]),
(50434278,4,0x16a,[]),
(285315302,4,0x169,[]),
(2164363494,4,0x169,[]),
(16882022,4,0x3b6ad6f3,[]),
(17340774,4,0x15cd7b4,[]),
(18913638,4,0x16bfadeb4a74,[]),
(17404262,4,0x2ab52ebd,[]),
(19435878,4,0x59695dbd4,[]),
(50893158,4,0x597a5dbd4,[]),
(285774182,4,0x56f7aa6caaa574,[]),
(2164822374,4,0x5bb5f552aaa574,[]),
(17406054,4,0xaab29,[]),
(18978918,4,0xdab29,[]),
(50436198,4,0x14fa74a,[]),
(285317222,4,0x27bbcf77dab29,[]),
(2164365414,4,0x294dab29,[]),
(19501158,4,0x169,[]),
(50958438,4,0x16a,[]),
(285839462,4,0x169,[]),
(2164887654,4,0x169,[]),
(17404146,2,0x0,[]),
(17406066,2,0x0,[]),
(17404386,2,0x0,[]),
(17406306,2,0x3fa,[]),
(536973558,8,0x0,[]),
(537432438,7,0x309,[]),
(536975478,7,0x8d5bd7,[]),
(537434230,7,0x308,[]),
(539007094,7,0x1896217,[]),
(541104246,7,0x188e217,[]),
(570464374,7,0x1654a17,[]),
(604018806,7,0x4c617,[]),
(805345398,7,0x4c617,[]),
(2684393590,7,0x188e217,[]),
(537497718,7,0x9,[]),
(539529334,7,0x4909,[]),
(541626486,7,0x4509,[]),
(570986614,7,0x10a,[]),
(604541046,7,0x109,[]),
(805867638,7,0x109,[]),
(2684915830,7,0x109,[]),
(536975718,4,0x5b73,[])]
def chunk24585_6 : List Item := [
(537497958,4,0x2cb,[]),
(539529574,4,0xc5b4bd5bd4,[]),
(541626726,4,0xd612ad2574,[]),
(570986854,4,0xbdb4bd5bd4,[]),
(604541286,4,0x22952574,[]),
(805867878,4,0x1ac6d2ab2574,[]),
(2684916070,4,0xd612ab2574,[]),
(539594854,4,0x7169,[]),
(541692006,4,0x7169,[]),
(571052134,4,0x16a,[]),
(604606566,4,0x169,[]),
(805933158,4,0x169,[]),
(537497842,2,0x0,[]),
(537499762,2,0x0,[]),
(537500002,2,0x33a,[]),
(537497844,1,0x0,[]),
(537499764,1,0x0,[]),
(537500004,1,0x1a,[]),
(1611141494,7,0x0,[]),
(1610684534,7,0x0,[]),
(1611143286,7,0x14,[]),
(1612716150,7,0x257,[]),
(1644173430,7,0x17,[]),
(1879054454,7,0x237,[]),
(3758102646,7,0x238,[]),
(1611206774,7,0x0,[]),
(1613238390,7,0x0,[]),
(1644695670,7,0x0,[]),
(1879576694,7,0x0,[]),
(3758624886,7,0x0,[]),
(1610682854,4,0xf,[]),
(1611141606,4,0xf,[]),
(1612714470,4,0xf,[]),
(1644171750,4,0xf,[]),
(1879052774,4,0xf,[]),
(3758100966,4,0x1f4,[]),
(1610684646,4,0x26f,[]),
(1611206886,4,0xf,[]),
(1612779750,4,0xf,[]),
(1644237030,4,0xf,[]),
(1879118054,4,0xf,[]),
(3758166246,4,0x9,[]),
(1611207014,4,0xf,[]),
(1613238630,4,0xf,[]),
(1644695910,4,0xf,[]),
(1879576934,4,0xf,[]),
(3758625126,4,0xf,[]),
(1611208806,4,0xf,[]),
(1612781670,4,0xceeef,[]),
(1644238950,4,0x2ef,[]),
(1879119974,4,0xcd2ef,[]),
(3758168166,4,0xd5b35ad2ef,[]),
(1613303910,4,0xf,[]),
(1644761190,4,0xf,[]),
(1879642214,4,0xf,[])]
def chunk24585_7 : List Item := [
(3758690406,4,0xf,[]),
(1611206898,2,0x0,[]),
(1611208818,2,0x0,[]),
(1611207138,2,0x0,[]),
(1611209058,2,0x17,[]),
(1074303798,6,0x4a5084247,[]),
(1073846838,6,0x95ae7,[]),
(1075878454,6,0x1095ae7,[]),
(1077975606,6,0x4907,[]),
(1342216758,6,0x1095ae7,[]),
(1074369078,6,0x107,[]),
(1076400694,6,0xee77ac2307,[]),
(1078497846,6,0x7f07,[]),
(1107857974,6,0x4b7ac2307,[]),
(1141412406,6,0x46707,[]),
(1342738998,6,0x677ac2307,[]),
(3221787190,6,0x677ac2307,[]),
(1076466214,4,0x1dcef1aa2f66,[]),
(1078563366,4,0xc2f66,[]),
(1342804518,4,0xad2d7a2f66,[]),
(1074371122,2,0x0,[]),
(1074371124,1,0x1daf726,[]),
(236598,6,0xbcaf6,[]),
(695350,6,0xc77f6,[]),
(2268214,6,0x1884af6,[]),
(4365366,6,0x1dfc347,[]),
(33725494,6,0x1784af6,[]),
(67279926,6,0xbcaf6,[]),
(268606518,6,0x5eb984af6,[5670421749092344137,14016717756573442377]),
(2147654710,6,0x3b884af6,[5670421747213295945]),
(758838,6,0x18fdd36,[]),
(2790454,6,0x31cc6536,[]),
(4887606,6,0xfa527,[]),
(34247734,6,0x18fdd36,[]),
(67802166,6,0x7fdd36,[]),
(269128758,6,0xeef1bfdd36,[14016717756572920137]),
(2148176950,6,0xee25cc6536,[5670421747212773705]),
(759078,4,0xef2c6,[]),
(2790694,4,0xe52c6,[]),
(4887846,4,0xef286,[]),
(34247974,4,0x3f7e5a86,[]),
(67802406,4,0x1de5a86,[]),
(269128998,4,0x18dd7f7a52c6,[12125212235709571737]),
(2148177190,4,0x62fde5a86,[4054761703461642905]),
(2855974,4,0x39ac66c6,[]),
(4953126,4,0x1c5a526,[]),
(34313254,4,0x6ac6,[]),
(67867686,4,0xe52c6,[]),
(269194278,4,0x18dd29fba6c6,[12124931860244488857]),
(760882,2,0x0,[]),
(760884,1,0x0,[]),
(1154102,6,0x95ae7,[]),
(1612854,6,0x77e7,[]),
(3185718,6,0x95ec7,[]),
(5282870,6,0x77e7,[])]
def chunk24585_8 : List Item := [
(34642998,6,0x95ae7,[]),
(68197430,6,0x95ae7,[]),
(1676342,6,0xd6527,[]),
(3707958,6,0x1cc6527,[]),
(5805110,6,0xfa527,[]),
(35165238,6,0x3ffbd927,[]),
(68719670,6,0x1cc6527,[]),
(270046262,6,0xfded8ca767,[14087649450686572873]),
(2149094454,6,0x398ca707,[]),
(1152422,4,0x0,[]),
(1611174,4,0x7d26,[]),
(5281190,4,0x19dee66,[]),
(34641318,4,0x4e46,[]),
(1676454,4,0x6,[]),
(3249318,4,0x1fde526,[]),
(5346470,4,0x8ef29,[]),
(34706598,4,0xd2d26,[]),
(68261030,4,0xde526,[]),
(269587622,4,0x7f794cf66,[]),
(2148635814,4,0x31bca706,[]),
(1676582,4,0x0,[]),
(3708198,4,0x7ec6,[]),
(5805350,4,0x3ffde526,[]),
(35165478,4,0xefec6,[]),
(68719910,4,0xefec6,[]),
(270046502,4,0xefec6,[]),
(2149094694,4,0x6329b7706,[]),
(1678374,4,0x6,[]),
(3251238,4,0x7ec6,[]),
(5348390,4,0x26e6,[]),
(34708518,4,0xefec6,[]),
(68262950,4,0xefec6,[]),
(269589542,4,0xefec6,[]),
(2148637734,4,0x73194db06,[]),
(3773478,4,0xfe526,[]),
(5870630,4,0x2526,[]),
(35230758,4,0x2c6,[]),
(68785190,4,0xfe526,[]),
(270111782,4,0x18fe526,[]),
(2149159974,4,0x398ca526,[]),
(1678386,2,0x0,[]),
(1676706,2,0x0,[]),
(1678388,1,0x0,[]),
(1676708,1,0x0,[]),
(536976438,6,0xbcaf6,[]),
(537435190,6,0xc5116,[]),
(537498678,6,0x6136,[]),
(539530294,6,0x18d6536,[]),
(541627446,6,0x7d27,[]),
(570987574,6,0x6136,[]),
(604542006,6,0x7fdd36,[]),
(805868598,6,0x1bfdd36,[]),
(2684916790,6,0x18d6536,[]),
(537498918,4,0x2c6,[]),
(539530534,4,0xe52c6,[])]
def chunk24585_9 : List Item := [
(541627686,4,0x7286,[]),
(570987814,4,0x15bda86,[]),
(604542246,4,0x15bda86,[]),
(805868838,4,0x2b7a52c6,[]),
(2684917030,4,0xe5a86,[]),
(539595814,4,0x6ac6,[]),
(541692966,4,0x5a526,[]),
(571053094,4,0x2c6,[]),
(604607526,4,0x1ca52c6,[]),
(805934118,4,0xd26c6,[]),
(537500722,2,0x0,[]),
(537500724,1,0x0,[]),
(1611207734,6,0x0,[]),
(1613239350,6,0x0,[]),
(1615336502,6,0x0,[]),
(1644696630,6,0x0,[]),
(1678251062,6,0x0,[]),
(1879577654,6,0x0,[]),
(3758625846,6,0x0,[]),
(1611207846,4,0xf,[]),
(1612780710,4,0xf,[]),
(1614877862,4,0xf,[]),
(1644237990,4,0xf,[]),
(1677792422,4,0xf,[]),
(1879119014,4,0xf,[]),
(3758167206,4,0x6,[]),
(1613304870,4,0xf,[]),
(1615402022,4,0xf,[]),
(1879643174,4,0xf,[]),
(3758691366,4,0x6,[]),
(1611209778,2,0x0,[]),
(1611208098,2,0x0,[]),
(1074499638,6,0x127,[]),
(1076531254,6,0x37ace127,[]),
(1078628406,6,0xce127,[]),
(1107988534,6,0x7107,[]),
(1141542966,6,0x127,[]),
(1342869558,6,0x1ace127,[]),
(3221917750,6,0x37ace127,[1058740126831896905]),
(1074499878,4,0x155fd26,[]),
(1076531494,4,0x1ac6536a5166,[3045955388237178521]),
(1078628646,4,0xae566,[]),
(1107988774,4,0x2b7b5166,[]),
(1141543206,4,0x2f6a5166,[]),
(1342869798,4,0x18dd6f6a5166,[12125212234635830937]),
(3221917990,4,0x1ac6536a5166,[4054761702387902105]),
(1076596774,4,0x37ac6566,[]),
(1078693926,4,0x5566,[]),
(1108054054,4,0x7166,[]),
(1141608486,4,0x166,[]),
(1342935078,4,0x31ade566,[12124931859170748057]),
(1074630710,6,0x127,[]),
(1076662326,6,0x35bce127,[]),
(1078759478,6,0x15ce127,[]),
(1108119606,6,0x107,[])]
def chunk24585_10 : List Item := [
(1141674038,6,0x7127,[]),
(3222048822,6,0x1cce127,[]),
(1074630950,4,0x155d526,[]),
(1076662566,4,0x6329a5166,[]),
(1078759718,4,0x3b5caf26,[]),
(1108119846,4,0x56b7b5166,[]),
(1141674278,4,0x2a9a5166,[]),
(3222049062,4,0x188d729a5166,[]),
(1076727846,4,0x35bc6566,[]),
(1078824998,4,0x5566,[]),
(1108185126,4,0x166,[]),
(1141739558,4,0x7166,[]),
(1343066150,4,0x358de566,[]),
(1075417142,6,0x7d27,[]),
(1077448758,6,0x7f7ace127,[]),
(1079545910,6,0x1ace127,[]),
(1108906038,6,0x7d07,[]),
(1142460470,6,0x7d27,[]),
(1075417254,4,0x6,[]),
(1079087270,4,0x169,[]),
(1108447398,4,0x166,[]),
(1142001830,4,0x166,[]),
(1075417382,4,0x3e9,[]),
(1077448998,4,0x18ca57ade526,[]),
(1079546150,4,0x1ade526,[]),
(1108906278,4,0x95dd26,[]),
(1142460710,4,0x5fd26,[]),
(1075419174,4,0x6,[]),
(1076992038,4,0x6b1949f26,[]),
(1079089190,4,0x326,[]),
(1142003750,4,0x1f26,[]),
(1077514278,4,0x1ac6566,[]),
(1079611430,4,0x6,[]),
(1108971558,4,0x166,[]),
(1142525990,4,0x166,[]),
(1343852582,4,0x1fde566,[]),
(3222900774,4,0x1ac6566,[]),
(1091145782,6,0x127,[]),
(1124634678,6,0x2647,[]),
(1158189110,6,0x127,[]),
(1091145894,4,0x166,[]),
(1157730470,4,0x166,[]),
(1091146022,4,0x3b55d526,[]),
(1093177638,4,0x3f7de536a5166,[]),
(1095274790,4,0x1dae566,[]),
(1091147814,4,0xed4e6,[]),
(1094817830,4,0x1da9f66,[]),
(1093242918,4,0x7d66,[]),
(1095340070,4,0x166,[]),
(1124700198,4,0x7d66,[]),
(1158254630,4,0x166,[]),
(1359581222,4,0xa7d66,[]),
(3238629414,4,0x166,[]),
(1611239478,6,0x127,[]),
(1611239718,4,0x6,[])]
def chunk24585_11 : List Item := [
(1613336614,4,0xb5166,[]),
(1615433766,4,0x166,[]),
(1644793894,4,0x166,[]),
(1678348326,4,0x166,[]),
(1879674918,4,0x166,[]),
(1613467654,4,0x1bc6966,[]),
(1615564806,4,0x165,[]),
(1879805958,4,0x2b4b5cc5,[]),
(1614385158,4,0x4966,[]),
(1645842438,4,0xc5,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def rows24585 := chunk24585_0 ++ chunk24585_1 ++ chunk24585_2 ++ chunk24585_3 ++ chunk24585_4 ++ chunk24585_5 ++ chunk24585_6 ++ chunk24585_7 ++ chunk24585_8 ++ chunk24585_9 ++ chunk24585_10 ++ chunk24585_11
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok24585_0 : chunk24585_0.all (routeTest 24585) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok24585_1 : chunk24585_1.all (routeTest 24585) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok24585_2 : chunk24585_2.all (routeTest 24585) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok24585_3 : chunk24585_3.all (routeTest 24585) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok24585_4 : chunk24585_4.all (routeTest 24585) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok24585_5 : chunk24585_5.all (routeTest 24585) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok24585_6 : chunk24585_6.all (routeTest 24585) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok24585_7 : chunk24585_7.all (routeTest 24585) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok24585_8 : chunk24585_8.all (routeTest 24585) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok24585_9 : chunk24585_9.all (routeTest 24585) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok24585_10 : chunk24585_10.all (routeTest 24585) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok24585_11 : chunk24585_11.all (routeTest 24585) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem pass24585 : rows24585.all (routeTest 24585) := by
  simp only [rows24585,List.all_append,ok24585_0,ok24585_1,ok24585_2,ok24585_3,ok24585_4,ok24585_5,ok24585_6,ok24585_7,ok24585_8,ok24585_9,ok24585_10,ok24585_11,Bool.and_self]
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25.D24585
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def iso24585 : List Nat := [1530900852477891055175872160316646010690936063784440064, 1385783832008018416201096534951902764123875563907109123, 891237890490662976472105950511866657274204089270980877, 838999387649026025882684690428960330926461111950168334, 1530900663897394314649119918822676262572675626300905728, 1385783643427521675674344293457933016005615126423574787, 891238079071159716998858192005836405392464526754486541, 838999576229522766409436931922930079044721549433673998, 1529451041471011278576686140956149044131415009773801504, 1387233643014898192800282554312399730683396617917747235, 843348820669665355680242748510451230605024273982083118, 886888457470023646674547892430375757595640927239065645, 1529450852890514538049933899462179296013154572290267168, 1387233454434401452273530312818429982565136180434212899, 843349009250162096206994990004420978723284711465588782, 886888646050520387201300133924345505713901364722571309]
def leftIds := rows24585.map Prod.fst
def rightK : List (List N) := [[1, 2, 4, 7, 8], [1, 2, 4, 7, 11], [1, 2, 4, 7, 16], [1, 2, 4, 7, 19], [1, 2, 4, 7, 21], [1, 2, 4, 7, 22], [1, 2, 4, 7, 25], [1, 2, 4, 7, 26], [1, 2, 4, 7, 28], [1, 2, 4, 7, 31], [1, 2, 4, 8, 11], [1, 2, 4, 8, 19], [1, 2, 4, 11, 16], [1, 2, 4, 11, 19], [1, 2, 4, 11, 21], [1, 2, 4, 11, 22], [1, 2, 4, 11, 25], [1, 2, 4, 11, 26], [1, 2, 4, 11, 28], [1, 2, 4, 11, 31], [1, 2, 4, 16, 19], [1, 2, 4, 19, 21], [1, 2, 4, 19, 22], [1, 2, 4, 19, 25], [1, 2, 4, 19, 26], [1, 2, 4, 19, 28], [1, 2, 4, 19, 31], [1, 2, 7, 8, 11], [1, 2, 7, 8, 16], [1, 2, 7, 8, 19], [1, 2, 7, 8, 21], [1, 2, 7, 8, 22], [1, 2, 7, 8, 25], [1, 2, 7, 8, 26], [1, 2, 7, 8, 28], [1, 2, 7, 8, 31], [1, 2, 7, 11, 16], [1, 2, 7, 16, 19], [1, 2, 7, 16, 21], [1, 2, 7, 16, 22], [1, 2, 7, 16, 25], [1, 2, 7, 16, 26], [1, 2, 7, 16, 28], [1, 2, 7, 16, 31], [1, 2, 8, 11, 16], [1, 2, 8, 11, 19], [1, 2, 8, 11, 21], [1, 2, 8, 11, 22], [1, 2, 8, 11, 25], [1, 2, 8, 11, 26], [1, 2, 8, 11, 28], [1, 2, 8, 11, 31], [1, 2, 8, 16, 19], [1, 2, 8, 19, 21], [1, 2, 8, 19, 22], [1, 2, 8, 19, 25], [1, 2, 8, 19, 26], [1, 2, 8, 19, 28], [1, 2, 8, 19, 31], [1, 2, 11, 16, 19], [1, 2, 11, 16, 21], [1, 2, 11, 16, 22], [1, 2, 11, 16, 25], [1, 2, 11, 16, 26], [1, 2, 11, 16, 28], [1, 2, 11, 16, 31], [1, 2, 16, 19, 21], [1, 2, 16, 19, 22], [1, 2, 16, 19, 25], [1, 2, 16, 19, 26], [1, 2, 16, 19, 28], [1, 2, 16, 19, 31], [1, 4, 7, 8, 11], [1, 4, 7, 8, 19], [1, 4, 7, 11, 16], [1, 4, 7, 16, 19], [1, 4, 8, 11, 19], [1, 4, 11, 16, 19], [1, 7, 8, 11, 16], [1, 7, 8, 16, 19], [1, 8, 11, 16, 19], [2, 4, 7, 8, 11], [2, 4, 7, 8, 19], [2, 4, 7, 11, 16], [2, 4, 7, 16, 19], [2, 4, 8, 11, 19], [2, 4, 11, 16, 19], [2, 7, 8, 11, 16], [2, 7, 8, 16, 19], [2, 8, 11, 16, 19]]
def leftK0 : List (List N) := [[5, 6, 9, 10, 12], [5, 6, 9, 10, 15]]
def leftK1 : List (List N) := [[5, 6, 9, 12, 15], [5, 6, 9, 12, 30]]
def leftK2 : List (List N) := [[5, 6, 9, 15, 30], [5, 6, 10, 12, 15]]
def leftK3 : List (List N) := [[5, 6, 10, 12, 29], [5, 6, 10, 15, 29]]
def leftK4 : List (List N) := [[5, 6, 12, 15, 17], [5, 6, 12, 15, 18]]
def leftK5 : List (List N) := [[5, 6, 12, 15, 20], [5, 6, 12, 15, 23]]
def leftK6 : List (List N) := [[5, 6, 12, 15, 24], [5, 6, 12, 15, 27]]
def leftK7 : List (List N) := [[5, 6, 12, 15, 29], [5, 6, 12, 15, 30]]
def leftK8 : List (List N) := [[5, 6, 12, 29, 30], [5, 6, 15, 29, 30]]
def leftK9 : List (List N) := [[5, 9, 10, 12, 15], [5, 9, 10, 12, 30]]
def leftK10 : List (List N) := [[5, 9, 10, 15, 30], [5, 9, 12, 15, 30]]
def leftK11 : List (List N) := [[5, 10, 12, 15, 17], [5, 10, 12, 15, 18]]
def leftK12 : List (List N) := [[5, 10, 12, 15, 20], [5, 10, 12, 15, 23]]
def leftK13 : List (List N) := [[5, 10, 12, 15, 24], [5, 10, 12, 15, 27]]
def leftK14 : List (List N) := [[5, 10, 12, 15, 29], [5, 10, 12, 15, 30]]
def leftK15 : List (List N) := [[5, 10, 12, 29, 30], [5, 10, 15, 29, 30]]
def leftK16 : List (List N) := [[5, 12, 15, 17, 30], [5, 12, 15, 18, 30]]
def leftK17 : List (List N) := [[5, 12, 15, 20, 30], [5, 12, 15, 23, 30]]
def leftK18 : List (List N) := [[5, 12, 15, 24, 30], [5, 12, 15, 27, 30]]
def leftK19 : List (List N) := [[5, 12, 15, 29, 30], [6, 9, 10, 12, 15]]
def leftK20 : List (List N) := [[6, 9, 10, 12, 29], [6, 9, 10, 15, 29]]
def leftK21 : List (List N) := [[6, 9, 12, 15, 17], [6, 9, 12, 15, 18]]
def leftK22 : List (List N) := [[6, 9, 12, 15, 20], [6, 9, 12, 15, 23]]
def leftK23 : List (List N) := [[6, 9, 12, 15, 24], [6, 9, 12, 15, 27]]
def leftK24 : List (List N) := [[6, 9, 12, 15, 29], [6, 9, 12, 15, 30]]
def leftK25 : List (List N) := [[6, 9, 12, 29, 30], [6, 9, 15, 29, 30]]
def leftK26 : List (List N) := [[6, 10, 12, 15, 29], [6, 12, 15, 17, 29]]
def leftK27 : List (List N) := [[6, 12, 15, 18, 29], [6, 12, 15, 20, 29]]
def leftK28 : List (List N) := [[6, 12, 15, 23, 29], [6, 12, 15, 24, 29]]
def leftK29 : List (List N) := [[6, 12, 15, 27, 29], [6, 12, 15, 29, 30]]
def leftK30 : List (List N) := [[9, 10, 12, 15, 17], [9, 10, 12, 15, 18]]
def leftK31 : List (List N) := [[9, 10, 12, 15, 20], [9, 10, 12, 15, 23]]
def leftK32 : List (List N) := [[9, 10, 12, 15, 24], [9, 10, 12, 15, 27]]
def leftK33 : List (List N) := [[9, 10, 12, 15, 29], [9, 10, 12, 15, 30]]
def leftK34 : List (List N) := [[9, 10, 12, 29, 30], [9, 10, 15, 29, 30]]
def leftK35 : List (List N) := [[9, 12, 15, 17, 30], [9, 12, 15, 18, 30]]
def leftK36 : List (List N) := [[9, 12, 15, 20, 30], [9, 12, 15, 23, 30]]
def leftK37 : List (List N) := [[9, 12, 15, 24, 30], [9, 12, 15, 27, 30]]
def leftK38 : List (List N) := [[9, 12, 15, 29, 30], [10, 12, 15, 17, 29]]
def leftK39 : List (List N) := [[10, 12, 15, 18, 29], [10, 12, 15, 20, 29]]
def leftK40 : List (List N) := [[10, 12, 15, 23, 29], [10, 12, 15, 24, 29]]
def leftK41 : List (List N) := [[10, 12, 15, 27, 29], [10, 12, 15, 29, 30]]
def leftK42 : List (List N) := [[12, 15, 17, 29, 30], [12, 15, 18, 29, 30]]
def leftK43 : List (List N) := [[12, 15, 20, 29, 30], [12, 15, 23, 29, 30]]
def leftK44 : List (List N) := [[12, 15, 24, 29, 30], [12, 15, 27, 29, 30]]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem leftOK : pool 24585 false 5 = (leftK0 ++ leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9 ++ leftK10 ++ leftK11 ++ leftK12 ++ leftK13 ++ leftK14 ++ leftK15 ++ leftK16 ++ leftK17 ++ leftK18 ++ leftK19 ++ leftK20 ++ leftK21 ++ leftK22 ++ leftK23 ++ leftK24 ++ leftK25 ++ leftK26 ++ leftK27 ++ leftK28 ++ leftK29 ++ leftK30 ++ leftK31 ++ leftK32 ++ leftK33 ++ leftK34 ++ leftK35 ++ leftK36 ++ leftK37 ++ leftK38 ++ leftK39 ++ leftK40 ++ leftK41 ++ leftK42 ++ leftK43 ++ leftK44) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem rightOK : pool 24585 true 5 = rightK := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem groupOK : iso24585.all (fun t => decide (Rule 24585 t)) := by decide +kernel
def clues0 := refs25 180 18 0xf090000000041800260e0029090000080008000003000341c00020c181818101810101010080808000800000000000018081000080818081808081e001785000bc2000260e000107010101090109010103800341c00020c0a020a0a0a020202021a121a1a1a1212121202020a1a02120a0a0a1a0a1a0a1e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece0 : Segment leftIds iso24585 (grid leftK0 rightK) clues0 := by decide +kernel
def clues1 := refs25 180 23 0x861000a3090016848000418003a0e0001050009820007410242424242408002b040609008000c1c381800242400000024001c1400030702000000c3c280000010b000087800041c00060e000000001600001e1e00000000000000000c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece1 : Segment leftIds iso24585 (grid leftK1 rightK) clues1 := by decide +kernel
def clues2 := refs25 180 20 0xe06008000c1c080000030f0a00000042c00021e00010700018384048481848484838483848484848484848487048007a16000106001386000742c00360c021010101010101007000082030084008080808081c00060e02020210100202100e08
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece2 : Segment leftIds iso24585 (grid leftK2 rightK) clues2 := by decide +kernel
def clues3 := refs25 180 21 0xe1e010001838580000061e0600000085800043c00020e00150702080806060200024101c3c2020202020202020120003070b000000c3c0c0000010b000087800041c002a0e02020202020202020e0202140202021c021c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece3 : Segment leftIds iso24585 (grid leftK3 rightK) clues3 := by decide +kernel
def clues4 := refs25 180 23 0x703004008a0e00000402000083000cc1824242804000106000e838006c18000002000d05070f000903000b00070f0700090a0002000e06060900000000000909090909090f801141c20202c0400010600198301800000208001d0b000d83008404040404040401c0002080202061016020e1e0e0202141004021c0c0c0210020202020218
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece4 : Segment leftIds iso24585 (grid leftK4 rightK) clues4 := by decide +kernel
def clues5 := refs25 180 24 0x7060080024140000081c180800330d03000000c18003a0e000f0600030201000041800020a0e0c1010061016100e1e1e0000140004001c0c0c00001000100019000482808081038301000661a0600000282800041c001a0e0604010000830080000020a0202060216020e1e0e1212141204121c0c1c02020212021217
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece5 : Segment leftIds iso24585 (grid leftK5 rightK) clues5 := by decide +kernel
def clues6 := refs25 180 20 0x2070608000f060000070606000cc340c00000306000e838004c10000c082c08080001060000828080810383008483870080838304040184058403878780000500010007030300000400040009000661a0600000282800741c00220a06040614030000830080000020a0202060216020e1e0e1212141204121c0c1c02020212021217
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece6 : Segment leftIds iso24585 (grid leftK6 rightK) clues6 := by decide +kernel
def clues7 := refs25 180 17 0x41c0c0e0c0e0c12001c0c0c000083000cc1824242804000106000e83800005010181018104820001a0a1010160e1e0e0c0e0c02100e1e0012060016000e1e0e0012140004001c0c0c1200000000001212121212122a000083000cc180c00000104000d8600840404040404040185818101810340002080202061016020e1e0e0202141004021c0c0c0210020202020218
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece7 : Segment leftIds iso24585 (grid leftK7 rightK) clues7 := by decide +kernel
def clues8 := refs25 180 18 0x81c183c183c181c181c181800330d03000000c180036100006041604160406040800008300004140404081c181c381c381c181c1820200c202c201c3c3c0000280008003818180000200020004800330d030000014140032120604061406140604070000830080000020a0202060216020e1e0e1212141204121c0c1c02020212021217
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece8 : Segment leftIds iso24585 (grid leftK8 rightK) clues8 := by decide +kernel
def clues9 := refs25 180 21 0x81a08020036838007c20014610001f07000e838006c18101002000d050d0d0d0d0d0d02800ac100834020003070e0604040d0d04040d040305001ac2000061e0808080814040000898000424000208080806081608081e16080808080408080804080808080816
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece9 : Segment leftIds iso24585 (grid leftK9 rightK) clues9 := by decide +kernel
def clues10 := refs25 180 10 0x3818020003070200000e44000022600010b0052830000414011e0806080600160e0e1e0604081400040c1c0c041200080800001a1a1a1a1a1a1a0808080808080814040604060414041212121212121212120808081212120814000000000000001a001a1a00001a0000041c0c0e0c0e0c1c0c1c0c1a1a061a161a0e1a061a1a1465
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece10 : Segment leftIds iso24585 (grid leftK10 rightK) clues10 := by decide +kernel
def clues11 := refs25 180 24 0x4f85000300400020c0033060903008000c183800001f060052838000004001a0a1200000000001212121212120b00558204850000801520a16161c0c0e0c0e0c1c0c1c0c061206000f001283000c41c00460c06181602000f830286060606060606018581810181018583c0002080618060a160e0e1e060418140a040c1c0c0c0a180a0a0a0a0a18
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece11 : Segment leftIds iso24585 (grid leftK11 rightK) clues11 := by decide +kernel
def clues12 := refs25 180 18 0x182c38183c183c183818381816005f060018838707058580000700000182400220c0616160416040616070000848000410180c2424182424182c38181c381c38381838182c000c002c3c1c3c2c08002800081838181800000000005200310703000001c18383802001106030b030a030a030b03800042400020806120612160e0e1e0614121412041c1c0c1c121212121216
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece12 : Segment leftIds iso24585 (grid leftK12 rightK) clues12 := by decide +kernel
def clues13 := refs25 180 19 0x301850603060605858703078307830703070304800260e06000005828705804001e0e06161604160406160700008480004102c2c38181c381c38381838182c300c302c3c1c3c2c08302830081838181830303030304400090506000004c1c382c2c08143814140c10000f07030b030a030a030b038000424000208060a060a160e0e1e06140a140a041c1c0c1c0a0a0a0a0a16
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece13 : Segment leftIds iso24585 (grid leftK13 rightK) clues13 := by decide +kernel
def clues14 := refs25 180 22 0x13e1400000c02005582000c41c24240c0400a9050e000007c18014a0e00000100068284800000000004848484848482c01560812140002005482830185078301828585870303830383070307030184818005800620e061c1616040e1c18160609000f830286060606060606018581810181018583c0002080618060a160e0e1e060418140a040c1c0c0c0a180a0a0a0a0a18
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece14 : Segment leftIds iso24585 (grid leftK14 rightK) clues14 := by decide +kernel
def clues15 := refs25 180 11 0x78307830703070301c013e14001307005084860606060185858105810185800000000000000480002080c06141e0c060c0c161c0c0e1c0e1c1c0c1c0c16160618161e0e1e1604001400040c1c0c0c00001818000018181818182f0009838282828281858185018501858484848484848481870585810387070581870000208060a0606160e0e1e0614121412041c1c0c1c0a0a0a0a12120a0a0a0a0a1c
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece15 : Segment leftIds iso24585 (grid leftK15 rightK) clues15 := by decide +kernel
def clues16 := refs25 180 15 0x23c4800660c009f0a000f830028424001a0a007b0500428b83018507830503030107030383038307030703048006a0a1c1c0416040e1c1c0414000c0b001082810181018105010701c00220a060e061e160e0e1e0e041c140c040c1c0c0c12000000000014121212121212000420
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece16 : Segment leftIds iso24585 (grid leftK16 rightK) clues16 := by decide +kernel
def clues17 := refs25 180 11 0x78307830703070301c013e14003505004e85810581058105010707000000070003400220a1c1c0416040e1c1c04140c0c1212120c12140c06141e0c140c0c041c0c0e1c0e1c1c0c1c0c160e061e161e0e1e1e041c140c040c1c0c0c000000000000141400140000000404450018828101048104848485010185018505010703c000a08060e061e160e0e1e0e141c140c041c1c0c1c121212121212141419
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece17 : Segment leftIds iso24585 (grid leftK17 rightK) clues17 := by decide +kernel
def clues18 := refs25 180 5 0x1e0c1e0c1c0c1c0c07004e858000078300010013a16060e061e160e0e1e0e141c140c041c1c0c1c121212121212141406141212120404160412041214040614061414041c1c12120e1c121c1c0416040e1c1c04140c0c120c1e0c12140c06141e0c140c0c041c0c0e1c0e1c1c0c1c0c160e061e161e0e1e1e041c140c040c1c0c0c000000000000141406140014000404160400000014041604160414041c1c001c0e1c008e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece18 : Segment leftIds iso24585 (grid leftK18 rightK) clues18 := by decide +kernel
def clues19 := refs25 180 14 0x300c1c0c3c2c1c1c3c1c08382818081838181824000000000028280c280c282408082c082c080028080c080c08280838381c381c38243838082c081c3838082818183c183c180028180c283c182818180838181c181c1838183818b40043080b00000841c00620e1806010010830008c2000360c0a1818181818181807000082010286028282828281c00060e0a180a0a180a0a180608
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece19 : Segment leftIds iso24585 (grid leftK19 rightK) clues19 := by decide +kernel
def clues20 := refs25 180 20 0x70f008000c1c2c0000030f0c0c0c0c0302000044c000212000104070f0c0c0c0c0b0c0c0c0b0c0c0a0c020c0c06020c0c0c0c0c0c0000c1c2c0000070d002f83000044c000212000104000a82050281028702850180006080a0a060a0a0a05
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece20 : Segment leftIds iso24585 (grid leftK20 rightK) clues20 := by decide +kernel
def clues21 := refs25 180 24 0x4f8501000004a0c003107001183050201008003e0c00a50704040080034143410101010103434343434341600ab04040a0d01002a414203c081c3c1c181c181c3c1c3c0c100c342000010600198305000005e0e0e00000f830084040404040404050101810181050103c00020806020610160e0e1e0e04021410040c1c0c040210020202020218
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece21 : Segment leftIds iso24585 (grid leftK21 rightK) clues21 := by decide +kernel
def clues22 := refs25 180 18 0x3c081c3c3c183c181c3c1c3c160005050f00000c41c1c1c0820081c20202028120029070a020b020b020a030000424000208141e02141e0202021e040e1e0e1c0e1c0e1e0e1e16100610161e0e1e1e04101410040c1c0c0410101010102a0025838001c181c1c020011060a02030a030a0a0203800042400020806020602160e0e1e0e14021402041c1c0c14020202020216
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece22 : Segment leftIds iso24585 (grid leftK22 rightK) clues22 := by decide +kernel
def clues23 := refs25 180 19 0x781850782020201010387878307830387838784800260e14000007820503810200c00520e1404160416041406000084800041008081c3c1c381c381c3c1c3c2c100c102c3c1c3c3c081028100818381808101010101044000b050a0f008012c1c1c082c081c3434340e000f070a02030a030a0a02038000424000208061a061a160e0e1e0e141a141a041c1c0c141a1a1a1a1a16
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece23 : Segment leftIds iso24585 (grid leftK23 rightK) clues23 := by decide +kernel
def clues24 := refs25 180 22 0x13e14141a0402005582000c41c1008280400a9050a000007c18014a0e08080100068286820202020206868686868682c01560808141a02005482878185078304040781038783830383038783878182018685800620e0e0e0416040e1c02021409000f830084040404040404050101810181050103c00020806020610160e0e1e0e04021410040c1c0c040210020202020218
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece24 : Segment leftIds iso24585 (grid leftK24 rightK) clues24 := by decide +kernel
def clues25 := refs25 180 11 0x78307830387838781c013a1600150600508482020202050105810581050104040404040404048000208141e06141e0c141e04040e1e0e1c0e1c0e1e0e1e16100610161e0e1e1e04041408040c1c0c04080808081010080808080830000a83068686868501018501850501008080808080808383810581038703810507000020806020602160e0e1e0e141a1414041c1c0c1402021a1a02021a1a1a1a1a1c
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece25 : Segment leftIds iso24585 (grid leftK25 rightK) clues25 := by decide +kernel
def clues26 := refs25 180 11 0x27c2820201420141420201420201400a7040101010c0c0c0101010c03050029c14014a0e1e06141e0c061e1e160e1e0e0c0e0c0e1e0e1e0602060a160e0e1e060402140a040c1c0c0402100a0a02020a0a0a0a0a0a0a1818181818181838001a8283838585810387038581840782c00420a060e061e160e0e1e0e041c140c040c1c0c0c021002020202060202020202021016101010101006160604060406160e2e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece26 : Segment leftIds iso24585 (grid leftK26 rightK) clues26 := by decide +kernel
def clues27 := refs25 180 17 0xab04070607010027c2800620e00a109000f8304018581810181018582001860a0200000082008400808080808180146101e06141e0c061e1e160e1e1e0c1e0c0e1e0e1e060e061e160e0e1e0e1b001a82858581058101858383840403840403838585810387038581878786400220a160e061e161e0e1e1e041c140c040c1c0c0c10101010101006060610101010161620
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece27 : Segment leftIds iso24585 (grid leftK27 rightK) clues27 := by decide +kernel
def clues28 := refs25 180 10 0x1c381c381c3c1c3c0e009d0b01010f010102002742c004608160614061406160e0e08000982058585808000a08160e061e161e0e1e1e041c140c040c1c0c0c101010101010060606140610101616160410101006161604160406160e0e0e100e1c100e0e1616040e1c0e16061e1e10101e0c10061e06141e0c061e1e160e1e1e0c1e0c0e1e0e1e060e061e160e0e1e0e141c140c041c1c0c1c020202020202060673
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece28 : Segment leftIds iso24585 (grid leftK28 rightK) clues28 := by decide +kernel
def clues29 := refs25 180 11 0x7038703878387818013618021e0c0203004a87808081858185018501858383808083401520a0202010052838507050301070703070080828014610060e061e160e0e1e0e041c140c040c1c0c0c021002020202060606140614021616160416041006160604060406160e0e0e1c0e1c020e0e1616040e1c0e16061e1e1e0c1e0c10061e06141e0c061e1e160e1e0e0c0e0c0e1e0e1e59
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece29 : Segment leftIds iso24585 (grid leftK29 rightK) clues29 := by decide +kernel
def clues30 := refs25 180 21 0x81c0c020036838007c2000060c081401000f83800741c003e08080814040300068286038782020186858203878182020506810207030106820202020206868686868688000760c1600000f840000c18300c0200110e000882828606060606060601858240002080a18060a160a0e1e060a18140a040a1c0c040a180a0a0a0a0a18
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece30 : Segment leftIds iso24585 (grid leftK30 rightK) clues30 := by decide +kernel
def clues31 := refs25 180 18 0x1010081c1830103c1810101c181800330d0300000ac20001a10080604160416040600008300004141414081c1814341c3814141c1830300c302c301c3c2c1010281008103818081010301030104800330d050300800041c001e0e0604061406140a060000830280000020a0a0a060a160a0e1e061a1a141a041a1c0c140a0a0a1a0a1a17
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece31 : Segment leftIds iso24585 (grid leftK31 rightK) clues31 := by decide +kernel
def clues32 := refs25 180 24 0x7060080024141010081c180800330d03000000c18003a0e0013040403020b0202000041800020a0e0c1818061816180e1e160808140804081c0c0408081808180819000482828281038301000661a0600000282800741c00220a06040614030000830280000020a0a0a060a160a0e1e061a1a141a041a1c0c140a0a0a1a0a1a17
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece32 : Segment leftIds iso24585 (grid leftK32 rightK) clues32 := by decide +kernel
def clues33 := refs25 180 16 0x20e06070607060d040e06050007c2000060c081401000f838007c18101028080c080c08280812000d050b070f07060706050c070f0404030d0b04070f0304040a0d02040e06020d04040404040d0d0d0d0d0d140007c2000060c1806010008870286060606060606018581810181018583c0002080a18060a160a0e1e060a18140a040a1c0c040a180a0a0a0a0a18
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece33 : Segment leftIds iso24585 (grid leftK33 rightK) clues33 := by decide +kernel
def clues34 := refs25 180 18 0x1010081c183c183c181c181c181800330d0300000041c004e1008060416041604060700008300004141414081c181c381c381c181c182c300c302c301c3c2c0810281008103818081010301030104800330d030000014140032120604061406140604070000830280000020a060a060a160a0e1e06141a141a041a1c0c140a0a0a1a0a1a17
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece34 : Segment leftIds iso24585 (grid leftK34 rightK) clues34 := by decide +kernel
def clues35 := refs25 180 15 0x22c50006a08009d0b000f8280264341000007d0500418c03018507830503010107030383038307030703048006a0a1a141c0416040e1c1c0414080c0c001082010181018105010701c00220a06160606160e0e1e0604041414040c1c0c041a080808080814141a1a1a1a1a040420
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece35 : Segment leftIds iso24585 (grid leftK35 rightK) clues35 := by decide +kernel
def clues36 := refs25 180 9 0x1e0c1e0c1c0c1c0c07004e858202078302010013a1614041c1c081c0e1c0808005c82068683870685070105810387070105030306830783068503018507830503010107030387038707030703058581818587838785810105050103070301020202020202050501850185020101058102010205140006e0806160606160e0e1e0614041414041c1c0c141a1a1a1a1a1a141406141a141a0404160416041a14040614062a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece36 : Segment leftIds iso24585 (grid leftK36 rightK) clues36 := by decide +kernel
def clues37 := refs25 180 8 0xf060f060e060e06038027c2800a20a009d0b0e020b02070e0e020a06060d0d0d060d0a06030a0f060a0602020e06070e070e0e060e060b0b03030b0f070f0b02020a0a02060e06020404040404040a0a030a040404020204020404040a020b020b020a020e0e0404040e042c000bc14006e0806160606160e0e1e0614041414041c1c0c141a1a1a1a1a1a14141a141a1a1a040416041a1a1a14040614062a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece37 : Segment leftIds iso24585 (grid leftK37 rightK) clues37 := by decide +kernel
def clues38 := refs25 180 7 0x6820202020205050185018505010105810581010501018101810501070703870387068507010581038707010503030783078302050301850783050301010703038303830703070311c0122221e06141e0c061e16160e1e0e0c0e0c0e1e0e1e12001a828281838585810387038581860783000420806160606160e0e1e0604041414040c1c0c040a180a0a0a0a06060a0a0a0a0a1616181818181806160604060406160e2e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece38 : Segment leftIds iso24585 (grid leftK38 rightK) clues38 := by decide +kernel
def clues39 := refs25 180 12 0x558203830380801361801030500508482800003e0a160604060406160600628282860282828281828282828282860583801461016160606161e0e1e1604041414040c1c0c04181818181818060606140614181616160416181806161604160406160e0e0e180e1c18060e1616040e1c0e16061e1e18181e0c18061e06141e0c061e16160e1e1e0c1e0c0e1e0e1e06160606160e0e1e0662
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece39 : Segment leftIds iso24585 (grid leftK39 rightK) clues39 := by decide +kernel
def clues40 := refs25 180 11 0x38703870387838781c013a161e0a1e0c0a04004e858281858185018501858383828283870283c013a081e06141e0c061e16160e1e1e0c1e0c0e1e0e1e06160606160e0e1e0614041414041c1c0c140a0a0a0a0a0a06060614060a0a1632002882858581058101858383860603860601838585810387038581878786400260816160606161e0e1e1604041414040c1c0c041818181818180606061418181816161621
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece40 : Segment leftIds iso24585 (grid leftK40 rightK) clues40 := by decide +kernel
def clues41 := refs25 180 12 0xe070e070f070f030026c3014143c141408009f0a0017828383804018a0a0a0a0a0a161616040a0a0a06160c005383050105050107070305028282801461006160606160e0e1e0604041414040c1c0c040a180a0a0a0a060606140614061616160416041606160604060406160e0e0e1c0e1c0a060e1616040e1c0e16061e1e1e0c1e0c18061e06141e0c061e16160e1e0e0c0e0c0e1e0e1e59
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece41 : Segment leftIds iso24585 (grid leftK41 rightK) clues41 := by decide +kernel
def clues42 := refs25 180 3 0x4800202000005050185018505010105810581010501018101810501070703870387070507010581038707010503030783078303050301850783050301010703038303830703070311c012222060e0606160e0e1e060404140c040c1c0c0402100a0a0202060606140614061616160416041606160604060406160e0e0e1c0e1c0e060e1616040e1c0e16061e1e1e0c1e0c1e061e06141e0c061e16160e1e0e0c0e0c0e1e0e1e59
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece42 : Segment leftIds iso24585 (grid leftK42 rightK) clues42 := by decide +kernel
def clues43 := refs25 180 9 0x1e0c1e0c0e0c0e0c070034928581058100c012a1e0c0e0c160e061e161e0e1e1e041c140c040c1c0c0c0e0c100010001a001d8203838387038703838381058103870381018303078307830301830185078301830301038308c00220a060e061e160e0e1e0e141c140c041c1c0c1c0e0c021202120606061406140604041604160404060427
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece43 : Segment leftIds iso24585 (grid leftK43 rightK) clues43 := by decide +kernel
def clues44 := refs25 180 9 0x1e0c1e0c0e0c0e0c070034928581058100c012a1e0c0e0c16160606161e0e1e1604041414040c1c0c040604160418081a001d8203838387038703818381058103870381018303078307830301830185078301830101038308c00220a06160606160e0e1e0614041414041c1c0c14060406140a1a0606061406140604041604160404060427
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece44 : Segment leftIds iso24585 (grid leftK44 rightK) clues44 := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem gridOK : certified 24585 4 leftIds iso24585 (clues0 ++ clues1 ++ clues2 ++ clues3 ++ clues4 ++ clues5 ++ clues6 ++ clues7 ++ clues8 ++ clues9 ++ clues10 ++ clues11 ++ clues12 ++ clues13 ++ clues14 ++ clues15 ++ clues16 ++ clues17 ++ clues18 ++ clues19 ++ clues20 ++ clues21 ++ clues22 ++ clues23 ++ clues24 ++ clues25 ++ clues26 ++ clues27 ++ clues28 ++ clues29 ++ clues30 ++ clues31 ++ clues32 ++ clues33 ++ clues34 ++ clues35 ++ clues36 ++ clues37 ++ clues38 ++ clues39 ++ clues40 ++ clues41 ++ clues42 ++ clues43 ++ clues44) := by
  refine ⟨groupOK,?_⟩
  have eq : menu 24585 4 = grid (leftK0 ++ leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9 ++ leftK10 ++ leftK11 ++ leftK12 ++ leftK13 ++ leftK14 ++ leftK15 ++ leftK16 ++ leftK17 ++ leftK18 ++ leftK19 ++ leftK20 ++ leftK21 ++ leftK22 ++ leftK23 ++ leftK24 ++ leftK25 ++ leftK26 ++ leftK27 ++ leftK28 ++ leftK29 ++ leftK30 ++ leftK31 ++ leftK32 ++ leftK33 ++ leftK34 ++ leftK35 ++ leftK36 ++ leftK37 ++ leftK38 ++ leftK39 ++ leftK40 ++ leftK41 ++ leftK42 ++ leftK43 ++ leftK44) rightK := by
    rw [menu,if_neg (by decide),if_neg (by decide),if_neg (by decide),options,leftOK,rightOK]
    rfl
  rw [eq]
  exact (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together piece0 piece1) piece2) piece3) piece4) piece5) piece6) piece7) piece8) piece9) piece10) piece11) piece12) piece13) piece14) piece15) piece16) piece17) piece18) piece19) piece20) piece21) piece22) piece23) piece24) piece25) piece26) piece27) piece28) piece29) piece30) piece31) piece32) piece33) piece34) piece35) piece36) piece37) piece38) piece39) piece40) piece41) piece42) piece43) piece44)

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem route24585 : RoutedChart 24585 4 :=
  completeChart _ _ _ _ _ (by decide) pass24585 gridOK
end Q6TwoAxis.Mid25.D24585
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj fr
  obtain ⟨r,inc,p,E,ct,hE,db⟩ := fr
  have h : HasChart z := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inc
    rcases inc with rfl|rfl|rfl
    · exact reached (by decide) (by decide) D16777238.route16777238 z ⟨inj,adj⟩ p E ct hE db
    · exact reached (by decide) (by decide) D134217750.route134217750 z ⟨inj,adj⟩ p E ct hE db
    · exact reached (by decide) (by decide) D24585.route24585 z ⟨inj,adj⟩ p E ct hE db
  obtain ⟨f,hf,t,ht,occ,pin⟩ := h
  have m : t.1 ∈ hosts25.map Prod.fst := List.mem_map.mpr ⟨t,ht,rfl⟩
  exact ⟨f,hf.bd,hf.inj,hf.link,t.1,m,occ⟩
