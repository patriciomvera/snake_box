import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1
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
namespace Cert26.L.Pair25
def run25 : Nat → Nat → Nat → Nat → Nat → Nat
  | 0,_,_,_,_ => 0
  | fuel+1,m,l,h,c =>
    match step m l h with
    | none => c+1
    | some (a,r) =>
      if a != l then run25 fuel m a r c else
      let k := c%64
      let next := run25 fuel m (a ||| (1 <<< k)) r (c >>> 6)
      if next = 0 then 0 else run25 fuel m a (dropBits r (1 <<< k)) (next-1)
theorem rejects {m b z : Nat} {v : Nat → Bool} (p : ValidPair m v b z)
    (fuel l h c : Nat) (fit : Fits v l h) : run25 fuel m l h c = 0 := by
  induction fuel generalizing l h c with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨a,r,e,f⟩ := step_ok p fit
    rw [run25,e]
    dsimp only
    split
    · exact ih _ _ _ f
    ·
      by_cases hit : v (c%64)
      · have inc : Fits v (a ||| (1 <<< (c%64))) r := by
          refine ⟨?_,f.2⟩
          intro i hi
          rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
          rcases Bool.or_eq_true_iff.mp hi with h'|h'
          · exact f.1 _ h'
          · exact (of_decide_eq_true h' : c%64 = i) ▸ hit
        rw [ih _ _ _ inc,if_pos rfl]
      split
      · rfl
      · refine ih _ _ _ ⟨f.1,?_⟩
        intro i hi
        have ne : c%64 ≠ i := fun e => hit (e.symm ▸ hi)
        rw [drops (p.bd i hi),Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
        simp [ne,f.2 i hi]

def Refuted (host pins : Nat) := ∀ v b z, ValidPair pins v b z → Fits v pins (upperMask host pins) → False
theorem check25 (host pins c : Nat) (ok : run25 64 pins pins (upperMask host pins) c = 1) :
    Refuted host pins := by
  intro v b z p fit
  rw [rejects p _ _ _ _ fit] at ok
  contradiction
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem fast00 : Refuted 80646784714829861 140737488355329 :=
  check25 _ _ 0x35df65974ca2fe2cb4d71c3d7df1368aabaf77ebef770d35d62aae93d774cb0c710a2d71c30c75cb1e3eaa8a0e8a2d71c3f3e2aae834d1435f7cfaae8aabafb64d71bcfbac2a8a0faaeb0ea20d65d140925758612281141758613aaa2811eaa40ad961848a05d3fbaaa28d14d00cbfb68a0450faae841baaa28feaba1138a04500d3de2811dd05c73d64c31d7faa8d74d71cbf3ee89faa8d74fb8aaf3ee892c35c73fe6835c73d71cffbaa873cb288f6c1c61171c3f7cb3db070e38a05c70fdf2c5972c34d143db3db070cb24b288f7c1c613a5b6f7c6ba5b683df11e96d90eb6eb6288f870cb2481c61070cb2481c613aefa8a0451e901100cb20aaae97eb3e4d7de597ed935d69775cb0c71845c70fef2c5c70fed875f7d659470e32cafbaaa28171c3fbcb171c3fb61d7df5965dd65c72c34d143eb17de597eb17de54c70cb24ba8a21d1c613c77caa281d0d347c4070cb27ca8a23db492565d15974d1eaa2892d1191dd71cf5974d1f7cb1a28b27adbee8aaae9775974d197ee9aeaa28b249f3db532feaae2fdb470c1810220408fa04084080c75f7fb7fb70c1810201f7f8e3823423220408aa04085d34061c32fb2eaaa32c306b (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer01 : Refuted 80654481296224293 72057594037927937 :=
  check25 _ _ 0x161ffdd74ca2c65cb1c3c0a1ffdd7dd7dd35c7f974cadcf1cb0ea2932832f0b7ff4a0cbf7faaefbdffdd77dbdd7dff7c112c34d75b028b3f0453ff75d32c31c61161d72c70f7ff6dd71cb0c75aabbed57dfbdfbdf64d758a2cfdd72c31c613fd6df791f75cb1c35d6aaefb55f7ef5b7d2c3dd71cb1e3dfb1c38ffd6df79dfbb7df6cffefb5b7de6e6bde7de432caaa2d9358f1961ffdd7b7ff51dd74c95d328b19728f2c70f083e0ea28b1bfdd7b9728f2c31f658f1ffdeeaa318728b0d31f75cb1c35d6aaefb55f7ed65cb0c7dffa8b2aefb5dfb1f75c72c34d1ff5b7de7658f1961ffdd7baa8f75d3faeaa28f75d328b19728f2c70f04174d71c3f7fdc3dd71f0c171cffaeaa28d74d71c32c95c70eef97dfb0d71f7ff7fd71cf4c70cb275b7de460f75c76bde470e38bde7ef79baa5c73fde470cb288c3658f1ffdd74d1c0a2c9dff1f75d3477fca2c9d6df794fde4b1c305011012cb0b288404117dff5f7196d88facfbe1c305013fd4807df1a69add72c34d141a1c613b5c73c70cb25a2884045f7b7dfd7dc65b623e4032ca10482222add74d128b27eabea870c1ebfdd72c70f5ffddd72c347fdd71cb0c71842c70d6db7fee2c70fff8b0c75b6dffb87dd71cb0d34501cb0fffb7d935d65c31c6117de5dd72c34d1417de51c61034d1407184ffdb6cfee1c38a2fee1c3887dd72c70d34508b7d935d65c31c61174d14071840cb2aadd744a24927ff6db092aa2caa870c1ff75cb1c38171c3228 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer02 : Refuted 80670767686375941 4503599627370497 :=
  check25 _ _ 0x3db7d74d8a61aa6d31831f0ffaaae1c3eaa8bd74d0c71a4e7ff5bffbebaffdb7fb7d74d8a61bfeaa6d31831fdb7d74d3c5f7bebb6d30c78869a49864c60c7c3fb870e21c693d74d1831c50c71a69069aeba693dffe93dffde7bea4f79f7fef04469a41c34db6a4f7ff871a693fe7bea4f7ff871a49ae9070e31c69268aa2889864c60c7eff9864c60c76a6bbee9bef7ef7efa4db6bbea6ba38aa288e6d77dd7db7d74d3c51850c78869bdb7d74dffaa83aaa8a6187ffaaae143eaa8bd74d0c71a4efaaadf5d3469bd74d886906922a8affe8aae9ae7fedbf5d346ba4f5d36e98aeaa1a49a28c51870d34661851831da9aefba6fbdea0e6187eff3c536efbaef78aa2aae9affaedbef7aa28c51870d3479b5df759a2efaabaef9a7ff6d16dfedf5d3458a61851831f040f14d70535cedb1c34d140f14d72a28821beff2aa1a6baa6bafbfe6df7c1464c60c76a6bbee9bef7b5df4f14d72eebee6df7c1e3f75ffef751c69bef7c2bdd7df3beaa8b9ffd6bfefaebbe69ffdb45b7fb7d74d14615b4c60c7c3db7d74d18f34518517b6d30c792035df5bf7feee29a8bbeaaefaaaef9bef777dd7beaac3dd703fbff7e7dd6a8a3f75d7b6d30c7d75a75f6dd75f5d3453cd70d14d17afad345f7c4caefaa96f75d6abaa8a674d3fdd530c71c7ebe1fdf06f7fedaefaaa4124c06924c069248aa2bffa2aba6b9ffb6d347bffa6baedb4d177dd708a4f75935916d62926187d64d7db64d7d74d17b6d344d145ebeb4d17df249a28e4edb4d377dd5d34fd661871faf87f7c0c15965bb6c70d34505aa288dd618d1444086fb77dfc4a9a13af902080c718410aaa08a6edb4d1345fa61fe983076 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer03 : Refuted 80670784865982981 4503599627370497 :=
  check25 _ _ 0xf6df5d3451921930c7c070d3b7d74d6baf7f48aefaaaef5d3534850c71a4edb6924faffdb7fb7d74d1464864c31fdb7d74d3c56d24c31fd74d49ae7babffbd74de9a0d35831c69a41464c31f0f5d379ebdfee1c693d74d1930c74c31c34d60c79a44c31fdffef7e1c69a40d36fdffde7be930c74c31e4f7ffbd74d1c6f5d3649aeaa493dffef7ff79efaf79f7fee41c34db9071969070d349a2881464c31fbfc51930c76a6bbee9bef7ef7efa9aeabbe936d349a288e6d77dd565851930c76a6bbe14da5ae936fbdf9b5df6eaba443edb6924cf1456faef9a7aef9efff6d6924cf6924c5ebbe69b7be7bfedf5d34f3cd16ab9a49674d3eab9a49674d146efa69d34fefa69d345aae9ba6925866d24864c31f03c5f6df5d35a49d34f18f69219d3cd15d34fe9a49619d34517b6da4930c792081bef9a6d0c73c31c535d70f14d71a28821beff9aa288bbb6bafbfe6df7cf5d3450c71a6f5d343187ffaaaef5d3431c690693a6bfedbf5d36e9a41870d34460c7bbe6fbdc3187effe9aebb6fbff71870d346d77dd4535cedb1c34d1bbafb9b7df2a987196f75ffb6fdd470d3fbdf0af75f7cd7ce9a4bfefab6df5d3460c7c10f7feeaefa6920d34834eef9bef777dd5a493c3dd703fbff7e7dd7be9a8fdd5b4930c7d75a75f6dd75f5d3453cd70d14d17afad345f7c69b4eaba6ffbe934965ad77dd5d34ff754c31c71faf87f7c1bbe9a4834e4124c06924e9affb6e474d3c7926196e9a49347bfd24d177dd70ba4f759356925b5aae926187d64d7db64d7d74d1524d134517afad345f7cefa6a3ba693dd75edb6924dd34fd661871faf87f7c0c12081431c69881431c64d2596edb1c34d199a5924265964c31ed74d166586108f7f40440411aebe99618758d17e4c7f83076 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer04 : Refuted 80670784899529221 4503599627370497 :=
  check25 _ _ 0x3be596c70d32ae3960ce1c6c3be596c70d3a8eb8e1c693ffaef7be596c70d3f9b6e6b8ef9b58f3831c60d96d36cf3866c64c31f9eea0c73bff9b4d665b4ce0c71a69161930c7c070d3e7af7fb871a465b4c64c31d30c76d35831e69130c7f7ffbdf871a693dfd36d9e7be930c74c31e4f7ff870d31c61c34e49aeaa4c196d392491b4c31cf6c34e66c34e6939efaf7ffae58718e2881c34ce1c6eff1c34ce0c71aa3aefb96fbdfbdfbea6baa0c73feb8718e288fdde7dd596c70d33871831c718ea8ebbebaa6794dbef7fdde7df7feea3ae6fff5df7be594bfed165b45b3db1c34ea9b9651aae983edb4d25996d33db4d25bbeaa6d34962be9ae385aae985e5947b6d349659b4c3b930cf3871b0efaa8a6d34966d3496286aae385b8e3c5e5947b6d3496b8f386ef9645b8e3ce18f6ce1930c79208034d1ef94db65d7396d970e28821beff21befa20ebbe74e288ff9f7caae3860c71a63871aef9bef7e7dd4e1871c63ae93def9a8e98e1c65bbdc7196779f75d75f5d675ffb6ee9a4f75d461c34d238718eb871a4f751a4ffb6faedbe7dd6e9a4f75d461c34f5935f5defde5945b65c4d26514d26513aef93493479f7caae9ae3833ce1c6c10a8ebbdef965b0d3ef967f4596d3c30b8e3f0eaabbdef96636d30c715b0d3bbe6fbdd96d3effeffb8e3fbff76d30c715de7dd5b65cb8e3d30c717abbeff9f7c5bdd47fbdf0e1bbe596c34e4124c2e924b8e3fb6d3496926b8e18717bfc61c5e7dd701a4f7593fedb9263865924b9f754f5935f5defde594461c565146ef91e7df06b8e8ee9a4f75386592d7b6d3b8e3f53861c7bbee7df0304820eb871a62071965a6edb1c34d64a61c34dde59450996596b8e3d66d30c716658613dffbe8eb9013e996593e5947e4c7f83076 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer05 : Refuted 84825365158077125 72057594037927937 :=
  check25 _ _ 0x9e65d6d935df5f6dff6177f6dff5dfdb7fc35d18535dddff9a77ffbeda035974f7fc35d37ff5b6fbab6f5dfdb7fedbd77f6dff6055dfdb7fc51455d3471845ffdfefb69a177f6dff617461fffbeda2dbd77f6dff5dfdb7feda685dfdb7fd85d187ffefb68b6f5dfdb7fd77f6dffb69a2f7f6dff61187ffefb68a28de6d964a8466d96fdfff75d30cb28e3375d31575b6dd65d37f7ffb5974f7ff75d37f7ed65d3dffdb75dfdfb5d6db7fd15d30cb28e30cbdffe65b6fba13e7d74f7db4df4df44574c32ca38c316d9fffe10c32d137ffdf2dbd77f6dff5df5f7fd863fdffbe7fb75b69a2dd74dfdfb5974f7fd7dffbe7dd6da68af7ff996dbeeb6dff6177f6dffdb7fd80d74d1c577f6dff4d77dddfff779dffefb69dfb0d74d1c77eefb69bdfff75b6fba877d2f9f4da6896d9fffea56d9fffe86db61dfff7c5dfdb7fe88177f6dffb69db75dfdfbdbeeb6dffdb7fe1beda3eebaea7ebfdfabff7d7de6d96b68b6832da6838a2c3bffece28b0fffbaeaffdfdbfdd74d2db7ff6dffffdfefa71db7fe15dfdb7ff187ff7fbeda68dfbdfbbeda61c5ffe6dbeeada2da0cb69a0e28b0efffb38a2c3dbee9fdd74d1df4ffe7d7fb65bedd74d2fbedd74d14d24d1dfff7cb6f5dfdb7fd8429c69a57dffbe7dd6da68b1a61831a5f5e6d96a775d34a9dd74f1450c69110104dfff795dfdb7fcedd74dfdfb0f75d35974ce7f7ffb32f7ff996dbeeb6dff3b6dff5d32cedffef7ed15d30cbbdffe65b6fba2b7d0edf6d0c5b67fff8b5b67fff8ab6d2b7ffdf31a71a4af79b6f5dfdb7fd85dfdb7fe8228e98ebafefb68a61a3ae9fdd74d1a28a0e28beba7f75d30e1443443dfff7c8510fde41 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer06 : Refuted 89656173338588195 140737488355329 :=
  check25 _ _ 0x3cebe77ef1c1f9a618c355dfbc7078cbfbbf3d9438e1a4871d5698630dcf1575c1e18c3455a79f5d51cb1cb230cb72cf798e1a4923ce9efae55dfbc73ef1cf798e127ef1c23de6385577ef1c20923c71471d5514fef1c2298630cbfbc706f3af9dfbc73ef1c1beebbf3de7ef1c1a21a38692487554dd5514fde69248f79a492298630c73dd73a73ef1c553e692e18c78630f9f5d72c8630dcf3d75ce7d75cb0b8c31c6e9efae8630feb91e7d7630d3451ebeb957bc71473ef067141a1a49869255f1c51c7554538638d5f1c5032d157c71c5538638d57bc7140dd73a73ef061cf122c39f5473cb1cf0b1c38e2e9efaec1d4438a22627554530cb8a27554530c73e37bebbeba9a432c31cf860c39f5d73cb1efaee7d755ebebbc71471d5630d37beb91c1c5134544544432d44544431cf40673c73cb39a618e255d739f5473cb06e9efaefbc7251f9a618e2fbc7218a1a492e127cebe77ef1c1c63d31d37beb8b0c2efb714104f7bf69f6183b714ed1f50efdefd0c2120402fbf9658c32c92259630c719c50413d129b070e38a9f7d96986095c51347da509618e2946f692fda430ad2cb104a441038e98cb2e3a6180ba6343b8e9a632c30ab (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer07 : Refuted 89656173573454883 140737488355329 :=
  check25 _ _ 0x3cebce9efa375545d47967cebce9efbeefcf650e3869751648f3afbd4d1679649479646f3d459e7de63869751649219eda649219248f3e78e479646f3d459e7de638697516492154d92486492298630c73fa7bef69e59455479659759454a79651559eda65d65155445553cf9e3a9e594556556514dd554a618c31cf47964f67b6bcfa98e147964f3994e18fcebe47964f1c6115679f6c649219eda6492192230c718ee7db19759455519eda65d6515543b9f6c8c31ce184799248e915548c31c6e84fae45923ee99e7bfba679efee99e7b184948859e48249e47e4612985d45924845550e1841c61038eb8b06510e28a26bcf9e3a28994530c73f9f7cb070e38a269e4c31c639eebebbee99e7b459259e691c38a3af9eebae378e0c73cefaee7ebaba61814c19754514f3e78e5148630c73f9f7cb197555148c31c6394ebebbee99e7b279a540e3ade3831cf3beba98ebe7eba3ad94504796651f9a618e2a618e26bcf9e38f3fcebe47964f1cf386a618e2a618e269e3b9f7cb0e186ebebb9ee28cee7b1b9e46a6b4d3f3e78e1cf4d33bafaee7be698eb0c2efbec6104f7bf69f6183bf7d65143bec6f7bf430848100befe596555d4d164922595975945550718413d129b070e38a9f7d96986096565d554f69f69a594509618e2386f694fda430ad (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer08 : Refuted 89662718886310947 72057594037927937 :=
  check25 _ _ 0x3ff5165d4cb4cb1c3c1957ff5db4b453fbdb7ff5d2d54531c3b2ef6effec131c3bbffacb9ebbff95c121c34d173d759b7d76effebbffb0b7d76effeb7d76effec061cf1d30cb248453f474532c3ffd459770c3075924b3fdb6586375924b4530c71932c3c3077db532c3abffaeb3077db704cb0e3865904abdec78e5f6db2aa9347d759aaa1cf4c32c923defdb2aaaaa9d6492cf2d30c71aab2a2c38e196411e2c923f0c71bf96413eebeefeee197effb1cf4c32c923eefeffb2cf4c31c696413efe5b432c921db65924744f5c75344826491d4d1119e4b1c32c70ddf65bac45977eb1df652c78e1f7bf6caaa96ab24abdb65a870e387fb247bf87eebeeec92386c92d86177d861753459e514c94532c64533cb1c3c202c70ec92384b1c3bbf7bff9ebac923ffe7a183df6eb240d3455ffd86075c4cb0c93d30c6964fde0c71aeb3ff9e9640c71bff6eb3d96475c10326183d8607618034d19247640d344466effe4c70c8630c2ef9e73ff5d55d6514d2c30c1d6492cf1c6fdd45224f1861bff5d71d45962af5d55d6514d2aaaa9d6492cf1c61bffbabbe79c7554534beffb2cf1c6b5df5d459e531dd7116582c72cbfba2cbf4b6790c281975c12065d13d20480492cf6cf6c0c28040bef0367ff5db658c92c61d3f7bb6caaaf7bb6ca8b1c34d21c34d2ffeebeefeec70d34832c91c34d2759b5df79f551d34ed77de53fba77eeb9651f6cf6c47ef2d9618c92c6b658633cb1c3c0b1c3610 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer09 : Refuted 89662719305737251 16385 :=
  check25 _ _ 0xf7fed1edb679edb2d16d30d16d10d3453ffb8d30cb6d164865bf7fed10d10fb6d3fbdf3b6d30fde536d34592536fdffbe51251edb67eebdffbfbdf15453ebfecb6d1648facf6d963ffb6ed9618d1f79649208edb2092fde59248edb6514c31c6edb6516d30fdf13edb45b4c34e39538e592cff9f5cf5cedb4c32fde536d3459248f3affe7bb6d9453f794db4d127b6d3459fbaf7fedb45923eb3db658ffedbb6586347de59248f7964923b6d94530c747ef7c209b658634530d3edb2cfedb6516d30db4c3ffdf7ef2c6d30fff596d32d38e197b6d945b4c34e396cff9f5c73bfd9e7db5cf2ce7de7cf6de7d4c38e172593aebcb21ea593ff9eedb6514fd9636d14c7ffd4c31fef2cffd8e14c31e593cb116499649644530d3edb2cff79edb6510fb65b4c61396fba99248e5beea6fbff9f6da9beea4c38e1964108e7df08e7db59248124b19248865904f3ffaec3be598db2d14c31c6fed2d30c71bcb24f6d4c38db2d14e30c71a1c1b4c396db39f7c73cf6d95cf2c9238f9f7c721921ffe7b0ef96634530c74c31fcb248d14e30c78618514c34fb6cb3dbefaab9f6daa592386db6192cf21ffeba04b06d2492fbcb24f6d9618fb6d24fde5927b6cb0c71b092ce7df1cf7c0d34baffe7b06d2492fbcb24f6d9618fb6d24c31c36cb3dbefaa834d2f2db3cffeb8b0c71be7bb6de0d34c32cfb3eb9e6cb3feb99450f7fef9edb65b4fb6d992ce7d73b6d9f7cf7c73965167b6d34baffe79b4591d1ef967967fedb547e594534bef7c452459253edb2cf6fba9947b6d34bcb6cf3ffae1fe793b3eb8b0fdffb47b6d9182edb6516d30fdf3b6d9ebee7d73b6d9f7cf7c73965167b6d34932c30930e193ef3db7cb532c30acc3fb6493febeff9f7c723ebee7df1c86db6192c830ebee7df1cf7c0d34bcb6c4d3b2c65143fedb45b4c323b6d945b4c310c (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer10 : Refuted 89678112468511779 17592186044417 :=
  check25 _ _ 0x449ef965b6516d16d11c34c9ef965b6516d11c34fb6d34594c36d14d36d3449ef9a6191effe67fef96d947b6d11c34fb6d945367ba7e3be3861db4538e54470d34470d3fbafbfed30e19070d397ef65fbff64ffaef995b47e78e3fe78e1870d39647bff930e38691c38e1964ebbe7fec34db1870e38659034d164923b6d9453ef965b6514dcffe78efbfed1ef96698d14c31d127be596db6516d10d39044c74c718e7192484c739c1c61192071041136fbfe9679f592481c613febef1be7ba992486f9eea47965be7beaa4c31c611c11e4c31cf3d92484c31c418e79924879e4c31c613ffae4e39470e38654db4d16492138e51c61116481c413eebb111679efeffd4c38e11c611167aef9459209a6dfbfec9ef96511c34c70d34c31cf4c31c639e73bfd9e7dffafbc1c34dbe7beaa3c639effeb994470d3959e7effd45927be69b654e3679fbff65b7dfbc3bebbef3be7ebada61ef96514470d3920c30edb4c61c38f9a61964183e698640d348639e7034d2eff679f7febef39efaa834d23c6392ffeb870e38650d3499e7effd279a6da619640d34fef0efae4e9b7ce7eba9b59450ef9679a619114d2a6190f6d164fe6986590778e1914d2e7df7d386e8e1bef114d2e7beaa1c63c6386ffeb914d2ffdf5e386e4e1a9b69863f9e38f1d14fd4d3fbc4d33bffaef534e9b430994470d31c34f6efaeff7870d3c3be594470d31c34f0ebff9e723ebff9e729860c30ffe79cfde0d349365143f7930cf4c318f18f1a98603c64d94503bf7914d2fde3cfffe79c1c63c63874c74ce0c26511c34c86516d10d310c (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer11 : Refuted 156860144140007433 33554433 :=
  check25 _ _ 0xebedb4f3af3eb67faffc9ef7f3e9febffef7f3e9febff889f3e9febffc7db3afb6d3cef7ebcfad9febff261836d3cf9aeafffefef8879fefef87cf8af9aebe6bac61faffdf82fb619efb60bf7be0ff4fb483cf5d9efffbeb4f3ebff8b6d3cfaffe1861dafffe86fffbebdd3ce209effd29c62beea14a18671c638affbffeea0698db4f3ebff876d3cfaffe7bff9effc5be718afba493fafff1ebedb4f3af3eb67faffe2ebedb4f3af3eb67fafff187cfa7fafffcfa7faffe1faffe28618a186286117fdffbe71c638aefee9a4938111e7fbfbfebdfffcf76d3cfafffafb6d3cebcfad9febffc76d3cfafffbf9a4d1db4f3ebffdb4f3ebffb6ff3efffdffbe71cebdfdb4f3efdfbe71c63afb6fff4f3d767bff4ef7d3bff7d2ffcf5defd77ee9a4f6d3cfafff1db4f3ebff4d3f3effcfbf845c7cfbff3efd2153d36effdedfef9c718e4e7bffc67bff876d3cb67bff4d2efee9a44af6db3afb6d3cef7ebcfad9febff276d3cfaffd8209f3450927fdffbe71c5bfff3452ffffdffbe71c5ffcf5df14be717ffbfefaf74f3817a69887cd14f14e9a49387a4934ffdffbe71c544927a68a3bfdffbe71fa68a3af9c7f3d747f38e9a6134fa68a3bfdffbe71d11844d34ef9c718e2884e0820ffb80829a4ef9c71471bb6846dd61d61249175844a75845d6111c648a1bb69b0bcfa7fafff1f3eb7ebff9c717efef1e7fbfbe1f9aeb1faffdff9aeafffeffeffa68a386ff7fef9c71459efb77bfffb4f3d77ebffdb4f3ebff84a1af9c5145dafffe16fffbebdd3ce0a2a71c5ffbffee9a6134ce1af9c717b69bef7f3e9febff27ebff441 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer12 : Refuted 161103075553655841 33554433 :=
  check25 _ _ 0x3ceb81a71fcebe3fe9effc9a38f069c7fb8eb7bff6c69c73e7bfffbca3ceb860f18f1a71fede7bff9efffceb0183be7871467dfafa7bff9f7ebe9effe42631ffbe792892adbef38ebddefffb6e7bff927de7bff9efb6fffddbffbc73ceb8627bff92f8cf1e7f3af8ffa7bff564eb8c249e387147afbfffb6db8e7fbfbcf3b861227fedbfb6e185b1c5647fbcf6c3e18c51bd84671c611cfbae07fef9d5fef9f8f1c587184f07184184ffd7639fefef3c68c6be71eadbef38f77bffec69c7fa7bffbfbdbffaa3c6be71fdf16dafffa1a71eaf7c5b63c63c69c7abadefffb6effeffe78e1c706fff9befafbdf38a069c7fa7bff567bffeb8faffe78e1c55fbaaa7bfffbaa861c3be78e1c67bff57eebeeb0c7ef7ce28455f9c7278e1c7073cfbae28f38a2fa3ff5ddbef38e869c7f479f7f3af8ffa7bff2469c7fa7bff6086c9fdb6c9e9beeffc7be7dfcebed964bef27dfffb6592eb8627bff9f7ebed964a19f7ebed964b1449fdb6ffdffbe78e78fae18c678d1ff7fef9d845bfef6113c70dc9f7ebed964a78cf1c30fff5d6fed966e7fef3ce3bae1838ec51fef3d846f6119c7387ffd74609b6fae306fce286e78e1c28a28bfff76ffef1c87ac28e18c28851c28868861ffd760187fef9ffefebfffafffae311ef8fefefebcc3ef38be78e3dbef38ebddefffb6e19efffff7ff9c8cfbffc6f8e3bfff76ffef1c87c87ae18faffffdffbe3fbce2f9fee3adefffb6ef8fef1cf3ae186183d86161870d5e1c8e3e3c72170f1870fc8470c3ffd767dfafa7bff267bff441 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer13 : Refuted 161384533366159461 2049 :=
  check25 _ _ 0x3cbe18e7bfaf9df3dfc9f2f8639f8ababfdfdb51cf148639d577ef3dffdf289e2fbaa8a9efebef3dfe7bfafbcf7f909fefdef8e7936fbce22abadeff7fedbf3dfe4f2f8639eff9df3dfce8baa8affd77fedbfbc71227fedbfb65bff5dffb6e78e1c7fedb455595595eaa294138aba77cf7fbe7f3dfe4ebef3dffedbdff7f3db7efef9c7595504ea251186f9e19d65541230db27f6db27a6fbf7f6e39f7f3afb65922499e38719e1ffb6dbfbc73aedbf3ff5d551f3dfe7dfcfb65929e3871f5d55147aa8afb64bfdffbe71d5ff7fef9c74679d18c36fed96ffd77fedb55bfbc71573aa8abe71dc9dc8c35101fff7cffcfba3bcfba8e71d655412755413efeffb65928e71d58e71d147fbc773fbd440f73e73ef7cf37fefdef8e77389e3ab6fb7bfdffb8639fef7f8639dcf16dbaf7f6ef8e7defed6dafffebe18e76fbe9cf7ce1df7f9e3fef9eff7b59553dffdffdfd4551c61def9e389bf6f8639dbef6ffeeaaa3cfba77cf7f5bdff7f3dfbfbc7bc7fbaf7ce1df7fbe71feeaaa21fbaf7ce3eea2aa8ff7fefa278c33a31c7fbaf7ce07fbaaa8aa88e7fbfbcf5b6df7f3db6f8639f7de7bf6bfaf9df3dfc98639ddf3dfca21b6fce286e26e1a22861fbaa22a8a8a1856dbdff787efef9c7a289e28630e88a18a1fbfbcf836dffbe7ffbf3dff19efffef7ce2aeaff7fedbea2ffb6f7be78e1f3dff1fbdf3cdffbe7e2aeaff7fedbebb6fff5dffb6f6594551f3dfcec4ef3dfcebe78e1c4ef5d594551a228e189455147eeaa28edc71faaa21e78e11fd75651546385547efef3e7bfafbcf7f27cf7f0c1 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer14 : Refuted 168486527996093985 140737488355329 :=
  check25 _ _ 0xcc36836d3e9b698f78f1c0db4dcf1aeb861c8871a6b836d369df7c73ae036d363c718f1c69b4fc71668b6d31e689a61c8ba630c3873ce1aebe51c638638f18714598e130c71836d3f386da61c8a6ba063c73ceb063c71a6d363c5068b8f1c477cc38bac3c5068a28b34c381a4db2f8f1ccdb0e2eb063c722cdb4c3816eb8c18f1c9a2c18f1c5168061cfef8e836d3f1c0db4d4f0cf5cf1470cefafa2f1c33c70c4c31c69aecdb4d4f0cf0ccd30fb4db2fc31b4c35bc70c1873e6b936da1cfea6b873f8f26b873dc6086bae3de3c71b4f861cdf369b47873ce1aebe89b4d159b4d11a6bb8f1cdf369b478f1ce3bf774da4db2f8f1c6d3e3c726f1c596de6f1c516cd661a6d34461cfdf39ae69b4e669be3c70f2fe986e3c70f1c3065a58eb8c13dd8eb8c25a471a64f71c69a58a0a53de5954f1c338718229ef7965df7d65ce569b4d11d30c189871d81d70c69821b4d14c304107805cf3db6963ce30a471a68a08a04db4c32e953c70c4db4c32f8718229f75df361a6d347ddd34db2d32c3053ce04db6dc6086d30c1201078ebbae261c33afae0db4d69bafaef1c53c33c31b4c31db4c31fc7145144db2cf95870c95871453cf6df1c31c5144c32d4ebbafafae6cb3db2cfba64c33c7947f3db470cbebbac611a4db6daf3861c9a2ebebb8f1ce3c7261e26936cb3e9993cf7d658bcf6da668936cbebbad6ebe9ae59a4db2c73e55bcf6d5936cbebbac6e3c70f1febbbafdb6eada6fdb5369bf6d3eb2c30b78377182374c304807d2012016fbddc53def7f7b184dfdef7f7b1bdefb4c30bf (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer15 : Refuted 169616993529903145 2147483649 :=
  check25 _ _ 0xb7df2ab69865e32e2ecaaeae38686df7cd6daada61972aba6e9865caaeb8f38f25d65b7d769865caaea9865e22abaf7cc2a8aae921ba2ba486aae38f8bacad865e2acbbbaa8b2eb5f7cb7dd65ab2e9bcba6fcf756e5b72ebaabaca28dbd65869262cbaebeeb8722cbae3cd6debeeb8f1ce3c738f1c961a49d6df5d8b2ea5b658498b2ea1a62cbab6197ac968aaea2e92f3deb249696deb2496d658692461fa4a1a491bafbaaae38fb6196d865cba6ed865b61962e9218ff5d3cf3f28a28bd778c9deaacbaebeb9be3c72df5dcbaedbeb24965adf5d18f38a238caecaaea1978eb2bb2eaae32abb8b8b7df32abab619646f2abab61932aba865aaecbafa1964abae3c735b7d772aba1edf7ccaaead86592193aa8aebeeaab8e3e2abaabb6dbaa2abac925aaeedf7ccaae8f1d6d6df5deaa2aabbd74f3861075a5de5b65869261a6a3a5b658692461e1a49869246596ebeb961d618e896eaa2881e5df7b619648658bac925baa8aaae387586117472faaebb6eae9beb8eb2c11abae3afbc73ae3acb0c2df5daba6eaebb6ee3865bac8e196eb2b7d75247cfa2aba4461fae3acb0a61956187eb24b0bae48e3e5d77b8e196b8e1871fae3acb01fac96497411e32abaedbcaaeaaebcf7596da5b251ebeeb8f1cd6debeeb8f1c275b7d75196d249451eb249696d96deb24962461c6b8e3fcf6da6a8a36f8f1cf3d77ac925861ee38fd7d74e3e5865d7796da49249aae3861c9b8e1961d65a5857077d65b6586926a288ded86590e184132ebe13ddf2c324bef50df596da49fbdfbdf65841fdd48f3faa9d74f38a74f88a8976cf1dd74f39718afbd886fc2 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer16 : Refuted 233156495332675265 1125899906842625 :=
  check25 _ _ 0x45b4ccb4d4dbecfb6ffdbeedbff30536fb61b6fffb6d76d34705d15d16d33cc3ccb4d4dbefc14d3cdf6dbff88cb4d3edbffedb5db4534adf5beedbff6fbb6ffe8a2d961a3fbed6bfedb65b4d1c706fbb6ffe8be53cdb516d3f8db7df536fb3edbff9a2b6ffe8b7db6ffffbedfefb6f3cd16fb65871459b6faefffb6da6d14d24719a28a5b62fef3ce471c2dbff522f7c71c6d14d2fef3e21534af4ad34c23e36fb536da73cbfff9c34c21b34c20c23fefafb7c51ed16d399cf2fffe6d35efff7df7737b4d308da24706fbb6ffe28affd1c7045b4fbbfffa2eeffcdbedf7c714f7cf7c71167fedb694453491c3bbff8a2c3187ff7fbed96d9514d2ffdfefb528bfbd23cd1536da53ffad94f34517fefab7df1c53ffbfdf7b653cd1768bdf1c8adfef3ce3914d2fef3d2bd2b4df8dffbebeded3763044536ccb4d4dbecfb6ffdbecfbffb65b6ffdaffb65b4d1c6d65b32d37d6fb3edbff6fbb6ffcc14dbed86df6dbff3ccbed36daefffb6d1c3dbfff6ffed961c705f0b7db6ffd9c3145966d961c70ffb6d30d36afff75da6f14530d14dcf2fffe4530d36efffbea6bed357c51edb4c36d373cbfff9b4db5d30efff7d914db32d37d4dbecfb6ffe232d34fb6ffd20adf5beedbff3efffb65b4f1b6586dbffa2df6dbffbed3713ccbed368459b6faefffb6da671edb68c345bed96185b4534afb4d4db69cf2fffefbebed9618536e1ffbe8f32fb4d99cf2fffe6d35efff7fb7fb736fb658766fbb6fff06fbb6ffe28226d30e28610d34a248f30d161145ffbea11768bb6d94bad9beb6493441 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer17 : Refuted 240564540131657185 72057594037927937 :=
  check25 _ _ 0xb26b8d2c97965f55ffdf0597d57ff72c95ffdec9aedd74be79a60da4d2c95ffdd7ff7c0d2c95ffdffd565f7a967b7ffebacc3fde734b26affeba6917ff734b67eb0b2592c967eba69375d64ae9a4fae9a479a617ff7c292c95ffde6faeb3eb0b259dd7592f9e698c300cb3d7ff70cb3de698a4b79a65824d3042cc2cd257ff7b26b97ff7c30c2eb0c34f5ffdd9c21a6eb0c3492c35ffdf75aef9a2cd657ff7f9e5ffdcd2595ffdfe79a5ffdfe79abac30d3fe79abac30d6492c3635ff7c0b349d7fdffd77c3bdffb26bbe79ad7fdcd275ff7698c2ef9eb9e2cd25963bffdd4d25961563fdd759208cdffdf5f44dffdf5f56482dff9ae59e12e796482fa690c1092c3b96482b3ca7eabfde7aae9a4faea8b3cb24d3279a48432cf34c2c9a449aa9aea8d3cd24b0e130d3cb0cb269a69dd75920be90c1092c3b96482b28575fb5ff75ff57fd77ef7b26bbe68d2c9bbeefd57fdd75b7df5f564ae7964be32e592b3c9aa5ffdcb269a69dd759232e592b28facfac9aea6eb0c36934b2755f55ffdf0d57d57ff7610c3eb3eb26b97ff7a61c30c2eb0c34f2c35ffdd7ff7a59857ff75ffdd7ff7bac30d3cb0c30eef9e698dffdf5f6e7be0eeb3c9ae5ffde986aa97ff7326baa34f2c30eeb2864b79a65834d37e36cf0d36ca68241edaee691a69a68934c11abac30d3cd24b0fbef75d66920840beedaf9a37e241e9efae5ffdd930d0cba57ff7bacba6917ff75ffdcb2615ffde934b25924d33ebac2c967eba690b2612c9a6157fdd7592bacba69375d6bbebacba691e698877ff7d7ddff9ae59ef8934c9a1ba4b3cee691afba30d0cd2c95ffdf0a20 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer18 : Refuted 240565639643283937 16385 :=
  check25 _ _ 0x3b6ba2c9d57d57ff7d57d57ff7ddaebedf7d7db3b6ba2c95ffde61355f55ffdd92755f55ffdf55f55ffde9dd6efa699366f6c5ffde69a69a6dd7592efa698649364117ff70fb6ba5ffdd7ff7f7cb17ff75ffde79a41195ffde9e9a6669b75d64bbe9a61990424b3feefa5ffdcd5ffde9eda64bd7fdfcf55ff75ba6925ffdc3fbbe97ff75ffdd7ff7843a57ff75ffdfbe9a61924ddd66775d624d65824defa692dd6e9a5ffde9eda659dd759963be9a489fbbe97ff70cb3c2864c3a6098615ffde95ffde9861dd7592efa6986493669ba69864936486487a69866424b3e02c99a41375d664bdd7a59252582b2413c9a413a0fc0fa082dfffa19375d6ea4dfffa06262c9658904efa65824b0fbe92098eba92069e612c17ff767086924d67be9a6493585bbe9add758935261261224b3d8dd749663c63adfffbbe9261a790d57d57ff72c95ffdd7ff75ff9e4f7cb17ff7a59357ff76495ffdcd64d24b0ff9e4ff79e693be9a61924b0fafb5f7cb37599dd75893775d6f7cb1960937cb3beece9a482c3afb5f7cb3df3a69867df2c2c9a618592c937f9d92c936c920c292c937cb192d924df2c61658b24df2c490d57d57ff710c0d7ff75ffde9357ff7a4b87b6ba5ffdfb6ba5ffdcb0cf5ffdd7ff7a4d857ff75ffdcd2c30fafb5f7cb0c0f75d6ebff83e9a79934b3d9f2c34c5d6ffee9a78906c9ac9a699a4820b7ffeaa62c9a6686c9a4fa0b26b2662c992f90b26fac9be241bbbaa69045ffde690465990424befaa992698669219199092e04a62596375d64a413be92eba9206bbeaaa49658dd759261261224befa612690a4befaaa1efa5ffdcb0d2e9a67a68b24108a (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer19 : Refuted 241691767116401889 2147483649 :=
  check25 _ _ 0x3c32a32eb2c45987eea1b2eaa28ec8678628eae98df544d2596f28a393df0caaeaa28fcb8c64934fbaaebabaa8a3bacaa28f2abb8628eaebdcbeebbf3eebbaaeb2444965baa28fdf2aba4ca28f2f95f6cb2ab8eaa28eeb228e98a3869f2abac92eb24bac93555164934ff7caaeb196ea65bca28cf399649aa28cf34c12efba32eb218ccbacabeeccbacfbafbafbaefeebb575de7fbafbafae3aeb0c349a618c34518c32596fcbac5759d12610fc321f2c3230feb2e3ae321bac3230e18c34630d924d3facaeaa18ea8ea8c965b8f28e3aae3aa8e38d924d3e208e595d7df22aaeb2457db2ab8eb0e304595d779d92698630ecbac30e8e38cc3a20aeb0c12e8e208c1220baf9edd55bdf2abac9279fcaaeb24deeb24259455decb1530458cbac5992698630e7649a619e30f74612594630d5aa38d58825d863eabaeeaebacb08a3869b0c3496196eae9babaee28e7ddbd556d947ac22849615458f2c311b2a46e398bac31161124d3e2cb0349658551aae46c44c3ae451ebe7bacb0349658eb2c0d2596159cd25963734964d259dd5457418caaebb6196ea8a3aa28ecf3d8a39f7d5545962caae38fdf5551658aae3baf9eaa28d16589d96374555ea8a33cdf9e65bbbe7ae6ec555b17aae6d55cf78e32aebb8a38696db659b2ab8e34f66ab8eebe7996774555c9237f77dec304f77aa3882082bbef77f7747e43ddfedfefac33ddfe248fe16d1851451b8e3e145144c391ebe7a14573db64f35e5c9851f89fc1 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer20 : Refuted 241709218375928515 129 :=
  check25 _ _ 0x32ebcebffae8bb8beeaaeeaffeeb0fbaeaeaa2f3dfeaffeea4f759610dcfae8beeaa8baaa5d7eff75e38beeaa8baa91e9b63ef0cf0ce8afae38fba2fbaa8e324f758e19458e59d1eb0e9b451c32baa891d658630fa6e18c331c63ebaaeb2c3eeaaba2abaedb651461975efeff7ebb6d9ff731c617eb0e9b451eb0d7debef1cfbcfbcebb6d944c37aedb64df1c60abae31c60e3fac3a6d147ef1cebb6d947aa8afae38c36e38c34c718d6186171894547eff746a8a38cc71887aedb65171896743ef218c36e18c3658fbc73fddbff76585fef1cfae39bfae39960febff8f843dd7fee8630fafaeff75cf3a25d7eaa2bef1c6d963ffae3baa8a86165887aa8a9458e36588faa8a658a8a967fbc73ffba3cd7218c373fdd7faefae5cf38e865345ff78a33a59cc23affe8beeaa865ebffb2fbaabaffecbeeaa87effcf7593dd64eb2baa8bbabffba9249618c3fbaa96ba2fbaabeeaaf3dd695aa8a386593ef3d925d7bfbfdd7fbaa8d8e2fbaabeff7f3dd6936a8a386592193aa8a8aaffeb8e3fef3dd7eff7abeea486a8a38649678e2fbaa8f36a8a58630db6588630fef1cdf77178e37278630febb7fae5e39cf38cfbaa8512efba5bfdfffbaffeebc70db8e3faffeebff9b63ef0c3ffbbfbbc70c34ffbbeaadfcfaeff7effdfaa97ebebbfdd7df771730f38affeebe3bc70df1c30defaabffae34c38a87aaa1d6138a945a63ff7df7eaaddc30e2a138a967963eb2baadf7cb7deea97caacaa38fcaacaa86516aaa58e78bfefffba0c290393fdd7924f1c30db8e3f0f1cb8e30d925170ff79259d73c55cf16a9e29c50e78d73d73e7165860 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer21 : Refuted 256067809273972193 36028797018963969 :=
  check25 _ _ 0x132c32c38e14cc38f8e14cf2c93532c32c38e10e387afa98e10cb3ce3c934438f2c93698522cf34b24f2da493c522cf2c9a65ebea61961a494930cb3cea6195d4930cb3e924d30488f38934c10d3042698524c92c38e738f2c934b24d63ee9234b2698e134b2698e12690e98e1efcfba696ebef7cfaefba6925a1a498630cb3cee9a4968630cb3e924d304e92a61451461a492cf38f24d30486324b0d35c38e14d26bb34c13424d74d304f7ab8d304fbf58ba4937dd135968692530cb3ce5930cb3e924d304b8d3046bafb68920cb3cb24d88b3cd0cb30d269a124c92c38a39cd2682438a2349a090e28a2f3ee9a4964434d7349a682c38e288935df4d269a0b0e38befcd269a0b0e38a24d25a2ebeda99638e3e9a4960d35e377d8fefe34d25bafb6860a61a6197cfba6980e39cb24ded6f3ee9a6218c92c34d72c93698e1c57c619618e724b9e30d74d12c937be9a61d698f534fd47a6984d1fbfd3b5ba24d77df3ad1a6238712c34d1eba47edbee9a2c935759a8639e30d74d34fd4fefd3ebe5b649088e3cd4d1c49a619628e73c9371a618e2a61a718638914d7a618e277da618e2fbfd31a618e2ebed8f24d5d68e7eba9da8d19d74fd69afbf69af96d92a619e3c619674574cd3cd24bf4b2fefd32cbfb60c294d304f71c432cc349a68c524c92c38e2f7d97186096597ee9a63d2c34fdc51693f524258638bdc7dc71692f7124b0c2d675d347fd97ff65ffd8d24d3cb9e35d3ff60c90f55ffdb5841 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer22 : Refuted 9240425018132022371 268435457 :=
  check25 _ _ 0x34f1c32c9b49c6de695035c7361a6defae3be31af1b69e78e71e714530d35c73e5b4de7bad35c73d30cbb61e6924836d961b4d3c70c75d3478e71e6be7baf9c6196d349ad35c796d24d3d146d34f46d3494f9eeb5e55ed3493c70cb86b2c9849b6b271b79a5410b26126dc6de6926dc6de691042eba79ec40d3469871c29e78e9a869b71b69e4bc79ee1c69e7868ba4922de698870cbb79a449ae2e9248239ef9e3a1d7dede691262e9248dbe78baf1ae1c79a6b871e69a492070cb121a432c813eeb8c034d1c61951c653c32c922b269b78c69e7d104e71865e69b44acb5c73c32f9a4824d779e3aef8e71b79a78e71b79a54509b69539ef9e3afae53be3afb9c514cb3c75f7da68ade69b875f68ade69da6a6ba79ee1c709a2a79e3a6badbe7b1e69e3abb7da2da68aba6dc69e7d3c935dfb6dd7e7147e78d753fb6dd7b4d3fe78d747afe78d76924b0c22042c8c69e4da6df69e69b7d2c308b269126ba924822befa9a9248dbad8b0c2fa1c702c923b2c923ae8b0c2c42269e78f14da6894e78e71c368b69a2e7be9ae78e71c36db9c70f9eda2e7de78e71c0f24d769e4db7deb6fb9c38f0db65e71c71f9ec4f35dc7ef1d27cf39a61809b69e78e71b79a69e39eda6baa79e29869e71c36eb8da9869e71c3e7a1e69e7dfbaf79e2987de71c0f24d779b69e71a61a79c69869e71f9ea61f79c4f24d75d1f6f9ee7d24d757f9e35d7492c34d1a79a6df5347ad9347e4d1a79c38f3aef924f1c32ede695101c32e1e69fbaa79a61a79c70a61a791d72c34d1e39c6bc79a7be3abb8e875f7da21cb0c2da2e79c70c6986046b4502d74501cf4432f9a492494cf1c92c30a54500c2e69b49b4f269860379eebad35c73c70cbb492ebb6b878b6bc79a44871c38dbeeb8c6daf1a7920c (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer23 : Refuted 9304018674500399685 1125899906842625 :=
  check25 _ _ 0xf1d72c70f976c73cf70baa3ea2ebddc796dd65ab2cf1d74d32a3acb8d35cb1c3b79b6d1d759e73975daaefb9e6abadb075d67b975cf3dc107163c75e3acb8cb5c70f9747e6ee6db0775cf3de5d73cf700d71f973cf435c7f79ef08470e3afeb2eab05c73fde7bc218eb4c70cb288716ac75d35c7287acb0f9747aaeaadb0775cf3d283a83acbe5db1cf3dc30acb3dcf3d4fcf75ddc7965dcf3d4eb8eb2c31c510b0cf0d71f976c73cf7deeea8f2d64ca2d71c38dc7963c75caacb8d72c70f976efb9aaeb6ce5d73cf708202044078e00cb2031c48201d759e71d64811d204f3de481202042045c70e33c81032ebeec0e38600cb2880c7144bbd75c1d75832ca2031c511e70810813df3e22013cb2e8040e30cbae01032c82aaeb975cf3d73cf470cbae1e5d73cf4b288e5d73cf7cd57acf2c314477cf5df3dae382ea832c877cf431c4204204e7df0812baaef84bace7df0810813d75c7bcf7728b0cbae3860f3ddcb2888eb2ddf3dd7710f2ca2051031d759cf3d73cf6a2e382eaab2c873cf5cf3dacb1c4f3ddfcf772eb8e183cf772ca22a2eb77cf75dc4aab8e182b2cf3cb288acb73cf451075c420412eaab8c8107aca2c34ede5ce5d73cf504b0f79eeea8f2eb8e1c171c52eb84bae386b2cf1d74fcd575c716ef9d71e8451d7592f792ebedef3ebababa4d3487faae8b0c18081202042042040c75f783df3d75c7881081081031d75bd75c78810812baae204e7df3edd6f87f8b0c1d90b2e9ac9acba65c73c70cb288b26b2e98b3cb0d65c714411efbcb2ef79ec40cbac40cb20aa9cf3d4171cf2ca2171c510810810bac410b5c70e3b2e9971c52eb863babaaa2e30c1822 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer24 : Refuted 9304018691680268805 16385 :=
  check25 _ _ 0xd965d35c70f977977cf485d6d8b0e3af977977cf5df3d4f6df65be593ecbae30c71174d71c377cf431d777cf438e182b8d71c377cf5df3dd960d3490ef9b7977ee5df3de5de5df3d14477cf705c3eeb86077cf704d241df3d2175b677cf44860490e5de5df3d22377cf5df3d8458c477cf6377cf63860fb6592fb659213ed964a0136df78174f0863dd74f65934900e38c413de7baa387b823efbd96490acbebed9df3d17afb677cf45121812404137fb65924eb8fed96493863812403113db7de0da05924171cf1202031c4104e7df21f7c80480483d75c4bdf3d75c404e7df04afbe845f7dbdf3beb7da0f7cefadf643e8c34d28c31c51378c31c51368c34d2876837d924101200c75d67b977977cf5df3d8c359715df3d77cf571c4f7b4c35971c513df16dbeebdef7d964930d65c71445971c51070e3aea77cf70e6b1c3861f79ec70e387df16dbeea1f79ec70e18ebaa077cf70f79ef6fbaf79ec38eba875ebab65aba978c34d241df3d77cf7758711df3d8ddf3d8d65c71445971c513de7bae177cf6377cf63876fbaf79eeb830863e7bafbaf65924208205d34d34908165d01c32fbe6de5dfb977cf4828517bae186a8e1eeb2f75971473f9ae177cf63879eeb2fbaf75971c5176fba16ba8af7cf5d73adbed9759e4c7f9678b0c1104f7cb048ebaacaa0b2aa875d6a978c34d2404f7c5b6810facabea93f8306e237da677cf77da64c3eeb8e181df3ddf69b6dd78c34d24230d34beda30d34beda04d3817fb64d749059df3d161837de05d2dd74238e08d00c7df69bbae38775c51f65d64d35870c1106 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer25 : Refuted 9308267738096480781 4398046511105 :=
  check25 _ _ 0xf3de5ade79b63c63c69c723cb511e78e1c7de5a18e3cb6dce7df34d3469b2cf386de79b65d76cb3d73c68f73c69c72289d718b18f1c63c723cf79234db718f1e718f1c8f79c7cf6df79a618fcf792373c79da6cb3ce3c71b7d369a29e6d869c7e699e6d869c7879a279b61a71f9a469c7a7dec69c7f79879a681a71e1a61a639e1a68da618e1a71cf2db6929e6d869c7879a289879e3a2984b6fba29f3de714463c718f1cb6d2f2d87de51451476dc63c79fde51c52f79a618d13c79d16cb3ce3c7191da6890db73c79f9a699a7df6879a0f9c717cf795cf1571771479f43c71769b6dc51e7e71e698638b9a618e2e6986389a6cb3ce8e7e69a368a689769b2cf8e71c6108f7c9b6f882073cb6fde7b3c63c69c72081cf2db691f7c9b6f873cb6c73cb6d1f79ec72fde473cb6e1c511a71d2690f7cdf6fa71c5f79edb3e71c56a669a1c613a237dbdf3e477dbdf3e4085e71c64519c71904101cf3873a73c7177dbdf3ef3e9c738610f1c6d363c7191d903c71761841104079e6bbd9b6f872fde7b1a71c72db6b7f7cfa71c73ceda79ae1e33c61fde71f3df79a71a696baa691cf3a98e79ae879f7c69b2cf386de79b63c63c69c7a1718b18f1e280b6fcf79e69a11e689c717de76dcf1e78d1da73c7146da68bdf26dbe17de7b6d19c715aeb7dbdf3e1473ceda79aef79c479e3da68e2edae8e9aee5aea6ba8a610669c7a6183dee98606daf7b8db87de714669c749a4298179c73d14671cf41040718ea60f7ba6181b1a71cff79edbe714469c73d02e71ce3ce9c715b5e71c568f9cf1c52cb2c738611b4671c56851c638f3c714ba5a18ea4b84120a (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer26 : Refuted 9308267738096481797 524289 :=
  check25 _ _ 0x8e738f1c6fb68f61e79a39ce3c71b68f61e79871879e6a799aef7c9b6fba48e3c7d879e6a3cb768879e3869f794639ce3c71beda3d879e6879a639ce3c71beda3d879e6f2dfb69a78e1efde688e738f1c6da3d879e6879a471879e6a7dec71879e6f791e79bcf6def19e387def9a683ce9e6b9cf7c869a26dbee9a4a39ce3c71beda3d879e6f2d9e1fbaf3de6838f1f61e798e3c7d879e6f3da7eda6a3eda6f3d38f1c6fb69a8a68da68a61e78e11e79beebb1e79879e6a2977cf79c5123edbeba6f2d8e1f79a3de69e7df39a48e69a08a618c6ba69fe9b6de73c61d71bedbeba6f3de698631ae9be9b6de73c61fcfae3868e738f1ee38f1c6886fb68f61e7992f3eb8e1a39ce3c7b8e3c71a21beda3d879e6450f79a769e68e79bda7bdbe6bde69da79b9c51f79a67fb69bde699f69a39e6a79f36fba4ad9e3869f79451f79a69e7bdbee9a4bde69e71451451da6dbcfae38ffba692e71451a618f6ba69c717eba616e9a18e79bedb73c51d7db75fee9a4b9c51db75fee9a4b9c513ce47ee9a4b9c513e39d71d24519feda6184e68f79e69a36fba692fbaf3de79a684479c79e3f3ee9a4bde7de713c79e3446da68b9a36df6df69a23c61d71e78fee9a4bde51c52f79a76de91875e18109aef7c9b6fba6901cf2fcdbef3db7de63869a1ae61a473cb210f36fbadbef3db63869a08f69e7bdbe6872cbfae38b3e39a71c59c7169e7beceee39c79f6986139a686873cbe7b2fbda688bef9a6181b4109f69869ae38f2e1e69e699f69869ae38f2c8fb69bde699ae38f2e6184da68b69a2208ba69c8e698678661848e69e3b8e3cbda68e2a638603cf2051279e18061c3f3de769e61a79a9f7bdbe6bcf799feda6f3de67da6da79bde7cdbee921a71c5fae9858858ee9a7fa6db71851d7f71f71fba692fba6929a78e33c61d7fba692e475e9876f9a1cb2c69c71671c5f79efbee69e32f9a616fef7cda79910c1 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer27 : Refuted 9312486495490817061 1125899906842625 :=
  check25 _ _ 0x8e73ae9973ce1a35e69c73ae9979a71c976d1831e78e1a7de708e73ae9973ce1a35e69c78e73ae9973ce1a35e69c7f69e5b4a39ceba65cf3868d79a71e61879861ddf699e36bb9a71e977de718e73ae9973ce1a35e69c78e73ae9973ce1a35e69c71871e78f19a71e78e1a7c77deda4a39ceba65cf3868d79a71ceba65e69c71839879e19a71ce1a69c76fc77de708e73ae9973ce1a35e69c78e73ae9973ce1a35e69c73869a71c63ae5c60c79e1b7ef1577de5b48eba65e69c7c1df6d76d3ae9979a71ddf6d6da48eba63ce9e6187c709861e61879861fbc5b6924861c39879e38669c76e69c7c70ee69c79a71fb6da492f1277de6924890f3868e73ae9835ee9975cf3868d79a71f090f3868e73ae9835ee9975cf3868d79a71d243de695e71f9c7de699d71ed9e3869f79c3ee71c171cf3aee71c218cf1e79a4f79a579c7f8eba31e793de699d71e79a38695e71e78f177d869efcf5d9d71fda79fbda79ed71cf3aef5d557de18cf1e79a46da492e71c29e7b6da4ae8e79b9c70a79edb692e71c29e7b6da4ae3839d71c6108439a48208e7df082031c63aef90e69208a618c81879c81831d7dfdf0ebbe1e71d7df7fae3a75c7184ba71a6d903aea8ea8ebaa3aeaa1f79a4920f5c73aea871842171c32061e7239a619e11c6123ba71a68929a71db77de709a71ddf796d249277de6927de70f79c70ba69e39a7f79f5d557dee9a78db6925c61c3bbe5f7dd71c31870e6da3e692571e30e71a68879e31e78db692f79c314bde69de91a6da91a68e284169a6bde6386924823df26bbe229e7b6beefeba39e6efeb8e9d71c6139a49fbbfbb1870feef9a6107a77de675c79e698eb869c7ba791df799d71e79a63ae1a71f126977defeb8e9d71e9f79ba79a46da4bdf0ebbe1e71d7dc6926dbdc7dc7bef9c5b6921870c79e38e6dad6da4b99b6a616beefbec79e3fb9a61ea63ae1a71f08a0 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer28 : Refuted 9312486512670685221 2049 :=
  check25 _ _ 0xbbeea977de46fae1ae9e62361bebb61ae9e6ba7988226baadaefbaa7de7bba7992a79f3977d1ae1ae9e62089aeab6bbee9a6eefbaba79b9c5df79ba79bdee6aaef9a4ae9e64bde63870c309aeab6bbeea9f79eee9e68718719aeab6bbeeb977dba799269b43edbeba3dae9e6ba79a387de70ba79bee9241df7923cfbaa5df79da79864b9c3ee92da798641043e426b8e77de6e986fb6dfd7555d2ba61925d08d24109a71cfbbeeae9e61e69e1fba77de70e5df6e9e6abee9276dc269e38524a1431f5277d439a71e7ce5df5af7caaefbad86a86faed86ba7988261a5df799e65f7ba69ee9e4879a49ba69ee9e49e692efbaa7de7b4a79a49e692efba69b77de6e9e477de679be9ae3ae9a4f5d5578e69c73f9a7eb9a6ddf793cefb6fae26769b9b9a499da6f9a4969b5cf1c6106df6fae9beba623afb6f5d557dc6ba69feba623de7177db7de69863fae99db61f79c36ba6fba4925d74b71ae9a7f79c314bde6986343afaedae917de49a7e71e69863fae3a9863a619e398613afb6dfafb6dc4ba69fedb7f5d56e9a4f5d5445d2ba69d25d0fae3beb8e42eb909841870e4fba77de709e492477de6927de709e492efba93de7b924bbee9a6fde709e4c24986fa6b8e5e71cff79c2e924c3d7555f7ba49a78d71870fde719a78f9efa69bb8e9c73c61e30f969b1cf269860fae1ae9e69aabbea7de7be5df6e9e69aabbee9afaedae9e677de679be9ae3979c73e68feba6f79c5df7de69c69c6969ba71a7e9ae3b1a71a579a39c73e1e5df7cbbee86fae1ae9e6277dbeba60c1a41fba9aea879e6a6107ee9ac3eea6baae71fba1e7992690a419aec26b9040742618e9e69ae3beea6baa9e693ee9a69a5c76a638613eea6baa93ee9a9ae9863a9a5a18e86020a (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer29 : Refuted 9313028141700365411 4503599627370497 :=
  check25 _ _ 0x1d4595530c75e1679879b69c3d8470e3e5de5d4595554534d37955530c75eb8e1ae1449679ae1e6da44b9e3b9b698438e15514de7557554c31d71c38d54c31d7c25b7debbe65b7d1d755d1d75434d166b86da49223859e6b879b69679879b691131d7de98470e34c7dfbe55753459ae1b69248684a49239efaa6db031cf39166da4922e6840c73ce459b692487bed99e61e6da7dae986b86b8470e396d74347be6b86da49849b7d2597630e30eda492396514d3b692480c75d596df5d1d78c34d1ef9649ae386b859e6b879b691147874555f9b694555f9b69c30e7bb69af03aeb1df6d979a618e2ef9679b69e6da6bf6de69862457554e6da47577e6da555f9eeda6bf6d979a618e2b9efb6536a6ba618d4d955d9453514b9478e3fed955c70c2204afbe9a7971cf3ae3ce649208ac9a6db218e2a6db070c25c73ceba924822befa3a92487ba7870c2f88269b4965755d7470c26420a9e7df2b0e35530c75e92431d7ae9459219248efaf8f64920eb99e5577dac9a6db031d7ae9459219e5577dac9a6d279a516492038e1959e69e61a6b8baf8f3ae77dae9b6c77dae9b628f9a61969ae58639576514e55571c30916498eb679a44919e61e6da531f7b9efa3ad9e69ebe3ce77dae9b6c77dae9e690e386590f3a9b6ce9ef9de7df2df7eda59075d5fa5907df69645e30d3fbdf09fb6964fbca79651b9e3a178e3c70e35558c34d578e3d58d30c75e1259e61e6da70f6d9611c38e1679879b695104535531d70e3aeda7ba79679b69ad13c70e2457554a796531f7a796475f9eeda6b4535c70e38ae7bed838e2a6db3a7be779f7cf65457554fb65d553ed870e3fbdf36b7ef3ce6985d5514c31d7c031d7920 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer30 : Refuted 9326561549992612525 72057594037927937 :=
  check25 _ _ 0xa4974945aa5d649748b6d3b5d35a2caa975925d22db4ea48b6d335d1935d34965304945926d3ba78926cb2a85d44d25936d649396d35df793542d25975925d26d348b6d3faa8e39e5f679532cf35c5d25b45975924cb4fb4cb3679567132cd77de56d3ef96534c2e36d9619678e2f79a96d3de536d649a5b496d71d34ff794db2ca5d25d25165d75925d26d3a0868b2922db4f469b2d22db4caaa868b29a2db4ed74d68b29d5ea49a2db4f088aa286cb2ad9628e7df08e72aaa2868b6d35cf28bc0aa2874d3cb6dd34f2e8a8a6a8a0a2db4d25865d24cb4fb2ea2936e39f76d35ca69b4d25864961a796d35258677de745d22db4f4c222aaa0b6d32aaa0d75c725b5c77de68e535d349650428b6ca5d349628b6e397d3cd7125b44cb6d45d34962aaa1a2ca4945923db68b29a2ca35d5d2594c222a8a14597a1d34f2e8a8a694592a28a8a68a2db4d14d25932fb49458b6d26d34524d128b3cdb524d128b3cd77de5349628b6d6530b8aa3de6859735d712594d305972aaa27edb4d4597de7e56534c0aaa8f79a2859471da8a4db2cf36d96859735d712594d305972aaa27a165302a8aa2597de72aa8a235df798e10742ca23d73e71c71b4d729a6d34961bd4d74d25b471413449b4d1f749fdb65f6385c07cefe96d71d34fedb2ca23b6d34935d6196504edb5d3463841101a8405ae964932d3eddf4b6d34f73658d3ee59e336d35df794dbeee77de5269b2caaa22db4cb6d35166d3de34fb2fb4d7de78ca2cf36d9e335df79ed459b4d7de7e7de4f36d961d3df7d2caaa2f749fdb6585cf3bee59e38a586a6ba29a49648b6d3c1251648b6d3a202a86d344b6db4d177de4aaa835d71c77de79e57594e5ba8a697f795b92db4d271b4d1f575b471429af566d34bc5d345aa9a5aa513a9a4bac10 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer31 : Refuted 9384806460756069433 274877906945 :=
  check25 _ _ 0xb6cf3b6ba3cc3ccb4d49ae8cb4d5d26f86baacf30d44f30d36d9618873cd36d8e136d34ce3cb24f3d3cdb618ebed2edaebaad1f6d96188fb4d27b6ba74f25d27d24db783cd27cb3cf4936d8cf3498659219618e28658638965c73ce8638ad8638bc92c89d5971cf96d34c20c1cf37cf4f3473cdc7aee386533cb0f30f32d36c90cb4d32d34f30dc4d963ecdb636e194cf2c93be0db6386533cb24e9ab6cf0cb4d36d8e194cf2c93734736d1e194cf2c917592b6cf1aefa3cc3ccb4d882347dcd1f7963ee58fb34f1d7ddbe3834f1d7dfa6920a58fb682b3c6baf8d1f73ed349f7c6bafac34c20cb4d08d3c75c24923ed34934c216d960bdf1aebeb4d59208d3ce34eb4f349f7c6bafbafad34e308592096482f0f349f0c20236db2e347dec6baf97496f5aebeb4d34f3bcb6cbad3ec3cc3713655d669aebb8e38ecf1aebe8cd3c75fa6925b68fdf1aebe8ddb4d30d3ce3cd323f25b6cba1b6cf3b6ba3cc3ccb4d89d3073cd92086232d3618e2f2c30eb4d3c75d652c36d8618e24475d4eab851f3d3cdb5186533cb2486286388d3c75d6865f2c92493a69234f1d7dfa6928e1c5146cf1aebe34f1d7454496dbdf3bebe692b4d31234f3bc48db6cb90edae8cb4db6cf0cb4debbae3891eab8ad3491cf37cf4f36d951f2d3cd24cf2c90d3c75f746d349b3c6baf9246d3495b6f7c6baf8934f3bcb6cb8f30d88db65f2c964f2c9228e3ebe496dbaf8f3adb2e8418e076d34f34c3ad34e3ceb4d24e3088e0de38605ccb4d3cfb4f34934c2078e18238605fa692492b4d24d30859146d34f34c39244cb4d3c78e1c5745449640934c38f3cd24730e3c785246d3494a1581086 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer32 : Refuted 9384806460756069465 2097153 :=
  check25 _ _ 0x25b4e3cd33ef25f0db6c38f37c36db21adbe3ee9234c36db3cebed9432d38f34cfbcbbc36db3cfba33c90db7ef2c8bed926feeab8e147b6bab2db3cb4f30d75afbaf2db3659afbaf2db3ef2cb65ae3c516beeadfbcb3a4a5b6cebed946beeadfbcb3c92cb62eab8e1451f3eeb6594f3eebcb2496b8e1c5145147cb36ebeb8e3f6594ae38714518e197cbacb4d27ebac26eb2196db3ef3d3c935df3d776594ebeb91f3d7765948e1c513ce4765948e1c513e5b5d354451b7ef2c30838f37c36db218ce3cdf0db6ceabfbcb2d96188e3cdf0db6c86336db3734c36db0db6cebbaf7c6d9618e2f3afb659438f37c36db3ef2cfbcb3aee3b65c4e3cdf0db6cf24b0db6138f37c36db3aeebb4e3cd33ef2cc618e247ebaceab9618a196eb2dfacf3d3cc35d36db1436db2585135d51433cb14b65863afb6ed86b33cb3bae3b658716d1f3d30d778961c5135dfba68db6cebb8ed971df7961c51bbcfb6f3dfb63cc35d38f37c36db145920baae2d9653ef2c3ecb4dfbcb0fb2d37aeeb8e244db7659438f37ef3d3cdb6544cf2c93aae2f3df3df2c90f30d7658f659436deab8ec30dc518fcf4c35d8601d6ebedfeb8e3ecb4d26c34d3c74beb8e3ecb4d25658e58d5bcb0c23afb7ebbae58638bafbaeeb9618e25a18cd3c71fcfb6ddb34f1c7fba696482ebbae388d3c71fcb244ac9168cd3c74968605fef3ebac865bacfacf3d3cc37ef0db6cdeef3e5be5acb6cf3db4f30d74db6c36db218fbb2db3cf4f30d77835dfba692f3afb7f3af963471fcfb7863eecbacf3edb76e18fb34f1c7fba69649796d38f34cfbc97c36db1496d38f34cfbc97c36db1141a41a41a490f2c32cb8e3c7fbcb3b6bab2e38f1ec308863f2c32cb8e3c769209a490b2d8e1b61b0c22d85a48296cb658e2b8e3c7f2c964b8e3c796180f248b6d6920ad86030d15afbaf2db3659afbab7ef2ce92f2db3afb650cb4d27ebac264265bacb7eb3cf4c24d771e9a4bed96536594b2d96be9a4bed965239633cc35d87afb732d349b4d34f1d232d3495a58e35a15dafbaf2db11141 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer33 : Refuted 9387354724963262177 140737488355329 :=
  check25 _ _ 0x34534d556f36f35574e3cd55d3d3e4fb8fb5d36daebce0869b8dbcd55d36f35574ce38e4f3efa4db6b3efad74c34f386085574f5d384da238d3ce1aebebbb6d55d3e18ebbe18213cd5d355535f789b6bce182386174c3ebb5d3ce39da6e36f35574dbcd55d355d35bcd55d33b4d3cf545d534d39537bed574de8dcd74db6b5d3055d34dcfbebdd3ce1820f7575735574f5d155d339bcd55d3f35d24e34f386bafae5574f5f24d57dc3ce39d55d339bcd55d3f35d24cd74f5d34d78f3dd5755d34f4d6fae8e734fd6e8e7d4f9cff349dd5dd5cf554138f34d535d5ebbd775d38d35d53b4d535d5d5754edd3ce38b8d3ce1aebebb45158baed74f8f345f5d145628f55f79d35d53b4d535d5d5754edd3ce3895d74dd38f4d74f3d51755d34fd35557d67faeebbd773bafbce1869bfbaed55f4d77ceed145678cedf38f78d574d3ee6db3cf5574c3095d743bafb8f34ce35f79f8f34faede79e769b9d7ba3cd35d4d55455d743bcf5754d357cd35355513d5d745f59feb8d3f3575d0eebeebbd77cee575d0e55d37aef5df33e78eebae69b6cfb8f5574c304da545d534d37a4db68dd3cefae18229f35d24d74d5755d374554129a53ce38938d45d574d35b5d30c2a5754d5f34d751544ddf38db5d30c1698214103083042042078534f02042074081575f6da78608a7cd74915504a74d535d58915d30c2a5b5d30d54414f34db6d55044f34db09b551044081081e3aef8608d57562095441075dd14f3cd55041174c20438eb8b05574f5d245574f38e2f74f3b6bafbeeb8d74c2e8bc934c30574d554d7df3eb8534c228e75574f5d245574f38e28b4d74f3d51755d34deb8d74c0f5349338e28945d574deb8534c30d3c575f6d5574e2d74934c304dbe3aef3d308a3ae0 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer34 : Refuted 9391858564842481185 2097153 :=
  check25 _ _ 0x18f3beb8acf1c3683edb2d8f38ebbceb1870da2db4536fb0fb6cbeb86bbe83edb2c69a26bbe98afb6cbf3ac3abbb6cb0c71a28baef38ab2c61c3ebb61a3cb6d3460edb2f8f29b7b6cb63ac3ab871a28a2efafbac38f3ae302eba691a68adf60338f22ebec38f20c3881b69871dac3edb2c71bb6cbf3ac3ab831a2edb2fae3b6cbedb2fafa68bae38f3bebebbb6cb8a6c3bada6cb3cb0c719680c8a0c3881b698e3ee20f1c538efae2bedb2db4dbefa0fb6cba7debeeb871aefa0ebedb2fee3c0db4d133b6cb33afbae3cedb2cc2eba6df7afbae1befa0fb6cb31c77b6cb31befa0fb6cb88cebeba66cb3cb0c7196fb86fbe83edb2cc714511efa2db69447df3beb80d3fbc75471823beb82faedbebeeb897ba6df7c61cefae0bebb6fb69b2c7ebb6fafae99663c714edc75a6dc513efae1c75c52671d594187adc75a6dc50b0faacb6fb63c63cefae11065ef7ee99472c307ba4b0c1e3cf7bdd8eb8c3ae3ae0bae9b6597afae2eba6d9650c71a688bae9b469a2e3cf60ef72e9965ef72e9965efafa5efae3c70c2eba6d338f3df7be8b6daf3ae18235efae18afb6cb6d3efae03edb2c36d10d1eb86da61b4d1ebeeb8f1c33b6cb33afbae3cedb2cc2eba6df5831c77bdcba6597afbae3ceb86da61c31a61c338f3dd56cdb4d1bb36d34669a669871d6cb3dc7530c7f7d9bd2c31f51bb6cb504eae89b4d1eae8adf5871debb6cbedbebeba68bc714ebeba6eeba6d9a58bcf7599b4d16cb3c71edf5871d1fc7165251fcf751913c771d714f756dc51bd514dd6dc51bd4b0c2596eeb69b2c305681658ce18237698e3c70c5861202042040432c811b4e02046cb2010c7ebeba68874d358719b2c74c3097 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer35 : Refuted 9392968650379842729 140737488355329 :=
  check25 _ _ 0xc9af38e93e9a4496996d745565be3a5d155925a6cbada65b5754d76996c6f306ba8a69d3455e1b6bae1855169b27ce3ae1855125a6cb3d34556932faed14db5f78a69db6ba35a4cb3e7551eeb9a76d95512db64f9cf9cff273fae273e73fa2db6984f2ebb4d7572edb6ba3cd9a7ae755169b6664dbe32e8facb248e9a25a65b455e9a25a65be9a25a65beb29864d16574544d167cc1aea21864d96dae3aec65d553aca2986e185516494da6cbada65b197454506e3cf594545756d945454965169b4d7dda65beb26996fcc1aea25d1554e9a25a65b1a69db6ba5d151b6ba455e1aeb55d445b64935b6baf306ba89b6bae9b6baca6e1aebcc1aea245b6493465d445927a89164919369b2cf13a6896996e66515755d945519365b6b8ebb98d1916494da6cbada65b9be6bce3a4fa69125a65b986e3cf515754556d35f79da65b9bacb8e996fbf38c3beb2c916494da6cbad5d535fcc17dd7ddaeb265155a65b9a789b6bae1ae9b64d6515786dae9b6ba9935d5e1ae916d924d1a645b64935b64935aeb28bce3a45924645927aca24da6cb3c29b8b229b86989992486996f8f2c5d1554eb25d15546996c69849b8b1a65be3c5d155a65b986e3cb1aeb29a2099619248538f046da7b8f02248684682ebeb8df4de2cd7d551f5b67ceb8e9b698f5545a6d9349238b1745551155924de2ce3cb1aeb28a6eb299924d186e3c575f44e2c64d9b8f2c99924d1b8f15d7d37d37de1aeb2882b7087aedbefae30c116494da6cbae1846997ddaeb2997dfae309dae97de7ebb6cbadbedb2eb9e68a185b64935b64937ae309a66d924d8b089369b2cfe3cb211a6998e30e3cb268bcc1aebebb8f2c649375f4df7ae3099924dd7d8ad8214da6cbebbae15f78a69e1f386dae8d4da6cb3f8f2c8a6ebebba69b378f2cd7db7861a6d99da6d36d96d33d3fae6d96d3b75ae69f53febb5b5547aef86ba3cd9a79f861a6d967eb9b64db67b9a6cfacb241 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer36 : Refuted 9392980234291656745 2049 :=
  check25 _ _ 0x73df2d86597ebaafb88b2e88f7d1928b8aa2eb2d7db56f3dd72a6d8655d619cf7cd7db75b61948e2acbaedbf6dd6d865e2a8b2ea2cba22d865e22cba8b2ebcf61975dd7b6197ac92586f7ccbafb28b2eaab8e8b2e88b619788b2ea2aba23db75b61962eb2496188975dc88bac925971cfbaa8b2ea4597d5df3db78cbaca293dd6585758673df2d3aea92ca28e1597de1f2df75978faeabee3eaa2cba209baa8b2ea196df7c8bacb8ab2edcb5cf7cab2ead86591bbaa8b2ea1d6492497cf6d93aabaca28e4961a498b2ead8648b2ea197df32ebeca2cbaaae3a2cba865f77b619648658bac925971cf6fdd77f75ddb5e2eb24bdb52869256cbb86926aba2cba3cecbbf77cbbf75ddb5fdb635e1a498b2e8f1c6111cbeabaedb461a49aba6e1249f7c26aeb826227eeb2c2ae9b84926227eeb2257246592472c164b0c3aaaeb865923b0c17eb25d64873d0b6197df32eae586e3acad864e3acbafb8eb2f7ccbabad86590e58e184f7cbb28a28a2586132184eaa472c164b04b04863a2492eaa43dd7db63f75a6d86520af38baa8b2eadf7c8bac9189cb7df38ab2ebb6e2cba4514961bafbaaae39147ac92586f75dfac925971cfe3ac9147afaef75dd71d25863a2eaa2bcf69ca3cbb77cf6da72ef28a36d2586aae3bac925865971cf8d618e8baa8ab5bd473ea2a586eaa2cba241a63a638d6184a63a63841101101eaaa638c6592a90ac9e3a6f8ebb975ddb5d6dd786924927eeb24beb8e5971fac923e58636e1a4927eeb226ee3aa87eb2eaa3e26e5d77975ddb5d6869249fae3ce975ddb5e1a493c71b2aa94a98ea887aa91ab282 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer37 : Refuted 9392984078268577481 140737488355329 :=
  check25 _ _ 0xf758f58657577579755455e5d55cbe57d97d5d575cf3ae0871d15d5e5d5575797554e38e575f7c55d735f7c4b2c32eb8608975552cb855c23873ce32ebeb9c74575797555d5e5d55757975572e9b2dd5e5d5539d5e5d55e32ecb2cecbb2fdf7dfbaedb2fc2f55d575c4b2c12cb06cb2f5f7c2f2eb86083f8eb2757575957d5539c7757575693baca28e1f55d6593873ce32ebeb97d5539c7757575693baca28e1f55d6591d5d5d655f5578cbb757572eb2ebbeb28a387d5759646cb3f8eb2faefbcf75ba3ebeba194b2fcf758e36cb8653dd5dd5cf545125d553bafa5d55a75963eb23a5863e3a73cfbef38c38fbacae8a5d559777555bac8e5575b8e9cf3efbce30e3eeb2b9297554e975572e3b2ce9618e58f8ee58636cbf38c3ce306cb2f8eb288e5575b8ed55d62fce30f38c1b2cbe3ac923c24baca3a786085975565d54baca28e1a5d5d51448e9ca2c92095d55755d5574475d4821020b8f3de18205d75905135ca2c920a5b78215d555f7eb2a61e18223155d555f7eb289c7559215dd5458c4a635f75f75f7eb28e2df7dfac920b8608175d64144175c920a59f8eb2d5547afaee3acb5551cba6f55512cffaed6e94bd653d75cf5455d545754577cf75165b5d551755155d555f7d459675f79feba9b7aca2fae9e38e36cb3cf3f5b6796104be1823b8cbee3efbd658dd5d51448cbefba4be3beb28e22fb8cbe3beb2482d5544befbd655d51759698e106bc2e8b088fc2277cf62925b708b09259ed9cfd6d9e58708a1ae0 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer38 : Refuted 9392984112627791561 140737488355329 :=
  check25 _ _ 0x6d7c924dd9757754d7565d535d5cbe57d97d5d575cf3ae0871d9754d7565d535d538e395d7df1575cd7df12cb0cbae182135d54b2e15708e1cf38cbafaef5d4d7578638eb275ceb8238608e3cf51e18215d554d7de175ceb860817596771d9754d7565d53d575536cb9754d754ecbb4974cb2ce4cbf7d4db2fc2f55d575c4b2c136cb2f5f7c2f2eb86083dd5d54955d3d655574cec925574d25d34974e93a1f55d6593873ce32ebebb249393cf515755535f7d649675574cec925574d25d34974e93a1f55d659135d5d65cbbcbaee15759644974db2cfc924fcd535e7fae2cfd693a1ebefbcf75ba93a14db2cbf3dd4f9e5b9d74f3d754513dd65d5757acb55d53a5d53d575755d5f38c136fbf38eb28b873ce32ebeb935d5f30e3a8bcf515754d55f7175967d5754e9754f55d5d5757ce30ef8eb28b55d5eb2e3bf38c3beb28b55515574db2cf556eb2fbce30fbacaecb29672cbe3ac8f9e76d55db5cf4d20924535d5a786085574d55d3921a515d51444d7569f38c29e3aca24d2095d55755d557447534821020b8f3de18205d75905105d5348296d2c5d65a525d32cb2fc55d70bf7ccbae182174dc608cbaed59694974e9855d659359525d36cb5d36f2ebbecbefdef595d5d5144d65a75961a78eb28bacb55515574db2d74dbe3aefb2fbeb26d74d20ab9f8eb25f79e93bafaed67961fae9675f55574934693936cbd6584bd5549344f5e7fae2cfd6ed4f9e574f3d75454935e98575454d1751e3cf53461165b7bd65a61ef55524d1ef5957545ac1c22ebec2e897df0c24967ba79618a25d36cbc213e2870c15778f3dc24865b625d36cbebbc21ae0 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer39 : Refuted 9392984490538253353 4503599627370497 :=
  check25 _ _ 0xe1c61a18eba638b2ef26ba6ba5573cebbaae388f5c71a4b8e7555c7ef2ef26ba8869ae5cf3871a38b2ef26ba6ba5573cebbaae388f5c71a4c9ae9755db469a41a493aca49a28e11a4eb29268a3ebbae92481a18eba5ae9d5d53871bb6b875754e1c66ba55dedaeb8b5ae9ae869a28e11a68a3ebbae9248a6b6d286b6d2ae92481a6ae389aa4923beb2c23ae9c9ae8e1c6c9ae899a287baed74e1c6c9ae8e1c6c9ae8e1c6c9aeb26baeb21a68e68faeeba7d70e1c6c9ae8e1c6c9aead75db668a1862c9bc9aebdb726baeb21a68a385d7268a375cebbae924846bb5d751b5d76ba4922ba492061d755498e9861f71875f79a28e1eeba4922ba5c7668a385deebb69248f5d5dd5fbae92485753a18eba7b6b88baca6387deba5c77d7575756becb0ca29b26ba6bebb2c0ec9aeb2c155c73871d5d4675756d863ae9ef2ef26ba923ae9c9ae9413053bebeeb25571cf3ae9a4efacb091b93a6bbeb275ce9a5d5512f7a692692575efacb2c0eba49ada61a6b8e675c8d7554f638d5d62caec2499552ebb05543b05575541ce1c75751821a45d544692ba496ba5d545aeaba498bacb01a4cb0ac69a4afacb0a70c329268a38514519a28faeeba6df5d72d76ba49add7298a38618461d74555061d7deba4976da49f7da628e1ae926385157505c73bae924870718410eb9aebe13dfbde9a4bef6b8e2f7d3971c6097551ae927ef7dfbda628e107cedae926baebb8eba7b6baedaebb6baae9f5cebb8d26baf4e1c6b7d49a6daebbae375caedadd72985d769857554187dddf7df69857a61575a63eb21a6ca6ca65d55329a657589cfbdfbdfbda61f7dfbacbeb871a68bcafb4bb6ba90e1c6c20 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer40 : Refuted 9392984628043198509 4398046511105 :=
  check25 _ _ 0x3c719cf7c3f5f6d3eda61961f7597597cf63d65869f7597b4963971cf2c8d6da6197df3db75b6195cf7ef7ef6d961a7dfbbf7cf9bfbce30c925865971cf2c9229865ecb869221a485bdb658692485c7ec86c824b3e5de92481d2a4921618eb8f1c6d6df7c961f75f6d95df3da6dd658e3f6d8e1a75963eedd658636c73cb248f6d969b65f7cc075c7192f6d95cf78f6d946592d65846592f6da7df38c1b1964873cb248ca272d73df21965b7d73df8f24bf7cb6196473cf619619565c786591b86924b3cebadf7cd6d91cf7cb65f3db4f2c9a75925863f7cc2d964b64b6590b3c75d64b28bdd77b97fbce30cae4b289624bca2b8ef75dee5c92cfca21c613045cf7cfbdf3efbce30c302cfc063ae73df21d7db65449a759618fdf09a759618fdb65cb08bdf3e3ceba587db65ca2b9724b3c7b8e196490a619698655973d61adf7cb6191cf7c865b7df2d86473df2197dded86592197de32b619644965c73ce1ce184478c164b04b0486390b6195b5cf8493c94895893c7184249c095d64902fdb75b6194829173df3e18eb9cb7df114b289118e3cb2bdb4638af6da463aef6da52ca28ae3971cf28b26918eb92ca388638f2cad4eb8b2a5841ecb248e32eed865938cb2c96c87184fbbe3bcb8c38196c9243be32e323cb278cb296107a8c88c71841298e3c164a940440bee98e984b06bc3df2d964fbce17592cb0c302cfc305863aeb64cb0c30c1618e249c0b28eb8eba93ae96518ea652ca878cad964ef8cb0c89a75961eb5964cb0a63a612eb8a0 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer41 : Refuted 9392992874380406829 274877906945 :=
  check25 _ _ 0xb7df38cba8495891cf2c458ff5b3e124b8492c473df38cbafa5b7d13cd65b7d96df7ce12cbaedb975f61a492ca1165c7cbaedb86924b3ceb875fcf753c9f3db473cb3c9a6158e3c75dcf7ce32eb8f7ce32ebb6cacba6f8cba2a16e12a9272ebb6f8cba38a86925b2565a92571cf2c493df6d2473cbf491cf2c411df3db4a3cb26911c11de3cf6df759618c73cb73df38c073cbf75dcb3c75d64bbe3aca2f384b8cba86596df72ecb5873bafaeb7df3cf69d658faca2e32ebdf32eaeb619328b8cba865e32ead864e32ea197dded86592196196486593ac925971cf9639635971cf4971cfeb28a5b7db8e932ebafaecba86591beae86493afae86592493eeb24965c73e58636d65c73cfeb288b2b8cba87593ebaefae925bbcf6de32ea3faef75ba4961a7db63869b69eb28b2eb59646f2ebb6fafaed658636faca2d659165c7ebe3ae1faca23cb248461964efa86593ce3047afbafbce30c30c0b3ceb91ef8eb2269d65863961f38cb08b8ea196486590b3c75d65baf8f3ae9619618cb3c75d6ca249046d96447af8f3aeeb8b7df11eb28bcb6d964ebe3cebbdb69eb28ae8a23cb278cba8fcf6da7af8f3aeeb28e2d4eba4961077dcb28b248207225df7c37487950de59652c91c78e58419c73cbf38eb2f492fafbeebef381d7592fbacb0f3824b2b2c32c32c0b3ceba33ae24eba9d4eba5877cb09471e39619c75d64b2e892571cf2e41cf2e2812cb09618162b2c258603b2ecb39259b5fac9258b38a5962c920fcb096180ff75ddb5cf2ca2c9207f75dd75b8c164892cf24b2b8c0e4892cfe301d049628e38e2c93cb24795694e947841106 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer42 : Refuted 9393001709110830793 2097153 :=
  check25 _ _ 0x2b6cb4bac9ceb8b8ce2cf3ae0ce2cf2486be3a921acc3cb6ec38ce2cf30eb249131ceb8f27f24e8f2eb8454d2e12eb2b3ce9838cb3c71deb8bacf124fae2eb3c865152eb2e2cf78b1c77a4b2e92cacf1d2dbc92464845efac924fa4b286517eb3ce92c9d71115116cf3bcbae18493865178f1d73afae7524d146b4db2cf85b2cf9453a47524d1925178f2c308738338b3ceb2eb8338b3cf30ef8ea2738338b3ceb2e2cf3cc38ea2f30f30925869ae2cb8ebb921afaca2ea230e3cb6d347ae0ce2cf3cc3be3a8a4eb28a19453aeb38b3dadb2ecf2cf3ce30ef8eb288cf1c756eeb2f8b3c46486517ce30865178eb2c8cf1c76195c74b6f8b3c453482decf52eb2df7f7c73ceb860eb0c22cf78f2cdf7dfce30ef8eb2893c920a1e18b0c23aca2872482975593865dfac965bceb861be184d34ce4fcb0c216865df7dfce30ef8eb28bac8b6d3f38c38eb25934825eefbae3c493e3ac8b6f249149345b2cf3ae493478f2c878eb29cbae1ebb3cb6e1eb2493465938eb2fb8f4ebbdf2ce3cf672eba61964eb863ae18964e25b24f1c778f78eb2df7ddb2cf3aee3df2c921925d4ba65dfac963aee3cb169649642db4d7cbafae7524d1e3cb3afae7524d146b4db2cf3a594ed524d1e3c97df3575c7134ce5ccbbeeb8f05112eb2e2cf324f2ebbc9330e3cba7ae3cdf8eb2f2c925e3c3aeb38b3db3d2eba78f77e3cf67bbcb24961eb863ae1896196196138cb2c961f1c76cf4e338f2cdf7b3d38ce3cb37df7c924dbcbaef7df24936ecb9c30e3cbae9878eb2f2c92197533cb25df0eb25965a587aca584b6d35fbacbef8eb273ae2e338b3c46b6cb4bac9ceb8b8ce2cf0506117ce3acb0f38eb2c3c71db3c761145b3c17beb8f1d718f38eb2c3ae3c718cb07189754fce3acb04fae3c7185d384b6d3945eb24f2f1c753cb2975eb25935d2450 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer43 : Refuted 9394110390426688045 4398046511105 :=
  check25 _ _ 0x161c673df076da49b4875d377df174dbf1d7181974d229a4875d3f7c4974e41c69ae6921d74da4875d3f6d8525d39071a689b4875d373df8d77d4974d25971c699b4875d36d21d74f87171cf35df3da6377df125d34965c71a68875d3f7ce26ba68bd9ae9a235d7269a24db4d26985871ad77df1b6dd34f1c65925875d328873df125d399cf7c4875d3b5d35cf7c49b4875d391849a2925d399cf7eb5d3525d373df3cb4d77d6db6926d25d39a4b925d39ad74d73df1b6da49b4974e691cf7c4974d25d391873c4974d871d4d71cf35df3db698638a66d868a9ae9a288a4d76925a2f6d71d34f61a2935c718461cb5cf7c5d35931875d25d161268a4c75dcf7e5971fdf125d34645d34525971c69ae4c75e35971dcf7c4974d19174d14965c71a68861d78cf37cf6973df135861d71875fdb6961268a8fdf3e73ef6da524d78fdb694965c71a6b931d7f6d90f37cf6da525971c699cf7c4c75e38a10634fb5921d74e371a6081d74da608f6da53ee64dbee44974e66921d25d38648d25d3864f6da694d74d25a94d71c61234fbf69ee94974d11875d36dcf7c4d61875e31875e9841afbefef0d75c608efb907184ed25d3469841101e0405aea4f305d71c691849a2a473df3ef7cf38c125971c6926b875d3f6da5268af7cfbdb694965c71a6ba1efce30f6da7ba694965c71a69136c75d38e986bec71a69298786ba8a044a4469ae4469a246da6bba288d75c89b29aad888a6a25e61968875d3ad2478612e90 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer44 : Refuted 9456581222574198481 4503599627370497 :=
  check25 _ _ 0x25b4ebac74f38c95db2d34cb4ebac74f38c15db2d34c3ae74c14db6c30d0dae996eb8e1c0ebac76cb4d96d3aeb1d3ce32576cb4d5ecba1afbea1acd7596d250eb9db4db5d36d96b8f1e9b6ad74de9b6ad74d74536d0dbae3870f9d34596b8e1c7074d3cebab8e1c708653cdb6ca0eb9db4df8eba536da3aedbb5d36db285eda1b692594523871c12594ba5b6c8e1c70496523871c12594b8e16d74d3083aeb1db2d36c30db0c35bee3b65c4ebac76cb4d3aeb1db2d3775943aeb1db2d34ebac76cb4d305b0db61c0ebac76cb4d96d3aeb1d3ce32576cb4d5d43aeb1db2d3706fbadbacebac76cb4d6fbad75943aeb0f3adb0c371c2c30db0c36c30ddf15d651430d16c36d9618c3b2d354b2d365870c2cbbe9618ebefbeeb8ed961c70ea5863afb961c70c0d7596dab2d35bee3b65c6cb4ddce32cb4db2d377decbbee8d7596fbae330d14db65871c173aeb1db2d3545920bd6ba3aef8db4d77df7eb8eb5d34c23be8ebbe36d35df7dfbaf5b6920aeb6d69208cb3c3dd34eba634c20e98eba63ae9a18c36920ad84d308b616920a5badb5a48232c90e32cb4d38cb2d3775acfa18fb863ecd65b6bb3aef8d35df7df7eebd6da4ad69232cf0e99a4ad85a4a5b5a48cb2496d3aeb1d3ce32576cb4dc25b4ebac74f38c95db2d3544143aeb1db2d3703aeb1db2d3706fbae36eb4965033aeb3069b65df70bacb65b2d49651d30d16ef9df7d74d14c345b3c94eba636d9630dd36516d32c92c30dc7036d95beeb8e58d2594bbe77d32cf2332c9648419a665b69243e5a6f9659639634c2265969965ad9618c3fbe9beea635d65b6964829a30fe5be58c3458fe5a1076fae3ad74db6cb0eb8cb4dbada3eb8eb5d36db285eda1b6925946ba3aef8db4d77d328b3cc77c576da49650c34536d96bad76da4965239638ccb3c866f969635a1dac3ae32d370920 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer45 : Refuted 9463893063826307593 16385 :=
  check25 _ _ 0xeebaa8a7bf3dd7da6d962efaa9caeaa25f6da6887bcfcf75b29b453e9af3adbefbf3dd69f6d96df5d73df3ab69af3adbef5b651f594796d73cb228a2d651473fbeaa861f758651473fdb69a08eebaa8a7bf3dd7da6d97acfacdbefd6fbadcb7baeaa29d6d947f75a6d966f75a6d97d87db6999ca3db69cdbee8a61ef3dfcf75b29b651473ed9451cf6fbe9beeda6bf2cb69a2a882efaaadaeaa29f35f61a6d96aa29f69b65c336fbf6befaaa886577db69efaaadaeaa29c35b651473e9b655bdd69b65f6da56eebaa8a75b651473ed9451cfb7d77db3c71443beaa97db691fdb695aaa3db69aa8f6da561cfedb64fb7d77db3c714aa8a4fa22efaaada9beebf7cb6ceabaa8a4f1f5b65144f3db7cae9a2a1fbeaa8bbeaa3fbcf73fcf7577df2cb65ae8a61a68a8faf36736fb8baeebe9cf2ceaba68a8f1fbcf7f3dd6ca6d94507dd7db655a9a08f75a6d956aa20a922a0a5b48a2cd6df7ccdbee2a2aebef75a6d956f75a6d956514f7cabaf905aaa3db69594f7cabafbed6d945129a2a5bafbdd6cb65ae8a61fbdd69b65141a6822a882b7da2cf02b7d76cf3d75441d945504a6176574505c7bdb69f69b65c3dd69b65f5db3c714cdbee5f6da7d87db69f5db3c714f68f6da75b65144b29f3db7dd6cb68b6986bcd9cdbefdd69b65141eaba2ba2ba28768f1c510a2ba28768f1c52ba28b65144a22ebad7aa2cb65ae8a61ae8a28b65141aabcd9cdbec5f3dd69f6d948ae8f6da45f3dd7da6d9422820bdf3ef9c510f9c525144fa986514173c228404050101165b6c0aba10101aae5bba6baa6f7df1c5aaa6822922aa08f75a6d9451fdd69b655a9b65ae8aa29bdb69d6d9451c71edf5df6cf1c594407a2a9bc716596f3dd5df7cb2d96ba298565bcf75b29b651c5042106 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer46 : Refuted 9465024045394515113 140737488355329 :=
  check25 _ _ 0x29459253e9a45a2596c965b5754d72596c6c1aea29a7d574d155925745564969b2cf4536d7de29935d59a79a79a75515f74e69db67a6da61345535a4cb2fef3dd775d3d554532db67a6da60f3669d92c923a68965b455e9a2596d368965beb29862596c65d15141bef3d651515d4965151525945a6d35f72596fac8965bc1aea25d1554e9a2596c69a769b657454e9b69155be9aa755d55116d924d69b6706ba8ba6da4db6baca66fa6a9c21a5aeb28a645b649346197554eb28a61865516494da6cb3c4e9a2596e62596e62e9459253e9a45a2596e61bef3d455d5155b4d7de72596e6eb25754d7c17dd7ddaeb245925a2596e69e26515535d5a5b64dd576515534559a64754d7561a516d924d1a664935924d6baca28b55d58691b28a25516494da6cb3c2995f6c8a655199b6666da62664920965b2596d5d7df2c5d1554eb25d15542596c6984995f6c2596c965b575f1164968965b986575f7cb1aeb29a20996192487915541226da782248684682ebeba92d3455a532dbefba574f55512fb6d9e9b6986692c92066ba65bed1554eb28a619926919925a6cb11ae996fb4d1561199269cb2649a6289925a6cb0ab85aeb01be6bacb09992462d92699a18515754556d35f79dae97de79e689aeb06c98616bacb04d75698516d924d9a66d924d8a286289545925369b2cf6bacb0b1aeb2c26649a592699a16bacac9a285b69e6bafae6ba65bed9261a666fb8a264969b2eb83a69b857de28669fa6dae9b6a93614da6cb3d5d7df2c862866ebebba6daa6169b2dbeeb6d96d36d96d33d3fae6d96d3ae69f53febb5ad544da6b9a7659fae2c907da6ca7df7dd55453f5b67a6da61936924834d1bda4434d1bda7df5aeb2a6208df6998df6282ca61f5b65b4f555166934906d (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer47 : Refuted 9465028619599088865 137438953473 :=
  check25 _ _ 0x59134965e3cd32a33eb8e34967afbc78934ca8eba434cfae3955feb8e0ea8a39de33eb8e649fae383aa28e1f9134967e59b259577ebebae34967acaeaa28d647eaae259faab8e35b459a7afaeb8967acaeaa28e1faabac8e78e1abeea39e385924dba39e38639e385e38cb9e3aa7bee9b6fe7965d545b451aaef9e38f34966410d25932ef9e3aeb0d25933eb8e8d644d25933afae3cceaef9e38cbac903fae3a339625957734964cfae38d25939efae39b2515576d65d544d25978f34c3ccfae3a30e7fae3a330d459a6efba33eb8eb8f38c6d164959755146eb0c34965e3cd30f33eb8e8c3863b8cb2432c93eeb2fba3aea955f7fbacbee8ebaa8e7649a7eeb2fba3aeaa38620b7fbdf96dcd38c13e58965138c115fbd396de3fbcf638ce7965f70d139e597259443572aaa5620b5eb0bac92e909658597eb2c165c9658630caeaa28e7eb0eb2c1b64c349a4c249658630caeaa28e1ba4bac90e7965d5dd75628e75975628e19e19e19ec30d259477eb2c3725961860e7965d5dc965547542e9116585574596228e7ebeb916588a38776d961157590f3639e3855d639e3855d64b27861795d4e32eb24b8e3cd3628e78a3a6185b5975518e764d659575248a69aaef9e38c129a43aa20820aeb2925961946c40240d45960db1e38db0cb19a4d248b6e90c93acaeaa28c30feb8e0ce7965f70e39ee92eb2439e59756339e5b75d59db6e7651dfacaeaa28ce7965d50f76d9551d6eb248e76db9d99ec30d55564c37526a8a30d944db2ca4d26d841 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer48 : Refuted 9465046070051212515 17592186044417 :=
  check25 _ _ 0x278a58a18f54635913496449565d134965644d259125575f4d25910455758411924d3ce7aacbafbc5578a39d92628e1dd5d57de759e38f349a57de78728a362acbaedb632e9b6f56ce7965d54628e1a628e1a5b5d545b45b4565d545e38f349644922cba87aca28f59575758a18e1d64ab2eb59646e19355516588a18e557d8a18d5d65d618e2aa2cbaedb975d554596155d645960f39e459632ebef23a61d6593597595678e3cd34d7b2ebef359646f5551fbc649232e9744d259d655d5d7544d2598759245f79259e459e38f351649a649618c334966557d349655d7dd655f79d9269f759618c33a18c37b28630fafbceea875964fbcd6593df35964fbceb2f259e586388210455759ecbaf84cba8e2a841155d678464934f391658cbaf91658ea38aa4596116583cea9964e248caade79618c38630e18c3ebe3f79cf8630ce8e33aa882bbac35964d64259625d62cb09752596375d664934f39e632ebef2193ef3cf0967c5fc975551632ebe63a8e2a8967555161924d3d544eb90a4da696d75516583693492293633620880a5a5544d950b55d55d7d2596fbeb2c3afbccb0eaaebe3cebaaebef278e38ceaae8bef3597ef239638ceba1a653658cd88da6586d9208c964f59e8a18cf649365259de79610cf8630d68630de38f8630e18c39e30d924d8f28f28de3b28e38d924d882efac1e38936378e24d8a378e24d860eb0258551618dd759e799d5544e6118e1a51611649350cbaedb5979755518e1a638696f555125912286320c (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem outer49 : Refuted 9470104854017432137 140737488355329 :=
  check25 _ _ 0xfba8fa8aa79b79baba69e6eae9a73c79baba69e6eae9a71e29e6eae9a5c536d79baba685aba68579baba6971cfd1cf1e6daeaa6fa6b473d79b69cf1cf3d4718638be6baaa879b6baa9be9a8e26baa1e6daeaa6fa6b771ee9e6dade64718638be6baaa85c714db5be9a8e26baa3473c6fa69e6da15e73c151c618e2f9aeaaa0d17aaa879b6baaa85c73f473c36d37cfbab638d71c536d8aafba8cd8aafba5e2a873de6de6de6c73da288aba68d73ef6ae9af34f4d471c3afbdf34b5aebef7cb6aebeb5b69e714aba68daba6b71c7471c11c705c71fafbcd3ef971fc1db69e7143eae9a3eae9afbcb7eea3ea2a9e6de6eae9a3de6eae9ab4daba69cfbdaba6b779baba6aae9addcfbcf6d5fa8aa6eae9a3c714465b6996daf34c1a6d94718638a679b68a211c6399c5071446ba69e21e51e144d08144f3eea8288e9c507e8512aba329ae9a6fb71e6a6891c616de68a8c86fb8638e369e7146ba69bec78c513aa0a23a7141fa144aab73ce9a4ba4b4f1c5fa6921c536de9217a692357e9a4873cdb7ab6aeaaeaa1cf6db6c73da29b6926da29ef3ee8aaae79a49e68a6ba69befa2aaadbeeb9ae36d47184db6b8e33571cf3cfeaeaea882f7df34c31f7aaa28ed87df7cd30c6aebb79a6d9b51f34c31aa28fcd30c6a8a35c787cd30c5a6d9f34c3169b6571d13cf73cb7a8aa6eae9a3eae9ab4daba6b473cf6d5cf1c58e16511c544517cfba87a47a16ab9bee38596fb4476fb17ae91e85aab0639a38de6da2881e61e31fef348c7f238db69e7149a31c5123e9a4baa9b68a1c79a38829878e18da6d91d19a31c5067c2d8708708473f085ef3e868aaec21c28aabb6b3fababaa2c211e29e0 (by decide +kernel)
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem finalPacket : run25 64 17592186044417 17592186044417 (upperMask 9470113650177492043 17592186044417) 0x2db34b2456cb3c58cf9c734b24f9c73e71cf9c73e71c79e1251c1478f9c72dbefa2cf1c79d18479e38a85d76cf8e71e71473d924db573e39c7f6165b9c764b9c73cdf6aefdabaeed6eaebe79c534c2d9e3871459f6aefdabaeed6d79c73cb9c79c716d3498678d964d3cb6c53c58cf9c7a088633c79e2aa31e7f4936d3c79cf1e7471d0f1e79e1251c3bed1c70d3a1e79a78e2aa83c79e2a8f1e72fb8eaf8f1e73c79cb6fa2db3c79fee879e69e38aaa1e73d9e385b651c70d3df6aebe79c65b2e71cf71b2d164936d5196cb65b2edefa8e2a22a22aa88714596cb3e2aa86cb45926d3685e86cb3e68e71c51116cf34b24f9c734b24f9c74916cf34b24f9c73e71d234b24f9c73e71d234b24f9c73e71d234b24f9c73e71d24b71e78e1489651c70d1471ef8b3493e71e1c5114d2599c714d2473cb6fbeaaa0f9c7f596cb6cf5cf9c748f24db4b3c71e798db7b36d2cf1e8a91c6136d1e78e208bed1c7471e2c923e2fb9e388b248a91c632c92079e67be8aa9e673e72a7079e6526aa69a664937eaa71c510b3c734f1cb6fbeaa2cf1c79e62dbefa471c3451c7be7be1e78ea9a20aefb473473efb4714f996cb3fefbe64934ffa71c513ed1cd237220bcefaf9e714d1b651c7024db5b651c479e324db61c6a1e799efb09a69e37be86e9a324db5efaa9ae8bed308fe85c8fe722f28830c0936db54b49651c30aa799446ec1447c4239c78e71eae9e8e71e785b47050f9c74923e71d22dbefaf9e492471c3451c8e67a65237220b1c23854c1485c8d47228271473d924f24f26208f2498a03705114519c73d124d4176cb3e39c72231e710c = 1 := by decide +kernel
theorem outer50 : Refuted 9470113650177492043 17592186044417 :=
  check25 9470113650177492043 17592186044417 0x2db34b2456cb3c58cf9c734b24f9c73e71cf9c73e71c79e1251c1478f9c72dbefa2cf1c79d18479e38a85d76cf8e71e71473d924db573e39c7f6165b9c764b9c73cdf6aefdabaeed6eaebe79c534c2d9e3871459f6aefdabaeed6d79c73cb9c79c716d3498678d964d3cb6c53c58cf9c7a088633c79e2aa31e7f4936d3c79cf1e7471d0f1e79e1251c3bed1c70d3a1e79a78e2aa83c79e2a8f1e72fb8eaf8f1e73c79cb6fa2db3c79fee879e69e38aaa1e73d9e385b651c70d3df6aebe79c65b2e71cf71b2d164936d5196cb65b2edefa8e2a22a22aa88714596cb3e2aa86cb45926d3685e86cb3e68e71c51116cf34b24f9c734b24f9c74916cf34b24f9c73e71d234b24f9c73e71d234b24f9c73e71d234b24f9c73e71d24b71e78e1489651c70d1471ef8b3493e71e1c5114d2599c714d2473cb6fbeaaa0f9c7f596cb6cf5cf9c748f24db4b3c71e798db7b36d2cf1e8a91c6136d1e78e208bed1c7471e2c923e2fb9e388b248a91c632c92079e67be8aa9e673e72a7079e6526aa69a664937eaa71c510b3c734f1cb6fbeaa2cf1c79e62dbefa471c3451c7be7be1e78ea9a20aefb473473efb4714f996cb3fefbe64934ffa71c513ed1cd237220bcefaf9e714d1b651c7024db5b651c479e324db61c6a1e799efb09a69e37be86e9a324db5efaa9ae8bed308fe85c8fe722f28830c0936db54b49651c30aa799446ec1447c4239c78e71eae9e8e71e785b47050f9c74923e71d22dbefaf9e492471c3451c8e67a65237220b1c23854c1485c8d47228271473d924f24f26208f2498a03705114519c73d124d4176cb3e39c72231e710c finalPacket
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
set_option maxRecDepth 8192 in
theorem all25 : ∀ pair ∈ hosts25, Refuted pair.1 pair.2 := by
  simp only [hosts25,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨fast00,
    outer01,
    outer02,
    outer03,
    outer04,
    outer05,
    outer06,
    outer07,
    outer08,
    outer09,
    outer10,
    outer11,
    outer12,
    outer13,
    outer14,
    outer15,
    outer16,
    outer17,
    outer18,
    outer19,
    outer20,
    outer21,
    outer22,
    outer23,
    outer24,
    outer25,
    outer26,
    outer27,
    outer28,
    outer29,
    outer30,
    outer31,
    outer32,
    outer33,
    outer34,
    outer35,
    outer36,
    outer37,
    outer38,
    outer39,
    outer40,
    outer41,
    outer42,
    outer43,
    outer44,
    outer45,
    outer46,
    outer47,
    outer48,
    outer49,
    outer50⟩
end Cert26.L.Pair25
namespace Cert26.L.Pair25
open Q6TwoAxis.Pair26

def HasChart (x : Fin 26 → Word) :=
  ∃ (f : Word → Nat), Iso f ∧ ∃ entry ∈ hosts25,
    (∀ t, entry.1.testBit t = true ↔ ∃ j, f (x j) = t) ∧
    (∀ t, entry.2.testBit t = true ↔ t = f (x 0) ∨ t = f (x 25))

theorem applied25 :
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
    (∀ x : Fin 26 → Word, ord 25 x → HasChart x) → False := by
  intro edge ord a b c sum hb ha l m r z start hl hm hr lm mr sep covers
  subst b
  obtain ⟨f,hf,entry,mem,occ,pin⟩ := covers m hm
  obtain ⟨v,i,j,p,fit⟩ := link a 25 c sum rfl ha l m r z start hl hm hr lm mr sep f hf _ _ occ pin
  exact all25 entry mem v i j p fit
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
open Cert26.L.Pair25
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro a c sum short l z r hz start hl hm hr lm mr sep cover
  obtain ⟨f,bd,inj,lk,v,mem,occ⟩ := cover
  change v ∈ hosts25.map Prod.fst at mem
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
  obtain ⟨g,hg,t',ht',oc,pin⟩ := markEnds z hm.1 hm.2 f ⟨bd,inj,lk⟩ t ht occ
  obtain ⟨w,i,j,p,fit⟩ := link a 25 c sum rfl short l z r hz start hl hm hr lm mr sep g hg _ _ oc pin
  exact all25 t' ht' w i j p fit
