import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/- Project onto the other five coordinates. Three doubles leave seven
   holes. Incidence bounds and coordinate permutations give three port
   sets and 86 joint shapes up to symmetry. Signed degree equations
   and a required axis edge allow integer certificates at those shapes.
   These implications use the normalized path itself. -/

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
open OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1

theorem projected_of_counterexample (bad : ¬ H2) :
    ∃ x : X, ordered x ∧ count x = 2 ∧ x 0 0 = false ∧ x 27 0 = false ∧
      (∑ v, doubl x v) = 2 ∧ (∑ v, occ x v) = 26 ∧ (∑ v, hole x v) = 6 ∧
      (∀ c : Bool, (∑ v, if color v = c then hole x v else 0) = 3) ∧
      (∀ u : W, mass x u * A (spin x) u + spin x u * A (mass x) u =
        4 * spin x u - 2 * ends x u) := by
  unfold H2 at bad
  obtain ⟨x,hx,origin,_,parity,two⟩ := Classical.not_not.mp bad
  have p := parity 0
  change count x % 2 = if x 27 0 = false then 0 else 1 at p
  change count x = 2 at two
  rw [two] at p
  have e : x 27 0 = false := by
    split at p
    · assumption
    · exact False.elim ((by decide : ¬ (2%2:Nat) = 1) p)
  have hf := And.intro (origin 0) e
  obtain ⟨d,o,h⟩ := total x hx two
  exact ⟨x,hx,two,origin 0,e,d,o,h,three x hx two hf,equation x hx hf⟩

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

private theorem findPort (x : X) (hx : ordered x) (two : count x = 2)
    (w : Option W) : ∃ u, some u ≠ w ∧ doubl x u = 1 := by
  by_contra no
  have avoid (u : W) (h : some u ≠ w) : doubl x u = 0 := by
    have a := columnTypes x hx u
    have b : doubl x u ≠ 1 := fun g => no ⟨u,h,g⟩
    omega
  have eq := (total x hx two).1
  cases w with
  | none =>
    have nz (u : W) := avoid u (by simp)
    simp [nz] at eq
  | some v =>
    have bd := monotoneZ (doubl x) (fun z => if v = z then 1 else 0) (by
      intro z
      by_cases e : v = z
      · have := columnTypes x hx z
        rw [if_pos e]; omega
      · rw [if_neg e,avoid z (by simpa using Ne.symm e)])
    rw [Fintype.sum_ite_eq, eq] at bd
    omega

open OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1

/-- All holes are forced into the two disjoint port neighborhoods. -/
theorem forcedNeighborhoods (bad : ¬ H2) :
    ∃ (x : X) (u v : W), ordered x ∧ count x = 2 ∧
      x 0 0 = false ∧ x 27 0 = false ∧
      doubl x u = 1 ∧ doubl x v = 1 ∧ color u ≠ color v ∧ ¬edge u v ∧
      (∀ z, doubl x z = 1 ↔ z = u ∨ z = v) ∧
      A (hole x) u = 3 ∧ A (hole x) v = 3 ∧
      (∀ z, hole x z = 1 → edge u z ∨ edge v z) ∧
      (∀ z, mass x z * A (spin x) z + spin x z * A (mass x) z =
        4 * spin x z - 2 * ends x z) := by
  obtain ⟨x,hx,two,f,g,_,_,_,_,eq⟩ := projected_of_counterexample bad
  have hf := And.intro f g
  obtain ⟨u,_,hu⟩ := findPort x hx two none
  obtain ⟨v,ne,hv⟩ := findPort x hx two (some u)
  obtain ⟨diff,notAdj⟩ := oppositePorts x hx two hf u v hu hv
    (fun e => ne (congrArg some e.symm))
  obtain ⟨_,h1,s1,_⟩ := saturation x hx two hf u hu
  obtain ⟨_,h2,s2,_⟩ := saturation x hx two hf v hv
  refine ⟨x,u,v,hx,two,f,g,hu,hv,diff,notAdj,?_,h1,h2,?_,eq⟩
  · intro z
    constructor
    · intro hz
      by_contra h
      have a := (oppositePorts x hx two hf z u hz hu
        (fun e => h (.inl e))).1
      have b := (oppositePorts x hx two hf z v hz hv
        (fun e => h (.inr e))).1
      exact diff ((Bool.eq_not_iff.mpr a.symm).trans (Bool.eq_not_iff.mpr b.symm).symm)
    · rintro (rfl | rfl) <;> assumption
  · intro z hz
    by_cases c : color z = color u
    · exact .inr (s2 z (c.symm ▸ diff) hz)
    · exact .inl (s1 z c hz)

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

def labels3 : List (Nat × Nat) :=
  [(22,2537),
   (22,10473),
   (22,10601),
   (22,26729),
   (22,66025),
   (22,67817),
   (22,67945),
   (22,75881),
   (22,526569),
   (22,526697),
   (22,532713),
   (22,532841),
   (22,534633),
   (22,548969),
   (22,33554921),
   (22,33556713),
   (22,33556841),
   (22,33564777),
   (22,33571049),
   (22,33571177),
   (22,33572969),
   (22,33620329),
   (22,33622121),
   (22,33636457),
   (22,34080873),
   (22,34087017),
   (22,34095209),
   (22,37765225),
   (22,100663529),
   (22,100663657),
   (22,100665449),
   (22,100671593),
   (22,369098857),
   (22,2147484137),
   (22,2147485929),
   (22,2147486057),
   (22,2147493993),
   (22,2147549545),
   (22,2147551337),
   (22,2148010089),
   (22,2148016233),
   (22,2181038313),
   (22,2181038441),
   (22,2181040233),
   (22,2181054569),
   (22,2248147049),
   (8201,4790),
   (8201,5030),
   (8201,37046),
   (8201,37286),
   (8201,37526),
   (8201,70310),
   (8201,98982),
   (8201,102566),
   (8201,103046),
   (8201,594470),
   (8201,626726),
   (8201,536871606),
   (8201,536871846),
   (8201,536875190),
   (8201,536875430),
   (8201,536875670),
   (8201,536875910),
   (8201,536907926),
   (8201,536908166),
   (8201,536937126),
   (8201,536940710),
   (8201,536941190),
   (8201,536969382),
   (8201,536969862),
   (8201,536973446),
   (8201,537461286),
   (8201,537464870),
   (8201,537497606),
   (268435465,17830038),
   (268435465,17830278),
   (268435465,537923734),
   (268435465,537923974),
   (268435465,537925654),
   (268435465,537925894),
   (268435465,537991174),
   (268435465,1610616982),
   (268435465,1610617222),
   (268435465,1610682502),
   (268435465,1611141142),
   (268435465,1611206662)]
end Q6TwoAxis

noncomputable section
open scoped Classical
namespace Q6TwoAxis

def enddiff (i : Fin 28) : ℤ := (if i = 0 then 1 else 0) - (if i = 27 then 1 else 0)

theorem position3 (x : X) (hx : ordered x) (endsFace : x 0 0 = false ∧ x 27 0 = true)
    (i : Fin 28) :
    wt x i * A (mass x) (q x i) + A (spin x) (q x i)
      + wt x i * mass x (q x i) - spin x (q x i) =
      4 * wt x i - 2 * enddiff i := by
  have weighted : (2 * wt x i) * (2 - last i) = 4 * wt x i - 2 * enddiff i := by
    by_cases z : i = 0 ∨ i = 27
    · rcases z with rfl|rfl <;> simp [last,enddiff,wt,endsFace]
    · simp [last,enddiff, (not_or.mp z).1, (not_or.mp z).2]; omega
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
theorem equation3 (x : X) (hx : ordered x) (endsFace : x 0 0 = false ∧ x 27 0 = true)
    (u : W) :
    mass x u * A (spin x) u + spin x u * A (mass x) u =
    4 * spin x u - 2 * ((if q x 0 = u then 1 else 0) - (if q x 27 = u then 1 else 0)) := by
  have grouped (i : Fin 28) :
      A (mass x) u * (if q x i = u then wt x i else 0)
        + A (spin x) u * (if q x i = u then 1 else 0)
        + mass x u * (if q x i = u then wt x i else 0)
        - spin x u * (if q x i = u then 1 else 0)
       = 4 * (if q x i = u then wt x i else 0) - 2 * (if q x i = u then enddiff i else 0) := by
    by_cases e : q x i = u
    · subst u
      simp only [ite_true,Int.mul_one]
      rw [Int.mul_comm (A (mass x) _),Int.mul_comm (mass x _)]
      exact position3 x hx endsFace i
    · simp [e]
  have factor : A (mass x) u * spin x u + A (spin x) u * mass x u
      + mass x u * spin x u - spin x u * mass x u =
      4 * spin x u - 2 * push x enddiff u := by
    unfold mass spin push
    rw [sumL,sumL,sumL,sumL,sumL,sumL]
    simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => grouped i)
  rw [Int.mul_comm (mass x u) (spin x u),Int.add_sub_cancel] at factor
  rw [Int.add_comm,Int.mul_comm (spin x u),Int.mul_comm (mass x u)]
  have e : push x enddiff u = (if q x 0 = u then 1 else 0) - (if q x 27 = u then 1 else 0) := by
    have t (i : Fin 28) : (if q x i = u then enddiff i else 0) =
        (if i = 0 then (if q x i = u then 1 else 0) else 0) -
        (if i = 27 then (if q x i = u then 1 else 0) else 0) := by
      unfold enddiff
      split_ifs <;> rfl
    unfold push
    simp only [t, Finset.sum_sub_distrib, Fintype.sum_ite_eq']
  rw [e] at factor
  exact factor

end Q6TwoAxis
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis
open OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1

theorem total3 (x : X) (hx : ordered x) (threeCount : count x = 3) :
    ∑ v, doubl x v = 3 ∧ ∑ v, occ x v = 25 ∧ ∑ v, hole x v = 7 := by
  have d := sumDoubl x (fun _ => 1)
  have c := sumCounts (fun i : Fin 27 => (x i.castSucc, x i.succ)) (fun t => t.1 0 != t.2 0)
  unfold count at threeCount
  rw [threeCount] at c
  simp only [Int.mul_one,crossing x hx] at d
  simp only [bne_iff_ne] at c
  have dbl : (∑ v, doubl x v) = 3 := d.trans c.symm
  have a := sumPush x (fun _ => 1) (fun _ => 1)
  change (∑ v, mass x v * 1) = _ at a
  simp only [Int.mul_one,massEq x hx, Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  have o : (∑ v, occ x v) = 25 := by omega
  refine ⟨dbl,o,?_⟩
  unfold hole
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,o]
  unfold W
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
  omega
theorem sameColor3 (x : X) (hx : ordered x)
    (hf : x 0 0 = false ∧ x 27 0 = true) :
    tone (q x 27) = tone (q x 0) := by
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

theorem balance3 (x : X) (hx : ordered x)
    (hf : x 0 0 = false ∧ x 27 0 = true) :
    ∑ v, occ x v * tone v = tone (q x 0) := by
  have a := sumPush x (fun _ => 1) tone
  change (∑ v, mass x v * tone v) = ∑ i, 1 * tone (q x i) at a
  simp only [Int.one_mul,massEq x hx, Int.add_mul, Finset.sum_add_distrib,sumDoubl x tone] at a
  have b := finS (fun i : Fin 28 => tone (q x i))
  have c := finE (fun i : Fin 28 => tone (q x i))
  rw [show Fin.last 27 = 27 from rfl,sameColor3 x hx hf] at c
  have d := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun (i : Fin 27) _ => (alternates x hx i).2)
  rw [Finset.sum_add_distrib,← sumL] at d
  have e : 2 * ((∑ i : Fin 28, tone (q x i)) : ℤ) =
      2 * (∑ i : Fin 27, if crossed x i then tone (q x i.castSucc) else 0) +
      2 * tone (q x 0) := by
    rw [← d, show ∀ n : ℤ, 2*n=n+n from fun n => by omega]
    refine (congrArg₂ (· + ·) b c).trans ?_
    exact (show ∀ a b c : ℤ, (a+b)+(a+c)=c+b+2*a by intros; omega) _ _ _
  omega

theorem holes3 (x : X) (hx : ordered x) (ht : count x = 3)
    (origin : ∀ a, x 0 a = false) (lastSide : x 27 0 = true) (c : Bool) :
    ∑ v, (if color v = c then hole x v else 0) = if c then 4 else 3 := by
  have hf := And.intro (origin 0) lastSide
  have e : tone (q x 0) = 1 := by simp [tone,color,q,origin]
  have a : ∑ v, hole x v * tone v = -1 := by
    simp only [hole,Int.sub_mul,Int.one_mul,Finset.sum_sub_distrib,tonesSum,balance3 x hx hf,e]
    decide
  have b (v : W) :
      2 * (if color v = c then hole x v else 0) =
      hole x v + (if c then -1 else 1) * (hole x v * tone v) := by
    unfold tone
    cases color v <;> cases c <;> simp <;> omega
  have d := (total3 x hx ht).2.2
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => b v)
  rw [← sumL, Finset.sum_add_distrib, ← sumL, a, d] at eq
  cases c <;> simp at eq ⊢ <;> omega

theorem need3 (x : X) (hx : ordered x) (u : W) (hu : doubl x u = 1) :
    5 ≤ A (mass x) u + A (hole x) u ∧ 3 ≤ A (hole x) u := by
  have b := massNear x hx u hu
  suffices h : 5 ≤ A (mass x) u + A (hole x) u by omega
  rw [← five u]
  unfold A
  rw [← Finset.sum_add_distrib]
  apply monotoneZ
  intro v
  have ht := columnTypes x hx v
  unfold hole
  by_cases e : edge u v
  · rw [if_pos e,if_pos e,if_pos e]
    dsimp only
    omega
  · rw [if_neg e,if_neg e,if_neg e]; decide

private theorem stepOfDouble (x : X) (u : W) (hu : doubl x u = 1) :
    ∃ a : Fin 27, q x a.castSucc = u ∧ q x a.succ = u := by
  by_contra h
  have no (a : Fin 27) : ¬(q x a.castSucc = u ∧ q x a.succ = u) :=
    fun w => h ⟨a,w⟩
  simp [doubl,no] at hu

theorem independent (x : X) (hx : ordered x) (u v : W)
    (hu : doubl x u = 1) (hv : doubl x v = 1) : ¬edge u v := by
  obtain ⟨a,ha,ha'⟩ := stepOfDouble x u hu
  obtain ⟨b,hb,hb'⟩ := stepOfDouble x v hv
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
  have sides := (crossing x hx b).mp (hb.trans hb'.symm)
  have around (i : Fin 28) (h : q x i = u) : seq i b.castSucc ∨ seq i b.succ := by
    by_cases he : x i 0 = x b.castSucc 0
    · exact .inl ((adj x hx _ _).mpr (.inl ⟨he,by rwa [h,hb]⟩))
    · have hh := (Bool.eq_not_iff.mpr he).trans (Bool.eq_not_iff.mpr sides.symm).symm
      exact .inr ((adj x hx _ _).mpr (.inl ⟨hh,by rwa [h,hb']⟩))
  have s := around _ ha
  have t := around _ ha'
  unfold seq at s t
  omega

theorem ports3 (x : X) (hx : ordered x) (three : count x = 3) :
    ∃ u v w : W, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ color u = color v ∧
      ∀ z, doubl x z = 1 ↔ z = u ∨ z = v ∨ z = w := by
  have tot := (total3 x hx three).1
  have choose (u v : W) : ∃ z, doubl x z = 1 ∧ u ≠ z ∧ v ≠ z := by
    by_contra no
    have lim := monotoneZ (doubl x)
      (fun z => (if u = z then 1 else 0) + (if v = z then 1 else 0)) (by
      intro z
      have h := columnTypes x hx z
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
      have h := columnTypes x hx i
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

theorem projected3 (bad : ¬ H3) :
    ∃ x : X, ordered x ∧ count x = 3 ∧ (∀ a, x 0 a = false) ∧ x 27 0 = true ∧
      (∑ v, doubl x v) = 3 ∧ (∑ v, occ x v) = 25 ∧ (∑ v, hole x v) = 7 ∧
      (∀ c : Bool, (∑ v, if color v = c then hole x v else 0) = if c then 4 else 3) ∧
      (∀ u, doubl x u = 1 → 3 ≤ A (hole x) u) ∧
      (∀ u v, doubl x u = 1 → doubl x v = 1 → ¬edge u v) := by
  unfold H3 at bad
  obtain ⟨x,hx,origin,_,parity,ht⟩ := Classical.not_not.mp bad
  have p := parity 0
  change count x % 2 = if x 27 0 = false then 0 else 1 at p
  change count x = 3 at ht
  rw [ht] at p
  have e : x 27 0 = true := by cases h : x 27 0 <;> simp [h] at p ⊢
  obtain ⟨d,o,h⟩ := total3 x hx ht
  exact ⟨x,hx,ht,origin,e,d,o,h,holes3 x hx ht origin e,
    fun u hu => (need3 x hx u hu).2,independent x hx⟩

end Q6TwoAxis
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis

theorem samePorts3 (x : X) (hx : ordered x) (ht : count x = 3)
    (origin : ∀ a, x 0 a = false) (lastSide : x 27 0 = true) (u v : W)
    (hu : doubl x u = 1) (hv : doubl x v = 1) (ne : u ≠ v) (hc : color u = color v) :
    color u = false ∧ A (hole x) u = 3 ∧ A (hole x) v = 3 := by
  have h₁ := (need3 x hx u hu).2
  have h₂ := (need3 x hx v hv).2
  have co := common u v ne (hole x) (by
    intro z
    have := columnTypes x hx z
    unfold hole; omega)
  have t := monotoneZ
    (fun z => (if edge u z then hole x z else 0) + (if edge v z then hole x z else 0))
    (fun z => (if color z = !(color u) then hole x z else 0) +
      (if edge u z ∧ edge v z then hole x z else 0)) (by
    intro z
    have hn : 0 ≤ hole x z := by
      have := columnTypes x hx z
      unfold hole; omega
    by_cases a : edge u z
    · rw [if_pos a, if_pos (oddStep a)]
      by_cases b : edge v z
      · rw [if_pos b,if_pos (And.intro a b)]
      · rw [if_neg b,if_neg (fun g => b g.2)]
    · rw [if_neg a, if_neg (fun h : edge u z ∧ edge v z => a h.1)]
      by_cases b : edge v z
      · have e := oddStep b
        rw [← hc] at e
        rw [if_pos b, if_pos e]; omega
      · rw [if_neg b]; split <;> omega)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,holes3 x hx ht origin lastSide] at t
  unfold A at *
  cases h : color u <;> rw [h] at t <;> simp only [Bool.not_false,
    Bool.not_true, Bool.false_eq_true, if_false, if_true] at t <;> try omega
  exact ⟨rfl,by omega,by omega⟩

theorem saturated3 (x : X) (hx : ordered x) (ht : count x = 3)
    (origin : ∀ a, x 0 a = false) (lastSide : x 27 0 = true) (z : W)
    (hz : doubl x z = 1) : A (hole x) z = 3 := by
  by_cases he : color z = true
  · have t := monotoneZ
      (fun v => if edge z v then hole x v else 0)
      (fun v => if color v = false then hole x v else 0) (by
      intro v
      have h : 0 ≤ hole x v := by
        have := columnTypes x hx v
        unfold hole; omega
      by_cases e : edge z v
      · have c := oddStep e
        rw [he] at c
        change color v = false at c
        rw [if_pos e,if_pos c]
      · rw [if_neg e]; split <;> omega)
    rw [holes3 x hx ht origin lastSide] at t
    have l := (need3 x hx z hz).2
    unfold A at *
    simpa using (Int.le_antisymm t l)
  obtain ⟨u,v,_,uv,_,_,c,d⟩ := ports3 x hx ht
  have hu := (d u).mpr (.inl rfl)
  have hv := (d v).mpr (.inr (.inl rfl))
  have a := samePorts3 x hx ht origin lastSide u v hu hv uv c
  by_cases e : z = u
  · exact e.symm ▸ a.2.1
  have f : color z = color u := by rw [a.1]; cases k : color z <;> simp_all
  exact (samePorts3 x hx ht origin lastSide z u hz hu e f).2.1

theorem endpoints3 (x : X) (hx : ordered x) (ht : count x = 3)
    (origin : ∀ a, x 0 a = false) (lastSide : x 27 0 = true) :
    q x 0 ≠ q x 27 ∧ mass x (q x 0) = 1 ∧ mass x (q x 27) = 1 := by
  have ne : q x 0 ≠ q x 27 := by
    intro h
    have s := (adj x hx 0 27).mpr (.inr ⟨by rw [origin,lastSide]; decide,h⟩)
    exact (by unfold seq; decide : ¬seq 0 27) s
  have endBal (u : W) (hu : doubl x u = 1) :
      (if q x 0 = u then (1:ℤ) else 0) = (if q x 27 = u then (1:ℤ) else 0) := by
    have t := saturated3 x hx ht origin lastSide u hu
    have z := (need3 x hx u hu).1
    have massU : A (mass x) u = 2 := by have m := massNear x hx u hu; omega
    let r := fun z => (mass x z + spin x z) / 2
    have twice : A (mass x) u + A (spin x) u = 2 * A r u := by
      unfold A
      rw [← Finset.sum_add_distrib, sumL]
      refine Finset.sum_congr rfl ?_
      intro v _
      have c := columnTypes x hx v
      by_cases e : edge u v
      · simp only [if_pos e, r]
        omega
      · simp [e]
    have eq := equation3 x hx ⟨origin 0,lastSide⟩ u
    have cu := columnTypes x hx u
    have mu : mass x u = 2 := by omega
    have su : spin x u = 0 := by omega
    rw [mu,su] at eq
    by_cases g : q x 0 = u <;> by_cases j : q x 27 = u <;> simp only [g,j,if_true,if_false] at eq ⊢ <;> omega
  have occAt (i : Fin 28) : occ x (q x i) = 1 := if_pos ⟨i,rfl⟩
  refine ⟨ne, ?_, ?_⟩
  · have nd : doubl x (q x 0) ≠ 1 := by
      intro h
      have b := endBal _ h
      simp [ne.symm] at b
    have := occAt 0
    have := columnTypes x hx (q x 0)
    omega
  · have nd : doubl x (q x 27) ≠ 1 := by
      intro h
      have b := endBal _ h
      simp [ne] at b
    have := occAt 27
    have := columnTypes x hx (q x 27)
    omega

end Q6TwoAxis
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis

theorem siteMass (x : X) (hx : ordered x) (i : Fin 28) :
    mass x (q x i) ≠ 0 ∧ (mass x (q x i) = 2 ∨ spin x (q x i) = wt x i) := by
  have occAt : occ x (q x i) = 1 := if_pos ⟨i,rfl⟩
  have t := columnTypes x hx (q x i)
  refine ⟨by omega,?_⟩
  by_cases d : mass x (q x i) = 2
  · exact .inl d
  right
  have m₁ : mass x (q x i) = 1 := by omega
  unfold mass push at m₁
  have eq := sharpZ (fun j => if i = j then 1 else 0)
    (fun j => if q x j = q x i then 1 else 0) (by
      intro j; by_cases z : i = j
      · subst j; simp
      · rw [if_neg z]; split <;> omega) (by rw [m₁,Fintype.sum_ite_eq])
  have e (j) : q x j = q x i ↔ i = j := by
    refine ⟨fun a => ?_,fun a => congrArg (q x) a.symm⟩
    by_contra n
    have t := eq j
    rw [if_pos a,if_neg n] at t
    omega
  unfold spin push
  simp only [e,Fintype.sum_ite_eq]

theorem crossesOne (x : X) (hx : ordered x) (ht : count x = 3) (E : N ≃ W) :
    ∃ i : Fin 27, (E.symm (q x i.castSucc)).val.testBit 1 ≠
                  (E.symm (q x i.succ)).val.testBit 1 := by
  let B (j : Fin 28) := (E.symm (q x j)).val.testBit 1
  by_contra no
  have step (i : Fin 27) : B i.castSucc = B i.succ :=
    Classical.byContradiction (fun h => no ⟨i,h⟩)
  have same (n : Nat) (h : n < 28) : B ⟨n,h⟩ = B 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let i : Fin 27 := ⟨n,by omega⟩
      exact (step i).symm.trans (ih (by omega))
  have cap : ∀ c : Bool, ∑ j : N, (if j.val.testBit 1 = c then (1:ℤ) else 0) = 16 := by
    intro c
    cases c <;> simp only [N,finS,Finset.univ_eq_empty,Finset.sum_empty] <;> decide +kernel
  have z := monotoneZ (fun i => occ x (E i))
    (fun i => if i.val.testBit 1 = B 0 then 1 else 0) (by
      intro i
      by_cases s : ∃ j, q x j = E i
      · obtain ⟨j,h⟩ := s
        have c : B j = B 0 := same j.val j.isLt
        unfold B at c
        rw [h, E.symm_apply_apply] at c
        rw [if_pos c]
        exact le_of_eq (if_pos ⟨j,h⟩)
      · unfold occ
        rw [if_neg s]
        split <;> omega)
  rw [cap,E.sum_comp (occ x),(total3 x hx ht).2.1] at z
  omega

theorem singleDir (i j : N) (n : near i j = true)
    (diff : i.val.testBit 1 ≠ j.val.testBit 1) : i.val ^^^ j.val = 2 := by
  have d : (i.val ^^^ j.val).testBit 1 = true := by
    rw [Nat.testBit_xor]
    cases a : i.val.testBit 1 <;> cases b : j.val.testBit 1 <;> simp_all
  simp only [near,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at n
  rcases n with e|e|e|e|e <;> rw [e] at d ⊢ <;> first | rfl | (revert d; decide)

theorem linked3 (x : X) (hx : ordered x) (ht : count x = 3)
    (E : N ≃ W) (hE : ∀ i j, near i j = true ↔ edge (E i) (E j)) :
    Linked (fun i => mass x (E i)) (fun i => spin x (E i)) := by
  obtain ⟨k,diff⟩ := crossesOne x hx ht E
  obtain ⟨layer,link⟩ : x k.castSucc 0 = x k.succ 0 ∧ edge (q x k.castSucc) (q x k.succ) := by
    rcases (adj x hx k.castSucc k.succ).mp (.inl rfl) with h|h
    · exact h
    · exact False.elim (diff (by rw [h.2]))
  have ne := (hE (E.symm (q x k.castSucc)) (E.symm (q x k.succ))).mpr
    (by simp only [Equiv.apply_symm_apply,link])
  refine ⟨_,_,singleDir _ _ ne diff,?_⟩
  simp only [Equiv.apply_symm_apply]
  obtain ⟨ha,ea⟩ := siteMass x hx k.castSucc
  obtain ⟨hb,eb⟩ := siteMass x hx k.succ
  refine ⟨ha,hb,?_⟩
  rcases ea with d|a
  · exact .inl d
  rcases eb with d|b
  · exact .inr (.inl d)
  · exact .inr (.inr (a.trans (Eq.trans (by unfold wt; rw [layer]) b.symm)))

theorem model3_transport (x : X) (hx : ordered x) (ht : count x = 3)
    (origin : ∀ a, x 0 a = false) (lastSide : x 27 0 = true)
    (r : N → ℤ) (E : N ≃ W)
    (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (hm : ∀ i, r i = mass x (E i)) :
    ∃ s p q, Model3 r s p q ∧ Linked r s := by
  have eq : r = fun i => mass x (E i) := funext hm
  rw [eq]
  obtain ⟨ne,f,g⟩ := endpoints3 x hx ht origin lastSide
  refine ⟨fun j => spin x (E j), E.symm (q x 0), E.symm (q x 27),
    ⟨fun z => ne (E.symm.injective z),by simp only [E.apply_symm_apply,f],
      by simp only [E.apply_symm_apply,g],?_,?_⟩,linked3 x hx ht E hE⟩
  · intro i
    have ty := columnTypes x hx (E i)
    dsimp only
    split <;> omega
  · intro i
    have e (k : Fin 28) : q x k = E i ↔ i = E.symm (q x k) :=
      ⟨fun h => by rw [h,E.symm_apply_apply],fun h => by rw [h,E.apply_symm_apply]⟩
    rw [stencil_transport E hE (spin x),stencil_transport E hE (mass x)]
    simpa only [e] using equation3 x hx ⟨origin 0,lastSide⟩ (E i)

end Q6TwoAxis
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis
namespace Triple

-- Two demands of three in the same color class cannot be paid from
-- disjoint sets of at most four holes.
theorem meet (x : X) (hx : ordered x) (u v : W) (same : color u = color v)
    (cap : ∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ 4)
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
    have z := columnTypes x hx y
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

theorem classify (x : X) (hx : ordered x) (u v w : W)
    (uw : u ≠ w) (vw : v ≠ w) (same : color u = color v)
    (un : ¬edge u w) (vn : ¬edge v w)
    (cap : ∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ 4)
    (hu : 3 ≤ A (hole x) u) (hv : 3 ≤ A (hole x) v) (hw : 3 ≤ A (hole x) w)
    (p : Fin 5 ≃ Fin 5) (a : atlas p u 0 = u) (b : atlas p u 3 = v)
    (n : N) (c : atlas p u n = w) : n ∈ mono ++ mixed := by
  rw [List.mem_append]
  by_cases se : color u = color w
  · have share (i : N) (r : W) (d : atlas p u i = r)
        (sr : color r = color w) (h : 3 ≤ A (hole x) r) : pair i n := by
      obtain ⟨z,ez,fz⟩ := meet x hx r w sr cap h hw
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
theorem portChart (x : X) (hx : ordered x) (u v w : W)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (same : color u = color v)
    (un : ¬edge u w) (vn : ¬edge v w)
    (cap : ∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ 4)
    (hu : 3 ≤ A (hole x) u) (hv : 3 ≤ A (hole x) v) (hw : 3 ≤ A (hole x) w) :
    ∃ E : N ≃ W, (∀ i j, near i j = true ↔ edge (E i) (E j)) ∧
      ∃ D ∈ ([22,8201,268435465] : List Nat), ∀ i : N,
        D.testBit i.val = true ↔ E i = u ∨ E i = v ∨ E i = w := by
  obtain ⟨p,a,b⟩ := start u v uv (meet x hx u v same cap hu hv)
  obtain ⟨n,c⟩ := (atlas p u).surjective w
  have row := classify x hx u v w uw vw same un vn cap hu hv hw p a b n c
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

end Q6TwoAxis
end

namespace Q6TwoAxis

def picks : Nat → List N → List (List N)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, a :: t => ((picks k t).map (a :: ·)) ++ picks (k+1) t

def outside : List N := [7,8,11,13,14,16,19,21,22,25,26,28,31]
def left3 : List N := [4,8,16]
def right3 : List N := [7,11,19]
def far3 (D : Nat) : List N :=
  if D = 8201 then [5,9,12,15,29] else [12,20,24,29,30]

def family (D : Nat) : List (List N) :=
  if D = 22 then (picks 3 outside).map ([0,3,5,6] ++ ·)
  else (picks 1 left3).flatMap fun a =>
    (picks 1 right3).flatMap fun b =>
      (picks 3 (far3 D)).map fun c => [1,2] ++ a ++ b ++ c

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

structure Shape (D : Nat) (f : N → ℤ) : Prop where
  bit : ∀ i, 0 ≤ f i ∧ f i ≤ 1
  total : score f (List.finRange 32) = 7
  cap : ∀ c, score f (side c) ≤ 4
  port : ∀ i : N, D.testBit i.val → f i = 0 ∧ 3 ≤ score f (neighbors i)

theorem fromPath (x : X) (hx : ordered x)
    (total : (∑ y, hole x y) = 7)
    (capacity : ∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ 4)
    (need : ∀ u, doubl x u = 1 → 3 ≤ A (hole x) u)
    (E : N ≃ W) (hE : ∀ i j, near i j = true ↔ edge (E i) (E j)) (D : Nat)
    (d : ∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1) :
    Shape D (fun i => hole x (E i)) := by
  constructor
  · intro i
    have := columnTypes x hx (E i)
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
    · have := columnTypes x hx (E i)
      unfold hole; omega
    · rw [neighbors,score_filter]
      change 3 ≤ stencil (fun j => hole x (E j)) i
      rw [stencil_transport E hE (hole x) i]
      exact need (E i) dbl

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

namespace Q6TwoAxis.Area

set_option maxHeartbeats 8000000 in
theorem case22 (f : N → ℤ) (h : Shape 22 f) :
    ∃ l ∈ family 22, ∀ i, i ∈ l ↔ f i = 1 := by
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
  have cap := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap total t1 t2 t4
  have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f (outside) = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 12 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
    simp only [score,outside,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b0,b3,b5,b6,s0,z1,z2,z4,z9,z10,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩ := core
  have p0 := pick f h.bit (outside) 3 s0
  let yes : List N := [0,3,5,6]
  let no : List N := [1,2,4,9,10,12,15,17,18,20,23,24,27,29,30]
  let extra := (outside)
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z9,z10,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  rw [family,if_pos rfl]
  exact List.mem_map.mpr ⟨_,p0,rfl⟩

set_option maxHeartbeats 8000000 in
theorem case8201 (f : N → ℤ) (h : Shape 8201 f) :
    ∃ l ∈ family 8201, ∀ i, i ∈ l ↔ f i = 1 := by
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
  have cap := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap total t0 t3 t13
  have core : f 1 = 1 ∧ f 2 = 1 ∧ score f (left3) = (1 : Nat) ∧ score f (right3) = (1 : Nat) ∧ score f (far3 8201) = (3 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 6 = 0 ∧ f 10 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 30 = 0 ∧ f 31 = 0 := by
    rw [show far3 8201 = [5,9,12,15,29] from by decide]
    simp only [score,left3,right3,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,s0,s1,s2,z0,z3,z6,z10,z13,z14,z17,z18,z20,z21,z22,z23,z24,z25,z26,z27,z28,z30,z31⟩ := core
  have p0 := pick f h.bit (left3) 1 s0
  have p1 := pick f h.bit (right3) 1 s1
  have p2 := pick f h.bit (far3 8201) 3 s2
  let yes : List N := [1,2]
  let no : List N := [0,3,6,10,13,14,17,18,20,21,22,23,24,25,26,27,28,30,31]
  let extra := (left3) ++ (right3) ++ (far3 8201)
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z6,z10,z13,z14,z17,z18,z20,z21,z22,z23,z24,z25,z26,z27,z28,z30,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  rw [family,if_neg (by decide : 8201 ≠ 22)]
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.append_assoc]

set_option maxHeartbeats 8000000 in
theorem case268435465 (f : N → ℤ) (h : Shape 268435465 f) :
    ∃ l ∈ family 268435465, ∀ i, i ∈ l ↔ f i = 1 := by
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
  obtain ⟨e28,t28⟩ := h.port 28 (by decide)
  rw [show neighbors 28 = [12,20,24,29,30] from by decide +kernel] at t28
  have cap := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap total t0 t3 t28
  have core : f 1 = 1 ∧ f 2 = 1 ∧ score f (left3) = (1 : Nat) ∧ score f (right3) = (1 : Nat) ∧ score f (far3 268435465) = (3 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 5 = 0 ∧ f 6 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 31 = 0 := by
    rw [show far3 268435465 = [12,20,24,29,30] from by decide]
    simp only [score,left3,right3,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,s0,s1,s2,z0,z3,z5,z6,z9,z10,z13,z14,z15,z17,z18,z21,z22,z23,z25,z26,z27,z28,z31⟩ := core
  have p0 := pick f h.bit (left3) 1 s0
  have p1 := pick f h.bit (right3) 1 s1
  have p2 := pick f h.bit (far3 268435465) 3 s2
  let yes : List N := [1,2]
  let no : List N := [0,3,5,6,9,10,13,14,15,17,18,21,22,23,25,26,27,28,31]
  let extra := (left3) ++ (right3) ++ (far3 268435465)
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z5,z6,z9,z10,z13,z14,z15,z17,z18,z21,z22,z23,z25,z26,z27,z28,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  rw [family,if_neg (by decide : 268435465 ≠ 22)]
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.append_assoc]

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

def Row (D : Nat) (rules : List Nat) (l : List N) (n : Nat) : Bool :=
  match rules[n]? with
  | some t => labels3.contains (D, bitmap t l)
  | none => false

def Cert (D : Nat) (rules refs : List Nat) : Prop :=
  rules.all (fun t => decide (Rule D t)) = true ∧
  (family D).length = refs.length ∧
  ((family D).zip refs).all (fun a => Row D rules a.1 a.2) = true

instance (D : Nat) (rules refs : List Nat) : Decidable (Cert D rules refs) := by
  unfold Cert
  infer_instance

def rules22 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1530900852477531365737186836795318132733217603450245376,
   1530804487568174846533248043246226578850134311142214144,
   1530804487567815157094562719724898700892415850808019456,
   1529451041471011278576686140956149044131415009773801504,
   1529451041470651589138000817434821166173696549439606816,
   1529306494106436965612749965350519896370212380810463296,
   1529306494106077276174064641829192018412493920476268608,
   1526455054547535516735689985164735679171571149110297120,
   1526455054547175827297004661643407801213852688776102432,
   1526406872092677412414377926629525963251170272789184832,
   1526406872092317722975692603108198085293451812454990144]
def refs22 : List Nat :=
  [0,2,8,0,1,3,9,0,4,6,0,0,4,0,0,1,5,0,4,6,0,6,
   2,0,2,7,2,4,6,2,8,4,6,8,0,8,10,8,1,3,9,1,5,7,
   1,1,5,1,5,7,1,7,3,5,7,3,1,9,11,9,0,2,0,8,4,6,
   0,4,0,0,2,8,0,4,6,0,6,2,0,2,10,2,4,6,2,8,4,6,
   8,0,8,10,8,1,3,9,0,4,6,0,1,5,1,5,7,1,7,3,5,7,
   3,1,9,11,9,0,2,0,8,4,6,0,0,0,2,8,0,4,6,0,4,4,
   2,8,0,4,10,4,1,1,5,0,4,6,0,1,5,0,4,6,0,1,1,5,
   6,1,1,5,10,5,0,2,0,8,4,6,6,0,6,10,2,8,6,6,3,3,
   7,2,4,6,2,3,3,0,4,7,0,7,2,4,6,2,3,8,7,7,0,2,
   2,10,4,6,9,11,9,0,8,10,8,9,9,0,4,11,4,11,2,9,6,6,
   0,8,10,8,4,6,0,8,8,10,1,5,1,5,7,1,7,3,5,7,3,1,
   9,11,9,1,3,1,9,5,7,1,1,5,7,1,1,5,11,5,1,3,1,9,
   5,7,3,9,7,7,1,3,3,11,5,7,5,7,1,9,9,11,0,0,2,8]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem ok22 : Cert 22 rules22 refs22 := by decide +kernel

def rules8201 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1530900663897394314649119918822676262572675626300905728,
   1387233643014898192800282554312399730683396617917747235,
   1387233454434401452273530312818429982565136180434212899]
def refs8201 : List Nat :=
  [0,2,0,0,0,2,0,0,2,0,1,2,1,2,1,2,1,1,2,1,2,2,
   2,2,2,2,2,2,2,2,0,3,0,0,0,3,3,0,3,0,1,3,1,1,
   1,3,1,1,3,1,3,3,3,3,3,3,3,3,3,3,0,0,0,0,0,0,
   0,0,0,0,1,1,1,1,1,1,1,1,1,1,0,2,0,0,0,2,1,1,
   3,0]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem ok8201 : Cert 8201 rules8201 refs8201 := by decide +kernel

def rules268435465 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1530900852477531365737186836795318132733217603450245376,
   1530900663897394314649119918822676262572675626300905728,
   1530900663896854780491091933540684445636097935799656704,
   1530900286736041144156930112313408888378436290999556352,
   1530900286735861299437587450552744949399577060832502016,
   1529451041471011278576686140956149044131415009773801504,
   1529451041470651589138000817434821166173696549439606816,
   1529450852890514538049933899462179296013154572290267168,
   1529450852889975003891905914180187479076576881789018144,
   1529450475729161367557744092952911921818915236988917792,
   1529450475728981522838401431192247982840056006821863456]
def refs268435465 : List Nat :=
  [0,0,6,2,8,0,3,9,1,4,2,0,6,2,8,2,5,11,1,4,3,1,
   7,4,10,0,3,9,3,5,0,0,6,2,8,0,3,9,1,4,2,0,6,2,
   8,2,5,11,1,4,5,1,7,4,10,2,5,11,3,5,1,1,7,2,8,0,
   3,9,1,5,4,0,6,4,10,2,5,11,3,4,3,1,7,4,10,0,3,9,
   3,5]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem ok268435465 : Cert 268435465 rules268435465 refs268435465 := by decide +kernel

theorem certified (D : Nat) (hD : D ∈ ([22,8201,268435465] : List Nat)) :
    ∃ rules refs, Cert D rules refs := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hD
  rcases hD with rfl|rfl|rfl
  · exact ⟨_,_,ok22⟩
  · exact ⟨_,_,ok8201⟩
  · exact ⟨_,_,ok268435465⟩

theorem takeRow (D : Nat) (hD : D ∈ ([22,8201,268435465] : List Nat))
    (l : List N) (hl : l ∈ family D) :
    ∃ t, Rule D t ∧ (D,bitmap t l) ∈ labels3 := by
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

theorem reduce3 (D : Nat) (hD : D ∈ ([22,8201,268435465] : List Nat))
    (l : List N) (hl : l ∈ family D) :
    ∃ H, (D,H) ∈ labels3 ∧ ∃ F : N ≃ N,
      (∀ i j, near i j = near (F i) (F j)) ∧
      (∀ i, D.testBit i.val = D.testBit (F i).val) ∧
      (∀ i : N, H.testBit i.val = true ↔ F i ∈ l) := by
  obtain ⟨t,hr,lab⟩ := Stabilizer.takeRow D hD l hl
  obtain ⟨G,lookup,iso,port⟩ := Stabilizer.sound D t hr
  refine ⟨_,lab,G.symm,?_,?_,Stabilizer.image t G lookup l⟩
  · intro i j
    simpa only [G.apply_symm_apply] using iso (G.symm i) (G.symm j)
  · intro i
    simpa only [G.apply_symm_apply] using port (G.symm i)

end Q6TwoAxis
end

noncomputable section
namespace Q6TwoAxis

private def bit (x t : N) : N :=
  ⟨x.val ^^^ t.val, Nat.xor_lt_two_pow (n:=5) x.isLt t.isLt⟩

private def localSum (f : N → ℤ) (x : N) : ℤ :=
  f (bit x 1) + f (bit x 2) + f (bit x 4) + f (bit x 8) + f (bit x 16)

private theorem localSum_eq (f : N → ℤ) (x : N) :
    stencil f x = localSum f x := by
  have eq (t y : N) : (bit x t = y) ↔ x.val ^^^ y.val = t.val := by
    constructor
    · rintro rfl
      change x.val ^^^ (x.val ^^^ t.val) = t.val
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    · intro h
      apply Fin.ext
      change x.val ^^^ t.val = y.val
      rw [← h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have l (y : N) : (if near x y then f y else 0) =
      (if bit x 1 = y then f y else 0) +
      (if bit x 2 = y then f y else 0) +
      (if bit x 4 = y then f y else 0) +
      (if bit x 8 = y then f y else 0) +
      (if bit x 16 = y then f y else 0) := by
    simp only [near,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false,
      eq]
    split_ifs <;> omega
  unfold stencil localSum
  simp only [l,Finset.sum_add_distrib,Fintype.sum_ite_eq]

/-- Transpose the local stencil along undirected cube edges. -/
theorem stencilShift (f g : N → ℤ) :
    (∑ i, f i * stencil g i) = ∑ i, stencil f i * g i := by
  unfold stencil
  simp only [sumL,mul_ite,Int.mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Int.mul_comm, sumL]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [near, Nat.xor_comm j.val i.val]
  split <;> simp only [*, if_true, Int.mul_comm]
  simp

private def wtAt (w : List ℤ) (i : N) : ℤ := w[i.val]?.getD 0

/-- Coordinates j,k and multipliers c,e describe a row in the transpose. -/
private def valid (r : N → ℤ) (j k : N) (c e : ℤ) (w : List ℤ) : Bool :=
  let z := wtAt w
  (List.finRange 32).all (fun i => (r i != 1) ||
    (localSum (fun l => z l * r l) i + z i * (localSum r i - 4) ==
      (if i = j then c else 0) + (if i = k then e else 0)))

private theorem combine (r : N → ℤ) (j k : N) (c e : ℤ) (w : List ℤ)
    (ok : valid r j k c e w) (s : N → ℤ) (p q : N)
    (h : Model3 r s p q) :
    c * s j + e * s k = -2 * (wtAt w p - wtAt w q) := by
  let z := wtAt w
  let u := fun i => z i * r i
  let v := fun i => z i * (stencil r i - 4)
  have bound (i : N) :
      u i * stencil s i + v i * s i =
        -2 * ((if i = p then z i else 0) - (if i = q then z i else 0)) := by
    have eq : (z i * (r i * stencil s i) + z i * (s i * stencil r i)) =
        z i * (4 * s i) - z i * (2 * ((if i = p then 1 else 0) - (if i = q then 1 else 0))) := by
      simpa only [Int.mul_add, Int.mul_sub] using congrArg (fun a => z i * a) (h.2.2.2.2 i)
    dsimp only [u,v]
    rw [Int.mul_assoc, Int.mul_assoc, Int.sub_mul, Int.mul_sub,
      Int.mul_comm (stencil r i) (s i)]
    rw [Int.mul_left_comm (z i) 2, Int.mul_sub (z i) (if i = p then 1 else 0)] at eq
    simp only [mul_ite,Int.mul_one,Int.mul_zero] at eq
    omega
  have total := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => bound i)
  rw [Finset.sum_add_distrib, stencilShift, ← sumL, Finset.sum_sub_distrib,
    Fintype.sum_ite_eq',Fintype.sum_ite_eq', ← Finset.sum_add_distrib] at total
  have coeff (i : N) :
      stencil u i * s i + v i * s i =
      (if i = j then c * s i else 0) + (if i = k then e * s i else 0) := by
    have ss := h.2.2.2.1 i
    by_cases h : r i = 1
    · have x := List.all_eq_true.mp ok i (List.mem_finRange i)
      simp only [h,bne_self_eq_false,Bool.false_or,beq_iff_eq] at x
      rw [← Int.add_mul]
      have replace : stencil u i + v i = (if i = j then c else 0) + (if i = k then e else 0) := by
        dsimp only [v]
        rw [localSum_eq,localSum_eq]
        exact x
      rw [replace,Int.add_mul]; split_ifs <;> simp
    · rw [if_neg h] at ss
      simp [ss]
  simp only [coeff,Finset.sum_add_distrib,Fintype.sum_ite_eq'] at total
  exact total

private def separate (r : N → ℤ) (j k : N) (c e : ℤ) (w : List ℤ)
    (allow : N → N → Bool) : Bool :=
  let xs := ((List.finRange 32).filter fun i => r i == 1).map fun i => (i, wtAt w i)
  r j == 1 && r k == 1 && valid r j k c e w &&
    xs.all (fun a => xs.all (fun b =>
      let z := -2 * (a.2 - b.2)
      a.1 == b.1 || (z != c+e && z != c-e && z != -c+e && z != -c-e) || allow a.1 b.1))

private theorem separated (r : N → ℤ) (j k : N) (c e : ℤ) (w : List ℤ)
    (allow : N → N → Bool) (ok : separate r j k c e w allow) (s : N → ℤ) (p q : N)
    (h : Model3 r s p q) : allow p q := by
  let xs := ((List.finRange 32).filter fun i => r i == 1).map fun i => (i, wtAt w i)
  have mem (i : N) (hi : r i = 1) : (i,wtAt w i) ∈ xs := by
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i, beq_iff_eq.mpr hi⟩, rfl⟩
  unfold separate at ok
  dsimp only at ok
  obtain ⟨⟨⟨rj,rk⟩,v⟩,test⟩ := by
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    exact ok
  have eq := combine r j k c e w v s p q h
  have hj := h.2.2.2.1 j
  have hk := h.2.2.2.1 k
  rw [if_pos rj] at hj
  rw [if_pos rk] at hk
  have avoid := List.all_eq_true.mp (List.all_eq_true.mp test _ (mem p h.2.1)) _ (mem q h.2.2.1)
  simp only [Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at avoid
  rcases avoid with (ne|no)|yes
  · exact False.elim (h.1 ne)
  · rcases hj with hj|hj <;> rcases hk with hk|hk <;> rw [hj,hk] at eq <;>
      simp only [Int.mul_neg,Int.mul_one] at eq <;> omega
  · exact yes

private theorem direct (r : N → ℤ) (j k : N) (c e : ℤ) (w : List ℤ)
    (ok : separate r j k c e w (fun _ _ => false))
    (s : N → ℤ) (p q : N) (h : Model3 r s p q) : False := by
  have nope := separated r j k c e w _ ok s p q h
  contradiction

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked0 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 2537) s p q) : False :=
  direct _ 9 12 72 216 [0, 798851874, 809479920, 0, 1904853211, 0, 0, 0, 0, -21396240, -42652368, 0, 1926202651, -2148093998, -2190606290, -1904853103, 275171797, 285799861, 264543733, -3555883957, -1904853211, 561018368, 561018404, 1619006658, 1354509617, 550390322, 571646450, -2169350252, -1397208569, 46692, 21302820, 2433847185]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked1 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 10473) s p q) : False :=
  direct _ 8 8 52 0 [0, -24289173, -144032918, 0, -144032918, 0, 0, 0, 270114088, 306488990, -91054575, 0, 84952827, 0, -67001500, 5983916, 75800600, 42594456, 128896367, -33441413, 128896367, 142565989, -188093908, -257910566, -300387190, -221535742, 176007823, 86419743, 421, 86419743, 117832, 78969332]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked2 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 10601) s p q) : False :=
  direct _ 7 7 0 0 [0, 664176, 39901, 0, 959223, 0, 0, 47196, 0, 885568, -729394, 0, 1109250, 0, -1251980, -381000, -62928, 222536, 221393, -1553178, -697929, 285466, -78660, 475392, 254000, -442784, 1172178, -919321, -666466, 1, 1144, 823784]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked3 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 26729) s p q) : False :=
  direct _ 7 7 12 0 [0, -14741, -14161, 0, -48649, 0, 0, -21157, 63452, 33968, 35128, 0, -33848, 0, 0, -7053, 7050, 640, 60, 62049, 34548, -6927, -5767, -35249, -35248, -33970, -35130, 34549, 33846, 61, 641, 7051]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked4 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 66025) s p q) : False :=
  direct _ 9 9 12 0 [0, 6213, 6770, 0, 682, 0, 0, 0, 0, 1244, 124, -12296, 12300, -120, -1246, -13666, 0, 1240, 120, -12300, 12296, -124, -1238, -13658, -13662, -1242, -122, 12298, -12298, 122, 1242, 13662]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked5 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 67817) s p q) : False :=
  direct _ 24 24 4 0 [0, 68825, 72085, 0, 3616, 0, 0, 0, 3616, -134030, -140550, 0, 278210, -141272, -147792, -144542, 0, 6872, 352, -419114, -3620, 140556, 134036, -3614, -3630, 134036, 140556, -3610, -278204, 362, 6882, 144522]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked6 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 67945) s p q) : False :=
  direct _ 7 7 0 0 [0, 810673, 812753, 0, -2732158, 0, 0, -5460140, 0, 5447596, 5439276, 0, 3284436, 1650546, 1638066, -8732048, 0, -3271924, -3280244, 4363936, 5460140, 558534, 554374, -2188232, -7644196, -3271892, -3263572, 8740400, -1108732, 16, 8336, 2171528]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked7 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 75881) s p q) : False :=
  direct _ 7 7 4 0 [0, -46328, -102510, 0, -102510, 0, 0, -138986, 207320, 114666, 92759, 0, -99, 0, -2302, -94964, 0, -22016, 90350, 161097, 90350, 68239, 46330, -183004, -207326, -114664, -92757, 114670, 101, 114670, 2304, 46324]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked8 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 526569) s p q) : False :=
  direct _ 8 8 84 0 [0, 1946356, 2149706, 0, 209265, 0, 0, 0, 12497388, 16796814, 16390114, 0, 3886790, -24582196, -24988896, -20689498, 12497388, 16796786, 16390086, 0, 3886762, -24582168, -24988868, -20689442, -37073634, -8604718, -8198018, 12078858, 28881594, 5894, 412594, 28881594]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked9 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 526697) s p q) : False :=
  direct _ 7 7 0 0 [0, 2811894, 2813254, 0, 2346085, 0, 0, 3284519, 0, 6097085, 6091645, 0, -7976689, -1870060, -1878220, 1879596, 469217, -466497, -471937, 0, -4222953, -1872780, -1875500, 4689442, 5161387, -3753728, -3748288, -7038255, 7032799, 8, 5448, 463761]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked10 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 532713) s p q) : False :=
  direct _ 9 9 12 0 [0, 8546307, 5010472, 0, 3596288, 0, 0, 0, 5010475, -3859060, 14264057, -31033245, 323225, 0, -7192399, -14647738, 3596285, -2444870, -2505143, 0, 15678235, -31033257, -5778197, -13233548, -10728222, 12789228, -5333889, 4242741, -5333877, 183, 60456, 23577906]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked12 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 534633) s p q) : False :=
  direct _ 7 7 0 0 [0, -88877090, -143650132, 0, -195184968, 0, 0, -208482242, 351098954, 219367894, -179820854, 0, 315823374, 0, -109821810, -136140466, 118502842, 74684342, 74546562, 0, 206139510, 157911770, -131593114, -280824018, -355370414, -173344774, 225843974, 234662786, -166730582, 166, 137946, 182163586]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked13 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 548969) s p q) : False :=
  direct _ 7 7 60 0 [0, -52769670, -52769670, 0, -54078745, 0, 0, -102806800, 197415980, -10701039, -16166801, -75710180, 181020830, 0, 0, -97341720, 51460580, 45995530, 45995530, 0, 62161930, 13548651, 8082889, -108271820, -154152990, -5465421, 341, 124209560, -89258490, 114360, 114360, 81175260]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked14 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 33554921) s p q) : False :=
  direct _ 9 9 4 0 [0, 455718, 381994, 0, 177618, 0, 0, 0, 0, 304934, 301600, -660092, 710352, -251340, -304936, -1015328, -103900, 103896, 100562, -455716, 509314, -455716, -304936, -613252, -713772, 0, -100560, 408794, -509312, 42, 3376, 1216368]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked15 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 33556713) s p q) : False :=
  direct _ 8 8 0 0 [0, 16532139, 12825488, 0, 1277237, 0, 0, 0, 1277237, -26803283, -26865618, 0, 57438017, -34341515, -36895729, -30634864, 9360130, 5046223, 4983888, -88680267, -6260995, 41209636, 6868251, 1214642, -3769116, 0, 36833134, -11244753, -47470501, 130, 62465, 40602380]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked16 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 33556841) s p q) : False :=
  direct _ 7 7 120 0 [0, 742445997, 584719977, 0, 1334041422, 0, 0, -108194448, 0, -4619712, -9131184, 0, 2780860944, -1489511706, -1602181506, -2776277292, 4272592356, 216352716, 211841244, -6620711688, -2776277292, 646874622, 322255338, 2559888516, 2348083332, 0, 432741552, -2988082476, -2357250576, 36060, 4547532, 3199887660]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked17 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 33564777) s p q) : False :=
  direct _ 7 7 56 0 [0, -37212310, -69508044, 0, -69508044, 0, 0, -93680360, 150148368, 75723748, 66137249, 0, -13813025, 0, 2680464, -52406320, -70198656, -6824276, 67436124, 115698913, 67436124, 35748639, 38593576, -134954344, -128047972, 0, -79949993, 74342496, 281, 74342496, 82096, 38593576]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked18 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 33571049) s p q) : False :=
  direct _ 15 15 52 0 [0, 2203196, 5284521, 0, 1961276, 0, 0, 0, 3323787, 8926677, -6124677, -11651673, 521813, -5005183, 0, -9449032, -4444339, -1082605, -1120036, 560276, 5526454, 560276, -8328428, -4444391, -3323813, 0, 3883521, 6647032, -2762969, 542, 37973, 7207876]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked19 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 33571177) s p q) : False :=
  direct _ 7 7 0 0 [0, 179102, 89400, 0, 89102, 0, 0, -1800, 0, 378004, -10796, -179996, -9604, -178208, 0, -369604, 369604, -364804, -3596, -181204, -2404, -181800, -361204, 366004, 370804, 0, 1196, 2396, 4, 1204, -360004, 360004]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked20 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 33572969) s p q) : False :=
  direct _ 12 12 20 0 [0, -13601062, -12001375, 0, -25502208, 0, 0, -21102422, 42104630, -44604890, 41904192, 0, 50705390, -14902506, 0, -6101308, 2900328, 12100796, 11901964, 299036, 24001932, 11901964, 15101338, -36103536, -48004692, 0, -18101880, 12100776, -26903078, 808, 199640, 29903620]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked21 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 33620329) s p q) : False :=
  direct _ 14 14 192 0 [0, 1476703, -115439, 0, -35897, 0, 0, -151372, 0, -1628103, 1787203, -1397161, 1469035, -1556245, 151316, -151340, 0, -1627975, 1787139, -1397161, 1468971, -1556245, 151380, -151404, -151396, 0, -310480, -7760, 7688, 310408, -3104706, 3104802]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked22 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 33622121) s p q) : False :=
  direct _ 7 7 0 0 [0, -11022405, -8806324, 0, -11489023, 0, 0, -23969482, 27410308, 1982772, 1953822, 0, 10730896, -5365498, 4898880, -12713768, 0, 5890216, 5861266, 15687976, 29334880, 6356834, 12713768, -35225196, -14667490, 0, -16650362, 23473714, -25427436, 100, 29050, 24436100]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked23 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 33636457) s p q) : False :=
  direct _ 8 8 2 0 [0, -37967, -112095, 0, -222202, 0, 0, -372266, 296325, -296329, 152053, -72138, 592481, 148076, 0, -296336, 0, 7404, 180, -72140, 440608, 148074, 448200, -448196, -448203, 0, -152050, 440612, -592478, 184, 7408, 296328]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked24 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 34080873) s p q) : False :=
  direct _ 8 8 468 0 [0, -13503412, -16475397, 0, -39492260, 0, 0, -69471186, 29978874, -2971764, -3569260, 0, 72382214, -2972050, -13143850, -69471316, 29978978, -2971972, -3569468, 0, 72382162, -2972154, -13143746, -69471056, -65840722, 0, 19685030, 52636058, -79642882, 60866, 658362, 85587086]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked25 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 34087017) s p q) : False :=
  direct _ 7 7 0 0 [0, -100476, -57923, 0, -190783, 0, 0, -349182, 249531, 84281, -166900, -48579, 481211, 0, 99645, -315967, 50241, 17851, 16201, 0, 364540, 150711, -99645, -382397, -398592, 0, 149049, 398586, -448821, 6, 1656, 298116]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked26 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 34095209) s p q) : False :=
  direct _ 12 12 4 0 [0, 187839, -5003, 0, -197599, 0, 0, -14764, 390442, -385562, 390688, -1146434, 14520, 765876, 0, 370676, 9884, -370916, -380192, 0, 770754, -385562, 5004, -400204, -19646, 0, 375310, -375802, -775636, 366, 9642, 395322]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked27 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 37765225) s p q) : False :=
  direct _ 8 8 12 0 [0, 206721, -307622, 0, -302456, 0, 0, -403360, 403358, -403352, 827136, -201558, 806472, -211890, 0, -403364, 403362, -403356, 827132, -201558, 806468, -211890, 0, -403356, -1230244, 0, -413692, -20420, -393028, 244, 10088, 816808]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked28 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 100663529) s p q) : False :=
  direct _ 8 8 252 0 [0, 1080792256, 1090643216, 0, 205520895, 0, 0, 0, -792318782, 410971216, 391269296, -792318824, 1574716044, -987918122, -987918122, -1985757876, -792318670, 410971132, 391269212, -792318880, 1574715960, -987918094, -987918094, -1985757708, -2376956304, 0, 0, 1183517364, -792318852, 70616, 19772536, 2768155068]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked29 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 100663657) s p q) : False :=
  direct _ 7 7 0 0 [0, -30134, -29894, 0, -59540, 0, 0, -104439, 0, -44419, -45379, -14641, 118592, 74909, 74429, -74181, -90286, -14161, -15121, 134697, 148850, 30018, 30498, -134697, -119568, 0, 0, 163979, -148850, 8, 968, 43923]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked30 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 100665449) s p q) : False :=
  direct _ 12 12 4 0 [0, 370334092, 370461612, 0, 82510245, 0, 0, 658798744, -329271050, -823050912, -823560992, 0, 658285464, -411397134, -411652174, 164763844, 1646868546, 165018888, 164508808, -3128973244, -1317854136, 576417626, 576672666, 1152833644, 988326440, 0, 0, -1482361340, -329271056, 1604, 511684, 164250564]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked31 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 100671593) s p q) : False :=
  direct _ 7 7 0 0 [0, -24561123, -9704705, 0, -50591440, 0, 0, -86888886, 67479476, 32796634, -59353004, -18357230, 130823048, 0, 29640168, -71542712, -44986342, 2104286, 2031692, 40850364, 100130700, 51153938, 21513696, -102235060, -104266678, 0, 0, 98099082, -126759812, 74, 72668, 75605948]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked32 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 369098857) s p q) : False :=
  direct _ 8 8 36 0 [0, 226353, 229823, 0, 463849, 0, 0, 306684, 4, 321294, 307414, -621028, -628690, -152976, -146036, 306672, 32, 321282, 307402, -621036, -628702, -152984, -146044, 306696, 18, 0, 0, -935380, 0, 724, 14604, 306684]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked33 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 2147484137) s p q) : False :=
  direct _ 16 16 20 0 [0, -814383, 1238467, 0, 425094, 0, 0, 0, 0, -918788, -5024488, 1699376, -3397742, 3326122, -779578, 4245920, 849178, 2477954, -1627746, -849188, -1000, -849188, -849188, -2547564, -849188, -2477944, 1627756, 1697356, 1010, 70610, 4176310, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked34 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 2147485929) s p q) : False :=
  direct _ 8 8 52 0 [0, -135929711, 116387809, 0, 156314949, 0, 0, 0, 351706916, 330478394, -174156646, 0, 390777174, -470631454, -975266494, -722948974, -429861004, 701720426, 197085386, -1172345094, -351706942, 410319102, 410319102, -351706890, -547098870, 60305566, 564940606, -547098922, 6786, 1693406, 506328446, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked35 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 2147486057) s p q) : False :=
  direct _ 7 7 28 0 [0, -2496269, -1307639, 0, -1269290, 0, 0, 556, 0, -2693672, -7448192, 0, -5076576, 7371494, 239714, 7611764, -556, 2376690, -2377830, 7615156, 5075450, -4996486, -2619226, -7610624, -5074310, -2378956, 2375564, 7611764, 3948, 158484, 4913004, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked36 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 2147493993) s p q) : False :=
  direct _ 7 7 36 0 [0, -6905133, -5815640, 0, -5815640, 0, 0, -11504542, 18415690, 9228956, 12265, 0, 4623351, 0, -11407942, -11456242, -4557142, 9132392, 2366090, 48481, 2366090, 4659567, 6796494, -11552806, -13864572, -4605424, 4611267, 54324, 181, 54324, 6820626, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked37 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 2147549545) s p q) : False :=
  direct _ 9 9 12 0 [0, -50839, -27252, 0, -25950, 0, 0, -104044, 0, 99326, 4966, 52146, -242, 49542, 2356, -104048, 0, 99322, 4962, 52142, -246, 49538, 2364, -104040, -104044, -99324, -4964, -244, 244, 4964, 99324, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked38 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 2147551337) s p q) : False :=
  direct _ 12 12 8 0 [0, 4589, 98849, 0, 103934, 0, 0, -496, 500, 189008, -188032, 0, -488, -9674, -198194, -208364, 0, 189020, -188020, -207388, -416236, 198202, 9682, 207372, -488, -189012, 188028, -208372, 484, 19844, 396884, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked39 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 2148010089) s p q) : False :=
  direct _ 8 8 12 0 [0, -762968, -580528, 0, -767529, 0, 0, -1343496, 767850, 940852, 211092, 0, 383444, 182438, -182442, -1343500, 767850, 940848, 211088, 0, 383440, 182442, -182438, -1343492, -1535376, -365204, 364556, -324, 324, 19204, 748964, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked40 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 2148016233) s p q) : False :=
  direct _ 7 7 0 0 [0, -13010496, -11117795, 0, -13285003, 0, 0, -21144762, 14094100, 15170492, -1076380, 3250824, 15184916, 0, -2709022, -20602960, 11926892, 14086888, 7599688, 0, 7592452, 6501636, -7043438, -21686564, -29279028, -6494424, 9752448, 6508848, 12, 7224, 6494424, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked41 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 2181038313) s p q) : False :=
  direct _ 8 8 180 0 [0, -6420749, 6261042, 0, 9632903, 0, 0, 0, 3368247, 9262791, -6311830, 105230, -13055552, 105230, 3368217, 3578677, 3368267, 9262731, -6311890, 105250, -13055612, 105250, 3368297, 3578797, 10104771, 0, -6740118, -6529638, 3604, 214084, 15788705, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked42 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 2181038441) s p q) : False :=
  direct _ 19 19 8 0 [0, -79799, 17411750, 0, 14268477, 0, 0, 6128572, 0, -6288162, -38046572, -3063470, -25473472, 3223068, -6288170, 31600424, -19183686, 19183694, -12574716, 3223068, -1624, -3063478, -6288162, -19343280, -6607354, 0, 12574712, 12734310, 1620, 161210, 31919620, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked43 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 2181040233) s p q) : False :=
  direct _ 7 7 92 0 [0, -7775062510, 2071510432, 0, 4681296827, 0, 0, -11407061744, 10384848882, 20715401112, -3093680882, 0, -10384848928, 5165276138, -4143063230, -10384848836, -3093765660, 18670975388, -5138106606, 5083937190, -6295997480, -5111021898, 11434146452, -12429274560, -7236871302, 0, -7291125634, -1103594222, 42412, 54296652, 23863378646, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked44 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 2181054569) s p q) : False :=
  direct _ 8 8 28 0 [0, -390352998, -553906689, 0, -488767132, 0, 0, -911926162, 391770498, 129330180, 781654944, 194942216, 521096716, 64663102, 0, -652320844, -131220166, 1167751480, 262444280, -193052216, 1886052, -62773102, 1167751480, -1171531480, -1432081812, 0, -260554280, -258664280, 3948, 1893948, 907201148, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked45 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 22 2248147049) s p q) : False :=
  direct _ 8 8 36 0 [0, -220278, -10498, 0, 232957, 0, 0, -230034, 734, 651066, -188054, -232962, -465184, 21718, 441278, -230046, 750, 651054, -188066, -232970, -465196, 21722, 441282, -230022, 2208, 0, 0, -232966, 724, 44164, 883284, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked46 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 4790) s p q) : False :=
  direct _ 8 8 368 0 [-409955205664, 0, 0, -121199733540, 0, 0, 190026949036, 0, 708205795264, 0, 1095218934752, -183067707620, 0, 216448297360, 432426416116, -1285716739880, 819910072768, -340656795516, -478781743856, 190026949036, 274837328220, -741115867656, -52372518044, 65819128552, -275308523056, -268821154148, -957564503760, 615964979828, -26421687068, 338744, 470856092, 603461436664]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked47 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 5030) s p q) : False :=
  direct _ 4 4 0 0 [10273531, 0, 0, 1441557, 23418408, 0, 17557924, 0, 0, 0, 23447872, 35198304, 0, -8, -11768, -41017564, 13174333, -17581492, -29302460, 4413047, -38104986, -4395375, -5848716, 55686470, 38093210, -13192005, -11738664, -20511726, 11756336, 8, 11768, 5831044]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked48 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 37046) s p q) : False :=
  direct _ 6 6 172 0 [-434875803, 0, 0, -434875803, 0, 0, -258667166, 0, 536007677, 842130224, 142756758, -115136237, 0, -459379042, -115522892, 0, 353579908, -248555806, 813346466, 353579908, 248944183, -362916236, -401811268, -402199731, -651143053, -344243580, -305348548, 861, 411147596, 401811354, 387516, 411147596]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked49 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 37286) s p q) : False :=
  direct _ 4 4 0 0 [-9916643, 0, 0, 38319303, -11373634, 0, 14130824, 0, 0, -68084958, -14224820, -22715834, 0, -18, -46998, 0, 7073239, 22731542, -16997718, -41162707, 5702462, 11373598, 25551456, -28434022, -5749478, 22715870, 8538012, 28387006, -38327121, 18, 46998, 4237653]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked50 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 37526) s p q) : False :=
  direct _ 5 5 0 0 [-304825, 0, 0, 356793, 0, 20600, -4476, 0, -658670, 0, -48948, 664566, 0, -108, -26748, 0, 311485, 5968, 7460, -350133, -685346, 20816, 17796, 637890, 658598, 17832, 20852, -664638, -350097, 72, 26676, 311521]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked51 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 70310) s p q) : False :=
  direct _ 4 4 0 0 [5459226, 0, 0, 33605880, 27659818, 0, 14021448, 0, -25524212, 0, -35851934, -10710800, 0, -8182489, -7990882, 21824204, 0, 17539612, 9159506, -29418900, -24939900, 21823932, -5647488, 7400152, 24933482, 25134580, 44225894, -42473230, -43836262, 136, 6282, 13242456]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked52 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 98982) s p q) : False :=
  direct _ 4 4 0 0 [-11616497, 0, 0, 48043337, 22986686, 0, -586378, 0, -24470273, 0, -48401032, 228683, 48887773, -12021124, -24100828, 0, 0, 469082, 428093, -48442089, -48055087, 24634433, 527764, 47585971, 47216526, 24276738, 48342418, -47685642, -48148883, 34, 99637, 23279892]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked53 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 102566) s p q) : False :=
  direct _ 4 4 0 0 [-25887743, 0, 0, 54240622, 162065252, 0, 50025438, 0, 15430534, 112885640, -74732166, -108305952, 0, 6358895, -24648280, 0, 0, -40020366, -2712692, -32844856, 1750048, 25552502, -87391534, 38270292, -1808522, -32728012, 117523698, -38328766, -100226220, 26, 58448, 94683888]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked54 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 103046) s p q) : False :=
  direct _ 4 4 0 0 [-135616884, 0, 0, 319150234, 135616984, 652897146, 62275094, 0, 3649182, 0, -308202538, 198130128, 0, 9182555, -245808344, 0, 0, -249338426, 14716028, -201779460, -579555456, -153982094, 172466454, 329978780, 579436306, 106423128, 44029034, -330097930, -154101344, 50, 119100, 183295100]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked55 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 594470) s p q) : False :=
  direct _ 4 4 20 0 [19247570, 0, 0, 57657540, 38409977, 0, -38466741, -106744925, 38409973, 0, -38466749, -106744929, 0, 8541768, 25625506, 76876922, 0, 47008513, 42709446, 0, -28379, 47008515, 42709442, -46980336, -28391, 47008511, 42709450, -46980324, -128127934, 202, 56568, 17026968]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked56 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 626726) s p q) : False :=
  direct _ 4 4 0 0 [-350097, 0, 0, 408651, 1497559, 0, -38501, -1537433, 1515891, -39758, 7561, -1519101, 0, -3094, 13749, 0, 0, 39990, 7793, 0, 738695, 30824, 26125, -778801, -783500, 49156, -10539, 733996, -1554508, 116, 44689, 1480484]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked57 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 536871606) s p q) : False :=
  direct _ 6 6 108 0 [-3363725649, 0, 0, -286638519, 0, 0, 339372432, 0, 1602732687, 0, 3989736600, 1602732687, -912649470, -2164554543, 3638967441, -7066823730, 7979414772, -8880667515, -1251963474, 1825240512, -1146378738, -5019250731, -2960222469, 5007795522, 2047631481, -4785404553, -6844432815, 2047631481, 58428, 0, 11396727, 6154232688]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked58 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 536871846) s p q) : False :=
  direct _ 4 4 16 0 [-1102720, 0, 0, 1102728, 5172365, 0, 2453100, 0, 0, 0, 1472892, 2721853, -1227852, -1962992, -21121, -2698140, 3433288, -3904867, -1963000, 492696, -4192157, -1717944, -2698144, 6379080, 5398888, -2208040, -1227840, -3702061, 2592, 0, 21121, 3923392]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked59 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 536875190) s p q) : False :=
  direct _ 6 6 0 0 [-993066, 0, 0, -250429, 0, 0, 198438, 0, 1387354, 493945, 694971, -587545, 0, -249563, 792896, -897729, 1590112, -1288568, 98791, 398613, 585823, -1194097, -396020, -491352, -590138, -794628, -1592705, 1384761, 5, 0, 4320, 1191504]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked60 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 536875430) s p q) : False :=
  direct _ 4 4 0 0 [24412764, 0, 0, 16909085, 164019598, 0, 96147458, 0, 0, 24530604, 43341536, 56904216, 0, 692849, -58920, -139547914, 71793614, -93493902, -98859994, 9523366, -144972986, -23027066, -67813220, 215439822, 144914126, -58289914, -13503760, -75950828, 60, 0, 58920, 81316920]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked61 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 536875670) s p q) : False :=
  direct _ 5 5 8 0 [-46704221, 0, 0, -10047266, 0, -73198694, -19978984, 0, -12742344, 0, 80435330, 39727032, 0, -23106917, 115548, -60571566, 67058204, -13665748, -26927162, 115548, -13088168, -26984852, -40073516, 99952610, 12973112, -40188900, -27100236, -39496264, 164, 0, 115220, 66942820]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked62 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 536875910) s p q) : False :=
  direct _ 4 4 0 0 [-1431297, 0, 0, 1219746, 6490302, 445642, 2425972, 0, 0, 0, 3618688, 5275076, 0, -2430482, -22540, -6067200, 5680138, -5257036, -3218116, -4500, -6499322, -1629338, -4041790, 11310716, 6476792, -4046300, -1633848, -5266056, 10, 0, 22540, 5675628]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked63 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 536907926) s p q) : False :=
  direct _ 5 5 60 0 [-24360796, 0, 0, -24360796, 0, -18204800, -11686616, 0, 5860069, 22616056, 18863156, 7242079, 0, -757161, 7209460, 0, 25447150, -23998668, 32920, 25447150, 20410729, -16690418, -30582692, 21792739, 1382311, -34203882, -20311608, 301, 21825960, 0, 32920, 21825960]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked64 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 536908166) s p q) : False :=
  direct _ 4 4 72 0 [-538703, 0, 0, 213980, 432274, 1095447, 412139, 0, 0, -409967, -448101, 217208, 0, 0, -17981, 0, 862370, -649500, 17981, -212888, -862382, -432274, -2154, 416435, 846567, -217208, -647328, 212900, 2166, 0, 17981, 647316]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked65 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 536937126) s p q) : False :=
  direct _ 4 4 0 0 [-1851334, 0, 0, 822734, 4550948, 0, 2347832, 0, 2397704, 0, 194588, -677408, -2083316, -1003664, -774712, 313188, 0, -3169996, -969280, 1404708, -1112796, -3122564, -1428404, 1160228, 3193692, -1452140, -945584, -1475836, 20, 0, 2420, 3146260]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked66 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 536940710) s p q) : False :=
  direct _ 4 4 0 0 [-461861, 0, 0, -851205, 2293096, 0, -925480, 0, -111742, 4291288, -1406184, -1109080, 0, -351656, -1258072, 2331224, 0, -1145890, 2072248, 1553858, 1849202, -332594, -1960504, -1035906, -1849640, -2367154, 2478894, -1295758, 2, 0, 440, 739240]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked67 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 536941190) s p q) : False :=
  direct _ 4 4 0 0 [-223716536, 0, 0, 118451877, 276309854, 378589452, 187529320, 0, 227091384, 0, 52593400, 59342932, 0, 8281074, -105342600, -240278684, 0, -332278020, -157935918, 6593732, -394995554, -292872002, 16562066, 348684122, 394839672, -45999750, -181091716, -108561402, 82, 0, 155964, 269716204]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked68 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 536969382) s p q) : False :=
  direct _ 4 4 0 0 [-576835, 0, 0, 2125502, 1807666, 0, 4746106, 0, 3769690, -7030538, 817510, -1149086, -5568200, 1635008, 2289016, 0, 0, -1476090, -4419102, -158906, 168098, -2457102, 649424, -1149110, 5395518, 1139918, -4909620, 3111110, 12, 0, 4584, 1966584]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked69 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 536969862) s p q) : False :=
  direct _ 4 4 0 0 [-436446176, 0, 0, 109355756, 681628208, 42257222, 122862394, 0, 341140002, 0, 108704524, -13072170, -232001386, -156520325, -245724976, 0, 0, -586430510, -354429312, 40954382, -423482294, -368587558, -313040838, 967655582, 655049212, -258797334, -82342856, -327416036, 188, 0, 434468, 640674014]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked70 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 536973446) s p q) : False :=
  direct _ 4 4 96 0 [-3516734832, 0, 0, 158687796, 5032784664, 4347018240, -16981992, 0, 3349544520, 4386650568, -3020786016, -1343214216, 0, -1011644604, -3026454360, 0, 0, -6364685232, 11313648, 1014501888, -2329351152, -3009495456, -2023312296, 4347018144, 2318060592, -4369691664, 1020124056, -340025928, 23088, 0, 11313648, 4018305864]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked71 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 537461286) s p q) : False :=
  direct _ 4 4 20 0 [-39362248, 0, 0, -13074693, 64311004, 0, 23466918, -5789156, 64311000, 0, 23466914, -5789160, -17815932, -23176024, -46642940, 17234148, 0, -52436946, -11878904, 0, 8762526, -52436944, -11878908, -8762524, 8762514, -52436948, -11878900, -8762516, 4848, 0, 290892, 70105008]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked72 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 537464870) s p q) : False :=
  direct _ 4 4 0 0 [-2589090, 0, 0, -1768565, 7299706, 0, 1408212, 2596482, 2583554, 8724510, -2356236, -2119670, 0, -707794, -5653120, 944328, 0, -5414730, 473084, 0, 3769968, -3056654, -4243068, -1411892, -3773648, -7772806, 5189236, 463868, 16, 0, 3696, 4703240]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked73 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 8201 537497606) s p q) : False :=
  direct _ 4 4 12 0 [-153913, 0, 0, -78896, 305246, 165062, -160130, 5166, 305250, 165050, -160134, 5170, 0, -82528, -315340, 0, 0, -310416, 4924, 0, -2340, -310418, 4928, 147694, -2340, -310414, 4920, 147706, 244, 0, 4924, 300324]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked74 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 268435465 17830038) s p q) : False :=
  direct _ 25 25 84 0 [-1749574, 0, 0, -156054, 0, -1902688, -1902632, 0, 1749574, 1749588, 1749560, 345938, 0, -1902688, -1902632, -113362, 1749574, 1749588, 1749560, 345938, 0, -1902688, -1902632, -113362, 0, -192824, -192880, -3765554, 2947, 266462, 266434, 3459382]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked75 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 268435465 17830278) s p q) : False :=
  direct _ 11 11 64 0 [-116286376, 0, 0, 104457028, 251287062, 116286376, 116286376, 0, 0, -139934832, -139934832, 12804772, 0, -99528002, -99528002, 22673064, 203990150, 116286376, 116286376, -115305864, 0, -35472684, -35472684, -233548144, 0, -53211602, -53211602, 22673064, 5136, 975392, 975392, 186251232]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked76 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 268435465 537923734) s p q) : False :=
  direct _ 24 24 44 0 [-167918464, 0, 0, -32823597, 0, -167918464, -88791560, 0, 358990996, 55972814, 143306830, -94073860, 0, -167918464, -88791560, -55972814, 358990996, 55972814, 143306830, -94073860, 0, -167918464, -88791560, -55972814, -222433712, -96998672, -176125576, 110488084, 4862, 0, 1457544, 350783884]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked77 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 268435465 537923974) s p q) : False :=
  direct _ 4 4 0 0 [-610956076, 0, 0, 353764381, 888179194, 619823242, 602088910, 0, 0, -909864240, -514382988, -21684912, 0, -378068788, -189195328, -88027790, 1002164612, 250299752, 157999380, -601766908, 0, 109712836, -96894956, -760410158, -188551592, -510110540, -303502748, 848116080, 134, 0, 321868, 588949028]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked78 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 268435465 537925654) s p q) : False :=
  direct _ 5 5 0 0 [-797159108, 0, 0, 324456777, 0, -1545017250, -403092500, 1028211251, 2241659873, 347021955, 1036552983, 0, 0, -1831797794, -916069905, -633802499, 2172050170, 927010350, 526174291, -1367779339, 0, -741430707, -515233846, -123423807, -2030916595, -62840124, -289036985, 756884290, 128, 0, 342016, 1719656448]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked79 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 268435465 537925894) s p q) : False :=
  direct _ 4 4 0 0 [-5542875, 0, 0, 193321, 12527089, 3908107, 7177643, -1828053, 0, -10060393, -3714750, 0, 0, -9644411, -3298768, -3492125, 11695125, -638571, -2882714, -164125, 0, -1054625, -7400268, -4324161, 2911910, -10476375, -4130732, 7787054, 36, 0, 29232, 14771232]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked80 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 268435465 537991174) s p q) : False :=
  direct _ 4 4 24 0 [-2868725245, 0, 0, 1458413682, 5495200482, 2747602785, 2989847729, -2674587508, 4094868395, -431377715, 358392906, 0, 0, -1041969649, -1410306487, -3358194719, 0, -4579337967, -3052893670, 683581819, 0, -1778643325, -1410306487, 53091857, 1715566904, -3484276461, -2326169002, 3295148778, 5082, 0, 9954084, 5126863644]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked81 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 268435465 1610616982) s p q) : False :=
  direct _ 8 8 8 0 [-7063883, 0, 0, -8250982, 0, -5893628, -5893628, 0, 8251226, 1195762, 1195762, 7072182, 0, -4731912, -4731912, -34046, 5927794, -4680908, -4680908, 11719046, 8148970, -7055344, -7055344, 2425566, 3485024, -10591496, -10591496, 122, 16962, 0, 0, 2391642]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked82 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 268435465 1610617222) s p q) : False :=
  direct _ 4 4 28 0 [-56148871, 0, 0, -36864675, 134485462, 29355926, 29355926, 0, 0, -48810390, -48810390, 112640266, 0, -73386840, -73386840, -53932376, 90454534, -36520198, -36520198, 29351978, -80899544, -31742696, -31742696, 88063816, 85328614, -88063816, -88063816, 1974, 172242, 0, 0, 34133414]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked83 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 268435465 1610682502) s p q) : False :=
  direct _ 4 4 4 0 [-628239, 0, 0, -262874, 1206281, 108598, 108598, 0, 730562, -258693, -258693, 734410, 0, -575949, -575949, -425854, 0, -784777, -784777, 625980, -166995, -521734, -521734, 843174, 1043302, -889023, -889023, 168, 2091, 0, 0, 417488]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked84 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 268435465 1611141142) s p q) : False :=
  direct _ 7 7 48 0 [-5606578, 0, 0, 30875796, 0, -13326964, -13326964, -30871928, 22212908, 6768280, 6768280, -48643816, 0, 15435012, 15435012, 21993696, 4656400, 17762248, 17762248, 0, -9087828, 2109952, 2109952, 4652544, -24536312, 10995896, 10995896, 5784, 105762, 0, 0, 26652024]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked85 (s : N → ℤ) (p q : N)
    (h : Model3 (occupancy 268435465 1611206662) s p q) : False :=
  direct _ 13 13 32 0 [-125888281, 0, 0, 1667176177, 1279300074, 912121627, 912121595, -3606821308, 503554860, 136376413, 136376381, -2055330880, 0, 1551774284, 1551774252, 503276276, 0, 387874343, 387874375, 0, -2851766734, 775746950, 775746982, 1551770764, -524531092, 1736, 1768, 280336, 10486364, 0, 0, 2055327376]
    (by decide +kernel) s p q h

private def pt (i j : N) : Bool := (i == 7 && j == 22) || (i == 22 && j == 7)

private abbrev rare := occupancy 22 532841

private theorem forcedEnd (s : N → ℤ) (p q : N) (h : Model3 rare s p q) :
    pt p q := by
  exact separated rare 7 7 54 0 [0, 957219329, 672702431, 0, 866803986, 0, 0, -192203221, 0, 1160795058, 3459640131, -2671878953, -1933404556, 0, -591761262, -1537608083, 1925811193, -1526253125, -1537608083, 0, 373033880, -3071437021, -192203194, 1153201695, 2690827328, 757440295, -1541404778, -3082827106, -1141846710, 17550, 11372508, 3455843436] pt (by decide +kernel) s p q h

private def cuts (i j : N) (c : ℤ) (w : List ℤ) : Bool :=
  rare i == 1 && rare j == 1 && c != 0 && wtAt w 7 == wtAt w 22 &&
  valid rare i j c c w

private def apart (s : N → ℤ) (i j : N) : Prop :=
  rare i ≠ 2 ∧ rare j ≠ 2 ∧ s i ≠ s j

private theorem cutSound (i j : N) (c : ℤ) (w : List ℤ) (ok : cuts i j c w)
    (s : N → ℤ) (p q : N) (h : Model3 rare s p q) : apart s i j := by
  have forced := forcedEnd s p q h
  simp only [pt,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at forced
  simp only [cuts,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨hi,hj⟩,nz⟩,same⟩,eq⟩ := ok
  have sum := combine _ _ _ _ _ _ eq s p q h
  have weight : wtAt w p = wtAt w q := by
    rcases forced with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact same
    · exact same.symm
  rw [weight,Int.sub_self,Int.mul_zero] at sum
  have spin := h.2.2.2.1 i
  rw [if_pos hi] at spin
  refine ⟨by omega,by omega,?_⟩
  intro e
  rw [←e] at sum
  rcases spin with x|x <;> rw [x] at sum <;> simp only [Int.mul_neg, Int.mul_one] at sum <;> omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked11 (s : N → ℤ) (p q : N)
    (h : Model3 rare s p q) (link : Linked rare s) : False := by
  let pairs : List (N × N) := [(9, 11), (12, 14), (16, 18), (20, 22), (21, 23), (24, 26), (25, 27), (28, 30), (29, 31)]
  have cover : ∀ i j : N, i.val ^^^ j.val = 2 → rare i ≠ 0 → rare j ≠ 0 →
      (i,j) ∈ pairs ∨ (j,i) ∈ pairs := by decide +kernel
  have off : ∀ i j : N, (i,j) ∈ pairs → apart s i j := by
    intro i j t
    simp only [pairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at t
    rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact cutSound _ _ 54 [0, 957220377, 672703152, 0, 866804904, 0, 0, -192203400, 0, 1160796312, 3459643812, -2671881792, -1933406616, 0, -591761916, -1537609704, 1925813208, -1526254746, -1537609704, 0, 373034292, -3071440308, -192203400, 1153202904, 2690830158, 757441092, -1541406408, -3082830366, -1141847892, 17550, 11372508, 3455847108] (by decide +kernel) s p q h
    · exact cutSound _ _ 54 [0, 957217110, 672700884, 0, 866802015, 0, 0, -192202752, 0, 1160792370, 3459632148, -2671872774, -1933400082, 0, -591759918, -1537604520, 1925806728, -1526249562, -1537604520, 0, 373032996, -3071429940, -192202752, 1153199016, 2690821086, 757438554, -1541401224, -3082819998, -1141844058, 17550, 11372508, 3455835444] (by decide +kernel) s p q h
    · exact cutSound _ _ 54 [0, 957219152, 672702326, 0, 866803824, 0, 0, -192203164, 0, 1160794824, 3459639456, -2671878452, -1933404202, 0, -591761172, -1537607762, 1925810812, -1526252804, -1537607762, 0, 373033820, -3071436460, -192203164, 1153201434, 2690826800, 757440148, -1541404484, -3082826518, -1141846476, 17550, 11372508, 3455842788] (by decide +kernel) s p q h
    · exact cutSound _ _ 1 [0, 20625850, 14495173, 0, 18677610, 0, 0, -4141532, 0, 25012434, 74547198, -57572777, -41660372, 0, -12751079, -33131878, 41496752, -32887205, -33131878, 0, 8038013, -66182324, -4141532, 24848814, 57981070, 16321077, -33213688, -66427754, -24604141, 378, 245052, 74465388] (by decide +kernel) s p q h
    · exact cutSound _ _ 108 [0, 2441633268, 1715899980, 0, 2211005763, 0, 0, -490263486, 0, 2960905338, 8824698954, -6815312112, -4931643876, 0, -1509438870, -3922063554, 4912275012, -3893099736, -3922063554, 0, 951518496, -7834487388, -490263486, 2941536582, 6863644794, 1932045576, -3931747932, -7863540738, -2912572656, 44766, 29008476, 8815014468] (by decide +kernel) s p q h
    · exact cutSound _ _ 18 [0, 321042344, 225618056, 0, 290717892, 0, 0, -64463140, 0, 389319720, 1160330724, -896123030, -648445690, 0, -198471162, -515699270, 645898942, -511890920, -515699270, 0, 125112044, -1030131052, -64463140, 386772990, 902478146, 254038342, -516972644, -1033951174, -382964622, 5886, 3814236, 1159057332] (by decide +kernel) s p q h
    · exact cutSound _ _ 108 [0, 1911480566, 1343326040, 0, 1730929347, 0, 0, -383812462, 0, 2318002998, 6908588946, -5335501064, -3860834320, 0, -1181693838, -3070464542, 3845671048, -3047789672, -3070464542, 0, 744915008, -6133382440, -383812462, 2302839618, 5373339206, 1512539932, -3078046124, -6156127402, -2280164856, 35046, 22709916, 6901007364] (by decide +kernel) s p q h
    · exact cutSound _ _ 108 [0, 1911480620, 1343326040, 0, 1730929293, 0, 0, -383812462, 0, 2318002998, 6908588946, -5335501064, -3860834320, 0, -1181693838, -3070464542, 3845671048, -3047789672, -3070464542, 0, 744915008, -6133382440, -383812462, 2302839618, 5373339206, 1512539824, -3078046124, -6156127402, -2280164748, 35046, 22709916, 6901007364] (by decide +kernel) s p q h
    · exact cutSound _ _ 108 [0, 2264912724, 1591706640, 0, 2050977573, 0, 0, -454779258, 0, 2746600830, 8185984902, -6322033524, -4574701428, 0, -1400188662, -3638192430, 4556734404, -3611325000, -3638192430, 0, 882649560, -7267442928, -454779258, 2728633914, 6366867870, 1792208076, -3647175996, -7294393302, -2701766484, 41526, 26908956, 8177001444] (by decide +kernel) s p q h
  obtain ⟨i,j,t,h1,h2,d⟩ := link
  rcases cover i j t h1 h2 with l|l
  · obtain ⟨a,b,g⟩ := off i j l
    exact d.elim a (fun f => f.elim b g)
  · obtain ⟨b,a,g⟩ := off j i l
    exact d.elim a (fun f => f.elim b (Ne.symm g))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem noModel3 (D H : Nat) (h : (D,H) ∈ labels3) (s : N → ℤ) (p q : N)
    (hM : Model3 (occupancy D H) s p q)
    (hL : Linked (occupancy D H) s) : False := by
  simp only [labels3,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact checked0 s p q hM
  · exact checked1 s p q hM
  · exact checked2 s p q hM
  · exact checked3 s p q hM
  · exact checked4 s p q hM
  · exact checked5 s p q hM
  · exact checked6 s p q hM
  · exact checked7 s p q hM
  · exact checked8 s p q hM
  · exact checked9 s p q hM
  · exact checked10 s p q hM
  · exact checked11 s p q hM hL
  · exact checked12 s p q hM
  · exact checked13 s p q hM
  · exact checked14 s p q hM
  · exact checked15 s p q hM
  · exact checked16 s p q hM
  · exact checked17 s p q hM
  · exact checked18 s p q hM
  · exact checked19 s p q hM
  · exact checked20 s p q hM
  · exact checked21 s p q hM
  · exact checked22 s p q hM
  · exact checked23 s p q hM
  · exact checked24 s p q hM
  · exact checked25 s p q hM
  · exact checked26 s p q hM
  · exact checked27 s p q hM
  · exact checked28 s p q hM
  · exact checked29 s p q hM
  · exact checked30 s p q hM
  · exact checked31 s p q hM
  · exact checked32 s p q hM
  · exact checked33 s p q hM
  · exact checked34 s p q hM
  · exact checked35 s p q hM
  · exact checked36 s p q hM
  · exact checked37 s p q hM
  · exact checked38 s p q hM
  · exact checked39 s p q hM
  · exact checked40 s p q hM
  · exact checked41 s p q hM
  · exact checked42 s p q hM
  · exact checked43 s p q hM
  · exact checked44 s p q hM
  · exact checked45 s p q hM
  · exact checked46 s p q hM
  · exact checked47 s p q hM
  · exact checked48 s p q hM
  · exact checked49 s p q hM
  · exact checked50 s p q hM
  · exact checked51 s p q hM
  · exact checked52 s p q hM
  · exact checked53 s p q hM
  · exact checked54 s p q hM
  · exact checked55 s p q hM
  · exact checked56 s p q hM
  · exact checked57 s p q hM
  · exact checked58 s p q hM
  · exact checked59 s p q hM
  · exact checked60 s p q hM
  · exact checked61 s p q hM
  · exact checked62 s p q hM
  · exact checked63 s p q hM
  · exact checked64 s p q hM
  · exact checked65 s p q hM
  · exact checked66 s p q hM
  · exact checked67 s p q hM
  · exact checked68 s p q hM
  · exact checked69 s p q hM
  · exact checked70 s p q hM
  · exact checked71 s p q hM
  · exact checked72 s p q hM
  · exact checked73 s p q hM
  · exact checked74 s p q hM
  · exact checked75 s p q hM
  · exact checked76 s p q hM
  · exact checked77 s p q hM
  · exact checked78 s p q hM
  · exact checked79 s p q hM
  · exact checked80 s p q hM
  · exact checked81 s p q hM
  · exact checked82 s p q hM
  · exact checked83 s p q hM
  · exact checked84 s p q hM
  · exact checked85 s p q hM

end Q6TwoAxis
end

namespace Q6TwoAxis

theorem exact3 (x : X) (hx : ordered x) (D : Nat)
    (hd : D ∈ ([22,8201,268435465] : List Nat)) (E : N ≃ W)
    (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (db : ∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1)
    (shape : Area.Shape D (fun i => hole x (E i))) :
    ∃ H, (D,H) ∈ labels3 ∧ ∃ G : N ≃ W,
      (∀ i j, near i j = true ↔ edge (G i) (G j)) ∧
      ∀ i, occupancy D H i = mass x (G i) := by
  have rows : ∃ l ∈ family D, ∀ i, i ∈ l ↔ hole x (E i) = 1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact Area.case22 _ shape
    · exact Area.case8201 _ shape
    · exact Area.case268435465 _ shape
  obtain ⟨l,h,inl⟩ := rows
  obtain ⟨H,hl,F,adj,fix,hit⟩ := reduce3 D hd l h
  refine ⟨H,hl,F.trans E,fun i j => ?_,fun i => ?_⟩
  · change near i j = true ↔ edge (E (F i)) (E (F j))
    rw [adj i j,hE]
  · change occupancy D H i = mass x (E (F i))
    have t := columnTypes x hx (E (F i))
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

end Q6TwoAxis

open Q6TwoAxis
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1.H3 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,hx,ht,orig,en,_,_,total,colors,need,free⟩ := projected3 bad
  obtain ⟨u,v,w,uv,uw,vw,same,found⟩ := ports3 x hx ht
  have hu := (found u).mpr (.inl rfl)
  have hv := (found v).mpr (.inr (.inl rfl))
  have hw := (found w).mpr (.inr (.inr rfl))
  have cap (c : Bool) : (∑ y, if color y = c then hole x y else 0) ≤ 4 := by
    rw [colors c]; split <;> omega
  obtain ⟨E,hE,D,hd,ports⟩ := portChart x hx u v w uv uw vw same
    (free u w hu hw) (free v w hv hw) cap (need u hu) (need v hv) (need w hw)
  have db (i : N) := (ports i).trans (found (E i)).symm
  have shape := Area.fromPath x hx total cap need E hE D db
  obtain ⟨H,hl,G,hG,hm⟩ := exact3 x hx D hd E hE db shape
  obtain ⟨s,p,r,model,linked⟩ := model3_transport x hx ht orig en _ G hG hm
  exact noModel3 D H hl s p r model linked
