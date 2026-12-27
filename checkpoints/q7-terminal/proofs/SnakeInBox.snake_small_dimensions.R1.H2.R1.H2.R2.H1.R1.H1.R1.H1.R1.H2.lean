import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/- Contract the two flips of the distinguished coordinate. Each double
   column forces three adjacent holes. The disjoint neighborhoods and
   their two occupied directions determine a labeled cube.
   The tables supply checked coordinate permutations to 14 normal forms.
   For each form an integer combination of degree equations contradicts
   the two endpoint contributions. No path recursion is needed. -/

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
def directions : List N := [7,11,13,14,19,21,22,25,26,28,31]
def flags : List N := [3,5,6,9,10,12,17,18,20,24]

def pattern (d a b : N) (i : Fin 5) : Nat :=
  (bits d i).toNat + 2 * (bits a i).toNat + 4 * (bits b i).toNat

def dig (t : Nat) (i : Fin 5) : Fin 5 :=
  ⟨(t / 28 / 5 ^ i.val) % 5, Nat.mod_lt _ (by decide)⟩
def part (t : Nat) : N × N × N := labels[t%14]?.getD (0,0,0)
def turn (t : Nat) : Bool := t%28 ≥ 14

def valid (d a b : N) (t : Nat) : Prop :=
  let (D,A,B) := part t
  let f := dig t
  (D,A,B) ∈ labels ∧
  (∀ i j, f i = f j → i = j) ∧
  (∀ i, pattern d (if turn t then b else a) (if turn t then a else b) i =
          pattern D A B (f i))

instance (d a b : N) (t : Nat) : Decidable (valid d a b t) := by
  unfold valid
  dsimp only
  infer_instance

def rowOk (d a : N) (line : List Nat) : Bool :=
  (flags.zip line).all (fun (b,t) => decide (valid d a b t)) && line.length == 10

theorem firstDir : (∀ d ∈ directions, d ≠ (0:N)) := by decide +kernel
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

namespace Q6TwoAxis
def groupOk (d : N) (mat : List (List Nat)) : Bool :=
  (flags.zip mat).all (fun (a,r) => rowOk d a r) && mat.length == 10
def t7 : List (List Nat) :=
  [[82040, 82041, 81929, 82042, 81930, 82043, 68042, 67930, 68043, 82044],
   [81481, 81480, 80809, 81482, 81483, 80810, 67482, 67483, 66810, 81484],
   [81257, 80697, 81256, 81259, 81258, 80698, 67259, 67258, 66698, 81260],
   [82056, 81496, 81273, 82045, 82047, 81487, 82046, 82048, 81488, 82049],
   [81944, 81497, 81272, 81935, 81933, 81263, 81936, 81934, 81264, 81937],
   [82057, 80824, 80712, 80815, 80703, 80813, 80816, 80704, 80814, 80817],
   [68056, 67496, 67273, 68046, 68048, 67488, 68045, 68047, 67487, 68049],
   [67944, 67497, 67272, 67936, 67934, 67264, 67935, 67933, 67263, 67937],
   [68057, 66824, 66712, 66816, 66704, 66814, 66815, 66703, 66813, 66817],
   [82058, 81498, 81274, 82063, 81951, 80831, 68063, 67951, 66831, 82050]]
set_option maxHeartbeats 10000000 in
theorem ok7 : groupOk 7 t7 = true := by decide +kernel
def t11 : List (List Nat) :=
  [[79240, 79242, 79130, 79241, 79129, 79243, 62442, 62330, 79244, 62443],
   [79256, 79245, 79247, 75896, 75673, 75887, 79246, 79248, 79249, 75888],
   [79144, 79135, 79133, 75897, 75672, 75663, 79136, 79134, 79137, 75664],
   [75881, 75882, 75883, 75880, 72409, 72410, 59082, 59083, 75884, 55610],
   [75657, 75659, 75658, 72297, 75656, 72298, 58859, 58858, 75660, 55498],
   [79257, 72415, 72303, 72424, 72312, 72413, 72416, 72304, 72417, 72414],
   [62456, 62446, 62448, 59096, 58873, 59088, 62445, 62447, 62449, 59087],
   [62344, 62336, 62334, 59097, 58872, 58864, 62335, 62333, 62337, 58863],
   [79258, 79263, 79151, 75898, 75674, 72431, 62463, 62351, 79250, 55631],
   [62457, 55616, 55504, 55624, 55512, 55614, 55615, 55503, 55617, 55613]]
set_option maxHeartbeats 10000000 in
theorem ok11 : groupOk 11 t11 = true := by decide +kernel
def t13 : List (List Nat) :=
  [[78125, 78136, 78127, 75336, 75327, 73993, 78126, 78129, 78128, 75328],
   [78122, 78120, 77450, 78121, 78123, 77449, 60762, 78124, 60090, 60763],
   [77455, 77464, 77453, 75337, 73983, 73992, 77456, 77457, 77454, 73984],
   [75322, 75321, 75323, 75320, 71850, 71849, 57962, 75324, 57963, 54490],
   [71855, 78137, 71183, 71864, 71853, 71192, 71856, 71857, 71184, 71854],
   [73979, 73977, 73978, 71177, 71178, 73976, 56619, 73980, 56618, 53818],
   [60766, 60776, 60768, 57976, 57968, 56633, 60765, 60769, 60767, 57967],
   [78143, 78138, 77471, 75338, 71871, 73994, 60783, 78130, 60111, 54511],
   [60096, 60104, 60094, 57977, 56624, 56632, 60095, 60097, 60093, 56623],
   [54496, 60777, 53824, 54504, 54494, 53832, 54495, 54497, 53823, 54493]]
set_option maxHeartbeats 10000000 in
theorem ok13 : groupOk 13 t13 = true := by decide +kernel
def t14 : List (List Nat) :=
  [[77789, 77791, 77800, 74991, 75000, 73881, 77793, 77790, 77792, 74992],
   [77231, 77229, 77240, 73871, 75001, 73880, 77233, 77232, 77230, 73872],
   [77786, 77226, 77784, 77787, 77785, 77225, 77788, 60314, 59754, 60315],
   [71631, 71071, 77801, 71629, 71640, 71080, 71633, 71632, 71072, 71630],
   [74986, 74987, 74985, 71626, 74984, 71625, 74988, 57514, 57515, 54154],
   [73867, 73866, 73865, 71066, 71065, 73864, 73868, 56395, 56394, 53594],
   [77807, 77247, 77802, 71647, 75002, 73882, 77794, 60335, 59775, 54175],
   [60318, 60320, 60328, 57520, 57528, 56409, 60321, 60317, 60319, 57519],
   [59760, 59758, 59768, 56400, 57529, 56408, 59761, 59759, 59757, 56399],
   [54160, 53600, 60329, 54158, 54168, 53608, 54161, 54159, 53599, 54157]]
set_option maxHeartbeats 10000000 in
theorem ok14 : groupOk 14 t14 = true := by decide +kernel
def t19 : List (List Nat) :=
  [[51240, 51242, 51130, 48442, 48330, 51244, 51241, 51129, 51243, 48443],
   [51256, 51245, 51247, 51246, 51248, 51249, 33896, 33673, 33887, 33888],
   [51144, 51135, 51133, 51136, 51134, 51137, 33897, 33672, 33663, 33664],
   [48456, 48446, 48448, 48445, 48447, 48449, 31096, 30873, 31088, 31087],
   [48344, 48336, 48334, 48335, 48333, 48337, 31097, 30872, 30864, 30863],
   [51258, 51263, 51151, 48463, 48351, 51250, 33898, 33674, 16431, 13631],
   [33881, 33882, 33883, 31082, 31083, 33884, 33880, 16409, 16410, 13610],
   [33657, 33659, 33658, 30859, 30858, 33660, 16297, 33656, 16298, 13498],
   [51257, 16415, 16303, 16416, 16304, 16417, 16424, 16312, 16413, 16414],
   [48457, 13616, 13504, 13615, 13503, 13617, 13624, 13512, 13614, 13613]]
set_option maxHeartbeats 10000000 in
theorem ok19 : groupOk 19 t19 = true := by decide +kernel
def t21 : List (List Nat) :=
  [[50125, 50136, 50127, 50126, 50129, 50128, 33336, 33327, 31993, 33328],
   [50122, 50120, 49450, 46762, 50124, 46090, 50121, 50123, 49449, 46763],
   [49455, 49464, 49453, 49456, 49457, 49454, 33337, 31983, 31992, 31984],
   [46766, 46776, 46768, 46765, 46769, 46767, 29976, 29968, 28633, 29967],
   [50143, 50138, 49471, 46783, 50130, 46111, 33338, 15871, 31994, 12511],
   [46096, 46104, 46094, 46095, 46097, 46093, 29977, 28624, 28632, 28623],
   [33322, 33321, 33323, 29962, 33324, 29963, 33320, 15850, 15849, 12490],
   [15855, 50137, 15183, 15856, 15857, 15184, 15864, 15853, 15192, 15854],
   [31979, 31977, 31978, 28619, 31980, 28618, 15177, 15178, 31976, 11818],
   [12496, 46777, 11824, 12495, 12497, 11823, 12504, 12494, 11832, 12493]]
set_option maxHeartbeats 10000000 in
theorem ok21 : groupOk 21 t21 = true := by decide +kernel
def t22 : List (List Nat) :=
  [[49789, 49791, 49800, 49793, 49790, 49792, 32991, 33000, 31881, 32992],
   [49231, 49229, 49240, 49233, 49232, 49230, 31871, 33001, 31880, 31872],
   [49786, 49226, 49784, 49788, 46314, 45754, 49787, 49785, 49225, 46315],
   [49807, 49247, 49802, 49794, 46335, 45775, 15647, 33002, 31882, 12175],
   [46318, 46320, 46328, 46321, 46317, 46319, 29520, 29528, 28409, 29519],
   [45760, 45758, 45768, 45761, 45759, 45757, 28400, 29529, 28408, 28399],
   [15631, 15071, 49801, 15633, 15632, 15072, 15629, 15640, 15080, 15630],
   [32986, 32987, 32985, 32988, 29514, 29515, 15626, 32984, 15625, 12154],
   [31867, 31866, 31865, 31868, 28395, 28394, 15066, 15065, 31864, 11594],
   [12160, 11600, 46329, 12161, 12159, 11599, 12158, 12168, 11608, 12157]]
set_option maxHeartbeats 10000000 in
theorem ok22 : groupOk 22 t22 = true := by decide +kernel
def t25 : List (List Nat) :=
  [[41725, 41726, 41729, 41736, 41727, 41728, 27736, 27727, 27728, 20793],
   [41166, 41165, 41169, 41176, 41168, 41167, 27176, 27168, 27167, 20233],
   [41743, 41183, 41730, 41738, 38271, 37711, 27738, 10271, 9711, 20794],
   [41722, 41162, 41724, 41720, 38250, 37690, 41721, 41723, 41163, 38249],
   [38255, 38256, 38257, 38264, 38253, 38254, 27737, 20783, 20784, 20792],
   [37696, 37695, 37697, 37704, 37694, 37693, 27177, 20224, 20223, 20232],
   [27722, 27162, 27724, 27721, 27723, 27163, 27720, 10250, 9690, 10249],
   [10255, 10256, 10257, 41737, 6783, 6784, 10264, 10253, 10254, 6792],
   [9696, 9695, 9697, 41177, 6224, 6223, 9704, 9694, 9693, 6232],
   [20779, 20219, 20780, 20777, 20778, 20218, 6777, 6778, 6218, 20776]]
set_option maxHeartbeats 10000000 in
theorem ok25 : groupOk 25 t25 = true := by decide +kernel
def t26 : List (List Nat) :=
  [[41389, 41393, 41390, 41391, 41400, 41392, 27391, 27400, 27392, 20681],
   [41407, 41394, 40735, 38047, 41402, 37375, 10047, 27402, 9375, 20682],
   [40718, 40721, 40717, 40720, 40728, 40719, 26720, 26728, 26719, 20009],
   [38031, 38033, 38032, 38029, 38040, 38030, 20671, 27401, 20672, 20680],
   [41386, 41388, 40714, 38026, 41384, 37354, 41387, 41385, 40715, 38025],
   [37360, 37361, 37359, 37358, 37368, 37357, 20000, 26729, 19999, 20008],
   [10031, 10033, 10032, 6671, 41401, 6672, 10029, 10040, 10030, 6680],
   [27386, 27388, 26714, 27387, 27385, 26715, 10026, 27384, 9354, 10025],
   [9360, 9361, 9359, 6000, 40729, 5999, 9358, 9368, 9357, 6008],
   [20667, 20668, 19995, 20666, 20665, 19994, 6666, 6665, 5994, 20664]]
set_option maxHeartbeats 10000000 in
theorem ok26 : groupOk 26 t26 = true := by decide +kernel
def t28 : List (List Nat) :=
  [[39154, 39167, 39055, 36367, 36255, 39162, 8367, 8255, 25162, 19562],
   [39153, 39149, 39150, 39151, 39152, 39160, 25151, 25152, 25160, 19561],
   [39041, 39038, 39037, 39040, 39039, 39048, 25040, 25039, 25048, 19449],
   [36353, 36351, 36352, 36349, 36350, 36360, 19551, 19552, 25161, 19560],
   [36241, 36240, 36239, 36238, 36237, 36248, 19440, 19439, 25049, 19448],
   [39148, 39146, 39034, 36346, 36234, 39144, 39147, 39035, 39145, 36345],
   [8353, 8351, 8352, 5551, 5552, 39161, 8349, 8350, 8360, 5560],
   [8241, 8240, 8239, 5440, 5439, 39049, 8238, 8237, 8248, 5448],
   [25148, 25146, 25034, 25147, 25035, 25145, 8346, 8234, 25144, 8345],
   [19548, 19547, 19435, 19546, 19434, 19545, 5546, 5434, 5545, 19544]]
set_option maxHeartbeats 10000000 in
theorem ok28 : groupOk 28 t28 = true := by decide +kernel
def t31 : List (List Nat) :=
  [[82051, 82052, 81940, 79252, 79140, 82053, 51252, 51140, 68053, 62453],
   [81492, 81491, 80820, 78132, 81493, 77460, 50132, 67493, 49460, 60773],
   [81268, 80708, 81267, 81269, 77796, 77236, 67269, 49796, 49236, 60325],
   [75892, 75332, 75893, 75891, 72420, 71860, 41732, 59093, 57973, 38260],
   [75668, 75669, 74996, 72308, 75667, 71636, 58869, 41396, 57525, 38036],
   [73989, 73988, 73876, 71188, 71076, 73987, 56629, 56405, 39156, 36356],
   [33892, 33332, 33893, 27732, 31093, 29973, 33891, 16420, 15860, 10260],
   [33668, 33669, 32996, 30869, 27396, 29525, 16308, 33667, 15636, 10036],
   [31989, 31988, 31876, 28629, 28405, 25156, 15188, 15076, 31987, 8356],
   [20789, 20229, 20005, 20788, 20676, 19556, 6788, 6676, 5556, 20787]]
set_option maxHeartbeats 10000000 in
theorem ok31 : groupOk 31 t31 = true := by decide +kernel
end Q6TwoAxis

namespace Q6TwoAxis

theorem aligned {α β : Type} {l : List α} {r : List β} {p : α × β → Bool}
    (len : l.length = r.length) (good : (l.zip r).all p = true)
    {a : α} (mem : a ∈ l) : ∃ b, p (a,b) = true := by
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  have lt' : i < (l.zip r).length := by simpa only [List.length_zip,← len,min_self]
  have h := List.all_eq_true.mp good _ (List.getElem_mem lt')
  rw [List.getElem_zip] at h
  exact ⟨_,h⟩

theorem tableSound (d : N) (hd : d ∈ directions) : ∃ mat, groupOk d mat = true := by
  simp only [directions, List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact ⟨_,ok7⟩
  exact ⟨_,ok11⟩
  exact ⟨_,ok13⟩
  exact ⟨_,ok14⟩
  exact ⟨_,ok19⟩
  exact ⟨_,ok21⟩
  exact ⟨_,ok22⟩
  exact ⟨_,ok25⟩
  exact ⟨_,ok26⟩
  exact ⟨_,ok28⟩
  exact ⟨_,ok31⟩

theorem matchTable (d a b : N) (hd : d ∈ directions) (ha : a ∈ flags) (hb : b ∈ flags) :
    ∃ t, valid d a b t := by
  obtain ⟨mat,h⟩ := tableSound d hd
  obtain ⟨all,len⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨line,hrow⟩ := aligned (show flags.length = mat.length from (eq_of_beq len).symm) all ha
  change rowOk d a line = true at hrow
  obtain ⟨all',len'⟩ := Bool.and_eq_true _ _ |>.mp hrow
  obtain ⟨t,v⟩ := aligned (show flags.length = line.length from (eq_of_beq len').symm) all' hb
  exact ⟨t,of_decide_eq_true v⟩

theorem tripleInj : ∀ a b c d e f : Bool,
    a.toNat + 2*b.toNat + 4*c.toNat = d.toNat + 2*e.toNat + 4*f.toNat →
    a = d ∧ b = e ∧ c = f := by decide

theorem cover (d a b : N) (hd : d ∈ directions) (ha : a ∈ flags) (hb : b ∈ flags) :
    ∃ D A B, (D,A,B) ∈ labels ∧ ∃ p : Fin 5 ≃ Fin 5,
      (∀ i, bits d i = bits D (p i)) ∧
      ((∀ i, bits a i = bits A (p i) ∧ bits b i = bits B (p i)) ∨
       (∀ i, bits b i = bits A (p i) ∧ bits a i = bits B (p i))) := by
  obtain ⟨t,h⟩ := matchTable d a b hd ha hb
  unfold valid at h
  obtain ⟨D,A,B,e⟩ : ∃ D A B, part t = (D,A,B) :=
    ⟨(part t).1,(part t).2.1,(part t).2.2,rfl⟩
  rw [e] at h
  obtain ⟨hl,inj,same⟩ := h
  let p := Equiv.ofBijective (dig t)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨@fun i j => inj i j,rfl⟩)
  have split (i : Fin 5) := tripleInj _ _ _ _ _ _ (same i)
  refine ⟨D,A,B,hl,p,fun i => (split i).1,?_⟩
  cases r : turn t
  · left; intro i; have z := (split i).2; rw [r] at z; exact z
  · right; intro i; have z := (split i).2; rw [r] at z; exact z

end Q6TwoAxis

noncomputable section
open scoped Classical
namespace Q6TwoAxis

theorem direction (u v : W) (hc : color u ≠ color v) (ne : ¬edge u v) :
    pack (shift u v) ∈ directions := by
  have finite : ∀ n : N, color (bits n) = true →
      (∀ i : Fin 5, ∃ j : Fin 5, flip (fun _ => false) i j ≠ bits n j) →
      n ∈ directions := by decide +kernel
  apply finite
  · rw [bits_pack, color_shift]
    cases l : color u <;> cases r : color v <;> simp_all
  · rw [bits_pack]
    intro i
    by_contra h
    have f : flip (fun _ => false) i = shift u v :=
      funext fun j => Classical.byContradiction (fun z => h ⟨j,z⟩)
    apply ne
    apply (edge_flip u v).mpr
    refine ⟨i,?_⟩
    have g := congrArg (view (Equiv.refl (Fin 5)) u) f
    have swap : view (Equiv.refl (Fin 5)) u (shift u v) = v := by
      funext j
      change (u j ^^ (u j ^^ v j)) = v j
      rw [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
    rw [swap] at g
    have ff := view_flip (Equiv.refl (Fin 5)) u (fun _ => false) i
    rw [view_zero] at ff
    exact ff.symm.trans g

def arms (x : X) (u : W) : W := fun i => decide (hole x (flip u i) = 0)

def missing (w : W) (i : Fin 5) : ℤ := if w i then 0 else 1

theorem armWeight (x : X) (hx : ordered x) (u : W) (count : A (hole x) u = 3) :
    pack (arms x u) ∈ flags := by
  have cert : ∀ n : N, let g := missing (bits n)
      g 0 + g 1 + g 2 + g 3 + g 4 = 3 → n ∈ flags := by decide +kernel
  apply cert
  rw [bits_pack]
  have eq (i : Fin 5) : missing (arms x u) i = hole x (flip u i) := by
    have h := columnTypes x hx (flip u i)
    have cases : hole x (flip u i) = 0 ∨ hole x (flip u i) = 1 := by unfold hole; omega
    rcases cases with z|z <;> simp [missing,arms,z]
  rw [stencil_five] at count
  simpa only [eq] using count

def chart (p : Fin 5 ≃ Fin 5) (u : W) : N ≃ W := cube.trans (view p u)

theorem chart_zero (p : Fin 5 ≃ Fin 5) (u : W) : chart p u 0 = u := by
  have z : bits 0 = (fun _ => false) := funext (by decide)
  change view p u (bits 0) = u
  rw [z,view_zero]

theorem chart_step (p : Fin 5 ≃ Fin 5) (u v : W) (d : N)
    (dir : ∀ i, shift u v i = bits d (p i)) : chart p u d = v := by
  funext i
  change (u i ^^ bits d (p i)) = v i
  rw [← dir]
  simp [shift]

theorem chart_cover (x : X) (hx : ordered x) (u v : W)
    (hc : color u ≠ color v) (ne : ¬edge u v)
    (h1 : A (hole x) u = 3) (h2 : A (hole x) v = 3) :
    ∃ d a b, (d,a,b) ∈ labels ∧ ∃ (p : Fin 5 ≃ Fin 5) (z : W),
      ((chart p z 0 = u ∧ chart p z d = v) ∨ (chart p z 0 = v ∧ chart p z d = u)) ∧
      (∀ i, arms x (chart p z 0) i = bits a (p i)) ∧
      (∀ i, arms x (chart p z d) i = bits b (p i)) := by
  obtain ⟨d,a,b,hl,p,hd,ab⟩ := cover _ _ _ (direction u v hc ne)
    (armWeight x hx u h1) (armWeight x hx v h2)
  simp only [bits_pack] at hd ab
  rcases ab with direct|reversed
  · have s := chart_step p u v d hd
    have f := chart_zero p u
    exact ⟨d,a,b,hl,p,u,.inl ⟨f,s⟩,by rw [f]; exact fun i => (direct i).1,
      by rw [s]; exact fun i => (direct i).2⟩
  · have eq : shift v u = shift u v := funext (fun i => Bool.xor_comm (v i) (u i))
    have s := chart_step p v u d (by rw [eq]; exact hd)
    have f := chart_zero p v
    exact ⟨d,a,b,hl,p,v,.inr ⟨f,s⟩,by rw [f]; exact fun i => (reversed i).1,
      by rw [s]; exact fun i => (reversed i).2⟩

end Q6TwoAxis
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis

theorem coded_adj (p : Fin 5 ≃ Fin 5) (z : W) (i j : N) :
    near i j = true ↔ edge (chart p z i) (chart p z j) :=
  (near_edge i j).trans (view_edge p z (bits i) (bits j)).symm

theorem armAt (x : X) (p : Fin 5 ≃ Fin 5) (z : W) (i j a : N)
    (ha : ∀ k, arms x (chart p z i) k = bits a (p k)) (e : near i j) :
    ((j.val ^^^ i.val) &&& a.val != 0) = decide (hole x (chart p z j) = 0) := by
  obtain ⟨k,hk⟩ := (edge_flip _ _).mp ((near_edge i j).mp e)
  have h := ha (p.symm k)
  rw [p.apply_symm_apply] at h
  rw [near_bit i j a k hk, ← h]
  have eq : flip (chart p z i) (p.symm k) = chart p z j := by
    change flip (view p z (bits i)) (p.symm k) = view p z (bits j)
    rw [← view_flip,p.apply_symm_apply,hk]
  unfold arms
  rw [eq]

theorem model_mass (x : X) (hx : ordered x) (u v : W)
    (hd : ∀ y, doubl x y = 1 ↔ y = u ∨ y = v)
    (holes : ∀ y, hole x y = 1 → edge u y ∨ edge v y)
    (d a b : N) (p : Fin 5 ≃ Fin 5) (z : W)
    (ports : (chart p z 0 = u ∧ chart p z d = v) ∨ (chart p z 0 = v ∧ chart p z d = u))
    (ha : ∀ k, arms x (chart p z 0) k = bits a (p k))
    (hb : ∀ k, arms x (chart p z d) k = bits b (p k)) (i : N) :
    m d a b i = mass x (chart p z i) := by
  let w := chart p z i
  have types := columnTypes x hx w
  have double : doubl x w = 1 ↔ i = 0 ∨ i = d := by
    rw [hd,← (chart p z).injective.eq_iff (a:=i) (b:=0),
      ← (chart p z).injective.eq_iff (a:=i) (b:=d)]
    rcases ports with ⟨r,t⟩|⟨r,t⟩
    · rw [r,t]
    · rw [r,t,or_comm]
  have demand : hole x w = 1 → near 0 i = true ∨ near d i = true := by
    rw [coded_adj p z,coded_adj p z]
    rcases ports with ⟨r,t⟩|⟨r,t⟩
    · rw [r,t]; exact holes _
    · rw [r,t,or_comm]; exact holes _
  have left : near 0 i = true → (i.val &&& a.val != 0) = decide (hole x w = 0) := by
    intro e
    simpa only [Fin.val_zero,Nat.xor_zero] using armAt x p z 0 i a ha e
  have right : near d i = true → ((i.val ^^^ d.val) &&& b.val != 0) = decide (hole x w = 0) :=
    armAt x p z d i b hb
  change m d a b i = mass x w
  by_cases h : i = 0 ∨ i = d
  · have db := double.mpr h
    have zero : single d a b i = false := by rcases h with rfl|rfl <;> simp [single]
    rw [m,zero,if_neg (by decide),if_pos h]
    omega
  have zero := mt double.mp h
  have n0 : i ≠ 0 := fun e => h (.inl e)
  have nd : i ≠ d := fun e => h (.inr e)
  have known : single d a b i = decide (hole x w = 0) := by
    cases e : near 0 i <;> cases f : near d i
    · have non : hole x w ≠ 1 := by simp [e,f] at demand; exact demand
      have yes : hole x w = 0 := by unfold hole at non ⊢; omega
      simp [single,n0,nd,e,f,yes]
    · simp [single,n0,nd,e,f,right f]
    · simp [single,n0,nd,e,f,left e]
    · simp [single,n0,nd,e,f,left e,right f]
  have ht : (hole x w = 0 ∧ mass x w = 1) ∨ (hole x w = 1 ∧ mass x w = 0) := by
    unfold hole; omega
  rcases ht with ⟨c,l⟩|⟨c,l⟩ <;> simp [m,known,c,l,h]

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
  split <;> simp only [*, if_true, Int.mul_comm] <;> simp

private def wtAt (w : List ℤ) (i : N) : ℤ := w[i.val]?.getD 0

private theorem mem_wt {w : List ℤ} (len : w.length = 32) (i : N) : wtAt w i ∈ w := by
  have h : i.val < w.length := len.symm ▸ i.isLt
  simpa only [wtAt,List.getElem?_eq_getElem h,Option.getD_some] using List.getElem_mem h

private def weightCheck (d a b j : N) (c : ℤ) (w : List ℤ) : Bool :=
  let z := wtAt w
  let r := m d a b
  single d a b j && w.length == 32 &&
    (List.finRange 32).all (fun i => !single d a b i ||
      (localSum (fun k => z k * r k) i + z i * (localSum r i - 4) == if i = j then c else 0)) &&
    w.all (fun u => w.all (fun v => 2 * (u+v) != c && 2 * (u+v) != -c))

/-- An integer weighted combination forces one spin, up to a multiplier,
    to equal minus twice a sum of two recorded weights. -/
private theorem weightSound (d a b j : N) (c : ℤ) (w : List ℤ)
    (ok : weightCheck d a b j c w) (s : N → ℤ) (p q : N) :
    ¬ Model d a b s p q := by
  intro model
  let z := wtAt w
  let r := m d a b
  let u := fun k => z k * r k
  let v := fun k => z k * (stencil r k - 4)
  have bound (i : N) :
      u i * stencil s i + v i * s i =
        -2 * ((if i = p then z i else 0) + (if i = q then z i else 0)) := by
    have lin := congrArg (fun a => z i * a) (model.2 i)
    have eq : (z i * (r i * stencil s i) + z i * (s i * stencil r i)) =
        z i * (4 * s i) - z i * (2 * ((if i = p then 1 else 0) + (if i = q then 1 else 0))) := by
      simpa only [r, Int.mul_add, Int.mul_sub] using lin
    dsimp only [u,v]
    rw [Int.mul_assoc, Int.mul_assoc, Int.sub_mul, Int.mul_sub,
      Int.mul_comm (stencil r i) (s i)]
    rw [Int.mul_left_comm (z i) 2, Int.mul_add (z i) (if i = p then 1 else 0)] at eq
    simp only [mul_ite,Int.mul_one,Int.mul_zero] at eq
    omega
  have total := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => bound i)
  rw [Finset.sum_add_distrib, stencilShift, ← sumL, Finset.sum_add_distrib,
    Fintype.sum_ite_eq',Fintype.sum_ite_eq', ← Finset.sum_add_distrib] at total
  simp only [weightCheck, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨hj,len⟩,rows⟩,disjoint⟩ := ok
  have coeff (i : N) :
      stencil u i * s i + v i * s i = if i = j then c * s i else 0 := by
    have ss := model.1 i
    by_cases h : single d a b i = true
    · have x := List.all_eq_true.mp rows i (List.mem_finRange i)
      simp only [h,Bool.not_true,Bool.false_or,beq_iff_eq] at x
      rw [← Int.add_mul]
      have replace : stencil u i + v i = if i = j then c else 0 := by
        dsimp only [v]
        rw [localSum_eq,localSum_eq]
        exact x
      rw [replace]; split <;> simp
    · rw [if_neg h] at ss
      simp [ss]
  simp only [coeff,Fintype.sum_ite_eq'] at total
  have bad := List.all_eq_true.mp (List.all_eq_true.mp disjoint (z p) (mem_wt len p))
      (z q) (mem_wt len q)
  simp only [Bool.and_eq_true,bne_iff_ne] at bad
  have sig := model.1 j
  rw [if_pos hj] at sig
  rcases sig with hjj|hjj <;> rw [hjj] at total <;> simp only [Int.mul_neg,Int.mul_one] at total <;> omega

-- Certificates
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem row0 (s : N → ℤ) (p q : N) : ¬ Model 7 3 3 s p q :=
  weightSound _ _ _ 9 24 [425, -944, -4108, 22381, 22381, -7460, -4308, 3777, 22381, 3781, 3787, 3788, 424, 429, 423, 22381, 22381, 3773, 3779, 3772, 432, 421, 439, 22381, -3780, -3249, -103, -3780, -428, 3255, 97, -428] (by decide +kernel) s p q

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem row1 (s : N → ℤ) (p q : N) : ¬ Model 7 3 5 s p q :=
  weightSound _ _ _ 1 80 [1665, -55201, 149223, -183867, 665254, 665254, -221751, 84925, 665254, 117909, 51921, 51931, 17317, 17327, -48661, 665254, 665254, 117909, 51921, 51931, 17317, 17327, -48661, 665254, -117899, -14057, -152493, 14037, 48651, -117899, 152513, 48651] (by decide +kernel) s p q

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem row2 (s : N → ℤ) (p q : N) : ¬ Model 7 3 9 s p q :=
  weightSound _ _ _ 6 186 [120311, -838470488, 149507725, 3431366128, 3431366128, 3431366128, -1143788709, 92759843, 3431366128, 137624142, 341330027, 263484919, 185639873, -47895389, 449245103, -317322239, 3431366128, -137864764, 652710335, 353213641, 6182429, -137624111, 359516381, 3431366128, -455066630, 622880958, -862237747, -161631930, -215709841, -5941776, 484895945, -215709841] (by decide +kernel) s p q

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem row3 (s : N → ℤ) (p q : N) : ¬ Model 7 3 12 s p q :=
  weightSound _ _ _ 1 0 [82, 149984, 149984, -214716, 753805, 753805, 753805, 115210, 753805, 82844, 82844, -60300, 113760, 21176, 21176, -141940, 753805, -18276, -18276, -40656, 74472, 1532, 1532, 753805, -150312, -110860, -110860, 251268, 71408, -54664, -54664, 71408] (by decide +kernel) s p q

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem row4 (s : N → ℤ) (p q : N) : ¬ Model 7 3 24 s p q :=
  weightSound _ _ _ 9 14 [228, -2331, -2338, 43627, 43627, 43627, 43627, 8212, 43627, -227, -227, 1885, 2339, 4452, 4445, -10324, 43627, -229, -229, 1879, 2337, 4444, 4451, -10320, -14542, -3992, -3992, 10778, -6558, 8212, 8212, -6558] (by decide +kernel) s p q

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem row5 (s : N → ℤ) (p q : N) : ¬ Model 7 9 9 s p q :=
  weightSound _ _ _ 1 0 [296, 2415894, 7474915, 7474915, 7474915, 7474915, 2491638, 934472, 15558, 224002, -262170, -438906, -262170, -438906, -457694, -716634, 7474915, -224594, -849334, -319126, -849334, -319126, -1411250, 7474915, 268630, -1777642, 881042, 754802, 881042, 754802, -792970, 899830] (by decide +kernel) s p q

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem row6 (s : N → ℤ) (p q : N) : ¬ Model 7 9 17 s p q :=
  weightSound _ _ _ 1 0 [60, 125270, 420691, 420691, 420691, 420691, 140230, 44940, 50110, -17270, -51690, -23230, -51690, -23230, -57650, 420691, 420691, 17150, -8270, -6810, -8270, -6810, -32230, -54610, 20310, -111650, 30770, 45730, 30770, 45730, -36850, 65190] (by decide +kernel) s p q

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem row7 (s : N → ℤ) (p q : N) : ¬ Model 7 9 10 s p q :=
  weightSound _ _ _ 1 8064 [3612784, 1717673207, 12945722908, 12945722908, 12945722908, -3229509943, 12945722908, 2642106096, -309350835, 824530077, 2288221183, -116757563, 872677051, -824529629, -20463615, -1958408525, 12945722908, 680089155, 2995991457, 2521737877, -1765820181, -2947845827, 27681567, 12945722908, -3373952209, -1291565257, 446572013, -1154342735, 1154344079, 4315240969, -1202489709, -405644335] (by decide +kernel) s p q

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem row8 (s : N → ℤ) (p q : N) : ¬ Model 7 9 18 s p q :=
  weightSound _ _ _ 1 0 [87, 44356, 524731, 524731, 524731, -4132, 524731, 72819, 74350, -61232, 118158, 37710, -109546, -76142, -27480, 524731, 524731, 20834, 117984, 84406, 37710, -109720, 118158, -119602, -96254, -19042, -84580, -19216, 29272, 174910, -36092, 722] (by decide +kernel) s p q

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem row9 (s : N → ℤ) (p q : N) : ¬ Model 7 9 24 s p q :=
  weightSound _ _ _ 1 0 [126, -20706, 968059, 968059, 968059, 968059, 968059, 237762, 182910, -42238, -574, -43386, -574, -43386, -64666, -135254, 968059, 41986, 83650, 26950, 83650, 26950, 131558, -303702, -322686, -33194, -74858, 178066, -74858, 178066, 136402, -53578] (by decide +kernel) s p q

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem row10 (s : N → ℤ) (p q : N) : ¬ Model 7 24 24 s p q :=
  weightSound _ _ _ 8 0 [300, 58753, 58753, 58753, 58753, 58753, 58753, 15612, 6330, -5299, -5303, -16932, 14280, 2651, 2647, -8982, 6330, -5299, -5303, -16932, 14280, 2651, 2647, -8982, -16938, 7951, 7955, 19584, -11628, 1, 5, -1626] (by decide +kernel) s p q

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem row11 (s : N → ℤ) (p q : N) : ¬ Model 31 3 3 s p q :=
  weightSound _ _ _ 1 0 [3, -21, -21, -15, 208, 17, 17, 19, 208, 17, 17, 19, 35, 1, 1, 208, 208, 17, 17, 19, 35, 1, 1, 208, 35, 1, 1, 208, 33, -69, -69, 51] (by decide +kernel) s p q

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem row12 (s : N → ℤ) (p q : N) : ¬ Model 31 3 5 s p q :=
  weightSound _ _ _ 1 0 [35, -1731, -15019, 6679, 57358, -8305, 7763, 6137, 57358, 2509, 7763, 1967, 3593, -2203, 4441, 57358, 57358, 2509, 7763, 1967, 3593, -2203, 4441, 57358, 11933, 1967, 8611, -16951, 1355, 57358, -19119, 9695] (by decide +kernel) s p q

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem row13 (s : N → ℤ) (p q : N) : ¬ Model 31 3 12 s p q :=
  weightSound _ _ _ 1 112 [1972, -285697, -285761, 128463, 1006678, 103540, 103556, 182181, 1006678, 103540, 103556, 182181, -207096, -16, 16, 1006678, 1006678, 232019, 232003, 78633, 0, 103532, 103564, -335559, 0, 103532, 103564, -335559, -207096, 1006678, 1006678, 101604] (by decide +kernel) s p q

theorem noModel (d a b : N) (h : (d,a,b) ∈ labels) (s : N → ℤ) (p q : N) :
    ¬ Model d a b s p q := by
  simp only [labels,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact row0 s p q
  · exact row1 s p q
  · exact row2 s p q
  · exact row3 s p q
  · exact row4 s p q
  · exact row5 s p q
  · exact row6 s p q
  · exact row7 s p q
  · exact row8 s p q
  · exact row9 s p q
  · exact row10 s p q
  · exact row11 s p q
  · exact row12 s p q
  · exact row13 s p q

end Q6TwoAxis
end

open Q6TwoAxis

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1.H2 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,u,v,hx,two,f,g,_,_,hc,ne,hd,h1,h2,holes,_⟩ := forcedNeighborhoods bad
  obtain ⟨d,a,b,hl,p,z,ports,ha,hb⟩ := chart_cover x hx u v hc ne h1 h2
  have hm := model_mass x hx u v hd holes d a b p z ports ha hb
  obtain ⟨s,r,t,h⟩ := model_transport x hx ⟨f,g⟩ d a b (chart p z) (coded_adj p z) hm
  exact noModel d a b hl s r t h
