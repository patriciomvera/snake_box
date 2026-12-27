import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
import Mathlib
noncomputable section
open scoped Classical
namespace Q6TwoAxis

abbrev W := Fin 5 → Bool
abbrev X := Fin 28 → Fin 6 → Bool

def edge (u v : W) : Prop :=
  ∃ a, u a ≠ v a ∧ ∀ b, b ≠ a → u b = v b

def A (f : W → ℤ) (u : W) : ℤ := ∑ v, if edge u v then f v else 0

theorem sumL {α : Type} [Fintype α] (z : ℤ) (f : α → ℤ) :
    z * (∑ i, f i) = ∑ i, z * f i := by
  suffices aux : ∀ s : Finset α, z * (∑ i ∈ s, f i) = ∑ i ∈ s, z * f i from aux _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h,Int.mul_add,ih]

end Q6TwoAxis
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis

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

end Q6TwoAxis
end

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
def chunk8201_0 : List Item := [
(5110,10,0x7f6b,[]),
(5878,8,0x7e5f9fee78,[]),
(6902,8,0x9cb58,[]),
(7030,7,0x2deafeef,[]),
(7142,4,0x8db59ac674,[]),
(7154,2,0x0,[]),
(7156,1,0x0,[]),
(7798,7,0x16afeef,[]),
(21238,8,0x15daf58,[]),
(21478,4,0x35b96e74,[]),
(23158,7,0x1a8d7f7,[]),
(23398,4,0xd56f5fde74,[]),
(37366,9,0x108ef2b,[]),
(37622,8,0x52f58,[]),
(37814,6,0x1af4bd0,[]),
(38134,8,0x6709,[]),
(38326,6,0x4bd1dc670,[]),
(39286,7,0x8db55cc617,[]),
(39410,2,0x0,[]),
(39412,1,0x0,[]),
(39542,7,0x6b12d6217,[]),
(39782,4,0x15bdb558de74,[]),
(39858,2,0x0,[]),
(39860,1,0x0,[]),
(40054,7,0xce711ce217,[]),
(40246,6,0x1095ae7,[])]
def chunk8201_1 : List Item := [
(40294,4,0x56b5bdab98de74,[]),
(40370,2,0x0,[]),
(40372,1,0x0,[]),
(53494,8,0x309,[]),
(53942,6,0x6250,[]),
(54454,6,0x3384ce50,[]),
(55414,7,0x3388e217,[]),
(55654,4,0xad6b7b6ab98de74,[]),
(55862,6,0x4ac7,[]),
(56374,6,0x1884ac7,[]),
(56614,4,0x19a9ed4,[]),
(70390,8,0x7ab73,[]),
(70630,4,0x3757ff73,[]),
(71398,4,0x7f6ffff73,[]),
(72310,7,0x2deafeef,[]),
(72422,4,0x1bff3dfedfffe57b3,[]),
(72434,2,0x0,[]),
(72436,1,0x1a,[]),
(72550,4,0xfafef3,[]),
(72674,2,0x3da,[]),
(72676,1,0x1a,[]),
(86758,4,0x15deb73,[]),
(88678,4,0x6bd6a57f7a577fefef3,[]),
(102646,8,0xe6f29,[]),
(103094,6,0x46b68d5b73,[]),
(103606,6,0x1cd653ecdb73,[])]
def chunk8201_2 : List Item := [
(104566,7,0x31ec551bcd7b7,[]),
(104806,4,0xf76d5f56f3,[]),
(105014,6,0x256beac7,[]),
(105526,6,0x12b5ec7,[]),
(105766,4,0x7bb535af3,[]),
(135926,8,0x153daf58,[]),
(136118,6,0xbf3dcbf51d7f7fb6,[]),
(136166,4,0x4f5ffed7bff3b4,[]),
(137846,7,0x1fd5796f7eef,[]),
(137910,6,0x1fe779d7f7fb6,[]),
(138086,4,0x27aadff7ff3b4,[]),
(138162,2,0x0,[]),
(138164,1,0x63ded52d2,[]),
(152246,6,0xbbeffd,[]),
(154166,6,0x1b95fe7,[]),
(168182,8,0x39ade709,[]),
(168374,6,0x17eceef25cb59dafb6,[]),
(168630,6,0x1ae6bd2d491a77a14e7bb6,[]),
(169142,6,0x119ecb28e77d9c524896f18f67b6,[]),
(170102,7,0x21af4b59c233847fb7,[]),
(170294,6,0xd4256beac7,[]),
(170342,4,0x3969ebdcbf319af3b4,[]),
(170418,2,0x0,[]),
(170420,1,0xd6259,[]),
(170550,6,0xf4256beac7,[]),
(171062,6,0xc4256bc2c7,[])]
def chunk8201_3 : List Item := [
(171302,4,0x1ad3b9ed4,[]),
(184502,6,0xb4611d,[]),
(186422,6,0x621286ac7,[]),
(186662,4,0x2d3d1ed4,[]),
(201398,6,0x29cbf51d7f7fb6,[]),
(201446,4,0x7ffb5abfd,[]),
(203318,6,0x1fb5fe7,[]),
(203366,4,0x7b77fd396f5ffd,[]),
(203430,4,0x37be6e7bfd,[]),
(203442,2,0x1a,[]),
(203444,1,0xf6358b5fdf56acae7bfd,[]),
(217766,4,0x3fb5effd,[]),
(233654,6,0x293b5f91b5a3b6,[]),
(235574,6,0x7a56beac7,[]),
(235814,4,0x3dcb5cf6366bcb5cfebd8dd,[]),
(266998,8,0x153cbd78,[]),
(267190,6,0x397b5effd,[]),
(267238,4,0x1f3fed7fe57b4,[]),
(268918,7,0x19d5b9eafeef,[15072036163761038473]),
(268982,6,0x74ede77bfd,[]),
(269158,4,0x1f3adfffe57b4,[]),
(269234,2,0xa47ee,[]),
(269236,1,0x0,[]),
(283318,6,0x5df74f5ffd,[]),
(285238,6,0xf6ee7,[]),
(299254,8,0x6709,[])]
def chunk8201_4 : List Item := [
(299446,6,0x3a3bcaf5fdef3d,[]),
(299702,6,0x4ebede7115e21384297a73dd,[]),
(300214,6,0x29ece33d,[]),
(301174,7,0x86751ce111cd7b7,[]),
(301366,6,0x8e611cf6d7ac327,[]),
(301414,4,0xacf3c9c731cd7b4,[]),
(301490,2,0xad339c6ab5a59d1,[]),
(301492,1,0x0,[]),
(301622,6,0x2bbffbb6bdb35c6607,[]),
(302134,6,0xf66b1c67b6bc327,[15169005942482690377]),
(302374,4,0x3b59e6b73ded4,[]),
(315574,6,0xb4533d,[]),
(317494,6,0x2319ec327,[]),
(317734,4,0x3b59e7b5a9ed4,[]),
(332470,6,0x1cbd7b3b5effd,[]),
(332518,4,0x3fb5abfd,[]),
(334390,6,0xfdae7,[]),
(334438,4,0x7b77fd39eadffd,[15072036163760972953]),
(334502,4,0x37be6e7bfd,[]),
(334514,2,0x677a,[]),
(334516,1,0x57bf,[]),
(348838,4,0x1b5effd,[]),
(364726,6,0xdafc8def3d,[]),
(366646,6,0x791ef573db5f27,[]),
(366886,4,0x7af5b9cd9b72b5b9cdd,[]),
(398006,6,0xe5db5edeffd,[])]
def chunk8201_5 : List Item := [
(399926,6,0x37fb5fe7,[]),
(430262,6,0xde7385a39bce11d,[]),
(432182,6,0x144729cce11db5fbfd7ac7,[]),
(432422,4,0x77fecdfbcd73d5b9ed4,[]),
(463526,4,0xfff6bdabfd,[]),
(529142,8,0x2d57af58,[]),
(529270,7,0xf,[]),
(529382,4,0x7d7fe57b4,[]),
(529394,2,0x0,[]),
(529396,1,0x1a,[]),
(530038,7,0xf,[]),
(531062,7,0x16aebef,[]),
(531302,4,0x57ffe57b4,[]),
(531314,2,0x2ba,[]),
(531316,1,0x1a,[]),
(545398,7,0x6b0f,[]),
(545638,4,0x697fe57b4,[]),
(561526,7,0x218d6f29,[]),
(561650,2,0x0,[]),
(561652,1,0x0,[]),
(561782,7,0xaeb12d6b10,[]),
(561974,6,0x3de87bd0ffac7,[]),
(562022,4,0x3d7ad7b4,[]),
(562098,2,0x0,[]),
(562100,1,0x16,[]),
(562294,7,0x8e329,[])]
def chunk8201_6 : List Item := [
(562486,6,0xf52ffde53bca6c7,[]),
(562534,4,0x671ebd738cd7b4,[]),
(562610,2,0x3d6,[]),
(562612,1,0x0,[]),
(563318,7,0x2b8d6710,[]),
(563570,2,0x3da,[]),
(563572,1,0x0,[]),
(564278,6,0x3fee6239c42c7,[]),
(564530,2,0x0,[]),
(564532,1,0x0,[]),
(577654,7,0x8e109,[]),
(577894,4,0x6717ae578cd7b4,[]),
(578102,6,0x2b596b18a42c7,[]),
(578614,6,0x73194a698ca6c7,[]),
(578854,4,0xcd71da9ed4,[]),
(594550,7,0xf,[]),
(594662,4,0xfaffd,[]),
(594674,2,0x0,[]),
(594676,1,0x3ef,[]),
(594790,4,0x2fdfe556f,[]),
(594914,2,0x6a9f,[]),
(594916,1,0xdfbef,[]),
(595558,4,0x7fef,[]),
(596582,4,0xe7ffd,[]),
(596594,2,0x3fda,[]),
(596596,1,0xbfbef,[])]
def chunk8201_7 : List Item := [
(596834,2,0x17a7bef,[]),
(596836,1,0xbfbef,[]),
(610918,4,0x2ffd,[]),
(626806,7,0xf6109,[]),
(626930,2,0x0,[]),
(626932,1,0x0,[]),
(627046,4,0xf557be66bd,[]),
(627254,6,0x2bb7b295d57ac7,[]),
(627302,4,0x3d7afb95e569d,[]),
(627378,2,0x0,[]),
(627380,1,0xde34a,[]),
(627766,6,0xe6b29ca6c7,[]),
(627814,4,0x39ade329,[]),
(627890,2,0x56d9,[]),
(627892,1,0x0,[]),
(628006,4,0x1ea9b3637f3d,[]),
(628850,2,0x19,[]),
(628852,1,0x0,[]),
(629090,2,0x33a,[]),
(629092,1,0x359,[]),
(629298,2,0x16,[]),
(629300,1,0xbe6bd,[]),
(629810,2,0x57d6,[]),
(629812,1,0x0,[]),
(630050,2,0x0,[]),
(630052,1,0x359,[])]
def chunk8201_8 : List Item := [
(643174,4,0x1cc6569,[]),
(643622,4,0x1ed5a1b1cad69d,[]),
(644134,4,0x18a9b29,[]),
(660086,7,0xf,[]),
(660150,6,0x1e5fa8ef7fb6,[]),
(660278,6,0x1e7,[]),
(660326,4,0x35fe2df4,[]),
(660402,2,0x1a,[]),
(660404,1,0xc52dadfbef,[]),
(662070,6,0x3fe7,[]),
(676406,6,0x1e7,[]),
(692342,7,0x6f59ce109,[]),
(692534,6,0x10feb79ba79efef294fac7,[]),
(692582,4,0x6b9ac65755f3b4,[]),
(692658,2,0x0,[]),
(692660,1,0x0,[]),
(692790,6,0x3fff76f6ffbb857ac7,[]),
(693302,6,0xf6b7cc653ca67084a6c7,[]),
(693542,4,0x68d6ef3d5b9ed4,[]),
(694326,6,0x1dffb59c2308efac7,[]),
(694578,2,0x16,[]),
(694580,1,0x7319,[]),
(708662,6,0x6109c2134426c7,[]),
(708902,4,0x6938a9ed4,[]),
(725558,6,0x1e7,[]),
(725606,4,0x7d6f,[])]
def chunk8201_9 : List Item := [
(725670,4,0x1f5abfd,[]),
(725682,2,0x0,[]),
(725684,1,0x63ef,[]),
(727602,2,0x1f,[]),
(727604,1,0xf6396bfbef,[]),
(741926,4,0x1ffd,[]),
(757814,6,0x1484a9094fac7,[]),
(757862,4,0x37ac6569,[]),
(757938,2,0x0,[]),
(757940,1,0x0,[]),
(758054,4,0x7aa65eb7eb197d,[]),
(758310,4,0x72dcd3b4a3d8d4b28e7e58dd,[]),
(758822,4,0x57dadfb58c9969,[]),
(759858,2,0x16,[]),
(759860,1,0x0,[]),
(760098,2,0x0,[]),
(760100,1,0x7ab7a58d9,[]),
(774182,4,0x18a9969,[]),
(791158,7,0xf,[]),
(791222,6,0x2d4b77bfd,[]),
(791350,6,0x59e7,[6044578409379620041,6787664101385530441]),
(791398,4,0x5e7fcaadf4,[]),
(791474,2,0x7629f,[11943876380320784397,11655716372980342797]),
(791476,1,0xed7fc,[]),
(793142,6,0x3fe7,[]),
(807478,6,0x3f47,[])]
def chunk8201_10 : List Item := [
(823414,7,0x11ce109,[]),
(823606,6,0xd7f794ef294fac7,[]),
(823654,4,0x337ae578cd7b4,[]),
(823730,2,0x19,[]),
(823732,1,0x0,[]),
(823862,6,0x7b19c215bffbb5afbb857ac7,[]),
(824374,6,0x14d7f7cc6531c6527,[15169005942482168137]),
(824614,4,0xcf31eed6e7f66d4,[]),
(825398,6,0x1dff9d9c2319efac7,[]),
(825650,2,0x5696,[]),
(825652,1,0x0,[]),
(839734,6,0x6329c2127,[]),
(839974,4,0xcd71da9ed4,[]),
(856630,6,0xd59e7,[]),
(856678,4,0x7d6f,[]),
(856742,4,0x1f5abfd,[]),
(856754,2,0x0,[]),
(856756,1,0x3ef,[]),
(858674,2,0x3df,[12416465719282294797]),
(858676,1,0xbfbef,[]),
(872998,4,0x1ffd,[]),
(888886,6,0x5652ab2127,[]),
(888934,4,0x737ac6569,[]),
(889010,2,0x0,[]),
(889012,1,0x0,[]),
(889126,4,0x3d532fd6a9b3d,[])]
def chunk8201_11 : List Item := [
(889382,4,0x7af5cb94735547a9cdd,[]),
(889894,4,0x1ebd39bc1b29,[]),
(890930,2,0x19,[]),
(890932,1,0x0,[]),
(891170,2,0x0,[]),
(891172,1,0x359,[]),
(905254,4,0x31536569,[]),
(922166,6,0x1e7,[]),
(954422,6,0x1ae670a425d9c2127,[]),
(954662,4,0xee7bcf7795b9ed4,[]),
(987686,4,0x7cef,[]),
(1019942,4,0x6f58c9969,[]),
(1053430,8,0x52f58,[]),
(1053622,6,0x1fdbf73,[]),
(1053670,4,0x1b7ff73,[]),
(1055350,7,0x355f7eef,[]),
(1055414,6,0xfbfcef7fb3,[]),
(1055542,6,0x7ee7,[]),
(1055590,4,0x6befdfef3,[]),
(1055654,4,0x3d7fc6dad6633,[]),
(1055666,2,0x0,[]),
(1055668,1,0x0,[]),
(1069750,6,0x5ffbdde53,[]),
(1069990,4,0x16dcb73,[]),
(1071670,6,0x1edcae7,[]),
(1071910,4,0xd5f31dfef3,[])]
def chunk8201_12 : List Item := [
(1085686,8,0xce709,[]),
(1085878,6,0x3facee5a8e773,[]),
(1085926,4,0x33b8e773,[]),
(1086134,6,0x8d6d12d5b73,[]),
(1086374,4,0x5b5b96b73,[]),
(1086646,6,0x194e773,[]),
(1086886,4,0x5b3b8e773,[]),
(1087606,7,0xcc738467b7,[]),
(1087670,6,0x1097a28c67b3,[]),
(1087798,6,0x33095ae7,[]),
(1087846,4,0x158e75acc6f3,[]),
(1087910,4,0x46dad6633,[]),
(1087922,2,0x0,[]),
(1087924,1,0x0,[]),
(1088054,6,0x4256beac7,[]),
(1088294,4,0x6b6adacc6f3,[]),
(1088566,6,0xae212b5ec7,[]),
(1088806,4,0x1ad6cc6f3,[]),
(1102006,6,0x329dde53,[]),
(1102246,4,0x16dc773,[]),
(1103926,6,0x31096ac7,[]),
(1104166,4,0x337b6adacc6f3,[]),
(1118902,6,0xd67fb7db73,[]),
(1118950,4,0x1b7ff73,[]),
(1119142,4,0xdbf73,[]),
(1120822,6,0xfdae7,[])]
def chunk8201_13 : List Item := [
(1120870,4,0x6befdfef3,[]),
(1120934,4,0x7afef9bdfedfeef7fb3,[]),
(1120946,2,0x0,[]),
(1120948,1,0x1a,[]),
(1121062,4,0xdfee7,[]),
(1121186,2,0x1a,[]),
(1121188,1,0x1a,[]),
(1135270,4,0x16deb73,[]),
(1137190,4,0x357f5b7fefef3,[]),
(1151158,6,0x3794db73,[]),
(1151206,4,0x1ade569,[]),
(1151398,4,0x3fbd6773,[]),
(1151654,4,0x16ceb72d6b73,[]),
(1152166,4,0x188ef29,[]),
(1153078,6,0x256beac7,[]),
(1153126,4,0xd6329,[]),
(1153190,4,0x27bd6329,[]),
(1153202,2,0x0,[]),
(1153204,1,0x0,[]),
(1153318,4,0xf5ae7,[]),
(1153442,2,0x1a,[]),
(1153444,1,0x0,[]),
(1153574,4,0xf9a5eb1af3,[]),
(1154086,4,0x5cf6e6329,[]),
(1167526,4,0x11de569,[]),
(1169446,4,0x313de329,[])]
def chunk8201_14 : List Item := [
(1184438,6,0x72eded6ffd,[]),
(1184678,4,0x7ffb5effd,[]),
(1186358,6,0x25fb5fe7,[]),
(1186598,4,0xf6fffb9ffd,[]),
(1216694,6,0x67125a33bce11d,[]),
(1216934,4,0x1e96b3b5ffdaced7d,[]),
(1218614,6,0x359fc256beac7,[]),
(1218854,4,0x1a729eb19e633d,[]),
(1249958,4,0xfff6bdabfd,[]),
(1251878,4,0xf6fffb9ffd,[]),
(1282214,4,0x6359ced69,[]),
(1284134,4,0xdeaf3d6329,[]),
(1315510,6,0x1cbd7b3b5effd,[]),
(1315750,4,0x3fb5effd,[]),
(1317430,6,0xffee7,[]),
(1317670,4,0x7b7fb9ffd,[]),
(1347766,6,0x662b4633d,[]),
(1348006,4,0xd47795c73d,[]),
(1349686,6,0x4511c67b6bf727,[]),
(1349926,4,0x8fef59c7338c73d,[]),
(1381030,4,0x7f6bdabfd,[]),
(1382950,4,0x7b7fb9ffd,[]),
(1413286,4,0x11de569,[]),
(1415206,4,0x627bd6329,[]),
(1577590,7,0xf,[]),
(1577654,6,0x2d4b77bfd,[])]
def chunk8201_15 : List Item := [
(1577782,6,0x1e7,[]),
(1577830,4,0x7d6f,[]),
(1577894,4,0xf6fdf5fbfd,[]),
(1577906,2,0x0,[]),
(1577908,1,0x3da,[]),
(1579574,6,0x3fe7,[]),
(1579814,4,0x7b46f9ffd,[]),
(1579826,2,0x1f,[]),
(1579828,1,0x3da,[]),
(1593910,6,0x3f47,[]),
(1594150,4,0x1ffd,[]),
(1609846,7,0x8ef59ce109,[]),
(1609910,6,0x6168c633d,[]),
(1610038,6,0xfeb794ef294fac7,[]),
(1610086,4,0x6b195ef3d,[]),
(1610150,4,0x30bde33d,[]),
(1610162,2,0x0,[]),
(1610164,1,0x0,[]),
(1610294,6,0x19d611a57fddffbb857ac7,[]),
(1610534,4,0x2f7f5bc7ffcffb1cdd,[]),
(1610806,6,0x7f5bc6531c6527,[]),
(1611046,4,0x8e306cdffb3633d,[]),
(1611830,6,0x1dffb59c2319efac7,[]),
(1612070,4,0xd6b19e633d,[]),
(1612082,2,0x1a,[]),
(1612084,1,0x19,[])]
def chunk8201_16 : List Item := [
(1626166,6,0x6329c2127,[]),
(1626406,4,0xc1b2bde33d,[]),
(1643062,6,0x1e7,[]),
(1643110,4,0x7d6f,[]),
(1643174,4,0x3df5abfd,[]),
(1643186,2,0x0,[]),
(1643188,1,0x3ef,[]),
(1643302,4,0x1e7,[]),
(1643426,2,0x35f,[]),
(1643428,1,0x1adfbef,[]),
(1645094,4,0x7b86f9ffd,[]),
(1645106,2,0x1f,[]),
(1645108,1,0xbfbef,[]),
(1645346,2,0x0,[]),
(1645348,1,0x3ef,[]),
(1659430,4,0x1ffd,[]),
(1675318,6,0x5652ab2127,[]),
(1675366,4,0x1ac6569,[]),
(1675430,4,0xf6169,[]),
(1675442,2,0x0,[]),
(1675444,1,0x0,[]),
(1675558,4,0x1fda7c7,[]),
(1675682,2,0x19,[]),
(1675684,1,0x0,[]),
(1675814,4,0x33a76947f9f3a51cdd,[]),
(1676326,4,0x62bbc1b29,[])]
def chunk8201_17 : List Item := [
(1677350,4,0x1bd6329,[]),
(1677362,2,0x19,[]),
(1677364,1,0x0,[]),
(1677602,2,0x0,[]),
(1677604,1,0x359,[]),
(1691686,4,0x1836569,[]),
(1708598,6,0x1e7,[]),
(1708838,4,0x7cef,[]),
(1740854,6,0x6f59c2909deb39c2127,[]),
(1741094,4,0x18ce3265efead7b5bc997d,[]),
(1774118,4,0x7cef,[]),
(1806374,4,0x1969,[]),
(1839670,6,0x1e7,[]),
(1839910,4,0x1f360ef,[12394298465358882841]),
(1871926,6,0xfef58ca5d9c2127,[]),
(1872166,4,0xc671932f7ff6bfb3633d,[]),
(1905190,4,0x7cef,[]),
(1937446,4,0x1969,[]),
(2102006,8,0xdaf58,[]),
(2102246,4,0x7f6ffee74,[]),
(2103926,7,0x6adebdfef,[]),
(2104166,4,0xf7f8fb7b77fbe74,[]),
(2134262,8,0x6709,[]),
(2134710,6,0x5eb1396b10,[]),
(2135222,6,0x3384e710,[]),
(2136182,7,0x6711ce217,[])]
def chunk8201_18 : List Item := [
(2136422,4,0xb5f36d4a74,[]),
(2136630,6,0x3d095ae7,[]),
(2137142,6,0x1ddfb1095ae7,[]),
(2137382,4,0x78f397ad4,[]),
(2167526,4,0x1b7ff73,[]),
(2169446,4,0x6adebfdfbde3dbbfdf3,[]),
(2233014,6,0xfffcf5bf7f7bbd6,[]),
(2234934,6,0x73fe7,[]),
(2265270,6,0x30a4a11af4928c494943bd6,[]),
(2267190,6,0x6fd884ad7d6ac7,[]),
(2267430,4,0xb4edaf1e7a97ad4,[]),
(2298534,4,0x7f5bfedeb,[]),
(2364086,6,0x3fbfebd9fedeb,[]),
(2366006,6,0x39e7,[7386858355963765065]),
(2396342,6,0xce719ce128,[]),
(2398262,6,0x3dcce119fb9deb5f27,[]),
(2398502,4,0x77398dcf9efad4,[]),
(2429606,4,0x1fdedeb,[]),
(2626166,7,0xf,[]),
(2626406,4,0x1fe2df4,[]),
(2658422,7,0x4b7ace109,[]),
(2658662,4,0x5fd8ca79bca574,[]),
(2658870,6,0x1dcef5856b10d625ac42c7,[]),
(2659382,6,0x1adf31bca778ca6c7,[]),
(2659622,4,0x18ca4f9efad4,[]),
(2691686,4,0x7d6f,[])]
def chunk8201_19 : List Item := [
(2723942,4,0xc737ac6569,[]),
(2724390,4,0x1ed7bfed2ace51f9ede9da51ec6,[]),
(2724902,4,0xc735bc1b29,[]),
(2757174,6,0x59e7,[]),
(2789430,6,0xdeb385213bd67084fac7,[]),
(2789670,4,0xd7b58ca4ebefad4,[]),
(2822694,4,0x7cef,[]),
(2854950,4,0x358deb1936969,[]),
(2888246,6,0x859e7,[]),
(2920502,6,0x1ae631bca5d9c2127,[]),
(2920742,4,0x63d8ca4f9efad4,[]),
(2953766,4,0x7cef,[]),
(2986022,4,0x1876f58c9969,[]),
(3150518,6,0x6b3fdbf73,[]),
(3150758,4,0x3fb7ff73,[]),
(3152438,6,0x39e7,[]),
(3152678,4,0x1e6f6eff73cd3,[]),
(3182774,6,0x3794e773,[]),
(3183014,4,0x33b8e773,[]),
(3184694,6,0x7b1095ae7,[]),
(3184934,4,0x37736d48d3,[]),
(3216038,4,0x1b7ff73,[]),
(3217958,4,0x1e6f6eff73cd3,[]),
(3248294,4,0xdcb1ade569,[]),
(3250214,4,0x627bd6329,[]),
(3674678,6,0x59e7,[])]
def chunk8201_20 : List Item := [
(3674918,4,0x7cef,[]),
(3706934,6,0x7f7ac63794ef59c2127,[]),
(3707174,4,0x3e9ff8fed6f794f8e6,[]),
(3740198,4,0x7cef,[]),
(3772454,4,0x1969,[]),
(4199158,8,0x2f58,[]),
(4199398,4,0x2affee74,[]),
(4201078,7,0xadfef,[]),
(4201318,4,0xabeb7fbe74,[]),
(4231414,8,0x6709,[]),
(4231862,6,0x2b10,[]),
(4232374,6,0x3384e710,[]),
(4233334,7,0x6711ce217,[]),
(4233574,4,0xadf55cc674,[]),
(4233782,6,0x2a7,[]),
(4234294,6,0x4738c4607,[]),
(4234534,4,0x54f4,[]),
(4264678,4,0x1b7ff73,[]),
(4266598,4,0x2b7fbfdbbfdf3,[]),
(4330166,6,0xd6fef,[]),
(4332086,6,0x3fe7,[]),
(4362422,6,0x30b4291d,[]),
(4364342,6,0x611847747,[]),
(4364582,4,0x4f5ac54f4,[]),
(4395686,4,0x7f6bdabfd,[]),
(4461238,6,0x33bdfbef,[])]
def chunk8201_21 : List Item := [
(4463158,6,0x1e7,[]),
(4493494,6,0x168c7b3d,[]),
(4495414,6,0x2319ec327,[]),
(4495654,4,0x1dacf3dad4f4,[]),
(4526758,4,0x7f6bdabfd,[]),
(4723318,7,0xf,[]),
(4723558,4,0x1caadf4,[]),
(4755574,7,0x477ace109,[]),
(4755814,4,0xc572bcd7b4,[]),
(4756022,6,0x159d636ed6207,[]),
(4756534,6,0x1cc6531c6527,[]),
(4756774,4,0x2b8ed4f4,[]),
(4788838,4,0x7d6f,[]),
(4821094,4,0x737ac6569,[]),
(4821542,4,0xa9b18e52bd,[]),
(4822054,4,0x18a9b29,[]),
(4854326,6,0x7,[]),
(4886582,6,0xa4ef59c2127,[]),
(4886822,4,0x9c54f4,[]),
(4919846,4,0x7cef,[]),
(4952102,4,0x1969,[]),
(4985398,6,0x7,[]),
(5017654,6,0x525d9c2127,[]),
(5017894,4,0x66b8ed4f4,[]),
(5050918,4,0x7cef,[]),
(5083174,4,0x36569,[])]
def chunk8201_22 : List Item := [
(5247670,6,0xcefef,[]),
(5247910,4,0x3fb7ff73,[]),
(5249590,6,0x1e7,[]),
(5249830,4,0x7dfbbfdf3,[]),
(5279926,6,0x52773,[]),
(5280166,4,0x33b8e773,[]),
(5281846,6,0x8c67a7,[]),
(5282086,4,0xdad6633,[]),
(5313190,4,0x1b7ff73,[]),
(5315110,4,0x3efbfdf3,[]),
(5345446,4,0x471ade569,[]),
(5347366,4,0x627bd6329,[]),
(5771830,6,0x7,[]),
(5772070,4,0x7cef,[]),
(5804086,6,0xa4ef59c2127,[]),
(5804326,4,0x183657ade33d,[]),
(5837350,4,0x7cef,[]),
(5869606,4,0x36569,[]),
(8393462,8,0xadaf58,[]),
(8393654,6,0x1f7f9cbdafb0,[]),
(8393702,4,0x35fdaffb5f3b4,[]),
(8395382,7,0xd7e2f,[]),
(8395446,6,0x24ed627cd3b10,[]),
(8395574,6,0x6fcfff9c7,[]),
(8395622,4,0x1caf3b4,[]),
(8395686,4,0x1a9cad4,[])]
def chunk8201_23 : List Item := [
(8395698,2,0x0,[]),
(8395700,1,0x0,[]),
(8409782,6,0x4b58c5250,[]),
(8410022,4,0x1adce54,[]),
(8411702,6,0xcefe7,[]),
(8411942,4,0x1a91ed4,[]),
(8458934,6,0xe5e759fed7d,[]),
(8458982,4,0xfff6bced7d,[]),
(8459174,4,0x7f6bd6d7d,[]),
(8460854,6,0x1bf3ffaff9c7,[]),
(8460902,4,0x7ffd,[]),
(8460966,4,0xdaf7e66e7bfd,[]),
(8460978,2,0x0,[]),
(8460980,1,0x1a,[]),
(8461094,4,0x39c63d3fd,[]),
(8461218,2,0x1a,[]),
(8461220,1,0x29a,[]),
(8475302,4,0x7f6bced7d,[]),
(8477222,4,0x33e36fe7e1bfd,[]),
(8524470,6,0xe5ffdafed7d,[]),
(8524710,4,0x9eb9a9cad4,[]),
(8526390,6,0x3ffaff9c7,[]),
(8526630,4,0x396b1a7ae1ed4,[]),
(8589990,4,0xfff6bfed7d,[]),
(8591910,4,0x51ce31ffd,[]),
(8655542,6,0xe5e7d9fed7d,[])]
def chunk8201_24 : List Item := [
(8655782,4,0x1d5e5d9daf6be76d4,[]),
(8657462,6,0xdf9ffe79c7,[]),
(8657702,4,0x767973cf4,[]),
(8721062,4,0xfff6bced7d,[]),
(8722982,4,0x51ce31ffd,[]),
(8917622,7,0x3cf,[]),
(8917686,6,0xf5eb0e5db10,[]),
(8917814,6,0xdf9e7,[]),
(8917862,4,0x34be2df4,[]),
(8917926,4,0xd4ad4,[]),
(8917938,2,0x0,[]),
(8917940,1,0x1a,[]),
(8919606,6,0xf79c7,[]),
(8919846,4,0xd1ed4,[]),
(8919858,2,0x19,[]),
(8919860,1,0x1a,[]),
(8933942,6,0x347,[]),
(8934182,4,0xd1ed4,[]),
(8983094,6,0xdf9e7,[]),
(8983142,4,0x2d6f,[]),
(8983206,4,0x3ebfa97d,[]),
(8983218,2,0x0,[]),
(8983220,1,0x3ef,[]),
(8983334,4,0x2d6f,[]),
(8983458,2,0x1a,[]),
(8983460,1,0x19dfbef,[])]
def chunk8201_25 : List Item := [
(8985126,4,0x1e71ffd,[]),
(8985138,2,0x1a,[]),
(8985140,1,0xcfbef,[]),
(8985378,2,0x0,[]),
(8985380,1,0x3ef,[]),
(8999462,4,0x2d7d,[]),
(9048630,6,0x1e7,[]),
(9048870,4,0x3da79ed4,[]),
(9114150,4,0x2d6f,[]),
(9179702,6,0xdf9e7,[]),
(9179942,4,0xbcbcf4,[]),
(9245222,4,0x2d6f,[]),
(9441974,6,0xe5e759fed7d,[]),
(9442214,4,0xfed79fed7d,[]),
(9443894,6,0xfff9c7,[]),
(9444134,4,0x3a4e31ffd,[]),
(9474230,6,0x3315a33d,[]),
(9476150,6,0x12f4738467a7,[]),
(9476390,4,0x368da8e4da9c73d,[]),
(9507494,4,0xfff6bced7d,[]),
(9509414,4,0x1ce31ffd,[]),
(9966134,6,0x1e7,[]),
(9966374,4,0x2d6f,[]),
(9998390,6,0x527cedeb39c2127,[]),
(9998630,4,0x31932f7ad9b3d,[]),
(10031654,4,0x2d6f,[])]
def chunk8201_26 : List Item := [
(10063910,4,0x1969,[]),
(10490550,6,0x2f5872f10,[]),
(10490790,4,0x37397ad4,[]),
(10492470,6,0x6fcfdfbfaff9c7,[]),
(10492710,4,0xf60f397ad4,[]),
(10556070,4,0x1fdedeb,[]),
(10557990,4,0x7fde761e773ce6,[]),
(11014710,6,0xdf9e7,[]),
(11014950,4,0x1e7efad4,[]),
(11080230,4,0x2d6f,[]),
(12587702,6,0x1fda96f,[]),
(12587942,4,0xdadf4,[]),
(12589622,6,0x33af7dc7,[]),
(12589862,4,0x198b8f4,[]),
(12653222,4,0x3fb5ed7d,[]),
(12655142,4,0xd7b66f9ffd,[]),
(13111862,6,0x347,[]),
(13112102,4,0xf4,[]),
(13177382,4,0x2d6f,[]),
(16782070,8,0x1ea97f73,[]),
(16782310,4,0xabeaffee74,[]),
(16783990,7,0x6adeafeef,[]),
(16784230,4,0x7d5f5fde74,[]),
(16814326,8,0x2969,[]),
(16814518,6,0xd7f3b8e773,[]),
(16814566,4,0x15de771cee74,[])]
def chunk8201_27 : List Item := [
(16815286,6,0x33b4e773,[]),
(16815526,4,0x3769cad4,[]),
(16816246,7,0x198a239fd7b7,[]),
(16816310,6,0xacbc8f4ad3,[]),
(16816438,6,0x1095ae7,[]),
(16816486,4,0x15aded58de74,[]),
(16816550,4,0x1a9cad4,[]),
(16816562,2,0x0,[]),
(16816564,1,0x0,[]),
(16817206,6,0xf4612b5ec7,[]),
(16817446,4,0x31ed4,[]),
(16830646,6,0x369dde53,[]),
(16830886,4,0x1bb4e54,[]),
(16832566,6,0x23096ac7,[]),
(16832806,4,0xb1ed4,[]),
(16847590,4,0x3fb7ff73,[]),
(16849510,4,0x16f57f77fb7fefef3,[]),
(16879798,6,0x1b4db73,[]),
(16879846,4,0xf6d69,[]),
(16880038,4,0x2dfde773,[]),
(16880806,4,0x4569,[]),
(16881718,6,0xf4ad7aeac7,[]),
(16881766,4,0xf5e9ea56fbbcf29,[]),
(16881830,4,0x7a9bdcf29,[]),
(16881842,2,0x0,[]),
(16881844,1,0x0,[])]
def chunk8201_28 : List Item := [
(16881958,4,0x3b535af3,[]),
(16882082,2,0x0,[]),
(16882084,1,0x0,[]),
(16882726,4,0x7af4ad2d735e69,[]),
(16896166,4,0x6d69,[]),
(16898086,4,0x5eb7bcf29,[]),
(16945334,6,0x36b52fba4afd9dde4bdafb6,[]),
(16945574,4,0x1fd6ed3fcad4,[]),
(16947254,6,0x154c256beac7,[]),
(16947494,4,0xd699ed4,[]),
(17010854,4,0xced69,[]),
(17012774,4,0x5e9ead2d73dcf7b1b29,[]),
(17076406,6,0x1b5ed7d,[]),
(17076646,4,0xaee71ced6baf6d4,[]),
(17078326,6,0x7a288d7b6bf727,[]),
(17078566,4,0x1bb59f6b5b9ed4,[]),
(17141926,4,0xf6d69,[]),
(17143846,4,0x1ebd3d4adcf739b29,[]),
(17306230,7,0xf,[11584784403971350921]),
(17306470,4,0x76bfaadf4,[]),
(17338486,7,0x8e509,[]),
(17338550,6,0xa4a3cbcafb6,[]),
(17338678,6,0x21afef374ef294fac7,[]),
(17338726,4,0xb76bebd5795d7b4,[]),
(17338790,4,0x54d6f4ad4,[]),
(17338802,2,0x0,[])]
def chunk8201_29 : List Item := [
(17338804,1,0x0,[]),
(17339446,6,0x297fe5394a6c7,[]),
(17339686,4,0x54d6afbb5b9ed4,[]),
(17340470,6,0x3bff5115efac7,[]),
(17340710,4,0x1adda9ed4,[]),
(17340722,2,0x0,[]),
(17340724,1,0x15,[]),
(17354806,6,0x154a134426c7,[]),
(17355046,4,0x3b535abda9ed4,[]),
(17371750,4,0x1ea7d6f,[]),
(17403958,6,0xca5094fac7,[]),
(17404006,4,0x1ede569,[]),
(17404070,4,0x169,[]),
(17404082,2,0x0,[]),
(17404084,1,0x0,[]),
(17404198,4,0x1532ebeb197d,[]),
(17404322,2,0x16,[]),
(17404324,1,0x0,[]),
(17404966,4,0x297f9969,[]),
(17405990,4,0x7a94b54e7b1b29,[]),
(17406002,2,0x16,[]),
(17406004,1,0x0,[]),
(17406242,2,0x0,[]),
(17406244,1,0x3f9,[]),
(17420326,4,0xa9969,[]),
(17469494,6,0x2909e51094fac7,[])]
def chunk8201_30 : List Item := [
(17469734,4,0xd7d26b7fd5b9ed4,[]),
(17535014,4,0x51969,[]),
(17600566,6,0x56534b2127,[]),
(17600806,4,0xd9ed6bdafbb5b9ed4,[]),
(17666086,4,0x1bc9969,[]),
(17830582,6,0xb6bdfdbf73,[]),
(17832502,6,0x97ee7,[]),
(17862838,6,0xda773,[]),
(17863078,4,0x33b8e773,[]),
(17864758,6,0xae53095ae7,[]),
(17864998,4,0x1adeb46f3,[]),
(17896102,4,0x6d7bfb7ff73,[]),
(17928358,4,0xf6d69,[]),
(17930278,4,0x6cdbbcf29,[]),
(18354742,6,0x1e7,[]),
(18386998,6,0xaca639b2127,[]),
(18387238,4,0xde77932f7ff6bfbc997d,[]),
(18420262,4,0x7cef,[]),
(18452518,4,0x1969,[]),
(18911414,6,0xda773,[]),
(18911654,4,0x27297ad4,[]),
(18913334,6,0x7bd095ae7,[]),
(18913574,4,0xf397ad4,[]),
(18976934,4,0xf6d69,[]),
(18978854,4,0x5e7bf6ed735ec6dcf29,[]),
(19435574,6,0x57b794ef284fac7,[])]
def chunk8201_31 : List Item := [
(19435814,4,0xdef4b5bca4ebefad4,[]),
(19501094,4,0x58dbc9969,[]),
(21008566,6,0x52773,[]),
(21008806,4,0xdee74,[]),
(21010486,6,0x457a7,[]),
(21010726,4,0x54f4,[]),
(21074086,4,0xf6d69,[]),
(21076006,4,0x27ba54d1dcf29,[]),
(21532726,6,0x2931ca127,[]),
(21532966,4,0x15ed4f4,[]),
(21598246,4,0x1969,[]),
(33559286,8,0x3cb5fb58,[]),
(33559526,4,0x55fbfbe74,[]),
(33561206,7,0x2deafeef,[]),
(33561446,4,0x55f5fde74,[]),
(33591542,8,0x2969,[]),
(33591990,6,0x5bbdac5a9396b10,[]),
(33592502,6,0xd2f984af10,[]),
(33593462,7,0xc4a17,[]),
(33593702,4,0xadeba95e74,[]),
(33594422,6,0x31095ae7,[]),
(33594662,4,0x15b9ed4,[]),
(33624806,4,0x2b7f7fdf3,[]),
(33626726,4,0x5bd5fddfbf7ef3,[]),
(33690294,6,0x1fff9eb7d2ff7bbd6,[]),
(33692214,6,0x25fb5fe7,[])]
def chunk8201_32 : List Item := [
(33722550,6,0x16a5211af251a5524a43bd6,[]),
(33724470,6,0xc4256beac7,[]),
(33724710,4,0x35cb9ed4,[]),
(33755814,4,0x1f7eb6adfdeb,[]),
(33821366,6,0xe7ebdbdfdeb,[]),
(33823286,6,0x37fb5fe7,[]),
(33853622,6,0x27852d28,[]),
(33855542,6,0x2b44429dfb9deb5e07,[]),
(33855782,4,0x76d59f2b5b9ed4,[]),
(33886886,4,0x1f7eb6adfdeb,[]),
(34083446,7,0xf,[]),
(34083686,4,0x5fbfcaadf4,[]),
(34115702,7,0xf6109,[]),
(34115942,4,0xd5ea9f5f95aa574,[]),
(34116150,6,0x1dac2b1a5431a5521857ac7,[]),
(34116662,6,0xe691ac27e84a6c7,[]),
(34116902,4,0x15ed6e7bfad4,[]),
(34148966,4,0x797ea7d6f,[]),
(34181222,4,0x35e56969,[]),
(34182182,4,0x3739a37ef5b1969,[]),
(34214454,6,0x1e7,[]),
(34246710,6,0x69484a9094fac7,[]),
(34246950,4,0x1aff3d5b9ed4,[]),
(34312230,4,0x34a36969,[]),
(34345526,6,0x1e7,[5900464320815391945]),
(34377782,6,0x1484a9094fac7,[])]
def chunk8201_33 : List Item := [
(34378022,4,0xad79bed6e75fad4,[]),
(34443302,4,0x34a36969,[]),
(34607798,6,0x1ed6f7f7b9f3,[]),
(34608038,4,0xdfdf7dfdf3,[]),
(34609718,6,0x97ee7,[]),
(34609958,4,0x79a56f7ef3,[]),
(34640054,6,0xa42773,[]),
(34640294,4,0x6e53,[]),
(34641974,6,0x31095ae7,[]),
(34642214,4,0xdad4af3,[]),
(34673318,4,0x35b56fefbfdf3,[]),
(34675238,4,0x79a56f7ef3,[]),
(34705574,4,0xf6d69,[]),
(34707494,4,0x6bc6b5e69,[]),
(35131958,6,0x1e7,[]),
(35132198,4,0xfefe8ef,[]),
(35164214,6,0x1484a9094fac7,[]),
(35164454,4,0xf5bbff1effbfada4f8e6,[]),
(35197478,4,0x7f7cef,[]),
(35229734,4,0x1a36969,[]),
(41947830,6,0xb77b5872f10,[]),
(41948070,4,0x1b9cad4,[]),
(41949750,6,0xa5bcf97bfaff9c7,[]),
(41949990,4,0x79ed4,[]),
(42013350,4,0xfedfbd29eb,[]),
(42015270,4,0xa39e773ce6,[])]
def chunk8201_34 : List Item := [
(42471990,6,0x579e7,[]),
(42472230,4,0x79ed4,[]),
(42537510,4,0x2d6f,[]),
(50368694,6,0xda773,[]),
(50368934,4,0x179cad4,[]),
(50370614,6,0x29095ae7,[]),
(50370854,4,0x1ed4,[]),
(50434214,4,0x169,[]),
(50436134,4,0xa5ab735af3ad2d735e69,[]),
(50892854,6,0x391a727faf7d094fac7,[]),
(50893094,4,0x6f57b5b9ed4,[]),
(50958374,4,0x15fbac6febceb1969,[]),
(67113718,8,0x3d78,[]),
(67113958,4,0x55fbfbe74,[]),
(67115638,7,0x2deafeef,[]),
(67115878,4,0x55f5fde74,[]),
(67145974,8,0x329,[]),
(67146422,6,0xbc2f10,[]),
(67146934,6,0x194e530,[]),
(67147894,7,0x154c617,[]),
(67148134,4,0xaded98de74,[]),
(67148854,6,0x1e95ae7,[]),
(67149094,4,0x3ded4,[]),
(67179238,4,0x15f7fdf3,[]),
(67181158,4,0x14afeefdfef3,[]),
(67244726,6,0x7dee5f9debffb6,[])]
def chunk8201_35 : List Item := [
(67246646,6,0x25fb5fe7,[]),
(67276982,6,0xc2d0a47788f2d125a3b6,[]),
(67278902,6,0x256bc2c7,[]),
(67279142,4,0x1699ed4,[]),
(67310246,4,0x1f5abfd,[]),
(67375798,6,0x1cbdaffd,[]),
(67377718,6,0x1bfdae7,[]),
(67408054,6,0x662b4233d,[]),
(67409974,6,0x3d14473db5f27,[]),
(67410214,4,0xcd6b73ded4,[]),
(67441318,4,0x1f5abfd,[]),
(67637878,7,0xf,[]),
(67638118,4,0x3fcaadf4,[]),
(67670134,7,0x11c6509,[]),
(67670374,4,0x63d7ae571cd7b4,[]),
(67670582,6,0x154b3b10ce290ffac7,[]),
(67671094,6,0x73194c7194a6c7,[]),
(67671334,4,0x2beed6e7be6d4,[]),
(67703398,4,0x7d6f,[]),
(67735654,4,0x1cc6569,[]),
(67736614,4,0x39bc1b29,[]),
(67768886,6,0x1e7,[]),
(67801142,6,0x1484d109426c7,[]),
(67801382,4,0x27d5b9ed4,[]),
(67866662,4,0x18c9969,[]),
(67899958,6,0x1e7,[])]
def chunk8201_36 : List Item := [
(67932214,6,0xc6538ca127,[]),
(67932454,4,0x19af31eed6e7be6d4,[]),
(67997734,4,0x18c9969,[]),
(68162230,6,0x37f7b9f3,[]),
(68162470,4,0x6fefdfdf3,[]),
(68164150,6,0x97ee7,[]),
(68164390,4,0x68fef3,[]),
(68194486,6,0x65398a133,[]),
(68194726,4,0xca633,[]),
(68196406,6,0x95ae7,[]),
(68196646,4,0xd6cc6f3,[]),
(68227750,4,0x15f7fdf3,[]),
(68229670,4,0x79b7eb7ef3,[]),
(68260006,4,0x6de569,[]),
(68261926,4,0x1836329,[]),
(68686390,6,0x1e7,[]),
(68686630,4,0x7cef,[]),
(68718646,6,0xc6538ca127,[]),
(68718886,4,0x3f98e4cbdfffb3473d,[]),
(68751910,4,0x7cef,[]),
(68784166,4,0x1969,[]),
(75502262,6,0x1ebc2f10,[]),
(75502502,4,0x4ad4,[]),
(75504182,6,0x47cfff9c7,[]),
(75504422,4,0x1ed4,[]),
(75567782,4,0x1b5ed7d,[])]
def chunk8201_37 : List Item := [
(75569702,4,0x51ce31ffd,[]),
(76026422,6,0xdf9e7,[]),
(76026662,4,0x79ed4,[]),
(76091942,4,0x2d6f,[]),
(83923126,6,0x65398a133,[]),
(83923366,4,0x4ad4,[]),
(83925046,6,0x1e95ae7,[]),
(83925286,4,0x1ed4,[]),
(83988646,4,0xde569,[]),
(83990566,4,0x3d5a5ae6bcf29,[]),
(84447286,6,0x1594d109426c7,[]),
(84447526,4,0xafbb5b9ed4,[]),
(84512806,4,0x1bc9969,[]),
(134222582,8,0xa7af58,[]),
(134222822,4,0xfac57fe57b4,[]),
(134224502,7,0xac51eafeef,[]),
(134224742,4,0xfadcffe57b4,[]),
(134288102,4,0x7d7cf2bfd,[]),
(134290022,4,0x57dffdcfeadffd,[]),
(134746742,7,0x3cf,[]),
(134746982,4,0x6bfca9df4,[]),
(134812262,4,0x7cef,[]),
(135271094,6,0xb72af6f7ddd,[]),
(135271334,4,0x331c456637bfd,[]),
(135273014,6,0x1fb5ec7,[]),
(135273254,4,0xb7bf7398fd,[])]
def chunk8201_38 : List Item := [
(135303350,6,0x6708ce11d,[]),
(135303590,4,0x115c73d,[]),
(135305270,6,0x21995aead62c7,[]),
(135305510,4,0x233347338c73d,[]),
(135336614,4,0x3ebf2bfd,[]),
(135338534,4,0x16f7ff7398fd,[]),
(135368870,4,0x239f5d69,[]),
(135370790,4,0x639a9e329,[]),
(135795254,6,0x1e7,[]),
(135795494,4,0x7360ef,[11854992135094970457,11818963612962301977]),
(135827510,6,0x2909c2127,[]),
(135827750,4,0x6338c9bd75d7983633d,[]),
(135860774,4,0x1cef,[]),
(135893030,4,0x6f5d69,[]),
(142611126,6,0xbf3dd85bb10,[]),
(142613046,6,0x8f9ffff9c7,[]),
(142676646,4,0x296ea73fe7297d,[]),
(143135286,6,0x79e7,[]),
(143200806,4,0x1cef,[]),
(151031990,6,0x168523ab4a3cba4915923b6,[]),
(151033910,6,0x1584ad7ed6c7,[]),
(151034150,4,0x31ed4,[]),
(151556150,6,0x1484d1094fac7,[]),
(151556390,4,0xed4d6afbb5b9ed4,[]),
(151621670,4,0x51969,[]),
(268440310,8,0x15b5ef58,[])]
def chunk8201_39 : List Item := [
(268440550,4,0x6aaffee74,[]),
(268442230,7,0x6adeafeef,[]),
(268442470,4,0x1aabe35fde74,[]),
(268472566,8,0x6329,[]),
(268473014,6,0x5ef589c672d5b10,[]),
(268473526,6,0x63298e530,[]),
(268474486,7,0x3354c617,[]),
(268474726,4,0x2b5adf598de74,[]),
(268474934,6,0x7a12b5ec7,[]),
(268475446,6,0x1bf6212b5ec7,[]),
(268475686,4,0x3373ded4,[]),
(268505830,4,0x36ffeb73,[]),
(268507750,4,0x16f57f77fb7f7fef3,[]),
(268571318,6,0x1f7ff5bbcbdfdbd76,[]),
(268573238,6,0x25fb5fe7,[]),
(268603574,6,0x36b4a928def5e5a6525a516,[]),
(268605494,6,0x1884ad786ac7,[]),
(268605734,4,0x5b573ded4,[]),
(268636838,4,0x7f5bfedeb,[]),
(268702390,6,0xffef59fedeb,[]),
(268704310,6,0x1bfdae7,[]),
(268734646,6,0xcc569c6528,[]),
(268736566,6,0x3d48eab1ca516bc327,[14016159204666515785]),
(268736806,4,0x3b9ad6e73ded4,[]),
(268767910,4,0x3ffdedeb,[]),
(268964470,7,0xf,[])]
def chunk8201_40 : List Item := [
(268964710,4,0x35faadf4,[]),
(268996726,7,0x37ac6509,[]),
(268996966,4,0x66f7ae539aa574,[]),
(268997174,6,0x33bd6156c6950c6952d621857ac7,[]),
(268997686,6,0xd6f194c7194a6c7,[]),
(268997926,4,0xcd6b73ded4,[]),
(269029990,4,0x5fd6f,[]),
(269062246,4,0x31ade569,[]),
(269062694,4,0x3fe56f54ffb4ab3947de9da51ec6,[]),
(269063206,4,0x5df58d9b29,[]),
(269095478,6,0x1e7,[]),
(269127734,6,0x6b385213ace109426c7,[]),
(269127974,4,0x1a4eeb73ded4,[]),
(269160998,4,0x3fcef,[]),
(269193254,4,0x635bc9969,[]),
(269226550,6,0x59e7,[4891658004284400841]),
(269258806,6,0x358ca5d8ca127,[14016159204665993545]),
(269259046,4,0x66b5adce93ded4,[]),
(269292070,4,0x3fcef,[]),
(269324326,4,0x635bc9969,[]),
(269488822,6,0xd67fb7db73,[]),
(269489062,4,0x3fb7ff73,[]),
(269490742,6,0x12fdae7,[]),
(269490982,4,0x79b31dfef3,[]),
(269521078,6,0x194e773,[]),
(269521318,4,0x5b3b8e773,[14089905098790938713])]
def chunk8201_41 : List Item := [
(269522998,6,0xc4256beac7,[]),
(269523238,4,0x1b5dcc6f3,[]),
(269554342,4,0x36ffeb73,[]),
(269556262,4,0x1e6f5b7f7fef3,[]),
(269586598,4,0x31ade569,[]),
(269588518,4,0x5cdbd6329,[]),
(270012982,6,0x1e7,[]),
(270013222,4,0xfe8ef,[]),
(270045238,6,0x6b194ef58ca127,[]),
(270045478,4,0x37f4ef293cbdade53bca4e6,[14087653848733067353]),
(270078502,4,0x3fcef,[]),
(270110758,4,0x1969,[]),
(276828854,6,0xbdeb0e5db10,[]),
(276829094,4,0x6b7393ed4,[]),
(276830774,6,0x23b7cbfaff9c7,[]),
(276831014,4,0x6a279cad4,[]),
(276894374,4,0x7f5bcedeb,[]),
(276896294,4,0x93b7179fdb73ce6,[]),
(277353014,6,0xadbf47,[]),
(277353254,4,0x34f3f6d4,[]),
(277418534,4,0x52d6f,[]),
(285249718,6,0xda773,[]),
(285249958,4,0x1bb4e539cad4,[]),
(285251638,6,0x37e8c256beac7,[]),
(285251878,4,0x63ded4,[]),
(285315238,4,0xf6d69,[])]
def chunk8201_42 : List Item := [
(285317158,4,0x6e779df71adae6bcf29,[]),
(285773878,6,0x2b298e509426c7,[]),
(285774118,4,0x2a6b56b73ded4,[]),
(285839398,4,0x37935d69,[]),
(536871926,10,0x3b6b,[]),
(536872694,8,0xd5b91daf0c,[]),
(536873846,7,0x7a5ff3aef,[]),
(536873970,2,0x0,[]),
(536873972,1,0x0,[]),
(536874614,7,0xd5bf1c22ef,[]),
(536875510,9,0xb,[]),
(536875766,8,0xa5ef58,[]),
(536875958,6,0x2fd0,[]),
(536876006,4,0x1b7ee74,[]),
(536876278,8,0x169,[]),
(536876470,6,0x2dfe7c670,[]),
(536876518,4,0xf7ee74,[]),
(536877302,8,0x1e76758,[]),
(536877430,7,0x12b7b3bf7eef,[]),
(536877542,4,0x8db5acc674,[]),
(536877554,2,0x0,[]),
(536877556,1,0x0,[]),
(536877686,7,0xd7bef,[]),
(536877750,6,0x1dac3b10,[]),
(536877926,4,0x167eaba8de74,[]),
(536878002,2,0x0,[])]
def chunk8201_43 : List Item := [
(536878004,1,0x0,[]),
(536878198,7,0xd5b31c22ef,[]),
(536878262,6,0x12b3b138e710,[]),
(536878390,6,0x1095ae7,[]),
(536878438,4,0x1f6bbeb98de74,[]),
(536878502,4,0x9cad4,[]),
(536878514,2,0x0,[]),
(536878516,1,0x0,[]),
(536888054,8,0x5978,[]),
(536889974,7,0x1a96117,[]),
(536890214,4,0x356d579a8dcf4,[]),
(536891638,8,0x169,[]),
(536891878,4,0x1aded74,[]),
(536892086,6,0x36b,[]),
(536892598,6,0xb4ce50,[]),
(536892838,4,0x336dce54,[]),
(536893558,7,0x1a8e117,[]),
(536893798,4,0x6ad6bd7598de74,[]),
(536894006,6,0x7,[]),
(536894518,6,0x84ae7,[]),
(536894758,4,0x16b9ed4,[]),
(536908022,8,0x309,[]),
(536908214,6,0x5fbd0,[]),
(536908246,5,0x211ceb6b,[]),
(536908982,6,0x32997b10,[]),
(536909014,5,0xde708,[])]
def chunk8201_44 : List Item := [
(536909942,7,0x188e217,[]),
(536910134,6,0x1095ae7,[]),
(536910166,5,0x108d6e7,[]),
(536910182,4,0x5af6d57598de74,[]),
(536910258,2,0x0,[]),
(536910260,1,0x0,[]),
(536910290,2,0x0,[]),
(536910292,1,0x0,[]),
(536910902,6,0x212b5ec7,[]),
(536910934,5,0x3d08d6e7,[]),
(536911142,4,0x63ded4,[]),
(536924342,6,0x308,[]),
(536924374,5,0x308,[]),
(536926262,6,0x4ac7,[]),
(536926294,5,0x11c22e7,[]),
(536926502,4,0xd1ed4,[]),
(536926534,4,0xbd685,[]),
(536937206,8,0x76d6c,[]),
(536939126,7,0x3fe75d0f,[]),
(536939366,4,0x75cec,[]),
(536940790,8,0x169,[]),
(536941030,4,0x6deb,[]),
(536941238,6,0x1e7db73,[]),
(536941286,4,0x35b7eb73,[]),
(536941750,6,0x4db73,[]),
(536941798,4,0x169,[])]
def chunk8201_45 : List Item := [
(536941990,4,0x3f73,[]),
(536942710,7,0x378ba32f,[]),
(536942822,4,0x35bc7e57bda69,[]),
(536942834,2,0x0,[]),
(536942836,1,0x0,[]),
(536942950,4,0x56cff5af3,[]),
(536943074,2,0x3da,[]),
(536943076,1,0x0,[]),
(536943158,6,0x5ae7,[]),
(536943206,4,0x56cffbef3,[]),
(536943270,4,0x1eb53d7379d3,[]),
(536943282,2,0x0,[]),
(536943284,1,0x16,[]),
(536943670,6,0xeb5ae7,[]),
(536943718,4,0x1fddcf4fdce9,[]),
(536943782,4,0x37b9eef6bd269,[]),
(536943794,2,0x3d6,[]),
(536943796,1,0x0,[]),
(536943910,4,0xf35af3,[]),
(536944034,2,0x0,[]),
(536944036,1,0x0,[]),
(536957158,4,0x169,[]),
(536957606,4,0x2d9deb73,[]),
(536958118,4,0x169,[]),
(536959078,4,0x533bfdce9,[]),
(536960038,4,0x1fddae7adce9,[])]
def chunk8201_46 : List Item := [
(536973494,6,0x4db73,[]),
(536973526,5,0xf6d68,[]),
(536975414,6,0x256beac7,[]),
(536975446,5,0x11aa2e7,[]),
(536975654,4,0x1535af3,[]),
(536975686,4,0x11b56e5,[]),
(537002742,8,0x1ad616c,[]),
(537002934,6,0x49ee,[]),
(537004662,7,0x1dac5d0f,[]),
(537004902,4,0x16e3b96b9e8c,[]),
(537004978,2,0x0,[]),
(537004980,1,0x32f8f337ed52d2,[]),
(537006326,8,0x169,[]),
(537006518,6,0x3dab6deb,[]),
(537006566,4,0x4f5adbd74,[]),
(537006774,6,0x2fcb7bbd6,[]),
(537007286,6,0x2deb7bbd6,[]),
(537007526,4,0x3e7b9cad4,[]),
(537008246,7,0xf7e5ac5d0f,[]),
(537008310,6,0x7fa5ac52487bbd6,[]),
(537008438,6,0xeb5ec7,[]),
(537008486,4,0x4f56b5cf6b4bf6b9df4,[]),
(537008550,4,0xb4f5a9cad4,[]),
(537008562,2,0x0,[]),
(537008564,1,0x61ded52d2,[]),
(537008694,6,0xb5ec7,[])]
def chunk8201_47 : List Item := [
(537009206,6,0x74ad6bc2c7,[]),
(537009446,4,0x1ad3b9ed4,[]),
(537019062,6,0x9eb1492f08,[]),
(537020982,6,0x1b95ec7,[]),
(537022646,6,0x275bbc92b,[]),
(537022886,4,0x27adce54,[]),
(537024566,6,0x1b95ec7,[]),
(537024806,4,0x5a7ab9ed4,[]),
(537039030,6,0x23dac524943bd6,[]),
(537039062,5,0x153beb08,[]),
(537039254,5,0x42d096b6b,[]),
(537040950,6,0x4256beac7,[]),
(537040982,5,0x72d296b08bfb47,[]),
(537041190,4,0x2d3d1ed4,[]),
(537041222,4,0x9ead5b9e85,[]),
(537041298,2,0x0,[]),
(537041300,1,0x0,[]),
(537055382,5,0x9db08,[]),
(537057302,5,0x29245ae7,[]),
(537068214,6,0xf318e,[]),
(537070134,6,0x1d6bd9c7,[]),
(537071798,6,0xb6d2b,[]),
(537071846,4,0x169,[]),
(537072038,4,0x6deb,[]),
(537072294,4,0x6b7ad6deb,[]),
(537072806,4,0x6169,[])]
def chunk8201_48 : List Item := [
(537073718,6,0xeb5ec7,[]),
(537073766,4,0x6adad52defdce9,[]),
(537073830,4,0x35bc5fceb5269,[]),
(537073842,2,0x0,[]),
(537073844,1,0x1a,[]),
(537073958,4,0xf3dafebd8e6,[]),
(537074082,2,0x16,[]),
(537074084,1,0xbfae6b1bce,[]),
(537074726,4,0x2d73fe96b98e9,[]),
(537088166,4,0x169,[]),
(537090086,4,0x1fadce9,[]),
(537104534,5,0xf6d68,[]),
(537106454,5,0x491645ae7,[]),
(537133814,8,0x55dcd616c,[]),
(537134006,6,0x14d59ee,[14169234862448894025]),
(537135734,7,0xe77bfcc5d0f,[15072036163224171657]),
(537135974,4,0x1f9f1dcb9e8c,[]),
(537136050,2,0xe,[]),
(537136052,1,0x7356,[]),
(537137398,8,0x169,[]),
(537137590,6,0x7edeb,[]),
(537137638,4,0x3e79dbd74,[]),
(537137846,6,0xd3f6e76deb,[]),
(537138358,6,0x5f969,[]),
(537138598,4,0x7cf6f5fad4,[]),
(537139318,7,0x359fe638ba32f,[15072036163224168073])]
def chunk8201_49 : List Item := [
(537139382,6,0xa5b4eccf169bb08,[]),
(537139510,6,0x75ae7,[]),
(537139558,4,0xffceb73e6b1b9df4,[]),
(537139622,4,0xb5b338d6f58ced4,[]),
(537139634,2,0x3ee,[]),
(537139636,1,0x0,[]),
(537139766,6,0x16bdbe7,[]),
(537140278,6,0x75ae7,[15169005941945852233]),
(537140518,4,0xd6cceb6bbcf4,[]),
(537150134,6,0xbcf149af08,[]),
(537152054,6,0x3dbbdbe7,[]),
(537153718,6,0x9ddd2b,[]),
(537153958,4,0x333ded74,[]),
(537155638,6,0xf6ee7,[]),
(537155878,4,0x2f5fdb33adcf4,[]),
(537170102,6,0x2d385e128,[]),
(537170134,5,0xcef08,[]),
(537170326,5,0x211d676b,[]),
(537172022,6,0xfb9deb5f39b6207,[]),
(537172054,5,0x1cd66baae63845f27,[1067747328769270057]),
(537172262,4,0x356d99d6b73ded4,[]),
(537172294,4,0xbd685,[]),
(537172370,2,0xad339c6ab5a59d1,[]),
(537172372,1,0x0,[]),
(537186454,5,0x308,[]),
(537188374,5,0xa46e7,[])]
def chunk8201_50 : List Item := [
(537199286,6,0xf318e,[]),
(537201206,6,0x3ad7b21c7,[1565251601210421705]),
(537202870,6,0x4ed2b,[]),
(537202918,4,0x169,[]),
(537203110,4,0x6deb,[]),
(537203366,4,0x7ef5fd6deb,[]),
(537203878,4,0x169,[]),
(537204790,6,0x75ae7,[5089743270051357001]),
(537204838,4,0x76bd9d5bd4fdce9,[11049758746965337753,15072036163224102553]),
(537204902,4,0x3bfbc5efe75269,[]),
(537204914,2,0x0,[]),
(537204916,1,0x0,[]),
(537205030,4,0x1e7b5ce6,[]),
(537205154,2,0xcd6f6,[]),
(537205156,1,0x0,[]),
(537205798,4,0x2d73d696b98e9,[]),
(537219238,4,0x169,[]),
(537221158,4,0x1fadce9,[]),
(537235606,5,0xf6d68,[]),
(537237526,5,0x11aa2e7,[]),
(537264822,6,0xc67b56d598e,[]),
(537266742,6,0x75afcc21c7,[]),
(537268406,6,0x4ed2b,[]),
(537268646,4,0xf6b6f5f3fb7aed4,[]),
(537270326,6,0x1875aeec23e7,[]),
(537270566,4,0x2c6b6bdcf5bf6bbcf4,[])]
def chunk8201_51 : List Item := [
(537301142,5,0x2979d6f08,[]),
(537303062,5,0x15b5696c23fac22e7,[]),
(537333926,4,0x169,[]),
(537335846,4,0xe3fe96b98e9,[]),
(537396086,7,0x1aa5bcf,[]),
(537396210,2,0x0,[]),
(537396212,1,0x1da,[]),
(537396854,7,0x7b0f,[]),
(537397878,7,0xec230f,[]),
(537398130,2,0x1a,[]),
(537398132,1,0x1a,[]),
(537399542,8,0x169,[]),
(537399670,7,0x34f,[]),
(537399782,4,0x7bd74,[]),
(537399794,2,0x0,[]),
(537399796,1,0x0,[]),
(537399926,7,0xf,[]),
(537399990,6,0xb77b585db10,[]),
(537400118,6,0x1e7,[]),
(537400166,4,0x5adf4,[]),
(537400242,2,0x0,[]),
(537400244,1,0x16,[]),
(537400438,7,0xf,[]),
(537400502,6,0x1695db10,[]),
(537400630,6,0x167e7c7,[]),
(537400678,4,0x195adf4,[])]
def chunk8201_52 : List Item := [
(537400742,4,0x3367cad4,[]),
(537400754,2,0x16,[]),
(537400756,1,0x0,[]),
(537401462,7,0x4b584610f,[]),
(537401702,4,0x1ead8f6b1df4,[]),
(537401714,2,0x1a,[]),
(537401716,1,0x19,[4945909556985503755]),
(537401910,6,0x7,[]),
(537402422,6,0x61f4c22c7,[]),
(537402662,4,0x359e73fad4,[]),
(537402674,2,0x0,[]),
(537402676,1,0x19,[]),
(537412214,7,0x16d610f,[]),
(537412454,4,0x1af5974,[]),
(537415798,7,0xf,[]),
(537416038,4,0x1a7bd74,[]),
(537416246,6,0x7,[]),
(537416758,6,0x7e6c7,[425213074611446473]),
(537416998,4,0x33679ed4,[]),
(537432182,7,0xf6109,[]),
(537432374,6,0xf27094fac7,[]),
(537432406,5,0x14c4347,[]),
(537432422,4,0xd613bb2574,[]),
(537432498,2,0x0,[]),
(537432500,1,0x0,[]),
(537432530,2,0x0,[])]
def chunk8201_53 : List Item := [
(537432532,1,0x0,[]),
(537433142,6,0x11d653ff26c7,[]),
(537433174,5,0x8eb79c2307,[]),
(537433382,4,0x6b56e7bfad4,[]),
(537434166,6,0x8f6107,[]),
(537434198,5,0x29ac2107,[]),
(537434418,2,0x0,[]),
(537434420,1,0x0,[]),
(537434450,2,0x3da,[]),
(537434452,1,0x0,[]),
(537448502,6,0x6118426c7,[]),
(537448534,5,0x8e107,[]),
(537448742,4,0x6aa9a9ed4,[]),
(537448774,4,0x46d7ad165,[]),
(537461366,7,0x2bcf,[]),
(537461490,2,0x0,[]),
(537461492,1,0x6b4c,[]),
(537461606,4,0x16c,[]),
(537462374,4,0xc,[]),
(537463410,2,0x1e,[]),
(537463412,1,0xd615aa5bcc,[]),
(537463650,2,0xc,[]),
(537463652,1,0x16f5bcc,[]),
(537464950,7,0xf,[]),
(537465062,4,0x6969,[]),
(537465074,2,0x0,[])]
def chunk8201_54 : List Item := [
(537465076,1,0x0,[]),
(537465190,4,0x3deb,[]),
(537465314,2,0x0,[]),
(537465316,1,0x0,[]),
(537465398,6,0x1e7,[]),
(537465446,4,0x2d6f,[]),
(537465510,4,0x3cb,[]),
(537465522,2,0x0,[]),
(537465524,1,0x694f,[]),
(537465910,6,0x7e7c7,[]),
(537465958,4,0x169,[]),
(537466022,4,0x6169,[]),
(537466034,2,0x0,[]),
(537466036,1,0x0,[]),
(537466150,4,0x2d6f,[]),
(537466274,2,0x3fd6,[]),
(537466276,1,0x3fa,[]),
(537466982,4,0x35ead8e9,[]),
(537466994,2,0x0,[]),
(537466996,1,0x0,[]),
(537467234,2,0x34f,[]),
(537467236,1,0x359,[]),
(537467442,2,0x16,[]),
(537467444,1,0x5afe379cf,[]),
(537467942,4,0x14b58c7f18e9,[]),
(537467954,2,0x3d6,[])]
def chunk8201_55 : List Item := [
(537467956,1,0x3fa,[]),
(537468194,2,0x0,[]),
(537468196,1,0xbd9c6,[]),
(537477734,4,0x6bdeb6d6c,[]),
(537481318,4,0x6969,[]),
(537481766,4,0x16d3de7,[]),
(537482278,4,0x5af637b59bd969,[]),
(537497654,6,0x1294fac7,[]),
(537497686,5,0x3daf2907,[]),
(537497702,4,0x2bec7969,[]),
(537497778,2,0x0,[]),
(537497780,1,0x0,[]),
(537497810,2,0x0,[]),
(537497812,1,0x0,[]),
(537497894,4,0x54cb,[]),
(537497926,4,0xd6f365fb65,[]),
(537498662,4,0xe52ded1969,[]),
(537498694,4,0x5aded6f19b5eb4a2f65,[]),
(537499698,2,0x0,[]),
(537499700,1,0x0,[]),
(537499730,2,0x3da,[]),
(537499732,1,0x0,[]),
(537499938,2,0x0,[]),
(537499940,1,0x1a,[]),
(537499970,2,0x33a,[]),
(537499972,1,0x0,[])]
def chunk8201_56 : List Item := [
(537514022,4,0xa9969,[]),
(537514054,4,0xbd68ad2f45,[]),
(537526902,7,0xd5b0f,[]),
(537527094,6,0x1e7,[]),
(537527142,4,0xa516c,[]),
(537527218,2,0x0,[]),
(537527220,1,0x7fda579cf,[]),
(537530486,7,0x34f,[]),
(537530550,6,0x3d2b,[]),
(537530678,6,0x1e7,[]),
(537530726,4,0xd69fed3d74,[]),
(537530790,4,0x1a7cad4,[]),
(537530802,2,0x0,[]),
(537530804,1,0x1a,[]),
(537530934,6,0x59e7,[]),
(537531446,6,0x187a3c7,[]),
(537531686,4,0xd679ed4,[]),
(537532470,6,0x1eec5907,[]),
(537532710,4,0x1a79ed4,[]),
(537532722,2,0x16,[]),
(537532724,1,0xf50dab1bce,[]),
(537543222,6,0x1e7,[]),
(537546806,6,0x1e7,[]),
(537547046,4,0x3da79ed4,[]),
(537563190,6,0x3084e1094fac7,[]),
(537563222,5,0xf677ac2907,[])]
def chunk8201_57 : List Item := [
(537563414,5,0x14c4347,[]),
(537563430,4,0x1a4fb09b9ed4,[]),
(537563462,4,0x6bd6b5eb4a2ee5,[]),
(537563538,2,0x0,[]),
(537563540,1,0x0,[]),
(537579542,5,0x16a6107,[]),
(537592374,6,0x1e7,[]),
(537592422,4,0xc,[]),
(537592498,2,0x0,[]),
(537592500,1,0xc,[]),
(537594418,2,0x0,[]),
(537594420,1,0x6acc,[]),
(537595958,6,0x1e7,[]),
(537596006,4,0x6969,[]),
(537596070,4,0x169,[]),
(537596082,2,0x0,[]),
(537596084,1,0x0,[]),
(537596198,4,0x3deb,[]),
(537596322,2,0x0,[]),
(537596324,1,0x1a,[]),
(537596454,4,0x1e3f8ef,[]),
(537596966,4,0x7969,[]),
(537597990,4,0x1af18e9,[]),
(537598002,2,0x0,[]),
(537598004,1,0x1a,[]),
(537598242,2,0x0,[])]
def chunk8201_58 : List Item := [
(537598244,1,0x69c6,[]),
(537608742,4,0xc,[]),
(537612326,4,0x169,[]),
(537628694,5,0x1ef2907,[]),
(537628710,4,0xc1969,[]),
(537628742,4,0x6778d2965,[]),
(537628818,2,0x0,[]),
(537628820,1,0x0,[]),
(537630738,2,0x0,[]),
(537630740,1,0x0,[]),
(537645062,4,0xc1965,[]),
(537657974,7,0x1857b0f,[]),
(537658166,6,0x1e7,[]),
(537658214,4,0x2b4ad16c,[]),
(537658290,2,0x0,[]),
(537658292,1,0x15e7d9dc,[14169234862448369739,15033925990702178379]),
(537661558,7,0x6bcf,[]),
(537661622,6,0x7d92b,[]),
(537661750,6,0x1e7,[]),
(537661798,4,0x67cff3d74,[]),
(537661862,4,0x32f7aed4,[]),
(537661874,2,0x0,[]),
(537661876,1,0x0,[]),
(537662006,6,0x79e7,[]),
(537662518,6,0xc3fc7,[]),
(537662758,4,0x19b3cf4,[])]
def chunk8201_59 : List Item := [
(537663542,6,0xf76107,[]),
(537663782,4,0x19b3cf4,[]),
(537663794,2,0xe,[]),
(537663796,1,0xd7f59,[4945909556985241675]),
(537674294,6,0x1e7,[]),
(537677878,6,0x1e7,[]),
(537678118,4,0xcbcf4,[]),
(537694262,6,0x1842756c2127,[]),
(537694294,5,0x1c8ef59c2907,[]),
(537694486,5,0x14c4347,[]),
(537694502,4,0x19f56e7bfad4,[]),
(537694534,4,0xc5af5a5165,[15574336093067175577]),
(537694610,2,0x19,[]),
(537694612,1,0x0,[]),
(537710614,5,0x8e107,[]),
(537723446,6,0x1e7,[]),
(537723494,4,0xc,[]),
(537723570,2,0x0,[]),
(537723572,1,0xc,[]),
(537725490,2,0x0,[]),
(537725492,1,0x16d6acc,[6067093658195226699,14574266083846448139]),
(537727030,6,0x1e7,[]),
(537727078,4,0x7969,[]),
(537727142,4,0x6969,[]),
(537727154,2,0x0,[]),
(537727156,1,0x0,[])]
def chunk8201_60 : List Item := [
(537727270,4,0x3deb,[]),
(537727394,2,0x0,[]),
(537727396,1,0x0,[]),
(537727526,4,0x1e3f8ef,[]),
(537728038,4,0x1e37969,[]),
(537729062,4,0x7c18e9,[]),
(537729074,2,0x0,[]),
(537729076,1,0x0,[]),
(537729314,2,0x0,[]),
(537729316,1,0x55c6,[]),
(537739814,4,0xc,[]),
(537743398,4,0x5969,[]),
(537759766,5,0x29af2907,[]),
(537759782,4,0x38d837969,[]),
(537759814,4,0xc5af5a2a9a5df45,[]),
(537759890,2,0x0,[]),
(537759892,1,0x0,[]),
(537761810,2,0x0,[]),
(537761812,1,0x0,[]),
(537776134,4,0x146b2f45,[]),
(537788982,6,0xd59e7,[]),
(537792566,6,0x1e7,[]),
(537792806,4,0xfd79ebe3cf4,[]),
(537825302,5,0xb677ac2907,[]),
(537854502,4,0xc,[]),
(537858086,4,0x169,[])]
def chunk8201_61 : List Item := [
(537890822,4,0xe51965,[]),
(537920246,8,0x616c,[]),
(537920438,6,0x49ee,[]),
(537920486,4,0x1db5fb6c,[]),
(537922166,7,0x22ec5d0f,[]),
(537922230,6,0x498e,[]),
(537922358,6,0x3ae7,[]),
(537922406,4,0x3eeb9eec,[]),
(537922470,4,0x3fe379cc,[]),
(537922482,2,0x0,[]),
(537922484,1,0x0,[]),
(537923830,8,0x169,[]),
(537924022,6,0x6deb,[]),
(537924070,4,0x6deb,[]),
(537924278,6,0x1db7db73,[]),
(537924518,4,0xdbf73,[]),
(537924790,6,0x2773,[]),
(537925030,4,0x3f73,[]),
(537925750,7,0x25ac5d0f,[]),
(537925814,6,0xc21fe8e113,[]),
(537925942,6,0x3ae7,[]),
(537925990,4,0x6befd46f3,[]),
(537926054,4,0x18bc6dad6633,[]),
(537926066,2,0x0,[]),
(537926068,1,0x0,[]),
(537926198,6,0xb5ec7,[])]
def chunk8201_62 : List Item := [
(537926438,4,0x693af3,[]),
(537926710,6,0x75ae7,[]),
(537926950,4,0x1e693af3,[]),
(537936566,6,0x11bdde53,[]),
(537936806,4,0x12dad6c,[]),
(537938486,6,0x1edcae7,[]),
(537938726,4,0xb6ada8dcec,[]),
(537940150,6,0x1bbc92b,[]),
(537940390,4,0xddb6b,[]),
(537942070,6,0x1edcae7,[]),
(537942310,4,0xd5edacc6f3,[]),
(537956534,6,0xda773,[]),
(537956566,5,0xceb08,[]),
(537956758,5,0x211ceb6b,[]),
(537956774,4,0x16dc773,[]),
(537956806,4,0x8ad65,[]),
(537958454,6,0x4256beac7,[]),
(537958486,5,0x25ac22e7,[]),
(537958550,5,0x271ceb08,[]),
(537958678,5,0x1095ae7,[]),
(537958694,4,0x6b6adacc6f3,[]),
(537958726,4,0x3cae5,[]),
(537958790,4,0x118ce25,[]),
(537958802,2,0x0,[]),
(537958804,1,0x0,[]),
(537972886,5,0x6708,[])]
def chunk8201_63 : List Item := [
(537973126,4,0x11dad65,[]),
(537974806,5,0x46e7,[]),
(537975046,4,0x5ce5,[]),
(537985718,6,0x318e,[]),
(537985766,4,0x7b6c,[]),
(537985958,4,0x5e9cc,[]),
(537987638,6,0x1d6bd9c7,[]),
(537987686,4,0x2ec,[]),
(537987750,4,0xc,[]),
(537987762,2,0x0,[]),
(537987764,1,0x1a,[]),
(537987878,4,0xb69cc,[]),
(537988002,2,0x0,[]),
(537988004,1,0x1a,[]),
(537989302,6,0xb6d2b,[]),
(537989350,4,0x169,[]),
(537989542,4,0x6deb,[]),
(537989798,4,0x35b7eb73,[]),
(537990310,4,0x169,[]),
(537991222,6,0x75ae7,[]),
(537991270,4,0x1ad7ce9,[]),
(537991334,4,0x1ade2f7f3a69,[]),
(537991346,2,0x0,[]),
(537991348,1,0x0,[]),
(537991462,4,0x1eb3ae7,[]),
(537991586,2,0x1a,[])]
def chunk8201_64 : List Item := [
(537991588,1,0x0,[]),
(537991718,4,0x19cfb1af3,[]),
(537992230,4,0x7f77398e9,[]),
(538002086,4,0x16c,[]),
(538004006,4,0xc,[]),
(538005670,4,0x169,[]),
(538007590,4,0x5ce9,[]),
(538022038,5,0x1ff6d68,[]),
(538022054,4,0x246f6d69,[]),
(538022086,4,0x12d6d65,[]),
(538022278,4,0x49dadad65,[]),
(538023958,5,0x12b22e7,[]),
(538023974,4,0x1a37b09,[]),
(538024006,4,0x89ee5,[]),
(538024070,4,0x378bcf45,[]),
(538024082,2,0x0,[]),
(538024084,1,0x0,[]),
(538024198,4,0xe5,[]),
(538024322,2,0x0,[]),
(538024324,1,0x0,[]),
(538038406,4,0x8ed65,[]),
(538040326,4,0x5ce5,[]),
(538051254,6,0x6798e,[]),
(538051494,4,0x6b7adb96c,[]),
(538053174,6,0x1d6bd9c7,[]),
(538053414,4,0xb7ae6338ec,[])]
def chunk8201_65 : List Item := [
(538054838,6,0x7fdab6d2b,[]),
(538055078,4,0x3fed6deb,[]),
(538056758,6,0x24eb5ec7,[]),
(538056998,4,0x69e7f6ad693bfeb5ce6,[]),
(538087574,5,0xa9eb08,[]),
(538087814,4,0x1e3665adad65,[]),
(538089494,5,0x74b58422e7,[]),
(538089734,4,0x18e5,[]),
(538116774,4,0xc,[]),
(538118694,4,0xc,[]),
(538120358,4,0x169,[]),
(538122278,4,0xd18e9,[]),
(538153094,4,0x25ad6d65,[]),
(538155014,4,0xd98e5,[]),
(538182326,6,0x319ed698e,[]),
(538182566,4,0xfefd9db96c,[]),
(538184246,6,0x1cfba1c7,[]),
(538184486,4,0xffae6338ec,[]),
(538185910,6,0x4ed2b,[]),
(538186150,4,0xcedeb,[]),
(538187830,6,0x73ee7,[]),
(538188070,4,0x3cf9cc5cfcdce6,[]),
(538218646,5,0x279cef08,[]),
(538218886,4,0x1b59feb31dad65,[]),
(538220566,5,0x331c22e7,[]),
(538220806,4,0x18e5,[])]
def chunk8201_66 : List Item := [
(538247846,4,0xc,[]),
(538249766,4,0xc,[]),
(538251430,4,0x169,[]),
(538253350,4,0xe398e9,[]),
(538284166,4,0x7f51ced65,[]),
(538286086,4,0xf18e5,[]),
(538444406,7,0x6b0f,[]),
(538444470,6,0xf3d8e,[]),
(538444598,6,0x1e7,[]),
(538444646,4,0x696c,[]),
(538444710,4,0x3c6f396c,[]),
(538444722,2,0x0,[]),
(538444724,1,0x6fda,[]),
(538446390,6,0x3dc7,[]),
(538446630,4,0x1e338ec,[]),
(538446642,2,0x0,[]),
(538446644,1,0x33da,[]),
(538447990,7,0x34f,[]),
(538448054,6,0x3d2b,[]),
(538448182,6,0x1e7,[]),
(538448230,4,0x3deb,[]),
(538448294,4,0x3deb,[]),
(538448306,2,0x0,[]),
(538448308,1,0x0,[]),
(538448438,6,0x79e7,[]),
(538448678,4,0x1e398ef,[])]
def chunk8201_67 : List Item := [
(538448950,6,0xc3fc7,[]),
(538449190,4,0x1e5996f,[]),
(538449974,6,0xf76107,[]),
(538450214,4,0x7f4e7e8e6,[]),
(538450226,2,0x19,[]),
(538450228,1,0x19,[]),
(538460726,6,0x1e7,[]),
(538460966,4,0xec,[]),
(538464310,6,0x1e7,[]),
(538464550,4,0x3deb,[]),
(538480694,6,0x6109c2127,[]),
(538480726,5,0x8ef3ac2907,[]),
(538480790,5,0x2b59ffb08,[]),
(538480918,5,0x2bd7c4347,[]),
(538480934,4,0xc2f764f8e6,[]),
(538480966,4,0x115fae5,[]),
(538481030,4,0xc2d65,[]),
(538481042,2,0x0,[]),
(538481044,1,0x0,[]),
(538482710,5,0x17d6107,[]),
(538482950,4,0x44e5,[]),
(538482962,2,0x0,[]),
(538482964,1,0x0,[]),
(538497046,5,0x198e107,[]),
(538497286,4,0x1891965,[]),
(538509878,6,0x1e7,[])]
def chunk8201_68 : List Item := [
(538509926,4,0xc,[]),
(538509990,4,0xc,[]),
(538510002,2,0x0,[]),
(538510004,1,0xc,[]),
(538510118,4,0xc,[]),
(538510242,2,0x0,[]),
(538510244,1,0x34c,[]),
(538511910,4,0xc,[]),
(538511922,2,0x0,[]),
(538511924,1,0xc,[]),
(538512162,2,0x0,[]),
(538512164,1,0xc,[]),
(538513462,6,0x1e7,[]),
(538513510,4,0x169,[]),
(538513574,4,0x6969,[]),
(538513586,2,0x0,[]),
(538513588,1,0x0,[]),
(538513702,4,0x1e7,[]),
(538513826,2,0x0,[]),
(538513828,1,0x0,[]),
(538513958,4,0x1e3f8ef,[]),
(538514470,4,0x37969,[]),
(538515494,4,0x1ac68e9,[]),
(538515506,2,0x0,[]),
(538515508,1,0x0,[]),
(538515746,2,0x0,[])]
def chunk8201_69 : List Item := [
(538515748,1,0x67c6,[]),
(538526246,4,0xc,[]),
(538529830,4,0x6969,[]),
(538546198,5,0x7b5ff2907,[]),
(538546214,4,0xe37969,[]),
(538546246,4,0x1bce34a5df45,[]),
(538546310,4,0x91bd8f6965,[]),
(538546322,2,0x0,[]),
(538546324,1,0x0,[]),
(538546438,4,0xe5,[]),
(538546562,2,0x0,[]),
(538546564,1,0x0,[]),
(538548230,4,0xc58e5,[]),
(538548242,2,0x0,[]),
(538548244,1,0x0,[]),
(538548482,2,0x0,[]),
(538548484,1,0x0,[]),
(538562566,4,0x3ca36965,[]),
(538575414,6,0x1e7,[]),
(538575654,4,0x68ec,[]),
(538578998,6,0x1e7,[]),
(538579238,4,0x1fed19eb,[]),
(538611734,5,0x677ac2907,[]),
(538611974,4,0x1bf1965,[]),
(538640934,4,0xc,[]),
(538644518,4,0x169,[])]
def chunk8201_70 : List Item := [
(538677254,4,0x1965,[]),
(538706486,6,0x1e7,[]),
(538706726,4,0xb68ec,[10124501570463901785]),
(538710070,6,0xd3f47,[]),
(538710310,4,0xff19eb,[]),
(538742806,5,0x3f78ef59c2907,[]),
(538743046,4,0x3de34565,[]),
(538772006,4,0xc,[]),
(538775590,4,0x169,[]),
(538808326,4,0x6b6965,[]),
(538968822,8,0x616c,[]),
(538970742,7,0x127610f,[]),
(538970982,4,0x7a9ebb8ec,[]),
(538972406,8,0x169,[]),
(538972646,4,0xdbd74,[]),
(538972854,6,0x5ef5872f10,[]),
(538973366,6,0xb4af10,[]),
(538973606,4,0x37397ad4,[]),
(538974326,7,0x3d2d610f,[]),
(538974566,4,0xb5df993e74,[]),
(538974774,6,0x1e7,[]),
(538975286,6,0xbb9e7,[]),
(538975526,4,0x3c73fad4,[]),
(539005110,6,0xc2710,[]),
(539005142,5,0x6b08,[]),
(539007030,6,0x1095ae7,[])]
def chunk8201_71 : List Item := [
(539007062,5,0x12d6107,[]),
(539007270,4,0x797ad4,[]),
(539007302,4,0xb1e85,[]),
(539037926,4,0x169,[]),
(539038374,4,0x1adbf73,[]),
(539038886,4,0x169,[]),
(539039846,4,0x6b56f677efdce9,[]),
(539040806,4,0xbd8db3fbf6b98e9,[]),
(539099830,6,0x6798e,[]),
(539101750,6,0xe7d9c7,[]),
(539103414,6,0xb6d2b,[]),
(539103654,4,0x9eb7397ad4,[]),
(539105334,6,0x3ce7eac7,[]),
(539105574,4,0x169ebc73fad4,[]),
(539136150,5,0x6b08,[]),
(539138070,5,0x4b5847ac7,[]),
(539168934,4,0x169,[]),
(539170854,4,0xd7bf6b98e9,[]),
(539230902,6,0x319eb598e,[]),
(539232822,6,0xe7a1c7,[]),
(539234486,6,0x4ed2b,[]),
(539234726,4,0x4f6f5fad4,[]),
(539236406,6,0x39e7,[14304319211736457545,5081017545773326665]),
(539236646,4,0x2d99fbf7b3cf4,[]),
(539267222,5,0xcef08,[]),
(539269142,5,0x17c2327,[])]
def chunk8201_72 : List Item := [
(539300006,4,0x169,[]),
(539301926,4,0xe3fbf6b98e9,[]),
(539492982,7,0x6b0f,[]),
(539493222,4,0xa516c,[]),
(539496566,7,0x34f,[]),
(539496806,4,0x34fd3d74,[]),
(539497014,6,0x59e7,[]),
(539497526,6,0xc3f27,[]),
(539497766,4,0x1e73fad4,[]),
(539529270,6,0xc2138426c7,[]),
(539529302,5,0x6f3ac2907,[]),
(539529510,4,0x61273fad4,[]),
(539529542,4,0x256b5165,[]),
(539558502,4,0xc,[]),
(539562086,4,0x6969,[]),
(539562534,4,0x1e3f8ef,[]),
(539563046,4,0x1969,[]),
(539594790,4,0x3d837969,[]),
(539594822,4,0xe63da55bfa5f345,[]),
(539623990,6,0x1e7,[]),
(539627574,6,0x1e7,[]),
(539627814,4,0x69e73fad4,[]),
(539660310,5,0x677ac2907,[]),
(539689510,4,0xc,[]),
(539693094,4,0x169,[]),
(539725830,4,0x1965,[])]
def chunk8201_73 : List Item := [
(539755062,6,0x1e7,[]),
(539758646,6,0x1e7,[]),
(539758886,4,0x3cf4,[]),
(539791382,5,0xbef59c2907,[]),
(539820582,4,0xc,[]),
(539824166,4,0x169,[]),
(539856902,4,0xd65db45,[]),
(540017334,6,0x6798e,[]),
(540017574,4,0x1bdb96c,[]),
(540019254,6,0x39e7,[]),
(540019494,4,0x5bc6338ec,[]),
(540020918,6,0x6d2b,[]),
(540021158,4,0x6deb,[]),
(540022838,6,0x39e7,[]),
(540023078,4,0x79b3273cd3,[]),
(540053654,5,0x6b08,[]),
(540053894,4,0x96b6bd6d65,[]),
(540055574,5,0x12d6107,[]),
(540055814,4,0xe5,[]),
(540082854,4,0xc,[]),
(540084774,4,0xc,[]),
(540086438,4,0x169,[]),
(540088358,4,0xd18e9,[]),
(540119174,4,0x24ed6d69,[]),
(540121094,4,0xe5,[]),
(540541494,6,0x1e7,[])]
def chunk8201_74 : List Item := [
(540541734,4,0x68ec,[]),
(540545078,6,0x1e7,[]),
(540545318,4,0xfd19eb,[]),
(540577814,5,0x6f3ac2907,[]),
(540578054,4,0x597edabfbd4ac5,[]),
(540607014,4,0xc,[]),
(540610598,4,0x169,[]),
(540643334,4,0x5b4bf5b45,[]),
(541065974,8,0x616c,[]),
(541067894,7,0x7610f,[]),
(541068134,4,0x4691bb8ec,[]),
(541069558,8,0x169,[]),
(541069798,4,0xdbd74,[]),
(541070006,6,0x36b,[]),
(541070518,6,0x16f,[]),
(541070758,4,0x2df4,[]),
(541071478,7,0x232d610f,[]),
(541071718,4,0x15bbf598be74,[]),
(541071926,6,0x7,[]),
(541072438,6,0x1e7,[]),
(541072678,4,0x3cf4,[]),
(541102262,6,0x148,[]),
(541102294,5,0x6b08,[]),
(541104182,6,0x6107,[]),
(541104214,5,0x25bd6107,[]),
(541104422,4,0x44f4,[])]
def chunk8201_75 : List Item := [
(541104454,4,0x8d685,[]),
(541135078,4,0x169,[]),
(541135526,4,0x1adbf73,[]),
(541136038,4,0x169,[]),
(541136998,4,0x6b5a57b3bfdce9,[]),
(541137958,4,0x23b398e9,[]),
(541196982,6,0xc,[]),
(541198902,6,0x3dc7,[]),
(541200566,6,0x16f,[]),
(541200806,4,0xd2df4,[]),
(541202486,6,0x7ebe7,[]),
(541202726,4,0x1ad3cf4,[]),
(541233302,5,0x9eb08,[]),
(541235222,5,0x25bd6107,[]),
(541266086,4,0x169,[]),
(541268006,4,0xd18e9,[]),
(541328054,6,0xc,[]),
(541329974,6,0x7a1c7,[]),
(541331638,6,0x16f,[]),
(541331878,4,0xf9adf4,[]),
(541333558,6,0x1e7,[]),
(541333798,4,0x3ff99bcf4,[]),
(541364374,5,0xcef08,[]),
(541366294,5,0x2b1c2327,[]),
(541397158,4,0x169,[]),
(541399078,4,0x1c7c98e9,[])]
def chunk8201_76 : List Item := [
(541590134,7,0x6b0f,[]),
(541590374,4,0x1ea516c,[]),
(541593718,7,0x34f,[]),
(541593958,4,0x34fd3d74,[]),
(541594166,6,0x147,[]),
(541594678,6,0x327,[]),
(541594918,4,0x44f4,[]),
(541626422,6,0xac2127,[]),
(541626454,5,0x8ef3ac2907,[]),
(541626662,4,0x154d4f4,[]),
(541626694,4,0x46f5a5165,[]),
(541655654,4,0xc,[]),
(541659238,4,0x6969,[]),
(541659686,4,0x3f8ef,[]),
(541660198,4,0x37969,[]),
(541691942,4,0xc6a7969,[]),
(541691974,4,0xef6f38d2a9a5f345,[]),
(541721142,6,0x7,[]),
(541724726,6,0x7,[]),
(541724966,4,0xf4,[]),
(541757462,5,0xf677ac2907,[]),
(541786662,4,0xc,[]),
(541790246,4,0x169,[]),
(541822982,4,0x1965,[]),
(541852214,6,0x7,[]),
(541855798,6,0x7,[])]
def chunk8201_77 : List Item := [
(541856038,4,0x64f4,[]),
(541888534,5,0x8ef59c2907,[]),
(541917734,4,0xc,[]),
(541921318,4,0x6969,[]),
(541954054,4,0x1965,[]),
(542114486,6,0xc,[]),
(542114726,4,0x1bdb96c,[]),
(542116406,6,0x1e7,[]),
(542116646,4,0x3c6338ec,[]),
(542118070,6,0x16f,[]),
(542118310,4,0x6deb,[]),
(542119990,6,0x1e7,[]),
(542120230,4,0x19facc5f3,[]),
(542150806,5,0x6b08,[]),
(542151046,4,0x465adad65,[]),
(542152726,5,0x12d6107,[]),
(542152966,4,0x18e5,[]),
(542180006,4,0xc,[]),
(542181926,4,0xc,[]),
(542183590,4,0x169,[]),
(542185510,4,0xd18e9,[]),
(542216326,4,0x4738d6d65,[]),
(542218246,4,0x18e5,[]),
(542638646,6,0x7,[]),
(542638886,4,0xec,[]),
(542642230,6,0x7,[])]
def chunk8201_78 : List Item := [
(542642470,4,0x799eb,[]),
(542674966,5,0x8ef3ac2907,[]),
(542675206,4,0x32a34565,[]),
(542704166,4,0xc,[]),
(542707750,4,0x6969,[]),
(542740486,4,0x676965,[]),
(545263862,8,0x169,[]),
(545264054,6,0x6deb,[]),
(545264102,4,0x1adbd74,[]),
(545264310,6,0xbdeb0e5db10,[]),
(545264550,4,0x1a9cad4,[]),
(545264822,6,0xb4af10,[]),
(545265062,4,0x1fb9cad4,[]),
(545265782,7,0x12d6119d610f,[]),
(545265846,6,0x762d2d3b10,[]),
(545265974,6,0x1e7dbd0979c7,[]),
(545266022,4,0x7b5989f31f1df4,[]),
(545266086,4,0x1a9cad4,[]),
(545266098,2,0x0,[]),
(545266100,1,0x0,[]),
(545266230,6,0x1f6d79c7,[]),
(545266470,4,0xd1ed4,[]),
(545266742,6,0x3d27ead98e107,[]),
(545266982,4,0xde79ed4,[]),
(545280182,6,0x8492b,[]),
(545280422,4,0x1adce54,[])]
def chunk8201_79 : List Item := [
(545282102,6,0x46107,[]),
(545282342,4,0x1a91ed4,[]),
(545329334,6,0x9d6d2b,[]),
(545329382,4,0x169,[]),
(545329574,4,0x6deb,[]),
(545329830,4,0x6b7ad6deb,[]),
(545330342,4,0x169,[]),
(545331254,6,0x1e7fb78f3907,[]),
(545331302,4,0x1af637ac64e9,[]),
(545331366,4,0x1ade37e75269,[]),
(545331378,2,0x0,[]),
(545331380,1,0x0,[]),
(545331494,4,0xf1ece7e8e6,[]),
(545331618,2,0x1a,[]),
(545331620,1,0x19,[]),
(545331750,4,0x7a4ad39e77e8e6,[]),
(545332262,4,0x8b8dbd9fd9f18e9,[]),
(545345702,4,0x169,[]),
(545347622,4,0x378918e9,[]),
(545394870,6,0x9d6d2b,[]),
(545395110,4,0x4f5c9cad4,[]),
(545396790,6,0x1e7e65a76107,[]),
(545397030,4,0x1634f5ee1ed4,[]),
(545460390,4,0x169,[]),
(545462310,4,0xd7b5bf18e9,[]),
(545525942,6,0x4ed2b,[])]
def chunk8201_80 : List Item := [
(545526182,4,0x9e73b7aed4,[]),
(545527862,6,0x1e7e63a76107,[]),
(545528102,4,0x73cd3cdbcef3cf4,[]),
(545591462,4,0x169,[]),
(545593382,4,0x69def18e9,[]),
(545788022,7,0xf,[]),
(545788086,6,0x3d2b,[]),
(545788214,6,0x1e7,[]),
(545788262,4,0x1a7bd74,[]),
(545788326,4,0xd4ad4,[]),
(545788338,2,0x0,[]),
(545788340,1,0x0,[]),
(545788470,6,0x1e7,[]),
(545788710,4,0x1a79ed4,[]),
(545788982,6,0x7e7c7,[]),
(545789222,4,0x1979ed4,[]),
(545790006,6,0x76107,[]),
(545790246,4,0xd1ed4,[]),
(545790258,2,0x19,[]),
(545790260,1,0x19,[]),
(545804342,6,0x7,[]),
(545804582,4,0xd1ed4,[]),
(545853494,6,0x1e7,[]),
(545853542,4,0x169,[]),
(545853606,4,0x6969,[]),
(545853618,2,0x0,[])]
def chunk8201_81 : List Item := [
(545853620,1,0x0,[]),
(545853734,4,0x3deb,[]),
(545853858,2,0x0,[]),
(545853860,1,0x0,[]),
(545853990,4,0x2d6f,[]),
(545854502,4,0xf1969,[]),
(545855526,4,0x1af68e9,[]),
(545855538,2,0x0,[]),
(545855540,1,0x0,[]),
(545855778,2,0x0,[]),
(545855780,1,0x67c6,[]),
(545869862,4,0x169,[]),
(545919030,6,0x3f47,[]),
(545919270,4,0x3da79ed4,[]),
(545984550,4,0x169,[]),
(546050102,6,0x3f47,[]),
(546050342,4,0xcbcf4,[]),
(546115622,4,0x169,[]),
(546308790,6,0x18cd798e,[]),
(546310710,6,0xfc21c7,[]),
(546310950,4,0x6f19cc,[]),
(546312374,6,0x6d2b,[]),
(546312614,4,0x6deb,[]),
(546314294,6,0xf3e5a76107,[]),
(546314534,4,0x1a89fd273ce6,[]),
(546345110,5,0xceb08,[])]
def chunk8201_82 : List Item := [
(546347030,5,0x12d6107,[]),
(546347270,4,0x18e5,[]),
(546377894,4,0x169,[]),
(546379814,4,0x35ef18e9,[]),
(546832950,6,0x1e7,[]),
(546833190,4,0x16c,[]),
(546836534,6,0x3f47,[]),
(546836774,4,0x799eb,[]),
(546869270,5,0x8ef3ac2907,[]),
(546869510,4,0xf1965,[]),
(546898470,4,0xc,[]),
(546902054,4,0x169,[]),
(546934790,4,0x1965,[]),
(547360950,6,0x6d2b,[]),
(547361190,4,0x37397ad4,[]),
(547362870,6,0xf3e5a76107,[]),
(547363110,4,0xf60f397ad4,[]),
(547426470,4,0x169,[]),
(547428390,4,0xd7b5bf18e9,[]),
(547885110,6,0x3f47,[]),
(547885350,4,0x1e73fad4,[]),
(547950630,4,0x169,[]),
(549458102,6,0x16f,[]),
(549458342,4,0x2df4,[]),
(549460022,6,0x225a76107,[]),
(549460262,4,0x6b318b8f4,[])]
def chunk8201_83 : List Item := [
(549523622,4,0x169,[]),
(549525542,4,0x6b79d98e9,[]),
(549982262,6,0x7,[]),
(549982502,4,0xf4,[]),
(550047782,4,0x169,[]),
(553648886,8,0x35e76d6c,[]),
(553649126,4,0xedd16c,[]),
(553650806,7,0xf7ede722ef,[]),
(553651046,4,0xeb9e8c,[]),
(553652470,8,0x169,[]),
(553652662,6,0x6deb,[]),
(553652710,4,0xfdbd74,[]),
(553653430,6,0x2773,[]),
(553653670,4,0xf9cad4,[]),
(553654390,7,0xf7ed145e8f,[]),
(553654454,6,0x43fcff4ad3,[]),
(553654582,6,0x3ae7,[]),
(553654630,4,0x2cfb5df58de74,[]),
(553654694,4,0x2fa9cad4,[]),
(553654706,2,0x0,[]),
(553654708,1,0x0,[]),
(553655350,6,0x1d2b5ae7,[]),
(553655590,4,0x31ed4,[]),
(553668790,6,0x1bbc92b,[]),
(553669030,4,0x1bb4e54,[]),
(553670710,6,0x1edcae7,[])]
def chunk8201_84 : List Item := [
(553670950,4,0xb1ed4,[]),
(553685174,6,0xda773,[]),
(553685206,5,0x36b,[]),
(553685414,4,0x3769cad4,[]),
(553685446,4,0xaeed58ed74,[]),
(553687094,6,0x4256beac7,[]),
(553687126,5,0x3d08d6e7,[]),
(553687334,4,0x31ed4,[]),
(553687366,4,0x5685,[]),
(553714406,4,0x5b6c,[]),
(553716326,4,0x2ec,[]),
(553717942,6,0xb6d2b,[]),
(553717990,4,0x169,[]),
(553718182,4,0x6deb,[]),
(553718950,4,0x169,[]),
(553719862,6,0x75ae7,[]),
(553719910,4,0xddcfea5bd4fdce9,[]),
(553719974,4,0xeddfceb5269,[]),
(553719986,2,0x0,[]),
(553719988,1,0x0,[]),
(553720102,4,0xf35af3,[]),
(553720226,2,0x0,[]),
(553720228,1,0x0,[]),
(553720870,4,0x2d73d696b98e9,[]),
(553734310,4,0x169,[]),
(553736230,4,0x7adce9,[])]
def chunk8201_85 : List Item := [
(553750694,4,0x169,[]),
(553750726,4,0xf6d65,[]),
(553752614,4,0xd5a5ae6b5e69,[]),
(553752646,4,0x8da95b9ee5,[]),
(553783478,6,0x9b6d2b,[]),
(553783718,4,0xf9cad4,[]),
(553785398,6,0xeb5ec7,[]),
(553785638,4,0xd699ed4,[]),
(553848998,4,0x169,[]),
(553850918,4,0x3fe96b98e9,[]),
(553914550,6,0x4ed2b,[]),
(553914790,4,0x7cffb7aed4,[]),
(553916470,6,0x75ae7,[]),
(553916710,4,0x1bdfb4eb6bbcf4,[]),
(553980070,4,0x169,[]),
(553981990,4,0xe3d696b98e9,[]),
(554173046,7,0x2bcf,[9855415341066397065,9278958986943701385]),
(554173286,4,0xa516c,[]),
(554176630,7,0xf,[]),
(554176694,6,0x7b92b,[]),
(554176822,6,0x1e7,[]),
(554176870,4,0xadbcff3d74,[]),
(554176934,4,0x54d67cad4,[]),
(554176946,2,0x0,[]),
(554176948,1,0x0,[]),
(554177590,6,0x3fc7,[])]
def chunk8201_86 : List Item := [
(554177830,4,0xd679ed4,[]),
(554178614,6,0xf722c7,[]),
(554178854,4,0xd679ed4,[]),
(554178866,2,0x0,[]),
(554178868,1,0x3d6,[]),
(554192950,6,0x1e7,[]),
(554193190,4,0xd679ed4,[]),
(554209334,6,0x23c9d6bc94fac7,[]),
(554209366,5,0x1e52227,[]),
(554209574,4,0x2a6b27d5b9ed4,[]),
(554209606,4,0x8daf5a5165,[]),
(554238566,4,0xc,[]),
(554242102,6,0x1e7,[]),
(554242150,4,0x169,[]),
(554242214,4,0x3969,[]),
(554242226,2,0x0,[]),
(554242228,1,0x0,[]),
(554242342,4,0x3deb,[]),
(554242466,2,0x0,[]),
(554242468,1,0x0,[]),
(554243110,4,0x169,[]),
(554244134,4,0x7f18e9,[]),
(554244146,2,0x0,[]),
(554244148,1,0x0,[]),
(554244386,2,0x0,[]),
(554244388,1,0x1c6,[])]
def chunk8201_87 : List Item := [
(554258470,4,0x5969,[]),
(554274854,4,0x14b1969,[]),
(554274886,4,0x1e55165,[]),
(554307638,6,0x1e7,[]),
(554307878,4,0xd679ed4,[]),
(554373158,4,0x169,[]),
(554438710,6,0x79e7,[]),
(554438950,4,0xfb99ebabcf4,[]),
(554504230,4,0x7969,[]),
(554697398,6,0xcf498e,[]),
(554699318,6,0x3ae7,[]),
(554700982,6,0x6d2b,[]),
(554701222,4,0x6deb,[]),
(554702902,6,0x3ae7,[]),
(554703142,4,0x37bf68baf3,[]),
(554733718,5,0x36b,[]),
(554735638,5,0xf6aa895ae7,[]),
(554762918,4,0xc,[]),
(554766502,4,0x169,[]),
(554768422,4,0xe398e9,[]),
(554799238,4,0x246f6d65,[]),
(555221558,6,0x1e7,[]),
(555225142,6,0x79e7,[]),
(555225382,4,0xff19eb,[]),
(555257878,5,0x7fde52227,[]),
(555287078,4,0xc,[])]
def chunk8201_88 : List Item := [
(555290662,4,0x7969,[]),
(555323398,4,0xde75965,[]),
(555749558,6,0x6d2b,[]),
(555749798,4,0x9cad4,[]),
(555751478,6,0x39e7,[]),
(555751718,4,0x39ed4,[]),
(555815078,4,0x169,[]),
(555816998,4,0xe3fbf6b98e9,[]),
(556273718,6,0x59e7,[]),
(556273958,4,0x1bcf39ed4,[]),
(556339238,4,0x169,[]),
(557846710,6,0x16f,[]),
(557846950,4,0x2df4,[]),
(557848630,6,0x1e7,[]),
(557848870,4,0xbbcf4,[]),
(557912230,4,0x169,[]),
(557914150,4,0xe398e9,[]),
(558370870,6,0x7,[]),
(558371110,4,0x5ecf4,[]),
(558436390,4,0x7969,[]),
(562041014,6,0x6d2b,[]),
(562041254,4,0xf9cad4,[]),
(562042934,6,0x3cfb7b5993907,[]),
(562043174,4,0x6f1ed4,[]),
(562106534,4,0x169,[]),
(562108454,4,0xfb77b5bf18e9,[])]
def chunk8201_89 : List Item := [
(562565174,6,0x1e7,[]),
(562565414,4,0xd679ed4,[]),
(562630694,4,0x169,[]),
(570426102,8,0x296c,[]),
(570428022,7,0x3d875d0f,[]),
(570428262,4,0xeb9e8c,[]),
(570429686,8,0x169,[]),
(570429926,4,0x7bd74,[]),
(570430134,6,0xb77b5872f10,[]),
(570430646,6,0xb4af10,[]),
(570430886,4,0x37397ad4,[]),
(570431606,7,0x95d0f,[]),
(570431846,4,0x5aef95e74,[]),
(570432054,6,0x2e7,[]),
(570432566,6,0x1095ae7,[]),
(570432806,4,0x173ded4,[]),
(570462390,6,0x2710,[]),
(570462422,5,0x2968,[]),
(570464310,6,0x1095ae7,[]),
(570464342,5,0x922e7,[]),
(570464550,4,0x3ded4,[]),
(570464582,4,0x5685,[]),
(570495206,4,0x169,[]),
(570495654,4,0x34a7edf3,[]),
(570496166,4,0x169,[]),
(570497126,4,0x35efdce9,[])]
def chunk8201_90 : List Item := [
(570498086,4,0x2d73d696b98e9,[]),
(570557110,6,0x6798e,[]),
(570560694,6,0x3deb,[]),
(570560934,4,0x35b9cad4,[]),
(570562614,6,0xeb5ec7,[]),
(570562854,4,0x1ab9ed4,[]),
(570593430,5,0x2968,[]),
(570626214,4,0x6969,[]),
(570628134,4,0xd7e96b98e9,[]),
(570688182,6,0xc67b56d598e,[15004486566842300489,6069344908219611209,15033925990669148489,14169234862415339849]),
(570691766,6,0x3deb,[]),
(570692006,4,0x1edcdef5fad4,[]),
(570693686,6,0x1d6ba3e7,[4945909556952211785]),
(570693926,4,0x5e76bbcf4,[]),
(570724502,5,0xf2968,[]),
(570757286,4,0x169,[]),
(570759206,4,0x71e96b98e9,[]),
(570950262,7,0x6b0f,[]),
(570950502,4,0xa516c,[]),
(570953846,7,0xf,[]),
(570954086,4,0x7bd74,[]),
(570954294,6,0xf59e7,[]),
(570954806,6,0x3fc7,[]),
(570955046,4,0x1e73fad4,[]),
(570986550,6,0x1294fac7,[]),
(570986582,5,0xf2907,[])]
def chunk8201_91 : List Item := [
(570986790,4,0xaf56e7bfad4,[]),
(570986822,4,0x2f5a5165,[]),
(571015782,4,0xc,[]),
(571019366,4,0x169,[]),
(571020326,4,0xf1969,[]),
(571052070,4,0x7bc9,[]),
(571052102,4,0x3cad2f45,[]),
(571081270,6,0x1e7,[]),
(571084854,6,0x1e7,[]),
(571085094,4,0x1a79ed4,[]),
(571117590,5,0x5b5cf2907,[]),
(571150374,4,0x169,[]),
(571212342,6,0x1e7,[6067093658161739849]),
(571215926,6,0x1e7,[]),
(571216166,4,0xf3cf4,[]),
(571248662,5,0xf2907,[]),
(571281446,4,0x169,[]),
(571474614,6,0x6798e,[]),
(571474854,4,0x3fedb96c,[]),
(571476534,6,0x3ae7,[]),
(571476774,4,0xb7ae6338ec,[]),
(571478198,6,0x3deb,[]),
(571478438,4,0x3deb,[]),
(571480118,6,0x3ae7,[]),
(571480358,4,0x1e693af3,[]),
(571510934,5,0x2968,[])]
def chunk8201_92 : List Item := [
(571511174,4,0x92d65,[]),
(571512854,5,0x922e7,[]),
(571513094,4,0x18e5,[]),
(571540134,4,0xc,[]),
(571542054,4,0xc,[]),
(571543718,4,0x169,[]),
(571545638,4,0xd18e9,[]),
(571576454,4,0x246f6d65,[]),
(571578374,4,0x18e5,[]),
(571998774,6,0x1e7,[]),
(571999014,4,0x68ec,[]),
(572002358,6,0x1e7,[]),
(572002598,4,0x3deb,[]),
(572035094,5,0x1ff2907,[]),
(572035334,4,0x6d5965,[]),
(572064294,4,0xc,[]),
(572067878,4,0x169,[]),
(572100614,4,0x36965,[]),
(578818230,6,0x3deb,[]),
(578818470,4,0x1b9cad4,[]),
(578820150,6,0x79fe93907,[]),
(578820390,4,0x1e79ed4,[]),
(578883750,4,0x169,[]),
(578885670,4,0x35ef18e9,[]),
(579342390,6,0x1e7,[]),
(579342630,4,0x79ed4,[])]
def chunk8201_93 : List Item := [
(579407910,4,0x169,[]),
(587206838,6,0x3deb,[]),
(587207078,4,0x179cad4,[]),
(587208758,6,0x3ae7,[]),
(587208998,4,0x1ed4,[]),
(587272358,4,0x169,[]),
(587274278,4,0xe398e9,[]),
(587730998,6,0x1e7,[]),
(587731238,4,0xde79ed4,[]),
(587796518,4,0x169,[]),
(603980534,8,0x185396c,[]),
(603982454,7,0x23875d0f,[]),
(603982694,4,0xeb9e8c,[]),
(603984118,8,0x169,[]),
(603984358,4,0x7bd74,[]),
(603984566,6,0xbc2f10,[]),
(603985078,6,0xb4ad30,[]),
(603985318,4,0x97ad4,[]),
(603986038,7,0x8dd0f,[]),
(603986278,4,0xb5df98de74,[]),
(603986486,6,0x2e7,[]),
(603986998,6,0x75ae7,[]),
(603987238,4,0x3ded4,[]),
(604016822,6,0xb4ad30,[]),
(604016854,5,0x2968,[]),
(604018742,6,0x95ae7,[])]
def chunk8201_94 : List Item := [
(604018774,5,0x8a2e7,[]),
(604018982,4,0x3ded4,[]),
(604019014,4,0xbd685,[]),
(604049638,4,0x169,[]),
(604050086,4,0x1b7edf3,[]),
(604050598,4,0x169,[]),
(604051558,4,0xa5bd4fdce9,[]),
(604052518,4,0x2d73d696b98e9,[]),
(604111542,6,0x14bb18e,[]),
(604115126,6,0x252b,[]),
(604115366,4,0x9cad4,[]),
(604117046,6,0xeb5ec7,[]),
(604117286,4,0x1699ed4,[]),
(604147862,5,0xa2968,[]),
(604180646,4,0x169,[]),
(604182566,4,0x7e96b98e9,[]),
(604242614,6,0x14bb18e,[15004486566808746057,15033925990635594057]),
(604246198,6,0x252b,[]),
(604246438,4,0x7cdef5fad4,[]),
(604248118,6,0x75ae7,[]),
(604248358,4,0x6cceb6bbcf4,[]),
(604278934,5,0x2968,[]),
(604311718,4,0x169,[]),
(604313638,4,0x5696b98e9,[]),
(604504694,7,0x30f,[]),
(604504934,4,0x516c,[])]
def chunk8201_95 : List Item := [
(604508278,7,0xf,[]),
(604508518,4,0x7bd74,[]),
(604508726,6,0xf59e7,[]),
(604509238,6,0x7e7c7,[]),
(604509478,4,0xf39ed4,[]),
(604540982,6,0x18427084a6c7,[]),
(604541014,5,0x8a907,[]),
(604541222,4,0x26b73ded4,[]),
(604541254,4,0x46d7ad165,[]),
(604570214,4,0xc,[]),
(604573798,4,0x169,[]),
(604574758,4,0x1969,[]),
(604606502,4,0xc1969,[]),
(604606534,4,0x2f5a2965,[]),
(604635702,6,0x1e7,[]),
(604639286,6,0x1e7,[]),
(604639526,4,0x679ed4,[]),
(604672022,5,0xa2907,[]),
(604704806,4,0x169,[]),
(604766774,6,0x1e7,[]),
(604770358,6,0x1e7,[]),
(604770598,4,0xcbcf4,[]),
(604803094,5,0x32907,[]),
(604835878,4,0x169,[]),
(605029046,6,0x18bb18e,[]),
(605029286,4,0x11db96c,[])]
def chunk8201_96 : List Item := [
(605030966,6,0x3ae7,[]),
(605031206,4,0x16b46e6338ec,[]),
(605032630,6,0x252b,[]),
(605032870,4,0x3deb,[]),
(605034550,6,0x3ae7,[]),
(605034790,4,0xd98baf3,[]),
(605065366,5,0x2968,[]),
(605065606,4,0x8ad65,[]),
(605067286,5,0x8a2e7,[]),
(605067526,4,0x18e5,[]),
(605094566,4,0xc,[]),
(605096486,4,0xc,[]),
(605098150,4,0x169,[]),
(605100070,4,0x18e9,[]),
(605130886,4,0x1136d65,[]),
(605132806,4,0x1ff18e5,[]),
(605553206,6,0x1e7,[]),
(605553446,4,0xec,[]),
(605556790,6,0x1e7,[]),
(605557030,4,0x3deb,[]),
(605589526,5,0x32907,[]),
(605589766,4,0x3fef1965,[]),
(605618726,4,0xc,[]),
(605622310,4,0x169,[]),
(605655046,4,0x1965,[]),
(612372662,6,0x252b,[])]
def chunk8201_97 : List Item := [
(612372902,4,0x4ad4,[]),
(612374582,6,0x1e8a1f193907,[]),
(612374822,4,0xf1ed4,[]),
(612438182,4,0x169,[]),
(612440102,4,0x7b3bf18e9,[]),
(612896822,6,0x1e7,[]),
(612897062,4,0x79ed4,[]),
(612962342,4,0x169,[]),
(620761270,6,0x252b,[]),
(620761510,4,0x4ad4,[]),
(620763190,6,0x3ae7,[]),
(620763430,4,0x1ed4,[]),
(620826790,4,0x169,[]),
(620828710,4,0x5696b98e9,[]),
(621285430,6,0x1e7,[]),
(621285670,4,0x679ed4,[]),
(621350950,4,0x169,[]),
(671092982,8,0xd6169,[]),
(671093174,6,0x5bfcb7cad0,[]),
(671093222,4,0x7fa2ff3d74,[]),
(671093942,6,0x11c2d3e92f10,[]),
(671094182,4,0xcbdf397ad4,[]),
(671094902,7,0x356b5638ba28f,[]),
(671094966,6,0x3b12d3b10,[]),
(671095094,6,0x3ae7,[]),
(671095142,4,0x7dad73dab1b9df4,[])]
def chunk8201_98 : List Item := [
(671095206,4,0x9cad4,[]),
(671095218,2,0x0,[]),
(671095220,1,0x0,[]),
(671095862,6,0x3a12b5ae7,[]),
(671096102,4,0xd73ded4,[]),
(671109302,6,0x169c5250,[]),
(671109542,4,0x3564ce54,[]),
(671111222,6,0x84ae7,[]),
(671111462,4,0x16b9ed4,[]),
(671158454,6,0x252b7bbd6,[]),
(671158502,4,0x7969,[]),
(671158694,4,0x3deb,[]),
(671159462,4,0x3def6169,[]),
(671160374,6,0xeb5ec7,[]),
(671160422,4,0x76bd6b5bd4fdce9,[10474423894568756889]),
(671160486,4,0x38dec5fceb5269,[]),
(671160498,2,0x0,[]),
(671160500,1,0x0,[]),
(671160614,4,0x79ed7bd8e6,[]),
(671160738,2,0x0,[]),
(671160740,1,0x16,[]),
(671161382,4,0x2d73d696b98e9,[]),
(671174822,4,0x5d69,[]),
(671176742,4,0x16adce9,[321626434781586009]),
(671223990,6,0x5bdeb7bbd6,[]),
(671224230,4,0x1cf6ada9cad4,[])]
def chunk8201_99 : List Item := [
(671225910,6,0xeb5ec7,[]),
(671226150,4,0x6b1ed4,[]),
(671289510,4,0x7969,[]),
(671291430,4,0xe3ba96b98e9,[]),
(671355062,6,0x169c2d28,[]),
(671355302,4,0xcbfd59b9ef5fad4,[]),
(671356982,6,0x1d6bb907,[]),
(671357222,4,0x1b369dab6bbcf4,[]),
(671420582,4,0x7969,[]),
(671422502,4,0xe3d696b98e9,[]),
(671617142,7,0x3cf,[]),
(671617206,6,0xb4db10,[]),
(671617334,6,0x1e7,[]),
(671617382,4,0x6bcbf2df4,[]),
(671617446,4,0x373567cad4,[]),
(671617458,2,0x0,[]),
(671617460,1,0x0,[]),
(671618102,6,0x61e7,[]),
(671618342,4,0x359e73fad4,[]),
(671619126,6,0x1eec5907,[]),
(671619366,4,0x359e73fad4,[]),
(671619378,2,0x0,[]),
(671619380,1,0x2d9,[]),
(671633462,6,0x1e7,[]),
(671633702,4,0x35679ed4,[]),
(671682614,6,0x1e7,[])]
def chunk8201_100 : List Item := [
(671682662,4,0x7969,[]),
(671682726,4,0x169,[]),
(671682738,2,0x0,[]),
(671682740,1,0x0,[]),
(671682854,4,0x2d6f,[]),
(671682978,2,0x0,[]),
(671682980,1,0x0,[]),
(671683622,4,0x37969,[]),
(671684646,4,0x7f18e9,[]),
(671684658,2,0x0,[]),
(671684660,1,0x0,[]),
(671684898,2,0x0,[]),
(671684900,1,0x1c6,[]),
(671698982,4,0x5d69,[]),
(671748150,6,0x1e7,[]),
(671748390,4,0xd679ed4,[]),
(671813670,4,0x169,[]),
(671879222,6,0x1e7,[]),
(671879462,4,0xbcbcf4,[]),
(671944742,4,0x169,[]),
(672137910,6,0x19ed618e,[]),
(672138150,4,0xd457e379cc,[]),
(672139830,6,0x75ae7,[]),
(672141494,6,0xc2d28,[]),
(672141734,4,0x3d17f9eb,[]),
(672143414,6,0x75ae7,[])]
def chunk8201_101 : List Item := [
(672143654,4,0x1e7b66d175ce6,[]),
(672174230,5,0x6708,[]),
(672174470,4,0x115c565,[]),
(672176150,5,0x75ab1c22e7,[]),
(672203430,4,0xc,[1246618903856167961]),
(672207014,4,0x7969,[]),
(672208934,4,0xe398e9,[]),
(672239750,4,0xf48de52e25,[]),
(672662070,6,0x1e7,[]),
(672665654,6,0x1e7,[]),
(672665894,4,0xbf196f,[]),
(672698390,5,0xdcf2907,[]),
(672727590,4,0xc,[]),
(672731174,4,0x169,[]),
(672763910,4,0x18e5,[]),
(673190070,6,0x5a710,[]),
(673190310,4,0x3d397ad4,[]),
(673191990,6,0x39e7,[]),
(673192230,4,0x3c73fad4,[]),
(673255590,4,0x7969,[]),
(673257510,4,0x71dd6b98e9,[]),
(673714230,6,0x1e7,[]),
(673714470,4,0x1e73fad4,[]),
(673779750,4,0x169,[]),
(675287222,6,0x16f,[]),
(675287462,4,0x2df4,[])]
def chunk8201_102 : List Item := [
(675289142,6,0x1e7,[]),
(675289382,4,0x3cf4,[]),
(675352742,4,0x7969,[]),
(675354662,4,0xe398e9,[]),
(675811382,6,0x7,[]),
(675811622,4,0xf4,[]),
(675876902,4,0x169,[]),
(679481526,6,0x5a710,[]),
(679481766,4,0x1a9cad4,[]),
(679483446,6,0x1f276107,[]),
(679483686,4,0x1ed4,[]),
(679547046,4,0x169,[]),
(679548966,4,0xee18e9,[]),
(680005686,6,0x1e7,[]),
(680005926,4,0x72da79ed4,[]),
(680071206,4,0x169,[]),
(687870134,6,0x5bdeb7bbd6,[]),
(687870374,4,0xf59f59cad4,[]),
(687872054,6,0x75ae7,[]),
(687872294,4,0x31ed4,[]),
(687935654,4,0x169,[]),
(687937574,4,0x3d696b98e9,[]),
(688394294,6,0x1e7,[]),
(688394534,4,0xd679ed4,[]),
(688459814,4,0x169,[]),
(704647350,6,0x5a710,[])]
def chunk8201_103 : List Item := [
(704647590,4,0x1f397ad4,[]),
(704649270,6,0x3ae7,[]),
(704649510,4,0x173ded4,[]),
(704712870,4,0x1e76969,[]),
(704714790,4,0xe3d696b98e9,[]),
(705171510,6,0x1e7,[]),
(705171750,4,0x1e73fad4,[]),
(705237030,4,0x7969,[]),
(738201782,6,0xb4ad30,[]),
(738202022,4,0x97ad4,[]),
(738203702,6,0x3ae7,[]),
(738203942,4,0x3ded4,[]),
(738267302,4,0x5d69,[]),
(738269222,4,0x5696b98e9,[]),
(738725942,6,0x1e7,[]),
(738726182,4,0xf39ed4,[]),
(738791462,4,0x169,[]),
(805307126,8,0x6d6c,[]),
(805309046,7,0x22eba28f,[]),
(805309286,4,0x1aaea2eb9eec,[]),
(805310710,8,0x169,[]),
(805310950,4,0x1adbd74,[]),
(805311158,6,0xbdeb0e5db10,[]),
(805311670,6,0xb4ad30,[]),
(805311910,4,0x7ee725bed4,[]),
(805312630,7,0x11ba32f,[])]
def chunk8201_104 : List Item := [
(805312870,4,0x1ab5df98de74,[]),
(805313078,6,0xb5ec7,[]),
(805313590,6,0x212b5ae7,[]),
(805313830,4,0xd73ded4,[]),
(805343414,6,0xb4ad30,[]),
(805343446,5,0x2fada968,[]),
(805345334,6,0x212b5ec7,[]),
(805345366,5,0x8a2e7,[]),
(805345574,4,0x1a3ded4,[]),
(805345606,4,0xbd685,[]),
(805376230,4,0x169,[]),
(805376678,4,0x6b5b7eb73,[]),
(805377190,4,0x169,[]),
(805378150,4,0x1af6b4ab7bd4fdce9,[]),
(805379110,4,0x2d73d3f6b98e9,[]),
(805438134,6,0x5bdee,[]),
(805440054,6,0x49d6bd9c7,[]),
(805441718,6,0x13ab6d2b,[]),
(805441958,4,0xd6e725bed4,[]),
(805443638,6,0x24eb5ec7,[]),
(805443878,4,0x1ab9ed4,[]),
(805474454,5,0x29ada968,[]),
(805476374,5,0xf225645ae7,[]),
(805507238,4,0x169,[]),
(805509158,4,0xd6bf6b98e9,[]),
(805569206,6,0x36b7d9ee,[14169234862180458825,14139795438353610825])]
def chunk8201_105 : List Item := [
(805571126,6,0x79d6ba1c7,[914640334368710985]),
(805572790,6,0x4ed2b,[]),
(805573030,4,0xf9edeb5bed4,[]),
(805574710,6,0x1b75ae7,[]),
(805574950,4,0x6cceb6bbcf4,[]),
(805605526,5,0x338da968,[]),
(805607446,5,0x359b56d58a2e7,[14016159204129644905]),
(805638310,4,0x169,[]),
(805640230,4,0x1c7f53f6b98e9,[]),
(805831286,7,0xd694f,[]),
(805831526,4,0xb7ad4c696c,[]),
(805834870,7,0x34f,[]),
(805835110,4,0x6b4fd3d74,[]),
(805835318,6,0xf59e7,[]),
(805835830,6,0x187e7c7,[425213074343027401]),
(805836070,4,0x359e7f1ed4,[]),
(805867574,6,0x18427084a6c7,[]),
(805867606,5,0x6f3ac2907,[]),
(805867814,4,0xd26b73ded4,[]),
(805867846,4,0x5af5a5165,[]),
(805896806,4,0xc,[]),
(805900390,4,0x6969,[]),
(805900838,4,0xa398ef,[]),
(805901350,4,0x1e37969,[]),
(805933094,4,0x6d9969,[]),
(805933126,4,0xc677a52f45,[])]
def chunk8201_106 : List Item := [
(805962294,6,0x1e7,[]),
(805965878,6,0x1e7,[]),
(805966118,4,0x1a79ed4,[]),
(805998614,5,0x677ac2907,[]),
(806027814,4,0xc,[]),
(806031398,4,0x169,[]),
(806064134,4,0xe51965,[]),
(806093366,6,0x59e7,[]),
(806096950,6,0x59e7,[]),
(806097190,4,0xcbcf4,[]),
(806129686,5,0x6f59c2907,[14016159204129122665]),
(806158886,4,0xc,[]),
(806162470,4,0x169,[]),
(806195206,4,0x1ca32f45,[]),
(806355638,6,0x5bdee,[]),
(806355878,4,0x12db96c,[]),
(806357558,6,0x1275ae7,[]),
(806357798,4,0x1ab6a37338ec,[]),
(806359222,6,0x6d2b,[]),
(806359462,4,0x6deb,[]),
(806361142,6,0x1275ae7,[]),
(806361382,4,0x3cd98baf3,[]),
(806391958,5,0x2fada968,[]),
(806392198,4,0x465adad65,[]),
(806393878,5,0x8a2e7,[]),
(806394118,4,0x18e5,[])]
def chunk8201_107 : List Item := [
(806421158,4,0xc,[]),
(806423078,4,0xc,[]),
(806424742,4,0x169,[]),
(806426662,4,0xd18e9,[]),
(806457478,4,0x2f2d6d65,[]),
(806459398,4,0x1ff18e5,[]),
(806879798,6,0x1e7,[]),
(806880038,4,0xc68ec,[]),
(806883382,6,0x1e7,[]),
(806883622,4,0xfd19eb,[]),
(806916118,5,0x6f3ac2907,[]),
(806916358,4,0x7fde34565,[]),
(806945318,4,0xc,[]),
(806948902,4,0x169,[]),
(806981638,4,0x1965,[]),
(813699254,6,0x6d2b,[]),
(813699494,4,0x35b9cad4,[]),
(813701174,6,0x3728a1f193907,[]),
(813701414,4,0x35289ed4,[]),
(813764774,4,0x169,[]),
(813766694,4,0xd7b5bf18e9,[]),
(814223414,6,0x1e7,[]),
(814223654,4,0x1a79ed4,[]),
(814288934,4,0x169,[]),
(822087862,6,0x6d2b,[]),
(822088102,4,0x3e725bed4,[])]
def chunk8201_108 : List Item := [
(822089782,6,0x75ae7,[]),
(822090022,4,0x63ded4,[]),
(822153382,4,0x169,[]),
(822155302,4,0xe3d3f6b98e9,[]),
(822612022,6,0x59e7,[]),
(822612262,4,0xbd9acf39ed4,[]),
(822677542,4,0x7969,[]),
(939528374,6,0xb4ad30,[]),
(939528614,4,0x1a7c6725bed4,[]),
(939530294,6,0x75ae7,[321626434513232457]),
(939530534,4,0xd73ded4,[]),
(939593894,4,0xf5d69,[]),
(939595814,4,0x71dd6b98e9,[321626434513166937]),
(940052534,6,0x1e7,[]),
(940052774,4,0x1acf39ed4,[]),
(940118054,4,0x169,[]),
(1073746678,8,0xacbd78,[]),
(1073746870,6,0x92dfb7c670,[]),
(1073746918,4,0x3eaffee74,[]),
(1073748598,7,0x228afeef,[]),
(1073748662,6,0x1dac5371cbb10,[]),
(1073748838,4,0x3eafade74,[]),
(1073748914,2,0x0,[]),
(1073748916,1,0x0,[]),
(1073762998,6,0xbc4e50,[]),
(1073764918,6,0x84ae7,[])]
def chunk8201_109 : List Item := [
(1073778934,8,0x6709,[]),
(1073779126,6,0x12dc670,[]),
(1073779382,6,0x17ac6a515db10,[]),
(1073779894,6,0x3384e710,[]),
(1073780854,7,0xce711ce217,[]),
(1073781046,6,0x33095ae7,[]),
(1073781094,4,0x15ad6f5d66b98de74,[]),
(1073781170,2,0x0,[]),
(1073781172,1,0x0,[]),
(1073781302,6,0x212b5ec7,[]),
(1073781814,6,0x212b5ec7,[]),
(1073782054,4,0xc9ed4,[]),
(1073795254,6,0x184ce50,[]),
(1073797174,6,0x84ac7,[]),
(1073797414,4,0xc9ed4,[]),
(1073812150,6,0x3fb7db73,[]),
(1073812198,4,0x36ffbf73,[]),
(1073814070,6,0xfdae7,[]),
(1073814118,4,0x7eeffbef3,[]),
(1073814182,4,0x6fe6ff6ffbffb3,[]),
(1073814194,2,0x0,[]),
(1073814196,1,0x16,[]),
(1073828518,4,0x2bbee773,[]),
(1073844406,6,0x3794db73,[]),
(1073846326,6,0x12b5ec7,[]),
(1073846566,4,0x3b535af3,[])]
def chunk8201_110 : List Item := [
(1073877686,6,0x7f6bfed7d,[]),
(1073879606,6,0x1fb5fe7,[]),
(1073909942,6,0xde73892d1bce11d,[]),
(1073911862,6,0x86656bc2c7,[]),
(1073912102,4,0xd699ed4,[]),
(1073943206,4,0xfff6bfed7d,[]),
(1074008758,6,0x36bfed7d,[]),
(1074010678,6,0xfbee7,[]),
(1074041014,6,0x662b4633d,[]),
(1074042934,6,0x8a2b1c67b6bc327,[]),
(1074043174,4,0x76b3cf6b5b5cf4,[]),
(1074074278,4,0x3fb5ed7d,[]),
(1074270838,7,0xf,[]),
(1074270902,6,0x2f0e5db10,[]),
(1074271030,6,0x59e7,[]),
(1074271078,4,0x2f2baadf4,[]),
(1074271154,2,0x0,[]),
(1074271156,1,0x16,[]),
(1074272822,6,0x3fe7,[]),
(1074287158,6,0x3f47,[]),
(1074303094,7,0x11ce109,[]),
(1074303286,6,0x3fade53bca6c7,[]),
(1074303334,4,0x19bd72bcd7b4,[]),
(1074303410,2,0x0,[]),
(1074303412,1,0x0,[]),
(1074303542,6,0x3b9deb0ad5b10d62b4c42c7,[])]
def chunk8201_111 : List Item := [
(1074304054,6,0x35bc6531c6527,[]),
(1074304294,4,0xce3b5b9ed4,[]),
(1074305078,6,0x631486239c42c7,[]),
(1074305330,2,0x0,[]),
(1074305332,1,0x0,[]),
(1074319414,6,0x6329c2127,[]),
(1074319654,4,0x66bda9ed4,[]),
(1074336310,6,0x29e7,[]),
(1074336358,4,0x2d6f,[]),
(1074336422,4,0x3ebfa97d,[]),
(1074336434,2,0x0,[]),
(1074336436,1,0x3ef,[]),
(1074338354,2,0x1f,[]),
(1074338356,1,0x5fef,[]),
(1074352678,4,0x1cfd,[]),
(1074368566,6,0x5652ab2127,[]),
(1074368614,4,0x737ac6569,[]),
(1074368690,2,0x0,[]),
(1074368692,1,0x0,[]),
(1074368806,4,0xa9976a9b3d,[]),
(1074369062,4,0xae6aed594735547a9cdd,[]),
(1074369574,4,0x35bc1b29,[]),
(1074370610,2,0x19,[]),
(1074370612,1,0x0,[]),
(1074370850,2,0x0,[]),
(1074370852,1,0x359,[])]
def chunk8201_112 : List Item := [
(1074384934,4,0x1536569,[]),
(1074401846,6,0x1e7,[]),
(1074434102,6,0x6f59c2909d52d9c2127,[]),
(1074434342,4,0x355b9ed4,[]),
(1074467366,4,0x1cef,[]),
(1074499622,4,0x6f58c9969,[]),
(1074532918,6,0x29e7,[]),
(1074565174,6,0x6b78ca639c2127,[]),
(1074565414,4,0xcdaf5ca4f4,[]),
(1074598438,4,0x1cef,[]),
(1074630694,4,0x6b78c9969,[]),
(1074795190,6,0x7f6f7db73,[]),
(1074795430,4,0x3fb7ff73,[]),
(1074797110,6,0xfdae7,[]),
(1074797350,4,0x697ef3,[]),
(1074827446,6,0x194e773,[]),
(1074827686,4,0x673b8e773,[]),
(1074829366,6,0x12b5ec7,[]),
(1074829606,4,0xd6d66dacc6f3,[]),
(1074860710,4,0x36ffbf73,[]),
(1074862630,4,0x3cdfb1af3,[]),
(1074892966,4,0x11de569,[]),
(1074894886,4,0x27bd6329,[]),
(1075319350,6,0x1e7,[]),
(1075319590,4,0x1cef,[]),
(1075351606,6,0xfef58ca639c2127,[])]
def chunk8201_113 : List Item := [
(1075351846,4,0x31932ebad9b3d,[]),
(1075384870,4,0x1cef,[]),
(1075417126,4,0x1969,[]),
(1075843766,6,0xe7af1a92f10,[]),
(1075845686,6,0xdb9e7,[]),
(1075876022,6,0x3384e710,[]),
(1075877942,6,0x37095ae7,[]),
(1075878182,4,0x3cad4,[]),
(1075909286,4,0x1b7ff73,[]),
(1076367926,6,0x53f47,[]),
(1076400182,6,0xe6f58c6f29dead9c2127,[]),
(1076400422,4,0xbe3293f6d4,[]),
(1076433446,4,0x1cef,[]),
(1076465702,4,0x1876f58c9969,[]),
(1077940918,6,0x296f,[]),
(1077942838,6,0x1e7,[]),
(1077973174,6,0x52710,[]),
(1077975094,6,0x18c4607,[]),
(1077975334,4,0x54f4,[]),
(1078006438,4,0x1b7ff73,[]),
(1078465078,6,0x347,[]),
(1078497334,6,0x52639c2127,[]),
(1078497574,4,0x15ed4f4,[]),
(1078530598,4,0x1cef,[]),
(1078562854,4,0x36569,[]),
(1082135222,6,0x39ebc6a515db10,[])]
def chunk8201_114 : List Item := [
(1082135462,4,0xfccad4,[]),
(1082137142,6,0x1b7c9c7,[]),
(1082137382,4,0xd98bcf4,[]),
(1082200742,4,0xfe76bced7d,[]),
(1082202662,4,0xa39c6398fd,[]),
(1082659382,6,0x6de7,[]),
(1082659622,4,0xbcbcf4,[]),
(1082724902,4,0x2d6f,[]),
(1090556086,6,0xda773,[]),
(1090556326,4,0x2bb9cad4,[]),
(1090558006,6,0x5612b5ec7,[]),
(1090558246,4,0x31ed4,[]),
(1090621606,4,0x1236d69,[]),
(1090623526,4,0x56e6bcf29,[]),
(1091080246,6,0x56534b2127,[]),
(1091080486,4,0x1b59ed7b5b9ed4,[]),
(1091145766,4,0x1bc9969,[]),
(1107301046,6,0xe7af1a92f10,[]),
(1107302966,6,0x7ee7,[]),
(1107333302,6,0xa5a710,[]),
(1107335222,6,0x1095ae7,[]),
(1107335462,4,0x1ed4,[]),
(1107366566,4,0xde94ffedf3,[]),
(1107825206,6,0x1e7,[]),
(1107857462,6,0x5212a426c7,[]),
(1107857702,4,0x3b5b9ed4,[])]
def chunk8201_115 : List Item := [
(1107922982,4,0x34a36969,[]),
(1140855478,6,0xbc2f10,[]),
(1140857398,6,0x7ee7,[]),
(1140887734,6,0x65398ad30,[]),
(1140889654,6,0x95ae7,[]),
(1140889894,4,0x1ed4,[]),
(1140920998,4,0x1b7edf3,[]),
(1141379638,6,0x1e7,[]),
(1141411894,6,0xc6538ca127,[]),
(1141412134,4,0x63b5b9ed4,[]),
(1141477414,4,0x18c9969,[]),
(1342182070,6,0x39ebc6a515db10,[]),
(1342183990,6,0xfdae7,[]),
(1342214326,6,0xc65398ad30,[]),
(1342216246,6,0x212b5ec7,[]),
(1342216486,4,0x193ded4,[]),
(1342247590,4,0x36ffbf73,[]),
(1342706230,6,0x53f47,[281097885763855561]),
(1342738486,6,0x358ca638ca127,[]),
(1342738726,4,0x66b73ded4,[]),
(1342771750,4,0x1cef,[]),
(1342804006,4,0x635bc9969,[]),
(1610613494,8,0x616c,[]),
(1610613686,6,0x3dcfdc670,[]),
(1610615414,7,0x22ec5d0f,[]),
(1610615654,4,0xb6ab1b9e8c,[])]
def chunk8201_116 : List Item := [
(1610615730,2,0x0,[]),
(1610615732,1,0x0,[]),
(1610617078,8,0x169,[]),
(1610617270,6,0x6deb,[]),
(1610617318,4,0xfdbd74,[]),
(1610617526,6,0x1ebc6a515db10,[]),
(1610618038,6,0xb4af10,[]),
(1610618278,4,0xf9cad4,[]),
(1610618998,7,0x11c5d0f,[]),
(1610619062,6,0x76271cbb10,[]),
(1610619190,6,0x3ae7,[]),
(1610619238,4,0x1f5bbeb98de74,[]),
(1610619302,4,0x1a9cad4,[]),
(1610619314,2,0x0,[]),
(1610619316,1,0x0,[]),
(1610619446,6,0x11b5ec7,[]),
(1610619958,6,0xae612b5ae7,[]),
(1610620198,4,0xd6bbcf4,[]),
(1610629814,6,0xbc4e50,[]),
(1610631734,6,0x84ae7,[]),
(1610633398,6,0x8492b,[]),
(1610633638,4,0xcce54,[]),
(1610635318,6,0x84ae7,[]),
(1610635558,4,0x5cf4,[]),
(1610649782,6,0xc2710,[]),
(1610649814,5,0xcef08,[])]
def chunk8201_117 : List Item := [
(1610650006,5,0x211d676b,[]),
(1610651702,6,0x212b5ec7,[]),
(1610651734,5,0x11c22e7,[]),
(1610651942,4,0x31ed4,[]),
(1610651974,4,0x5685,[]),
(1610652050,2,0x0,[]),
(1610652052,1,0x0,[]),
(1610666134,5,0x308,[]),
(1610668054,5,0x846e7,[]),
(1610678966,6,0xe7db73,[]),
(1610680886,6,0xeb5dc7,[]),
(1610682550,6,0xb6d2b,[]),
(1610682598,4,0x169,[]),
(1610682790,4,0x6deb,[]),
(1610683046,4,0x6b5b7bf73,[]),
(1610683558,4,0x169,[]),
(1610684470,6,0xe45ae7,[]),
(1610684518,4,0x6ab4fdce9,[]),
(1610684582,4,0xd6f17b5269,[]),
(1610684594,2,0x0,[]),
(1610684596,1,0x0,[]),
(1610684710,4,0xf35af3,[]),
(1610684834,2,0x0,[]),
(1610684836,1,0x0,[]),
(1610685478,4,0x2d73d696b98e9,[]),
(1610698918,4,0x169,[])]
def chunk8201_118 : List Item := [
(1610700838,4,0xadce9,[]),
(1610715286,5,0x8ed68,[]),
(1610717206,5,0x11aa2e7,[]),
(1610744502,6,0x334e65b18d3988,[]),
(1610746422,6,0xc3ad7859c7,[]),
(1610748086,6,0x1e9b6d2b,[]),
(1610748326,4,0x1f39cad4,[]),
(1610750006,6,0x76116bc2c7,[]),
(1610750246,4,0x6b4ed6bbcf4,[]),
(1610780822,5,0x153d6f08,[]),
(1610782742,5,0x56d5b6a58422e7,[]),
(1610813606,4,0x169,[]),
(1610815526,4,0x173d696b98e9,[]),
(1610875574,6,0x1973318cb988,[]),
(1610877494,6,0x61cfba1c7,[]),
(1610879158,6,0x4ed2b,[]),
(1610879398,4,0x7cf3b7aed4,[]),
(1610881078,6,0x1d843ee7,[]),
(1610881318,4,0x1ad5cce36bbcf4,[]),
(1610911894,5,0xcef08,[]),
(1610913814,5,0x2d5b5731c22e7,[]),
(1610944678,4,0x169,[]),
(1610946598,4,0x173d696b98e9,[]),
(1611137654,7,0x630f,[]),
(1611137846,6,0x1e7,[]),
(1611137894,4,0xa516c,[])]
def chunk8201_119 : List Item := [
(1611137970,2,0x0,[]),
(1611137972,1,0x16,[]),
(1611141238,7,0x28f,[]),
(1611141302,6,0x3d2b,[]),
(1611141430,6,0x1e7,[]),
(1611141478,4,0x197bd74,[]),
(1611141542,4,0x197cad4,[]),
(1611141554,2,0x0,[]),
(1611141556,1,0x0,[]),
(1611141686,6,0x1e7,[]),
(1611142198,6,0x1e7,[]),
(1611142438,4,0xcbcf4,[]),
(1611143222,6,0xf76107,[]),
(1611143462,4,0x19b3cf4,[]),
(1611143474,2,0x0,[]),
(1611143476,1,0x19,[]),
(1611153974,6,0x1e7,[]),
(1611157558,6,0x1e7,[]),
(1611157798,4,0xcbcf4,[]),
(1611173942,6,0xc2132c2127,[]),
(1611173974,5,0x8ef59c2907,[]),
(1611174166,5,0x14c4347,[]),
(1611174182,4,0x335b9ed4,[]),
(1611174214,4,0x5af5a5165,[]),
(1611174290,2,0x0,[]),
(1611174292,1,0x0,[])]
def chunk8201_120 : List Item := [
(1611190294,5,0x8e107,[]),
(1611203126,6,0x1e7,[]),
(1611203174,4,0xc,[]),
(1611203250,2,0x0,[]),
(1611203252,1,0xc,[]),
(1611205170,2,0x0,[]),
(1611205172,1,0xc,[]),
(1611206710,6,0x1e7,[]),
(1611206758,4,0x169,[]),
(1611206822,4,0x6969,[]),
(1611206834,2,0x0,[]),
(1611206836,1,0x0,[]),
(1611206950,4,0x3deb,[]),
(1611207074,2,0x0,[]),
(1611207076,1,0x0,[]),
(1611207206,4,0x1cef,[]),
(1611207718,4,0x169,[]),
(1611208742,4,0x7c18e9,[]),
(1611208754,2,0x0,[]),
(1611208756,1,0x0,[]),
(1611208994,2,0x0,[]),
(1611208996,1,0x1c6,[]),
(1611219494,4,0xc,[]),
(1611223078,4,0x169,[]),
(1611239446,5,0x535532907,[]),
(1611239462,4,0x58d835169,[])]
def chunk8201_121 : List Item := [
(1611239494,4,0x5af5a2a9a5df45,[]),
(1611239570,2,0x0,[]),
(1611239572,1,0x0,[]),
(1611241490,2,0x0,[]),
(1611241492,1,0x0,[]),
(1611255814,4,0x146b2f45,[]),
(1611268662,6,0x1e7,[]),
(1611272246,6,0x3e87,[]),
(1611272486,4,0xd3cf4,[]),
(1611304982,5,0x677ac2907,[]),
(1611334182,4,0xc,[]),
(1611337766,4,0x169,[]),
(1611370502,4,0xe51965,[]),
(1611399734,6,0x6de7,[]),
(1611403318,6,0x3e87,[]),
(1611403558,4,0xcbcf4,[]),
(1611436054,5,0x6b79c2907,[]),
(1611465254,4,0xc,[]),
(1611468838,4,0x169,[]),
(1611501574,4,0x3946b2f45,[]),
(1611662006,6,0x6dcf65b73,[]),
(1611662246,4,0x76d6c,[]),
(1611663926,6,0x75ae7,[]),
(1611664166,4,0x19b6b3175cec,[]),
(1611665590,6,0x6d2b,[]),
(1611665830,4,0x6deb,[])]
def chunk8201_122 : List Item := [
(1611667510,6,0x1d845ae7,[]),
(1611667750,4,0x693af3,[]),
(1611698326,5,0x19cef08,[]),
(1611698566,4,0x11dad65,[]),
(1611700246,5,0x11c22e7,[]),
(1611700486,4,0x18e5,[]),
(1611727526,4,0xc,[]),
(1611729446,4,0xc,[]),
(1611731110,4,0x169,[]),
(1611733030,4,0x17398e9,[]),
(1611763846,4,0x11ced65,[]),
(1611765766,4,0x12518e5,[]),
(1612186166,6,0x1e7,[]),
(1612186406,4,0xec,[]),
(1612189750,6,0x7e707,[]),
(1612189990,4,0x799eb,[]),
(1612222486,5,0x8ef59c2907,[]),
(1612222726,4,0x24a34565,[]),
(1612251686,4,0xc,[]),
(1612255270,4,0x169,[]),
(1612288006,4,0x6b6965,[]),
(1612710582,6,0x1873310,[]),
(1612712502,6,0x939e7,[]),
(1612714166,6,0x6d2b,[]),
(1612714406,4,0x9cad4,[]),
(1612716086,6,0xec21e7,[])]
def chunk8201_123 : List Item := [
(1612716326,4,0xb3cf4,[]),
(1612746902,5,0xcef08,[]),
(1612748822,5,0x96107,[]),
(1612779686,4,0x169,[]),
(1612781606,4,0x68f9dfe96b98e9,[]),
(1613234742,6,0x61e7,[]),
(1613238326,6,0x1e7,[]),
(1613238566,4,0x3cf4,[]),
(1613271062,5,0x6f59c2907,[]),
(1613300262,4,0xc,[]),
(1613303846,4,0x169,[]),
(1613336582,4,0xd65db45,[]),
(1614807734,6,0xc,[]),
(1614809654,6,0x1e7,[]),
(1614811318,6,0x16f,[]),
(1614811558,4,0x2df4,[]),
(1614813238,6,0x1e7,[]),
(1614813478,4,0x3cf4,[]),
(1614844054,5,0xcef08,[]),
(1614845974,5,0x8e107,[]),
(1614876838,4,0x169,[]),
(1614878758,4,0x1a398e9,[]),
(1615331894,6,0x7,[]),
(1615335478,6,0x7,[]),
(1615335718,4,0xf4,[]),
(1615368214,5,0x8ef59c2907,[])]
def chunk8201_124 : List Item := [
(1615397414,4,0xc,[]),
(1615400998,4,0x169,[]),
(1615433734,4,0x1965,[]),
(1619005622,6,0x6d2b,[]),
(1619005862,4,0x7cad4,[]),
(1619007542,6,0x1f276107,[]),
(1619007782,4,0x35b598bcf4,[]),
(1619071142,4,0x169,[]),
(1619073062,4,0x1ac98e9,[]),
(1619529782,6,0x7e707,[]),
(1619530022,4,0xcbcf4,[]),
(1619595302,4,0x169,[]),
(1627394230,6,0x6d2b,[]),
(1627394470,4,0xf9cad4,[]),
(1627396150,6,0x75ae7,[]),
(1627396390,4,0xd6bbcf4,[]),
(1627459750,4,0x169,[]),
(1627461670,4,0x173d696b98e9,[]),
(1627918390,6,0x1e7,[]),
(1627918630,4,0x6b3cf4,[]),
(1627983910,4,0x169,[]),
(1644167862,6,0x16e63990,[]),
(1644171446,6,0x3deb,[]),
(1644171686,4,0x9cad4,[]),
(1644173366,6,0x722e7,[]),
(1644173606,4,0x16bbcf4,[])]
def chunk8201_125 : List Item := [
(1644204182,5,0x2968,[]),
(1644236966,4,0x169,[]),
(1644238886,4,0xb9e96b98e9,[]),
(1644692022,6,0x1e7,[]),
(1644695606,6,0x1e7,[]),
(1644695846,4,0x3cf4,[]),
(1644728342,5,0x1232907,[]),
(1644761126,4,0x169,[]),
(1677722294,6,0x16e63990,[]),
(1677725878,6,0x252b,[]),
(1677726118,4,0x4ad4,[]),
(1677727798,6,0x722e7,[]),
(1677728038,4,0x16bbcf4,[]),
(1677758614,5,0x2968,[]),
(1677791398,4,0x169,[]),
(1677793318,4,0x5696b98e9,[]),
(1678246454,6,0x1e7,[]),
(1678250038,6,0x1e7,[]),
(1678250278,4,0x3cf4,[]),
(1678282774,5,0x1532907,[]),
(1678315558,4,0x169,[]),
(1744834742,6,0x5a710,[]),
(1744834982,4,0x1f59cad4,[]),
(1744836662,6,0x1d845ae7,[]),
(1744836902,4,0xd6bbcf4,[]),
(1744900262,4,0x169,[])]
def chunk8201_126 : List Item := [
(1744902182,4,0x173d696b98e9,[]),
(1745358902,6,0x1e7,[]),
(1745359142,4,0x6b3cf4,[]),
(1745424422,4,0x169,[]),
(1879048886,6,0x16e65b10,[]),
(1879050806,6,0x1275ae7,[]),
(1879052470,6,0x6d2b,[]),
(1879052710,4,0x3e725bed4,[]),
(1879054390,6,0xe45ae7,[]),
(1879054630,4,0xd6bbcf4,[]),
(1879085206,5,0x338da968,[]),
(1879087126,5,0x8a2e7,[]),
(1879117990,4,0x169,[]),
(1879119910,4,0x173d696b98e9,[]),
(1879573046,6,0xb51e7,[]),
(1879576630,6,0x3e87,[]),
(1879576870,4,0xcbcf4,[]),
(1879609366,5,0x6f59c2907,[]),
(1879638566,4,0xc,[]),
(1879642150,4,0x169,[]),
(1879674886,4,0x1ca32f45,[]),
(2147488502,8,0xadaf58,[]),
(2147488742,4,0x6aafd4674,[]),
(2147490422,7,0x46b7d572f,[]),
(2147490662,4,0xd56afac674,[]),
(2147522678,7,0xce711ce217,[])]
def chunk8201_127 : List Item := [
(2147523638,6,0x108c612b5ec7,[]),
(2147554022,4,0x2dbd2a4ed6b73,[]),
(2147555942,4,0x3d6a56f97d2b6a56f3,[]),
(2147619510,6,0x296f8494a73d76,[]),
(2147621430,6,0x4aceb5ec7,[]),
(2147653686,6,0x23b484ad7d6ac7,[]),
(2147685030,4,0xed6edbd694b,[]),
(2147750582,6,0x1ac436a539eb,[4891658002405876809]),
(2147752502,6,0x1c459dccdae7,[]),
(2147784758,6,0x3b88d2358e708b5f27,[]),
(2147816102,4,0x3abdcef79cbd4b,[]),
(2148012662,7,0xd614f,[]),
(2148012902,4,0xd6aafabd74,[]),
(2148044918,7,0x37ace109,[]),
(2148045158,4,0xce235ca719aa574,[]),
(2148045366,6,0x76b0ad5b10d625ac42c7,[]),
(2148045878,6,0x14e63194c7194a6c7,[]),
(2148046118,4,0x6711ae527c66d4,[]),
(2148078182,4,0x34faa9eb,[]),
(2148143670,6,0x59e7,[]),
(2148175926,6,0xdeb3852132d67084a6c7,[]),
(2148176166,4,0x1adeb1949ed4,[]),
(2148209190,4,0xf3bce6,[]),
(2148274742,6,0x554fceaa7,[5900464318701462729,4891658002405352649]),
(2148306998,6,0xd7318ca5d9c2127,[]),
(2148307238,4,0x6711ae527c66d4,[])]
def chunk8201_128 : List Item := [
(2148340262,4,0xf3bce6,[]),
(2148537014,6,0x294e7db73,[]),
(2148537254,4,0x677a7ea33,[]),
(2148538934,6,0x25675ae7,[]),
(2148539174,4,0x1e6cc4d3,[]),
(2148569270,6,0xde5398a133,[]),
(2148569510,4,0xca633,[]),
(2148571190,6,0x118c256beac7,[]),
(2148571430,4,0x35b5acc4d3,[]),
(2148602534,4,0xb6f4a76b73,[]),
(2148604454,4,0x799dab5cd3,[]),
(2148634790,4,0x471ade569,[]),
(2148636710,4,0x7b1bd6329,[]),
(2149061174,6,0xb29e7,[]),
(2149061414,4,0x7d3ce6,[]),
(2149093430,6,0x1bd63194ef59c2127,[]),
(2149093670,4,0xaa71949f98c6538ca4e6,[]),
(2149126694,4,0x3bce6,[]),
(2149158950,4,0x1969,[]),
(2155877046,6,0x5eb0e5db10,[]),
(2155877286,4,0x35b9cad4,[]),
(2155878966,6,0x316e67128c24fc6218d79c7,[]),
(2155879206,4,0x35279ed4,[]),
(2155942566,4,0xed6f3bd694b,[]),
(2155944486,4,0x5379d4b4a729e7d7b8fb70e6,[]),
(2156401206,6,0x6b2853f47,[])]
def chunk8201_129 : List Item := [
(2156401446,4,0x6b1c79ed4,[]),
(2156466726,4,0x3cfc53ce6,[]),
(2164297910,6,0xde5398a133,[]),
(2164298150,4,0xd69cad4,[]),
(2164299830,6,0x3b18c256beac7,[]),
(2164300070,4,0x31ed4,[]),
(2164363430,4,0xde569,[]),
(2164365350,4,0xd4ad2d735ef634f29,[]),
(2164822070,6,0x15bca6884a6c7,[]),
(2164822310,4,0x2a6b463549ed4,[]),
(2164887590,4,0xac9969,[]),
(2684357238,7,0x49d846b0f,[]),
(2684358902,8,0x6969,[6492332526771022089]),
(2684359142,4,0x1a8a574,[]),
(2684359350,6,0xb5eb0e5db10,[]),
(2684359862,6,0x169caf10,[425213072464503369]),
(2684360102,4,0x19b6e725fad4,[]),
(2684360822,7,0x25ac232f,[]),
(2684361062,4,0x356bd9facc674,[]),
(2684361270,6,0x12b5ec7,[]),
(2684361782,6,0x212b5ae7,[]),
(2684362022,4,0xd739ed4,[]),
(2684393526,6,0x212b5ec7,[]),
(2684393558,5,0x252d6107,[]),
(2684424422,4,0x6969,[425213072464438809]),
(2684424870,4,0xb6f5a56b73,[])]
def chunk8201_130 : List Item := [
(2684425382,4,0xd6569,[]),
(2684426342,4,0xdeb35f5ab6a5ce9,[]),
(2684427302,4,0xbd8c7cd696b98e9,[]),
(2684489910,6,0x252b,[]),
(2684490150,4,0x4f5b9cad4,[]),
(2684491830,6,0x1c8b5ec7,[]),
(2684492070,4,0x5a7ab9ed4,[]),
(2684555430,4,0x6969,[]),
(2684557350,4,0xd3a96b98e9,[]),
(2684620982,6,0xca52b,[]),
(2684621222,4,0x333de6295fad4,[]),
(2684622902,6,0x1d9c5ae7,[]),
(2684623142,4,0x1ad99d6f6cbcf4,[]),
(2684686502,4,0x6569,[]),
(2684688422,4,0x38f9cd696b98e9,[]),
(2684879478,7,0xd5b0f,[]),
(2684879718,4,0x1ea516c,[]),
(2684883062,7,0x34f,[]),
(2684883302,4,0x6b4fd3d74,[]),
(2684883510,6,0x59e7,[]),
(2684884022,6,0xc3f27,[425213072463979209]),
(2684884262,4,0x1acf39ed4,[]),
(2684915766,6,0xc2138426c7,[]),
(2684915798,5,0x6f3ac2907,[]),
(2684916006,4,0xd61273fad4,[]),
(2684916038,4,0x5af5a5165,[])]
def chunk8201_131 : List Item := [
(2684948582,4,0x6969,[]),
(2684949030,4,0x1e753ce6,[]),
(2684949542,4,0x1969,[]),
(2685010486,6,0x1e7,[]),
(2685014070,6,0x1e7,[]),
(2685014310,4,0x3da79ed4,[]),
(2685046806,5,0x6f3ac2907,[]),
(2685079590,4,0x169,[]),
(2685141558,6,0x19d59e7,[6067093656047810633]),
(2685145142,6,0x167eb27,[5900464318164592329]),
(2685145382,4,0xcbcf4,[]),
(2685177878,5,0x6f59c2907,[]),
(2685210662,4,0x169,[]),
(2685403830,6,0x184318e,[]),
(2685404070,4,0x113396c,[]),
(2685405750,6,0x75ae7,[]),
(2685405990,4,0x6a46338ec,[]),
(2685407414,6,0x252b,[]),
(2685407654,4,0x8e92b,[]),
(2685409334,6,0x75ae7,[]),
(2685409574,4,0x3cdacc4d3,[]),
(2685440150,5,0xceb08,[]),
(2685440390,4,0x8ad65,[]),
(2685442070,5,0x12d6107,[]),
(2685442310,4,0x18e5,[]),
(2685469350,4,0xc,[])]
def chunk8201_132 : List Item := [
(2685471270,4,0xc,[]),
(2685472934,4,0x6969,[]),
(2685474854,4,0x1ac98e9,[]),
(2685505670,4,0x12d6d65,[]),
(2685507590,4,0x18e5,[]),
(2685927990,6,0x1e7,[]),
(2685928230,4,0x68ec,[]),
(2685931574,6,0x1e7,[]),
(2685931814,4,0xfd19eb,[]),
(2685964310,5,0x6f3ac2907,[]),
(2685964550,4,0x1e34565,[]),
(2685993510,4,0xc,[]),
(2685997094,4,0x169,[]),
(2686029830,4,0x36965,[]),
(2692747446,6,0xd252b,[]),
(2692747686,4,0x35b9cad4,[]),
(2692749366,6,0x67128a1fa76107,[]),
(2692749606,4,0x35279ed4,[]),
(2692812966,4,0x6969,[]),
(2692814886,4,0x37ad4b9af6b1cf18e9,[]),
(2693271606,6,0x3f47,[]),
(2693271846,4,0x1a79ed4,[]),
(2693337126,4,0x6969,[]),
(2701136054,6,0x252b,[]),
(2701136294,4,0xd69cad4,[]),
(2701137974,6,0x75ae7,[])]
def chunk8201_133 : List Item := [
(2701138214,4,0x31ed4,[]),
(2701201574,4,0x169,[]),
(2701203494,4,0xe3d696b98e9,[]),
(2701660214,6,0x59e7,[]),
(2701660454,4,0xd679ed4,[]),
(2701725734,4,0x169,[]),
(2818576566,6,0x24b4eb10,[]),
(2818576806,4,0xd593397ad4,[]),
(2818578486,6,0x75ae7,[]),
(2818578726,4,0xd739ed4,[]),
(2818642086,4,0xd1969,[]),
(2818644006,4,0x38f9d5696b98e9,[321626432634118745]),
(2819100726,6,0xd61e7,[]),
(2819100966,4,0x1a35b4f39ed4,[]),
(2819166246,4,0x6969,[]),
(3221230262,6,0x939ebc6a515db10,[281097883885331529]),
(3221232182,6,0x8c25675ae7,[]),
(3221264438,6,0x84612b5ec7,[]),
(3221295782,4,0x6f397aaaed6773,[]),
(3221754422,6,0x1853f27,[281097883884807369]),
(3221786678,6,0xdeb18ca639c2127,[]),
(3221786918,4,0x19c46b949ed4,[]),
(3221819942,4,0xf3bce6,[]),
(3758100662,6,0xca52b,[]),
(3758100902,4,0x199cad4,[]),
(3758102582,6,0x45d845ae7,[])]
def chunk8201_134 : List Item := [
(3758102822,4,0xd6b3cf4,[]),
(3758166182,4,0x6569,[]),
(3758168102,4,0x347cd696b98e9,[]),
(3758621238,6,0x61e7,[]),
(3758624822,6,0x7e707,[]),
(3758625062,4,0xcbcf4,[]),
(3758657558,5,0x6f59c2907,[]),
(3758690342,4,0x169,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def rows8201 := chunk8201_0 ++ chunk8201_1 ++ chunk8201_2 ++ chunk8201_3 ++ chunk8201_4 ++ chunk8201_5 ++ chunk8201_6 ++ chunk8201_7 ++ chunk8201_8 ++ chunk8201_9 ++ chunk8201_10 ++ chunk8201_11 ++ chunk8201_12 ++ chunk8201_13 ++ chunk8201_14 ++ chunk8201_15 ++ chunk8201_16 ++ chunk8201_17 ++ chunk8201_18 ++ chunk8201_19 ++ chunk8201_20 ++ chunk8201_21 ++ chunk8201_22 ++ chunk8201_23 ++ chunk8201_24 ++ chunk8201_25 ++ chunk8201_26 ++ chunk8201_27 ++ chunk8201_28 ++ chunk8201_29 ++ chunk8201_30 ++ chunk8201_31 ++ chunk8201_32 ++ chunk8201_33 ++ chunk8201_34 ++ chunk8201_35 ++ chunk8201_36 ++ chunk8201_37 ++ chunk8201_38 ++ chunk8201_39 ++ chunk8201_40 ++ chunk8201_41 ++ chunk8201_42 ++ chunk8201_43 ++ chunk8201_44 ++ chunk8201_45 ++ chunk8201_46 ++ chunk8201_47 ++ chunk8201_48 ++ chunk8201_49 ++ chunk8201_50 ++ chunk8201_51 ++ chunk8201_52 ++ chunk8201_53 ++ chunk8201_54 ++ chunk8201_55 ++ chunk8201_56 ++ chunk8201_57 ++ chunk8201_58 ++ chunk8201_59 ++ chunk8201_60 ++ chunk8201_61 ++ chunk8201_62 ++ chunk8201_63 ++ chunk8201_64 ++ chunk8201_65 ++ chunk8201_66 ++ chunk8201_67 ++ chunk8201_68 ++ chunk8201_69 ++ chunk8201_70 ++ chunk8201_71 ++ chunk8201_72 ++ chunk8201_73 ++ chunk8201_74 ++ chunk8201_75 ++ chunk8201_76 ++ chunk8201_77 ++ chunk8201_78 ++ chunk8201_79 ++ chunk8201_80 ++ chunk8201_81 ++ chunk8201_82 ++ chunk8201_83 ++ chunk8201_84 ++ chunk8201_85 ++ chunk8201_86 ++ chunk8201_87 ++ chunk8201_88 ++ chunk8201_89 ++ chunk8201_90 ++ chunk8201_91 ++ chunk8201_92 ++ chunk8201_93 ++ chunk8201_94 ++ chunk8201_95 ++ chunk8201_96 ++ chunk8201_97 ++ chunk8201_98 ++ chunk8201_99 ++ chunk8201_100 ++ chunk8201_101 ++ chunk8201_102 ++ chunk8201_103 ++ chunk8201_104 ++ chunk8201_105 ++ chunk8201_106 ++ chunk8201_107 ++ chunk8201_108 ++ chunk8201_109 ++ chunk8201_110 ++ chunk8201_111 ++ chunk8201_112 ++ chunk8201_113 ++ chunk8201_114 ++ chunk8201_115 ++ chunk8201_116 ++ chunk8201_117 ++ chunk8201_118 ++ chunk8201_119 ++ chunk8201_120 ++ chunk8201_121 ++ chunk8201_122 ++ chunk8201_123 ++ chunk8201_124 ++ chunk8201_125 ++ chunk8201_126 ++ chunk8201_127 ++ chunk8201_128 ++ chunk8201_129 ++ chunk8201_130 ++ chunk8201_131 ++ chunk8201_132 ++ chunk8201_133 ++ chunk8201_134
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_0 : chunk8201_0.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_1 : chunk8201_1.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_2 : chunk8201_2.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_3 : chunk8201_3.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_4 : chunk8201_4.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_5 : chunk8201_5.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_6 : chunk8201_6.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_7 : chunk8201_7.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_8 : chunk8201_8.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_9 : chunk8201_9.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_10 : chunk8201_10.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_11 : chunk8201_11.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_12 : chunk8201_12.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_13 : chunk8201_13.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_14 : chunk8201_14.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_15 : chunk8201_15.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_16 : chunk8201_16.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_17 : chunk8201_17.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_18 : chunk8201_18.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_19 : chunk8201_19.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_20 : chunk8201_20.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_21 : chunk8201_21.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_22 : chunk8201_22.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_23 : chunk8201_23.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_24 : chunk8201_24.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_25 : chunk8201_25.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_26 : chunk8201_26.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_27 : chunk8201_27.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_28 : chunk8201_28.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_29 : chunk8201_29.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_30 : chunk8201_30.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_31 : chunk8201_31.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_32 : chunk8201_32.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_33 : chunk8201_33.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_34 : chunk8201_34.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_35 : chunk8201_35.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_36 : chunk8201_36.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_37 : chunk8201_37.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_38 : chunk8201_38.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_39 : chunk8201_39.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_40 : chunk8201_40.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_41 : chunk8201_41.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_42 : chunk8201_42.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_43 : chunk8201_43.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_44 : chunk8201_44.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_45 : chunk8201_45.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_46 : chunk8201_46.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_47 : chunk8201_47.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_48 : chunk8201_48.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_49 : chunk8201_49.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_50 : chunk8201_50.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_51 : chunk8201_51.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_52 : chunk8201_52.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_53 : chunk8201_53.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_54 : chunk8201_54.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_55 : chunk8201_55.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_56 : chunk8201_56.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_57 : chunk8201_57.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_58 : chunk8201_58.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_59 : chunk8201_59.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_60 : chunk8201_60.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_61 : chunk8201_61.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_62 : chunk8201_62.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_63 : chunk8201_63.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_64 : chunk8201_64.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_65 : chunk8201_65.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_66 : chunk8201_66.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_67 : chunk8201_67.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_68 : chunk8201_68.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_69 : chunk8201_69.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_70 : chunk8201_70.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_71 : chunk8201_71.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_72 : chunk8201_72.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_73 : chunk8201_73.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_74 : chunk8201_74.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_75 : chunk8201_75.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_76 : chunk8201_76.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_77 : chunk8201_77.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_78 : chunk8201_78.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_79 : chunk8201_79.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_80 : chunk8201_80.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_81 : chunk8201_81.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_82 : chunk8201_82.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_83 : chunk8201_83.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_84 : chunk8201_84.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_85 : chunk8201_85.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_86 : chunk8201_86.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_87 : chunk8201_87.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_88 : chunk8201_88.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_89 : chunk8201_89.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_90 : chunk8201_90.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_91 : chunk8201_91.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_92 : chunk8201_92.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_93 : chunk8201_93.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_94 : chunk8201_94.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_95 : chunk8201_95.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_96 : chunk8201_96.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_97 : chunk8201_97.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_98 : chunk8201_98.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_99 : chunk8201_99.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_100 : chunk8201_100.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_101 : chunk8201_101.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_102 : chunk8201_102.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_103 : chunk8201_103.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_104 : chunk8201_104.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_105 : chunk8201_105.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_106 : chunk8201_106.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_107 : chunk8201_107.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_108 : chunk8201_108.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_109 : chunk8201_109.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_110 : chunk8201_110.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_111 : chunk8201_111.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_112 : chunk8201_112.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_113 : chunk8201_113.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_114 : chunk8201_114.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_115 : chunk8201_115.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_116 : chunk8201_116.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_117 : chunk8201_117.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_118 : chunk8201_118.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_119 : chunk8201_119.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_120 : chunk8201_120.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_121 : chunk8201_121.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_122 : chunk8201_122.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_123 : chunk8201_123.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_124 : chunk8201_124.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_125 : chunk8201_125.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_126 : chunk8201_126.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_127 : chunk8201_127.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_128 : chunk8201_128.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_129 : chunk8201_129.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_130 : chunk8201_130.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_131 : chunk8201_131.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_132 : chunk8201_132.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_133 : chunk8201_133.all (routeTest 8201) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok8201_134 : chunk8201_134.all (routeTest 8201) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
private theorem joinRows8201 {l r : List Item}
    (a : l.all (routeTest 8201)) (b : r.all (routeTest 8201)) :
    (l ++ r).all (routeTest 8201) := by
  rw [List.all_append, a, b]
  rfl

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem pass8201 : rows8201.all (routeTest 8201) :=
  (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 (joinRows8201 ok8201_0 ok8201_1) ok8201_2) ok8201_3) ok8201_4) ok8201_5) ok8201_6) ok8201_7) ok8201_8) ok8201_9) ok8201_10) ok8201_11) ok8201_12) ok8201_13) ok8201_14) ok8201_15) ok8201_16) ok8201_17) ok8201_18) ok8201_19) ok8201_20) ok8201_21) ok8201_22) ok8201_23) ok8201_24) ok8201_25) ok8201_26) ok8201_27) ok8201_28) ok8201_29) ok8201_30) ok8201_31) ok8201_32) ok8201_33) ok8201_34) ok8201_35) ok8201_36) ok8201_37) ok8201_38) ok8201_39) ok8201_40) ok8201_41) ok8201_42) ok8201_43) ok8201_44) ok8201_45) ok8201_46) ok8201_47) ok8201_48) ok8201_49) ok8201_50) ok8201_51) ok8201_52) ok8201_53) ok8201_54) ok8201_55) ok8201_56) ok8201_57) ok8201_58) ok8201_59) ok8201_60) ok8201_61) ok8201_62) ok8201_63) ok8201_64) ok8201_65) ok8201_66) ok8201_67) ok8201_68) ok8201_69) ok8201_70) ok8201_71) ok8201_72) ok8201_73) ok8201_74) ok8201_75) ok8201_76) ok8201_77) ok8201_78) ok8201_79) ok8201_80) ok8201_81) ok8201_82) ok8201_83) ok8201_84) ok8201_85) ok8201_86) ok8201_87) ok8201_88) ok8201_89) ok8201_90) ok8201_91) ok8201_92) ok8201_93) ok8201_94) ok8201_95) ok8201_96) ok8201_97) ok8201_98) ok8201_99) ok8201_100) ok8201_101) ok8201_102) ok8201_103) ok8201_104) ok8201_105) ok8201_106) ok8201_107) ok8201_108) ok8201_109) ok8201_110) ok8201_111) ok8201_112) ok8201_113) ok8201_114) ok8201_115) ok8201_116) ok8201_117) ok8201_118) ok8201_119) ok8201_120) ok8201_121) ok8201_122) ok8201_123) ok8201_124) ok8201_125) ok8201_126) ok8201_127) ok8201_128) ok8201_129) ok8201_130) ok8201_131) ok8201_132) ok8201_133) ok8201_134)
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
namespace Q6TwoAxis.Mid25.D8201
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def iso8201 : List Nat := [1530900852477891055175872160316646010690936063784440064, 1530900663897394314649119918822676262572675626300905728, 1387233643014898192800282554312399730683396617917747235, 1387233454434401452273530312818429982565136180434212899]
def leftIds := rows8201.map Prod.fst
private theorem combineKeys {a b : Keys} {x y : List Item} (p : Nat)
    (h : a.vals = x.map Prod.fst) (g : b.vals = y.map Prod.fst) :
    (Keys.fork p a b).vals = (x ++ y).map Prod.fst := by
  rw [Keys.vals,h,g,List.map_append]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def block0 : Keys := (.fork 299446 (.fork 104566 (.fork 40294 (.fork 37622 (.fork 7156 (.fork 7030 (.fork 5878 (.tip 5110) (.fork 6902 (.tip 5878) (.tip 6902))) (.fork 7142 (.tip 7030) (.fork 7154 (.tip 7142) (.tip 7154)))) (.fork 21478 (.fork 7798 (.tip 7156) (.fork 21238 (.tip 7798) (.tip 21238))) (.fork 23398 (.fork 23158 (.tip 21478) (.tip 23158)) (.fork 37366 (.tip 23398) (.tip 37366))))) (.fork 39412 (.fork 38326 (.fork 37814 (.tip 37622) (.fork 38134 (.tip 37814) (.tip 38134))) (.fork 39286 (.tip 38326) (.fork 39410 (.tip 39286) (.tip 39410)))) (.fork 39858 (.fork 39542 (.tip 39412) (.fork 39782 (.tip 39542) (.tip 39782))) (.fork 40054 (.fork 39860 (.tip 39858) (.tip 39860)) (.fork 40246 (.tip 40054) (.tip 40246)))))) (.fork 71398 (.fork 55414 (.fork 53494 (.fork 40370 (.tip 40294) (.fork 40372 (.tip 40370) (.tip 40372))) (.fork 53942 (.tip 53494) (.fork 54454 (.tip 53942) (.tip 54454)))) (.fork 56374 (.fork 55654 (.tip 55414) (.fork 55862 (.tip 55654) (.tip 55862))) (.fork 70390 (.fork 56614 (.tip 56374) (.tip 56614)) (.fork 70630 (.tip 70390) (.tip 70630))))) (.fork 72674 (.fork 72434 (.fork 72310 (.tip 71398) (.fork 72422 (.tip 72310) (.tip 72422))) (.fork 72436 (.tip 72434) (.fork 72550 (.tip 72436) (.tip 72550)))) (.fork 88678 (.fork 72676 (.tip 72674) (.fork 86758 (.tip 72676) (.tip 86758))) (.fork 103094 (.fork 102646 (.tip 88678) (.tip 102646)) (.fork 103606 (.tip 103094) (.tip 103606))))))) (.fork 171302 (.fork 152246 (.fork 136118 (.fork 105526 (.fork 104806 (.tip 104566) (.fork 105014 (.tip 104806) (.tip 105014))) (.fork 105766 (.tip 105526) (.fork 135926 (.tip 105766) (.tip 135926)))) (.fork 137910 (.fork 136166 (.tip 136118) (.fork 137846 (.tip 136166) (.tip 137846))) (.fork 138162 (.fork 138086 (.tip 137910) (.tip 138086)) (.fork 138164 (.tip 138162) (.tip 138164))))) (.fork 170102 (.fork 168374 (.fork 154166 (.tip 152246) (.fork 168182 (.tip 154166) (.tip 168182))) (.fork 168630 (.tip 168374) (.fork 169142 (.tip 168630) (.tip 169142)))) (.fork 170418 (.fork 170294 (.tip 170102) (.fork 170342 (.tip 170294) (.tip 170342))) (.fork 170550 (.fork 170420 (.tip 170418) (.tip 170420)) (.fork 171062 (.tip 170550) (.tip 171062)))))) (.fork 235574 (.fork 203318 (.fork 186662 (.fork 184502 (.tip 171302) (.fork 186422 (.tip 184502) (.tip 186422))) (.fork 201398 (.tip 186662) (.fork 201446 (.tip 201398) (.tip 201446)))) (.fork 203442 (.fork 203366 (.tip 203318) (.fork 203430 (.tip 203366) (.tip 203430))) (.fork 217766 (.fork 203444 (.tip 203442) (.tip 203444)) (.fork 233654 (.tip 217766) (.tip 233654))))) (.fork 268982 (.fork 267190 (.fork 235814 (.tip 235574) (.fork 266998 (.tip 235814) (.tip 266998))) (.fork 267238 (.tip 267190) (.fork 268918 (.tip 267238) (.tip 268918)))) (.fork 269236 (.fork 269158 (.tip 268982) (.fork 269234 (.tip 269158) (.tip 269234))) (.fork 285238 (.fork 283318 (.tip 269236) (.tip 283318)) (.fork 299254 (.tip 285238) (.tip 299254)))))))) (.fork 562486 (.fork 399926 (.fork 317734 (.fork 301490 (.fork 301174 (.fork 299702 (.tip 299446) (.fork 300214 (.tip 299702) (.tip 300214))) (.fork 301366 (.tip 301174) (.fork 301414 (.tip 301366) (.tip 301414)))) (.fork 302134 (.fork 301492 (.tip 301490) (.fork 301622 (.tip 301492) (.tip 301622))) (.fork 315574 (.fork 302374 (.tip 302134) (.tip 302374)) (.fork 317494 (.tip 315574) (.tip 317494))))) (.fork 334514 (.fork 334390 (.fork 332470 (.tip 317734) (.fork 332518 (.tip 332470) (.tip 332518))) (.fork 334438 (.tip 334390) (.fork 334502 (.tip 334438) (.tip 334502)))) (.fork 364726 (.fork 334516 (.tip 334514) (.fork 348838 (.tip 334516) (.tip 348838))) (.fork 366886 (.fork 366646 (.tip 364726) (.tip 366646)) (.fork 398006 (.tip 366886) (.tip 398006)))))) (.fork 531314 (.fork 529270 (.fork 432422 (.fork 430262 (.tip 399926) (.fork 432182 (.tip 430262) (.tip 432182))) (.fork 463526 (.tip 432422) (.fork 529142 (.tip 463526) (.tip 529142)))) (.fork 529396 (.fork 529382 (.tip 529270) (.fork 529394 (.tip 529382) (.tip 529394))) (.fork 531062 (.fork 530038 (.tip 529396) (.tip 530038)) (.fork 531302 (.tip 531062) (.tip 531302))))) (.fork 561652 (.fork 545638 (.fork 531316 (.tip 531314) (.fork 545398 (.tip 531316) (.tip 545398))) (.fork 561526 (.tip 545638) (.fork 561650 (.tip 561526) (.tip 561650)))) (.fork 562022 (.fork 561782 (.tip 561652) (.fork 561974 (.tip 561782) (.tip 561974))) (.fork 562100 (.fork 562098 (.tip 562022) (.tip 562098)) (.fork 562294 (.tip 562100) (.tip 562294))))))) (.fork 596834 (.fork 578614 (.fork 563572 (.fork 562612 (.fork 562534 (.tip 562486) (.fork 562610 (.tip 562534) (.tip 562610))) (.fork 563318 (.tip 562612) (.fork 563570 (.tip 563318) (.tip 563570)))) (.fork 564532 (.fork 564278 (.tip 563572) (.fork 564530 (.tip 564278) (.tip 564530))) (.fork 577894 (.fork 577654 (.tip 564532) (.tip 577654)) (.fork 578102 (.tip 577894) (.tip 578102))))) (.fork 594790 (.fork 594662 (.fork 578854 (.tip 578614) (.fork 594550 (.tip 578854) (.tip 594550))) (.fork 594674 (.tip 594662) (.fork 594676 (.tip 594674) (.tip 594676)))) (.fork 595558 (.fork 594914 (.tip 594790) (.fork 594916 (.tip 594914) (.tip 594916))) (.fork 596594 (.fork 596582 (.tip 595558) (.tip 596582)) (.fork 596596 (.tip 596594) (.tip 596596)))))) (.fork 627890 (.fork 627046 (.fork 626806 (.fork 596836 (.tip 596834) (.fork 610918 (.tip 596836) (.tip 610918))) (.fork 626930 (.tip 626806) (.fork 626932 (.tip 626930) (.tip 626932)))) (.fork 627378 (.fork 627254 (.tip 627046) (.fork 627302 (.tip 627254) (.tip 627302))) (.fork 627766 (.fork 627380 (.tip 627378) (.tip 627380)) (.fork 627814 (.tip 627766) (.tip 627814))))) (.fork 629092 (.fork 628850 (.fork 627892 (.tip 627890) (.fork 628006 (.tip 627892) (.tip 628006))) (.fork 628852 (.tip 628850) (.fork 629090 (.tip 628852) (.tip 629090)))) (.fork 629810 (.fork 629298 (.tip 629092) (.fork 629300 (.tip 629298) (.tip 629300))) (.fork 630050 (.fork 629812 (.tip 629810) (.tip 629812)) (.fork 630052 (.tip 630050) (.tip 630052)))))))))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem good0 : block0.vals = (chunk8201_0 ++ chunk8201_1 ++ chunk8201_2 ++ chunk8201_3 ++ chunk8201_4 ++ chunk8201_5 ++ chunk8201_6 ++ chunk8201_7).map Prod.fst := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def block8 : Keys := (.fork 1085686 (.fork 823414 (.fork 725670 (.fork 692582 (.fork 660326 (.fork 660086 (.fork 643622 (.tip 643174) (.fork 644134 (.tip 643622) (.tip 644134))) (.fork 660150 (.tip 660086) (.fork 660278 (.tip 660150) (.tip 660278)))) (.fork 662070 (.fork 660402 (.tip 660326) (.fork 660404 (.tip 660402) (.tip 660404))) (.fork 692342 (.fork 676406 (.tip 662070) (.tip 676406)) (.fork 692534 (.tip 692342) (.tip 692534))))) (.fork 694326 (.fork 692790 (.fork 692658 (.tip 692582) (.fork 692660 (.tip 692658) (.tip 692660))) (.fork 693302 (.tip 692790) (.fork 693542 (.tip 693302) (.tip 693542)))) (.fork 708662 (.fork 694578 (.tip 694326) (.fork 694580 (.tip 694578) (.tip 694580))) (.fork 725558 (.fork 708902 (.tip 708662) (.tip 708902)) (.fork 725606 (.tip 725558) (.tip 725606)))))) (.fork 759858 (.fork 757814 (.fork 727602 (.fork 725682 (.tip 725670) (.fork 725684 (.tip 725682) (.tip 725684))) (.fork 727604 (.tip 727602) (.fork 741926 (.tip 727604) (.tip 741926)))) (.fork 757940 (.fork 757862 (.tip 757814) (.fork 757938 (.tip 757862) (.tip 757938))) (.fork 758310 (.fork 758054 (.tip 757940) (.tip 758054)) (.fork 758822 (.tip 758310) (.tip 758822))))) (.fork 791222 (.fork 760100 (.fork 759860 (.tip 759858) (.fork 760098 (.tip 759860) (.tip 760098))) (.fork 774182 (.tip 760100) (.fork 791158 (.tip 774182) (.tip 791158)))) (.fork 791474 (.fork 791350 (.tip 791222) (.fork 791398 (.tip 791350) (.tip 791398))) (.fork 793142 (.fork 791476 (.tip 791474) (.tip 791476)) (.fork 807478 (.tip 793142) (.tip 807478))))))) (.fork 889382 (.fork 856630 (.fork 824374 (.fork 823730 (.fork 823606 (.tip 823414) (.fork 823654 (.tip 823606) (.tip 823654))) (.fork 823732 (.tip 823730) (.fork 823862 (.tip 823732) (.tip 823862)))) (.fork 825650 (.fork 824614 (.tip 824374) (.fork 825398 (.tip 824614) (.tip 825398))) (.fork 839734 (.fork 825652 (.tip 825650) (.tip 825652)) (.fork 839974 (.tip 839734) (.tip 839974))))) (.fork 858676 (.fork 856754 (.fork 856678 (.tip 856630) (.fork 856742 (.tip 856678) (.tip 856742))) (.fork 856756 (.tip 856754) (.fork 858674 (.tip 856756) (.tip 858674)))) (.fork 888934 (.fork 872998 (.tip 858676) (.fork 888886 (.tip 872998) (.tip 888886))) (.fork 889012 (.fork 889010 (.tip 888934) (.tip 889010)) (.fork 889126 (.tip 889012) (.tip 889126)))))) (.fork 1053622 (.fork 905254 (.fork 890932 (.fork 889894 (.tip 889382) (.fork 890930 (.tip 889894) (.tip 890930))) (.fork 891170 (.tip 890932) (.fork 891172 (.tip 891170) (.tip 891172)))) (.fork 954662 (.fork 922166 (.tip 905254) (.fork 954422 (.tip 922166) (.tip 954422))) (.fork 1019942 (.fork 987686 (.tip 954662) (.tip 987686)) (.fork 1053430 (.tip 1019942) (.tip 1053430))))) (.fork 1055654 (.fork 1055414 (.fork 1053670 (.tip 1053622) (.fork 1055350 (.tip 1053670) (.tip 1055350))) (.fork 1055542 (.tip 1055414) (.fork 1055590 (.tip 1055542) (.tip 1055590)))) (.fork 1069750 (.fork 1055666 (.tip 1055654) (.fork 1055668 (.tip 1055666) (.tip 1055668))) (.fork 1071670 (.fork 1069990 (.tip 1069750) (.tip 1069990)) (.fork 1071910 (.tip 1071670) (.tip 1071910)))))))) (.fork 1184438 (.fork 1120870 (.fork 1087924 (.fork 1086886 (.fork 1086134 (.fork 1085878 (.tip 1085686) (.fork 1085926 (.tip 1085878) (.tip 1085926))) (.fork 1086374 (.tip 1086134) (.fork 1086646 (.tip 1086374) (.tip 1086646)))) (.fork 1087798 (.fork 1087606 (.tip 1086886) (.fork 1087670 (.tip 1087606) (.tip 1087670))) (.fork 1087910 (.fork 1087846 (.tip 1087798) (.tip 1087846)) (.fork 1087922 (.tip 1087910) (.tip 1087922))))) (.fork 1102246 (.fork 1088566 (.fork 1088054 (.tip 1087924) (.fork 1088294 (.tip 1088054) (.tip 1088294))) (.fork 1088806 (.tip 1088566) (.fork 1102006 (.tip 1088806) (.tip 1102006)))) (.fork 1118902 (.fork 1103926 (.tip 1102246) (.fork 1104166 (.tip 1103926) (.tip 1104166))) (.fork 1119142 (.fork 1118950 (.tip 1118902) (.tip 1118950)) (.fork 1120822 (.tip 1119142) (.tip 1120822)))))) (.fork 1152166 (.fork 1121188 (.fork 1120948 (.fork 1120934 (.tip 1120870) (.fork 1120946 (.tip 1120934) (.tip 1120946))) (.fork 1121062 (.tip 1120948) (.fork 1121186 (.tip 1121062) (.tip 1121186)))) (.fork 1151158 (.fork 1135270 (.tip 1121188) (.fork 1137190 (.tip 1135270) (.tip 1137190))) (.fork 1151398 (.fork 1151206 (.tip 1151158) (.tip 1151206)) (.fork 1151654 (.tip 1151398) (.tip 1151654))))) (.fork 1153318 (.fork 1153190 (.fork 1153078 (.tip 1152166) (.fork 1153126 (.tip 1153078) (.tip 1153126))) (.fork 1153202 (.tip 1153190) (.fork 1153204 (.tip 1153202) (.tip 1153204)))) (.fork 1153574 (.fork 1153442 (.tip 1153318) (.fork 1153444 (.tip 1153442) (.tip 1153444))) (.fork 1167526 (.fork 1154086 (.tip 1153574) (.tip 1154086)) (.fork 1169446 (.tip 1167526) (.tip 1169446))))))) (.fork 1577782 (.fork 1315750 (.fork 1218614 (.fork 1186598 (.fork 1184678 (.tip 1184438) (.fork 1186358 (.tip 1184678) (.tip 1186358))) (.fork 1216694 (.tip 1186598) (.fork 1216934 (.tip 1216694) (.tip 1216934)))) (.fork 1251878 (.fork 1218854 (.tip 1218614) (.fork 1249958 (.tip 1218854) (.tip 1249958))) (.fork 1284134 (.fork 1282214 (.tip 1251878) (.tip 1282214)) (.fork 1315510 (.tip 1284134) (.tip 1315510))))) (.fork 1349926 (.fork 1347766 (.fork 1317430 (.tip 1315750) (.fork 1317670 (.tip 1317430) (.tip 1317670))) (.fork 1348006 (.tip 1347766) (.fork 1349686 (.tip 1348006) (.tip 1349686)))) (.fork 1413286 (.fork 1381030 (.tip 1349926) (.fork 1382950 (.tip 1381030) (.tip 1382950))) (.fork 1577590 (.fork 1415206 (.tip 1413286) (.tip 1415206)) (.fork 1577654 (.tip 1577590) (.tip 1577654)))))) (.fork 1610038 (.fork 1579814 (.fork 1577906 (.fork 1577830 (.tip 1577782) (.fork 1577894 (.tip 1577830) (.tip 1577894))) (.fork 1577908 (.tip 1577906) (.fork 1579574 (.tip 1577908) (.tip 1579574)))) (.fork 1593910 (.fork 1579826 (.tip 1579814) (.fork 1579828 (.tip 1579826) (.tip 1579828))) (.fork 1609846 (.fork 1594150 (.tip 1593910) (.tip 1594150)) (.fork 1609910 (.tip 1609846) (.tip 1609910))))) (.fork 1610534 (.fork 1610162 (.fork 1610086 (.tip 1610038) (.fork 1610150 (.tip 1610086) (.tip 1610150))) (.fork 1610164 (.tip 1610162) (.fork 1610294 (.tip 1610164) (.tip 1610294)))) (.fork 1611830 (.fork 1610806 (.tip 1610534) (.fork 1611046 (.tip 1610806) (.tip 1611046))) (.fork 1612082 (.fork 1612070 (.tip 1611830) (.tip 1612070)) (.fork 1612084 (.tip 1612082) (.tip 1612084)))))))))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem good8 : block8.vals = (chunk8201_8 ++ chunk8201_9 ++ chunk8201_10 ++ chunk8201_11 ++ chunk8201_12 ++ chunk8201_13 ++ chunk8201_14 ++ chunk8201_15).map Prod.fst := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def block16 : Keys := (.fork 3674918 (.fork 2136422 (.fork 1677350 (.fork 1645346 (.fork 1643188 (.fork 1643110 (.fork 1626406 (.tip 1626166) (.fork 1643062 (.tip 1626406) (.tip 1643062))) (.fork 1643174 (.tip 1643110) (.fork 1643186 (.tip 1643174) (.tip 1643186)))) (.fork 1643428 (.fork 1643302 (.tip 1643188) (.fork 1643426 (.tip 1643302) (.tip 1643426))) (.fork 1645106 (.fork 1645094 (.tip 1643428) (.tip 1645094)) (.fork 1645108 (.tip 1645106) (.tip 1645108))))) (.fork 1675442 (.fork 1675318 (.fork 1645348 (.tip 1645346) (.fork 1659430 (.tip 1645348) (.tip 1659430))) (.fork 1675366 (.tip 1675318) (.fork 1675430 (.tip 1675366) (.tip 1675430)))) (.fork 1675682 (.fork 1675444 (.tip 1675442) (.fork 1675558 (.tip 1675444) (.tip 1675558))) (.fork 1675814 (.fork 1675684 (.tip 1675682) (.tip 1675684)) (.fork 1676326 (.tip 1675814) (.tip 1676326)))))) (.fork 1839910 (.fork 1708598 (.fork 1677602 (.fork 1677362 (.tip 1677350) (.fork 1677364 (.tip 1677362) (.tip 1677364))) (.fork 1677604 (.tip 1677602) (.fork 1691686 (.tip 1677604) (.tip 1691686)))) (.fork 1741094 (.fork 1708838 (.tip 1708598) (.fork 1740854 (.tip 1708838) (.tip 1740854))) (.fork 1806374 (.fork 1774118 (.tip 1741094) (.tip 1774118)) (.fork 1839670 (.tip 1806374) (.tip 1839670))))) (.fork 2102246 (.fork 1905190 (.fork 1871926 (.tip 1839910) (.fork 1872166 (.tip 1871926) (.tip 1872166))) (.fork 1937446 (.tip 1905190) (.fork 2102006 (.tip 1937446) (.tip 2102006)))) (.fork 2134262 (.fork 2103926 (.tip 2102246) (.fork 2104166 (.tip 2103926) (.tip 2104166))) (.fork 2135222 (.fork 2134710 (.tip 2134262) (.tip 2134710)) (.fork 2136182 (.tip 2135222) (.tip 2136182))))))) (.fork 2723942 (.fork 2366006 (.fork 2233014 (.fork 2137382 (.fork 2136630 (.tip 2136422) (.fork 2137142 (.tip 2136630) (.tip 2137142))) (.fork 2167526 (.tip 2137382) (.fork 2169446 (.tip 2167526) (.tip 2169446)))) (.fork 2267190 (.fork 2234934 (.tip 2233014) (.fork 2265270 (.tip 2234934) (.tip 2265270))) (.fork 2298534 (.fork 2267430 (.tip 2267190) (.tip 2267430)) (.fork 2364086 (.tip 2298534) (.tip 2364086))))) (.fork 2626406 (.fork 2398502 (.fork 2396342 (.tip 2366006) (.fork 2398262 (.tip 2396342) (.tip 2398262))) (.fork 2429606 (.tip 2398502) (.fork 2626166 (.tip 2429606) (.tip 2626166)))) (.fork 2658870 (.fork 2658422 (.tip 2626406) (.fork 2658662 (.tip 2658422) (.tip 2658662))) (.fork 2659622 (.fork 2659382 (.tip 2658870) (.tip 2659382)) (.fork 2691686 (.tip 2659622) (.tip 2691686)))))) (.fork 3150518 (.fork 2822694 (.fork 2757174 (.fork 2724390 (.tip 2723942) (.fork 2724902 (.tip 2724390) (.tip 2724902))) (.fork 2789430 (.tip 2757174) (.fork 2789670 (.tip 2789430) (.tip 2789670)))) (.fork 2920502 (.fork 2854950 (.tip 2822694) (.fork 2888246 (.tip 2854950) (.tip 2888246))) (.fork 2953766 (.fork 2920742 (.tip 2920502) (.tip 2920742)) (.fork 2986022 (.tip 2953766) (.tip 2986022))))) (.fork 3184694 (.fork 3152678 (.fork 3150758 (.tip 3150518) (.fork 3152438 (.tip 3150758) (.tip 3152438))) (.fork 3182774 (.tip 3152678) (.fork 3183014 (.tip 3182774) (.tip 3183014)))) (.fork 3217958 (.fork 3184934 (.tip 3184694) (.fork 3216038 (.tip 3184934) (.tip 3216038))) (.fork 3250214 (.fork 3248294 (.tip 3217958) (.tip 3248294)) (.fork 3674678 (.tip 3250214) (.tip 3674678)))))))) (.fork 5247670 (.fork 4463158 (.fork 4233574 (.fork 4199398 (.fork 3740198 (.fork 3706934 (.tip 3674918) (.fork 3707174 (.tip 3706934) (.tip 3707174))) (.fork 3772454 (.tip 3740198) (.fork 4199158 (.tip 3772454) (.tip 4199158)))) (.fork 4231414 (.fork 4201078 (.tip 4199398) (.fork 4201318 (.tip 4201078) (.tip 4201318))) (.fork 4232374 (.fork 4231862 (.tip 4231414) (.tip 4231862)) (.fork 4233334 (.tip 4232374) (.tip 4233334))))) (.fork 4330166 (.fork 4234534 (.fork 4233782 (.tip 4233574) (.fork 4234294 (.tip 4233782) (.tip 4234294))) (.fork 4264678 (.tip 4234534) (.fork 4266598 (.tip 4264678) (.tip 4266598)))) (.fork 4364342 (.fork 4332086 (.tip 4330166) (.fork 4362422 (.tip 4332086) (.tip 4362422))) (.fork 4395686 (.fork 4364582 (.tip 4364342) (.tip 4364582)) (.fork 4461238 (.tip 4395686) (.tip 4461238)))))) (.fork 4821094 (.fork 4723558 (.fork 4495654 (.fork 4493494 (.tip 4463158) (.fork 4495414 (.tip 4493494) (.tip 4495414))) (.fork 4526758 (.tip 4495654) (.fork 4723318 (.tip 4526758) (.tip 4723318)))) (.fork 4756022 (.fork 4755574 (.tip 4723558) (.fork 4755814 (.tip 4755574) (.tip 4755814))) (.fork 4756774 (.fork 4756534 (.tip 4756022) (.tip 4756534)) (.fork 4788838 (.tip 4756774) (.tip 4788838))))) (.fork 4919846 (.fork 4854326 (.fork 4821542 (.tip 4821094) (.fork 4822054 (.tip 4821542) (.tip 4822054))) (.fork 4886582 (.tip 4854326) (.fork 4886822 (.tip 4886582) (.tip 4886822)))) (.fork 5017654 (.fork 4952102 (.tip 4919846) (.fork 4985398 (.tip 4952102) (.tip 4985398))) (.fork 5050918 (.fork 5017894 (.tip 5017654) (.tip 5017894)) (.fork 5083174 (.tip 5050918) (.tip 5083174))))))) (.fork 8395698 (.fork 5772070 (.fork 5281846 (.fork 5249830 (.fork 5247910 (.tip 5247670) (.fork 5249590 (.tip 5247910) (.tip 5249590))) (.fork 5279926 (.tip 5249830) (.fork 5280166 (.tip 5279926) (.tip 5280166)))) (.fork 5315110 (.fork 5282086 (.tip 5281846) (.fork 5313190 (.tip 5282086) (.tip 5313190))) (.fork 5347366 (.fork 5345446 (.tip 5315110) (.tip 5345446)) (.fork 5771830 (.tip 5347366) (.tip 5771830))))) (.fork 8393654 (.fork 5837350 (.fork 5804086 (.tip 5772070) (.fork 5804326 (.tip 5804086) (.tip 5804326))) (.fork 5869606 (.tip 5837350) (.fork 8393462 (.tip 5869606) (.tip 8393462)))) (.fork 8395446 (.fork 8393702 (.tip 8393654) (.fork 8395382 (.tip 8393702) (.tip 8395382))) (.fork 8395622 (.fork 8395574 (.tip 8395446) (.tip 8395574)) (.fork 8395686 (.tip 8395622) (.tip 8395686)))))) (.fork 8460980 (.fork 8458934 (.fork 8410022 (.fork 8395700 (.tip 8395698) (.fork 8409782 (.tip 8395700) (.tip 8409782))) (.fork 8411702 (.tip 8410022) (.fork 8411942 (.tip 8411702) (.tip 8411942)))) (.fork 8460854 (.fork 8458982 (.tip 8458934) (.fork 8459174 (.tip 8458982) (.tip 8459174))) (.fork 8460966 (.fork 8460902 (.tip 8460854) (.tip 8460902)) (.fork 8460978 (.tip 8460966) (.tip 8460978))))) (.fork 8524470 (.fork 8461220 (.fork 8461094 (.tip 8460980) (.fork 8461218 (.tip 8461094) (.tip 8461218))) (.fork 8475302 (.tip 8461220) (.fork 8477222 (.tip 8475302) (.tip 8477222)))) (.fork 8526630 (.fork 8524710 (.tip 8524470) (.fork 8526390 (.tip 8524710) (.tip 8526390))) (.fork 8591910 (.fork 8589990 (.tip 8526630) (.tip 8589990)) (.fork 8655542 (.tip 8591910) (.tip 8655542)))))))))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem good16 : block16.vals = (chunk8201_16 ++ chunk8201_17 ++ chunk8201_18 ++ chunk8201_19 ++ chunk8201_20 ++ chunk8201_21 ++ chunk8201_22 ++ chunk8201_23).map Prod.fst := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def block24 : Keys := (.fork 17076646 (.fork 10557990 (.fork 8985378 (.fork 8919858 (.fork 8917814 (.fork 8721062 (.fork 8657462 (.tip 8655782) (.fork 8657702 (.tip 8657462) (.tip 8657702))) (.fork 8917622 (.fork 8722982 (.tip 8721062) (.tip 8722982)) (.fork 8917686 (.tip 8917622) (.tip 8917686)))) (.fork 8917938 (.fork 8917862 (.tip 8917814) (.fork 8917926 (.tip 8917862) (.tip 8917926))) (.fork 8919606 (.fork 8917940 (.tip 8917938) (.tip 8917940)) (.fork 8919846 (.tip 8919606) (.tip 8919846))))) (.fork 8983218 (.fork 8934182 (.fork 8919860 (.tip 8919858) (.fork 8933942 (.tip 8919860) (.tip 8933942))) (.fork 8983142 (.fork 8983094 (.tip 8934182) (.tip 8983094)) (.fork 8983206 (.tip 8983142) (.tip 8983206)))) (.fork 8983460 (.fork 8983334 (.fork 8983220 (.tip 8983218) (.tip 8983220)) (.fork 8983458 (.tip 8983334) (.tip 8983458))) (.fork 8985138 (.fork 8985126 (.tip 8983460) (.tip 8985126)) (.fork 8985140 (.tip 8985138) (.tip 8985140)))))) (.fork 9476150 (.fork 9179942 (.fork 9048630 (.fork 8985380 (.tip 8985378) (.fork 8999462 (.tip 8985380) (.tip 8999462))) (.fork 9114150 (.fork 9048870 (.tip 9048630) (.tip 9048870)) (.fork 9179702 (.tip 9114150) (.tip 9179702)))) (.fork 9442214 (.fork 9245222 (.tip 9179942) (.fork 9441974 (.tip 9245222) (.tip 9441974))) (.fork 9444134 (.fork 9443894 (.tip 9442214) (.tip 9443894)) (.fork 9474230 (.tip 9444134) (.tip 9474230))))) (.fork 9998630 (.fork 9509414 (.fork 9476390 (.tip 9476150) (.fork 9507494 (.tip 9476390) (.tip 9507494))) (.fork 9966374 (.fork 9966134 (.tip 9509414) (.tip 9966134)) (.fork 9998390 (.tip 9966374) (.tip 9998390)))) (.fork 10490790 (.fork 10063910 (.fork 10031654 (.tip 9998630) (.tip 10031654)) (.fork 10490550 (.tip 10063910) (.tip 10490550))) (.fork 10492710 (.fork 10492470 (.tip 10490790) (.tip 10492470)) (.fork 10556070 (.tip 10492710) (.tip 10556070))))))) (.fork 16817206 (.fork 16782310 (.fork 12589862 (.fork 11080230 (.fork 11014710 (.tip 10557990) (.fork 11014950 (.tip 11014710) (.tip 11014950))) (.fork 12587942 (.fork 12587702 (.tip 11080230) (.tip 12587702)) (.fork 12589622 (.tip 12587942) (.tip 12589622)))) (.fork 13111862 (.fork 12653222 (.tip 12589862) (.fork 12655142 (.tip 12653222) (.tip 12655142))) (.fork 13177382 (.fork 13112102 (.tip 13111862) (.tip 13112102)) (.fork 16782070 (.tip 13177382) (.tip 16782070))))) (.fork 16815526 (.fork 16814326 (.fork 16783990 (.tip 16782310) (.fork 16784230 (.tip 16783990) (.tip 16784230))) (.fork 16814566 (.fork 16814518 (.tip 16814326) (.tip 16814518)) (.fork 16815286 (.tip 16814566) (.tip 16815286)))) (.fork 16816486 (.fork 16816310 (.fork 16816246 (.tip 16815526) (.tip 16816246)) (.fork 16816438 (.tip 16816310) (.tip 16816438))) (.fork 16816562 (.fork 16816550 (.tip 16816486) (.tip 16816550)) (.fork 16816564 (.tip 16816562) (.tip 16816564)))))) (.fork 16881842 (.fork 16849510 (.fork 16830886 (.fork 16817446 (.tip 16817206) (.fork 16830646 (.tip 16817446) (.tip 16830646))) (.fork 16832806 (.fork 16832566 (.tip 16830886) (.tip 16832566)) (.fork 16847590 (.tip 16832806) (.tip 16847590)))) (.fork 16880806 (.fork 16879846 (.fork 16879798 (.tip 16849510) (.tip 16879798)) (.fork 16880038 (.tip 16879846) (.tip 16880038))) (.fork 16881766 (.fork 16881718 (.tip 16880806) (.tip 16881718)) (.fork 16881830 (.tip 16881766) (.tip 16881830))))) (.fork 16898086 (.fork 16882082 (.fork 16881844 (.tip 16881842) (.fork 16881958 (.tip 16881844) (.tip 16881958))) (.fork 16882726 (.fork 16882084 (.tip 16882082) (.tip 16882084)) (.fork 16896166 (.tip 16882726) (.tip 16896166)))) (.fork 16947494 (.fork 16945574 (.fork 16945334 (.tip 16898086) (.tip 16945334)) (.fork 16947254 (.tip 16945574) (.tip 16947254))) (.fork 17012774 (.fork 17010854 (.tip 16947494) (.tip 17010854)) (.fork 17076406 (.tip 17012774) (.tip 17076406)))))))) (.fork 18911414 (.fork 17404322 (.fork 17339446 (.fork 17338486 (.fork 17141926 (.fork 17078326 (.tip 17076646) (.fork 17078566 (.tip 17078326) (.tip 17078566))) (.fork 17306230 (.fork 17143846 (.tip 17141926) (.tip 17143846)) (.fork 17306470 (.tip 17306230) (.tip 17306470)))) (.fork 17338726 (.fork 17338550 (.tip 17338486) (.fork 17338678 (.tip 17338550) (.tip 17338678))) (.fork 17338802 (.fork 17338790 (.tip 17338726) (.tip 17338790)) (.fork 17338804 (.tip 17338802) (.tip 17338804))))) (.fork 17355046 (.fork 17340710 (.fork 17339686 (.tip 17339446) (.fork 17340470 (.tip 17339686) (.tip 17340470))) (.fork 17340724 (.fork 17340722 (.tip 17340710) (.tip 17340722)) (.fork 17354806 (.tip 17340724) (.tip 17354806)))) (.fork 17404070 (.fork 17403958 (.fork 17371750 (.tip 17355046) (.tip 17371750)) (.fork 17404006 (.tip 17403958) (.tip 17404006))) (.fork 17404084 (.fork 17404082 (.tip 17404070) (.tip 17404082)) (.fork 17404198 (.tip 17404084) (.tip 17404198)))))) (.fork 17666086 (.fork 17406244 (.fork 17405990 (.fork 17404324 (.tip 17404322) (.fork 17404966 (.tip 17404324) (.tip 17404966))) (.fork 17406004 (.fork 17406002 (.tip 17405990) (.tip 17406002)) (.fork 17406242 (.tip 17406004) (.tip 17406242)))) (.fork 17469734 (.fork 17420326 (.tip 17406244) (.fork 17469494 (.tip 17420326) (.tip 17469494))) (.fork 17600566 (.fork 17535014 (.tip 17469734) (.tip 17535014)) (.fork 17600806 (.tip 17600566) (.tip 17600806))))) (.fork 17896102 (.fork 17862838 (.fork 17830582 (.tip 17666086) (.fork 17832502 (.tip 17830582) (.tip 17832502))) (.fork 17864758 (.fork 17863078 (.tip 17862838) (.tip 17863078)) (.fork 17864998 (.tip 17864758) (.tip 17864998)))) (.fork 18386998 (.fork 17930278 (.fork 17928358 (.tip 17896102) (.tip 17928358)) (.fork 18354742 (.tip 17930278) (.tip 18354742))) (.fork 18420262 (.fork 18387238 (.tip 18386998) (.tip 18387238)) (.fork 18452518 (.tip 18420262) (.tip 18452518))))))) (.fork 33624806 (.fork 21076006 (.fork 19435814 (.fork 18913574 (.fork 18911654 (.tip 18911414) (.fork 18913334 (.tip 18911654) (.tip 18913334))) (.fork 18978854 (.fork 18976934 (.tip 18913574) (.tip 18976934)) (.fork 19435574 (.tip 18978854) (.tip 19435574)))) (.fork 21008806 (.fork 19501094 (.tip 19435814) (.fork 21008566 (.tip 19501094) (.tip 21008566))) (.fork 21010726 (.fork 21010486 (.tip 21008806) (.tip 21010486)) (.fork 21074086 (.tip 21010726) (.tip 21074086))))) (.fork 33561446 (.fork 21598246 (.fork 21532726 (.tip 21076006) (.fork 21532966 (.tip 21532726) (.tip 21532966))) (.fork 33559526 (.fork 33559286 (.tip 21598246) (.tip 33559286)) (.fork 33561206 (.tip 33559526) (.tip 33561206)))) (.fork 33593462 (.fork 33591990 (.fork 33591542 (.tip 33561446) (.tip 33591542)) (.fork 33592502 (.tip 33591990) (.tip 33592502))) (.fork 33594422 (.fork 33593702 (.tip 33593462) (.tip 33593702)) (.fork 33594662 (.tip 33594422) (.tip 33594662)))))) (.fork 34083686 (.fork 33755814 (.fork 33692214 (.fork 33626726 (.tip 33624806) (.fork 33690294 (.tip 33626726) (.tip 33690294))) (.fork 33724470 (.fork 33722550 (.tip 33692214) (.tip 33722550)) (.fork 33724710 (.tip 33724470) (.tip 33724710)))) (.fork 33855542 (.fork 33823286 (.fork 33821366 (.tip 33755814) (.tip 33821366)) (.fork 33853622 (.tip 33823286) (.tip 33853622))) (.fork 33886886 (.fork 33855782 (.tip 33855542) (.tip 33855782)) (.fork 34083446 (.tip 33886886) (.tip 34083446))))) (.fork 34181222 (.fork 34116150 (.fork 34115702 (.tip 34083686) (.fork 34115942 (.tip 34115702) (.tip 34115942))) (.fork 34116902 (.fork 34116662 (.tip 34116150) (.tip 34116662)) (.fork 34148966 (.tip 34116902) (.tip 34148966)))) (.fork 34246950 (.fork 34214454 (.fork 34182182 (.tip 34181222) (.tip 34182182)) (.fork 34246710 (.tip 34214454) (.tip 34246710))) (.fork 34345526 (.fork 34312230 (.tip 34246950) (.tip 34312230)) (.fork 34377782 (.tip 34345526) (.tip 34377782)))))))))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem good24 : block24.vals = (chunk8201_24 ++ chunk8201_25 ++ chunk8201_26 ++ chunk8201_27 ++ chunk8201_28 ++ chunk8201_29 ++ chunk8201_30 ++ chunk8201_31 ++ chunk8201_32).map Prod.fst := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def block33 : Keys := (.fork 75569702 (.fork 67246646 (.fork 42471990 (.fork 34707494 (.fork 34640054 (.fork 34608038 (.fork 34443302 (.tip 34378022) (.fork 34607798 (.tip 34443302) (.tip 34607798))) (.fork 34609718 (.tip 34608038) (.fork 34609958 (.tip 34609718) (.tip 34609958)))) (.fork 34642214 (.fork 34640294 (.tip 34640054) (.fork 34641974 (.tip 34640294) (.tip 34641974))) (.fork 34675238 (.fork 34673318 (.tip 34642214) (.tip 34673318)) (.fork 34705574 (.tip 34675238) (.tip 34705574))))) (.fork 35229734 (.fork 35164214 (.fork 35131958 (.tip 34707494) (.fork 35132198 (.tip 35131958) (.tip 35132198))) (.fork 35164454 (.tip 35164214) (.fork 35197478 (.tip 35164454) (.tip 35197478)))) (.fork 41949750 (.fork 41947830 (.tip 35229734) (.fork 41948070 (.tip 41947830) (.tip 41948070))) (.fork 42013350 (.fork 41949990 (.tip 41949750) (.tip 41949990)) (.fork 42015270 (.tip 42013350) (.tip 42015270)))))) (.fork 67113958 (.fork 50370854 (.fork 50368694 (.fork 42472230 (.tip 42471990) (.fork 42537510 (.tip 42472230) (.tip 42537510))) (.fork 50368934 (.tip 50368694) (.fork 50370614 (.tip 50368934) (.tip 50370614)))) (.fork 50892854 (.fork 50434214 (.tip 50370854) (.fork 50436134 (.tip 50434214) (.tip 50436134))) (.fork 50958374 (.fork 50893094 (.tip 50892854) (.tip 50893094)) (.fork 67113718 (.tip 50958374) (.tip 67113718))))) (.fork 67147894 (.fork 67145974 (.fork 67115638 (.tip 67113958) (.fork 67115878 (.tip 67115638) (.tip 67115878))) (.fork 67146422 (.tip 67145974) (.fork 67146934 (.tip 67146422) (.tip 67146934)))) (.fork 67149094 (.fork 67148134 (.tip 67147894) (.fork 67148854 (.tip 67148134) (.tip 67148854))) (.fork 67181158 (.fork 67179238 (.tip 67149094) (.tip 67179238)) (.fork 67244726 (.tip 67181158) (.tip 67244726))))))) (.fork 67932214 (.fork 67670134 (.fork 67377718 (.fork 67279142 (.fork 67276982 (.tip 67246646) (.fork 67278902 (.tip 67276982) (.tip 67278902))) (.fork 67310246 (.tip 67279142) (.fork 67375798 (.tip 67310246) (.tip 67375798)))) (.fork 67410214 (.fork 67408054 (.tip 67377718) (.fork 67409974 (.tip 67408054) (.tip 67409974))) (.fork 67637878 (.fork 67441318 (.tip 67410214) (.tip 67441318)) (.fork 67638118 (.tip 67637878) (.tip 67638118))))) (.fork 67735654 (.fork 67671094 (.fork 67670374 (.tip 67670134) (.fork 67670582 (.tip 67670374) (.tip 67670582))) (.fork 67671334 (.tip 67671094) (.fork 67703398 (.tip 67671334) (.tip 67703398)))) (.fork 67801142 (.fork 67736614 (.tip 67735654) (.fork 67768886 (.tip 67736614) (.tip 67768886))) (.fork 67866662 (.fork 67801382 (.tip 67801142) (.tip 67801382)) (.fork 67899958 (.tip 67866662) (.tip 67899958)))))) (.fork 68260006 (.fork 68164390 (.fork 68162230 (.fork 67932454 (.tip 67932214) (.fork 67997734 (.tip 67932454) (.tip 67997734))) (.fork 68162470 (.tip 68162230) (.fork 68164150 (.tip 68162470) (.tip 68164150)))) (.fork 68196406 (.fork 68194486 (.tip 68164390) (.fork 68194726 (.tip 68194486) (.tip 68194726))) (.fork 68227750 (.fork 68196646 (.tip 68196406) (.tip 68196646)) (.fork 68229670 (.tip 68227750) (.tip 68229670))))) (.fork 68751910 (.fork 68686630 (.fork 68261926 (.tip 68260006) (.fork 68686390 (.tip 68261926) (.tip 68686390))) (.fork 68718646 (.tip 68686630) (.fork 68718886 (.tip 68718646) (.tip 68718886)))) (.fork 75502502 (.fork 68784166 (.tip 68751910) (.fork 75502262 (.tip 68784166) (.tip 75502262))) (.fork 75504422 (.fork 75504182 (.tip 75502502) (.tip 75504182)) (.fork 75567782 (.tip 75504422) (.tip 75567782)))))))) (.fork 268440550 (.fork 135303350 (.fork 134222582 (.fork 83925046 (.fork 76091942 (.fork 76026422 (.tip 75569702) (.fork 76026662 (.tip 76026422) (.tip 76026662))) (.fork 83923126 (.tip 76091942) (.fork 83923366 (.tip 83923126) (.tip 83923366)))) (.fork 83990566 (.fork 83925286 (.tip 83925046) (.fork 83988646 (.tip 83925286) (.tip 83988646))) (.fork 84447526 (.fork 84447286 (.tip 83990566) (.tip 84447286)) (.fork 84512806 (.tip 84447526) (.tip 84512806))))) (.fork 134746742 (.fork 134224742 (.fork 134222822 (.tip 134222582) (.fork 134224502 (.tip 134222822) (.tip 134224502))) (.fork 134288102 (.tip 134224742) (.fork 134290022 (.tip 134288102) (.tip 134290022)))) (.fork 135271094 (.fork 134746982 (.tip 134746742) (.fork 134812262 (.tip 134746982) (.tip 134812262))) (.fork 135273014 (.fork 135271334 (.tip 135271094) (.tip 135271334)) (.fork 135273254 (.tip 135273014) (.tip 135273254)))))) (.fork 135893030 (.fork 135368870 (.fork 135305510 (.fork 135303590 (.tip 135303350) (.fork 135305270 (.tip 135303590) (.tip 135305270))) (.fork 135336614 (.tip 135305510) (.fork 135338534 (.tip 135336614) (.tip 135338534)))) (.fork 135795494 (.fork 135370790 (.tip 135368870) (.fork 135795254 (.tip 135370790) (.tip 135795254))) (.fork 135827750 (.fork 135827510 (.tip 135795494) (.tip 135827510)) (.fork 135860774 (.tip 135827750) (.tip 135860774))))) (.fork 151031990 (.fork 142676646 (.fork 142611126 (.tip 135893030) (.fork 142613046 (.tip 142611126) (.tip 142613046))) (.fork 143135286 (.tip 142676646) (.fork 143200806 (.tip 143135286) (.tip 143200806)))) (.fork 151556150 (.fork 151033910 (.tip 151031990) (.fork 151034150 (.tip 151033910) (.tip 151034150))) (.fork 151621670 (.fork 151556390 (.tip 151556150) (.tip 151556390)) (.fork 268440310 (.tip 151621670) (.tip 268440310))))))) (.fork 268964710 (.fork 268571318 (.fork 268474486 (.fork 268472566 (.fork 268442230 (.tip 268440550) (.fork 268442470 (.tip 268442230) (.tip 268442470))) (.fork 268473014 (.tip 268472566) (.fork 268473526 (.tip 268473014) (.tip 268473526)))) (.fork 268475446 (.fork 268474726 (.tip 268474486) (.fork 268474934 (.tip 268474726) (.tip 268474934))) (.fork 268505830 (.fork 268475686 (.tip 268475446) (.tip 268475686)) (.fork 268507750 (.tip 268505830) (.tip 268507750))))) (.fork 268702390 (.fork 268605494 (.fork 268573238 (.tip 268571318) (.fork 268603574 (.tip 268573238) (.tip 268603574))) (.fork 268605734 (.tip 268605494) (.fork 268636838 (.tip 268605734) (.tip 268636838)))) (.fork 268736566 (.fork 268704310 (.tip 268702390) (.fork 268734646 (.tip 268704310) (.tip 268734646))) (.fork 268767910 (.fork 268736806 (.tip 268736566) (.tip 268736806)) (.fork 268964470 (.tip 268767910) (.tip 268964470)))))) (.fork 269160998 (.fork 269029990 (.fork 268997174 (.fork 268996726 (.tip 268964710) (.fork 268996966 (.tip 268996726) (.tip 268996966))) (.fork 268997686 (.tip 268997174) (.fork 268997926 (.tip 268997686) (.tip 268997926)))) (.fork 269063206 (.fork 269062246 (.tip 269029990) (.fork 269062694 (.tip 269062246) (.tip 269062694))) (.fork 269127734 (.fork 269095478 (.tip 269063206) (.tip 269095478)) (.fork 269127974 (.tip 269127734) (.tip 269127974))))) (.fork 269324326 (.fork 269258806 (.fork 269193254 (.tip 269160998) (.fork 269226550 (.tip 269193254) (.tip 269226550))) (.fork 269259046 (.tip 269258806) (.fork 269292070 (.tip 269259046) (.tip 269292070)))) (.fork 269490742 (.fork 269488822 (.tip 269324326) (.fork 269489062 (.tip 269488822) (.tip 269489062))) (.fork 269521078 (.fork 269490982 (.tip 269490742) (.tip 269490982)) (.fork 269521318 (.tip 269521078) (.tip 269521318)))))))))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem good33 : block33.vals = (chunk8201_33 ++ chunk8201_34 ++ chunk8201_35 ++ chunk8201_36 ++ chunk8201_37 ++ chunk8201_38 ++ chunk8201_39 ++ chunk8201_40).map Prod.fst := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def block41 : Keys := (.fork 536943670 (.fork 536878514 (.fork 285839398 (.fork 276830774 (.fork 270013222 (.fork 269556262 (.fork 269523238 (.tip 269522998) (.fork 269554342 (.tip 269523238) (.tip 269554342))) (.fork 269588518 (.fork 269586598 (.tip 269556262) (.tip 269586598)) (.fork 270012982 (.tip 269588518) (.tip 270012982)))) (.fork 270078502 (.fork 270045238 (.tip 270013222) (.fork 270045478 (.tip 270045238) (.tip 270045478))) (.fork 276828854 (.fork 270110758 (.tip 270078502) (.tip 270110758)) (.fork 276829094 (.tip 276828854) (.tip 276829094))))) (.fork 285249718 (.fork 276896294 (.fork 276831014 (.tip 276830774) (.fork 276894374 (.tip 276831014) (.tip 276894374))) (.fork 277353254 (.fork 277353014 (.tip 276896294) (.tip 277353014)) (.fork 277418534 (.tip 277353254) (.tip 277418534)))) (.fork 285315238 (.fork 285251638 (.fork 285249958 (.tip 285249718) (.tip 285249958)) (.fork 285251878 (.tip 285251638) (.tip 285251878))) (.fork 285773878 (.fork 285317158 (.tip 285315238) (.tip 285317158)) (.fork 285774118 (.tip 285773878) (.tip 285774118)))))) (.fork 536877302 (.fork 536875510 (.fork 536873846 (.fork 536871926 (.tip 285839398) (.fork 536872694 (.tip 536871926) (.tip 536872694))) (.fork 536873972 (.fork 536873970 (.tip 536873846) (.tip 536873970)) (.fork 536874614 (.tip 536873972) (.tip 536874614)))) (.fork 536876006 (.fork 536875766 (.tip 536875510) (.fork 536875958 (.tip 536875766) (.tip 536875958))) (.fork 536876470 (.fork 536876278 (.tip 536876006) (.tip 536876278)) (.fork 536876518 (.tip 536876470) (.tip 536876518))))) (.fork 536877926 (.fork 536877554 (.fork 536877430 (.tip 536877302) (.fork 536877542 (.tip 536877430) (.tip 536877542))) (.fork 536877686 (.fork 536877556 (.tip 536877554) (.tip 536877556)) (.fork 536877750 (.tip 536877686) (.tip 536877750)))) (.fork 536878262 (.fork 536878004 (.fork 536878002 (.tip 536877926) (.tip 536878002)) (.fork 536878198 (.tip 536878004) (.tip 536878198))) (.fork 536878438 (.fork 536878390 (.tip 536878262) (.tip 536878390)) (.fork 536878502 (.tip 536878438) (.tip 536878502))))))) (.fork 536910934 (.fork 536894758 (.fork 536892086 (.fork 536889974 (.fork 536878516 (.tip 536878514) (.fork 536888054 (.tip 536878516) (.tip 536888054))) (.fork 536891638 (.fork 536890214 (.tip 536889974) (.tip 536890214)) (.fork 536891878 (.tip 536891638) (.tip 536891878)))) (.fork 536893558 (.fork 536892598 (.tip 536892086) (.fork 536892838 (.tip 536892598) (.tip 536892838))) (.fork 536894006 (.fork 536893798 (.tip 536893558) (.tip 536893798)) (.fork 536894518 (.tip 536894006) (.tip 536894518))))) (.fork 536910134 (.fork 536908246 (.fork 536908022 (.tip 536894758) (.fork 536908214 (.tip 536908022) (.tip 536908214))) (.fork 536909014 (.fork 536908982 (.tip 536908246) (.tip 536908982)) (.fork 536909942 (.tip 536909014) (.tip 536909942)))) (.fork 536910260 (.fork 536910182 (.fork 536910166 (.tip 536910134) (.tip 536910166)) (.fork 536910258 (.tip 536910182) (.tip 536910258))) (.fork 536910292 (.fork 536910290 (.tip 536910260) (.tip 536910290)) (.fork 536910902 (.tip 536910292) (.tip 536910902)))))) (.fork 536941750 (.fork 536926534 (.fork 536924374 (.fork 536911142 (.tip 536910934) (.fork 536924342 (.tip 536911142) (.tip 536924342))) (.fork 536926294 (.fork 536926262 (.tip 536924374) (.tip 536926262)) (.fork 536926502 (.tip 536926294) (.tip 536926502)))) (.fork 536940790 (.fork 536939126 (.fork 536937206 (.tip 536926534) (.tip 536937206)) (.fork 536939366 (.tip 536939126) (.tip 536939366))) (.fork 536941238 (.fork 536941030 (.tip 536940790) (.tip 536941030)) (.fork 536941286 (.tip 536941238) (.tip 536941286))))) (.fork 536942950 (.fork 536942710 (.fork 536941798 (.tip 536941750) (.fork 536941990 (.tip 536941798) (.tip 536941990))) (.fork 536942834 (.fork 536942822 (.tip 536942710) (.tip 536942822)) (.fork 536942836 (.tip 536942834) (.tip 536942836)))) (.fork 536943206 (.fork 536943076 (.fork 536943074 (.tip 536942950) (.tip 536943074)) (.fork 536943158 (.tip 536943076) (.tip 536943158))) (.fork 536943282 (.fork 536943270 (.tip 536943206) (.tip 536943270)) (.fork 536943284 (.tip 536943282) (.tip 536943284)))))))) (.fork 537068214 (.fork 537007286 (.fork 536973526 (.fork 536944036 (.fork 536943794 (.fork 536943718 (.tip 536943670) (.fork 536943782 (.tip 536943718) (.tip 536943782))) (.fork 536943910 (.fork 536943796 (.tip 536943794) (.tip 536943796)) (.fork 536944034 (.tip 536943910) (.tip 536944034)))) (.fork 536958118 (.fork 536957158 (.tip 536944036) (.fork 536957606 (.tip 536957158) (.tip 536957606))) (.fork 536960038 (.fork 536959078 (.tip 536958118) (.tip 536959078)) (.fork 536973494 (.tip 536960038) (.tip 536973494))))) (.fork 537004662 (.fork 536975654 (.fork 536975414 (.tip 536973526) (.fork 536975446 (.tip 536975414) (.tip 536975446))) (.fork 537002742 (.fork 536975686 (.tip 536975654) (.tip 536975686)) (.fork 537002934 (.tip 537002742) (.tip 537002934)))) (.fork 537006326 (.fork 537004978 (.fork 537004902 (.tip 537004662) (.tip 537004902)) (.fork 537004980 (.tip 537004978) (.tip 537004980))) (.fork 537006566 (.fork 537006518 (.tip 537006326) (.tip 537006518)) (.fork 537006774 (.tip 537006566) (.tip 537006774)))))) (.fork 537022646 (.fork 537008562 (.fork 537008310 (.fork 537007526 (.tip 537007286) (.fork 537008246 (.tip 537007526) (.tip 537008246))) (.fork 537008486 (.fork 537008438 (.tip 537008310) (.tip 537008438)) (.fork 537008550 (.tip 537008486) (.tip 537008550)))) (.fork 537009206 (.fork 537008564 (.tip 537008562) (.fork 537008694 (.tip 537008564) (.tip 537008694))) (.fork 537019062 (.fork 537009446 (.tip 537009206) (.tip 537009446)) (.fork 537020982 (.tip 537019062) (.tip 537020982))))) (.fork 537040950 (.fork 537024806 (.fork 537022886 (.tip 537022646) (.fork 537024566 (.tip 537022886) (.tip 537024566))) (.fork 537039062 (.fork 537039030 (.tip 537024806) (.tip 537039030)) (.fork 537039254 (.tip 537039062) (.tip 537039254)))) (.fork 537041298 (.fork 537041190 (.fork 537040982 (.tip 537040950) (.tip 537040982)) (.fork 537041222 (.tip 537041190) (.tip 537041222))) (.fork 537055382 (.fork 537041300 (.tip 537041298) (.tip 537041300)) (.fork 537057302 (.tip 537055382) (.tip 537057302))))))) (.fork 537137846 (.fork 537074084 (.fork 537073718 (.fork 537071846 (.fork 537070134 (.tip 537068214) (.fork 537071798 (.tip 537070134) (.tip 537071798))) (.fork 537072294 (.fork 537072038 (.tip 537071846) (.tip 537072038)) (.fork 537072806 (.tip 537072294) (.tip 537072806)))) (.fork 537073842 (.fork 537073766 (.tip 537073718) (.fork 537073830 (.tip 537073766) (.tip 537073830))) (.fork 537073958 (.fork 537073844 (.tip 537073842) (.tip 537073844)) (.fork 537074082 (.tip 537073958) (.tip 537074082))))) (.fork 537134006 (.fork 537090086 (.fork 537074726 (.tip 537074084) (.fork 537088166 (.tip 537074726) (.tip 537088166))) (.fork 537106454 (.fork 537104534 (.tip 537090086) (.tip 537104534)) (.fork 537133814 (.tip 537106454) (.tip 537133814)))) (.fork 537136052 (.fork 537135974 (.fork 537135734 (.tip 537134006) (.tip 537135734)) (.fork 537136050 (.tip 537135974) (.tip 537136050))) (.fork 537137590 (.fork 537137398 (.tip 537136052) (.tip 537137398)) (.fork 537137638 (.tip 537137590) (.tip 537137638)))))) (.fork 537153718 (.fork 537139622 (.fork 537139318 (.fork 537138358 (.tip 537137846) (.fork 537138598 (.tip 537138358) (.tip 537138598))) (.fork 537139510 (.fork 537139382 (.tip 537139318) (.tip 537139382)) (.fork 537139558 (.tip 537139510) (.tip 537139558)))) (.fork 537140278 (.fork 537139636 (.fork 537139634 (.tip 537139622) (.tip 537139634)) (.fork 537139766 (.tip 537139636) (.tip 537139766))) (.fork 537150134 (.fork 537140518 (.tip 537140278) (.tip 537140518)) (.fork 537152054 (.tip 537150134) (.tip 537152054))))) (.fork 537172022 (.fork 537155878 (.fork 537153958 (.tip 537153718) (.fork 537155638 (.tip 537153958) (.tip 537155638))) (.fork 537170134 (.fork 537170102 (.tip 537155878) (.tip 537170102)) (.fork 537170326 (.tip 537170134) (.tip 537170326)))) (.fork 537172370 (.fork 537172262 (.fork 537172054 (.tip 537172022) (.tip 537172054)) (.fork 537172294 (.tip 537172262) (.tip 537172294))) (.fork 537186454 (.fork 537172372 (.tip 537172370) (.tip 537172372)) (.fork 537188374 (.tip 537186454) (.tip 537188374)))))))))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem good41 : block41.vals = (chunk8201_41 ++ chunk8201_42 ++ chunk8201_43 ++ chunk8201_44 ++ chunk8201_45 ++ chunk8201_46 ++ chunk8201_47 ++ chunk8201_48 ++ chunk8201_49).map Prod.fst := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def block50 : Keys := (.fork 537465076 (.fork 537400742 (.fork 537301142 (.fork 537205154 (.fork 537203878 (.fork 537202918 (.fork 537201206 (.tip 537199286) (.fork 537202870 (.tip 537201206) (.tip 537202870))) (.fork 537203110 (.tip 537202918) (.fork 537203366 (.tip 537203110) (.tip 537203366)))) (.fork 537204902 (.fork 537204790 (.tip 537203878) (.fork 537204838 (.tip 537204790) (.tip 537204838))) (.fork 537204916 (.fork 537204914 (.tip 537204902) (.tip 537204914)) (.fork 537205030 (.tip 537204916) (.tip 537205030))))) (.fork 537237526 (.fork 537219238 (.fork 537205156 (.tip 537205154) (.fork 537205798 (.tip 537205156) (.tip 537205798))) (.fork 537221158 (.tip 537219238) (.fork 537235606 (.tip 537221158) (.tip 537235606)))) (.fork 537268406 (.fork 537264822 (.tip 537237526) (.fork 537266742 (.tip 537264822) (.tip 537266742))) (.fork 537270326 (.fork 537268646 (.tip 537268406) (.tip 537268646)) (.fork 537270566 (.tip 537270326) (.tip 537270566)))))) (.fork 537399782 (.fork 537396212 (.fork 537335846 (.fork 537303062 (.tip 537301142) (.fork 537333926 (.tip 537303062) (.tip 537333926))) (.fork 537396086 (.tip 537335846) (.fork 537396210 (.tip 537396086) (.tip 537396210)))) (.fork 537398130 (.fork 537396854 (.tip 537396212) (.fork 537397878 (.tip 537396854) (.tip 537397878))) (.fork 537399542 (.fork 537398132 (.tip 537398130) (.tip 537398132)) (.fork 537399670 (.tip 537399542) (.tip 537399670))))) (.fork 537400166 (.fork 537399926 (.fork 537399794 (.tip 537399782) (.fork 537399796 (.tip 537399794) (.tip 537399796))) (.fork 537399990 (.tip 537399926) (.fork 537400118 (.tip 537399990) (.tip 537400118)))) (.fork 537400438 (.fork 537400242 (.tip 537400166) (.fork 537400244 (.tip 537400242) (.tip 537400244))) (.fork 537400630 (.fork 537400502 (.tip 537400438) (.tip 537400502)) (.fork 537400678 (.tip 537400630) (.tip 537400678))))))) (.fork 537432532 (.fork 537412454 (.fork 537401716 (.fork 537401462 (.fork 537400754 (.tip 537400742) (.fork 537400756 (.tip 537400754) (.tip 537400756))) (.fork 537401702 (.tip 537401462) (.fork 537401714 (.tip 537401702) (.tip 537401714)))) (.fork 537402662 (.fork 537401910 (.tip 537401716) (.fork 537402422 (.tip 537401910) (.tip 537402422))) (.fork 537402676 (.fork 537402674 (.tip 537402662) (.tip 537402674)) (.fork 537412214 (.tip 537402676) (.tip 537412214))))) (.fork 537432182 (.fork 537416246 (.fork 537415798 (.tip 537412454) (.fork 537416038 (.tip 537415798) (.tip 537416038))) (.fork 537416758 (.tip 537416246) (.fork 537416998 (.tip 537416758) (.tip 537416998)))) (.fork 537432422 (.fork 537432374 (.tip 537432182) (.fork 537432406 (.tip 537432374) (.tip 537432406))) (.fork 537432500 (.fork 537432498 (.tip 537432422) (.tip 537432498)) (.fork 537432530 (.tip 537432500) (.tip 537432530)))))) (.fork 537448774 (.fork 537434418 (.fork 537433382 (.fork 537433142 (.tip 537432532) (.fork 537433174 (.tip 537433142) (.tip 537433174))) (.fork 537434166 (.tip 537433382) (.fork 537434198 (.tip 537434166) (.tip 537434198)))) (.fork 537434452 (.fork 537434420 (.tip 537434418) (.fork 537434450 (.tip 537434420) (.tip 537434450))) (.fork 537448534 (.fork 537448502 (.tip 537434452) (.tip 537448502)) (.fork 537448742 (.tip 537448534) (.tip 537448742))))) (.fork 537463410 (.fork 537461492 (.fork 537461366 (.tip 537448774) (.fork 537461490 (.tip 537461366) (.tip 537461490))) (.fork 537461606 (.tip 537461492) (.fork 537462374 (.tip 537461606) (.tip 537462374)))) (.fork 537463652 (.fork 537463412 (.tip 537463410) (.fork 537463650 (.tip 537463412) (.tip 537463650))) (.fork 537465062 (.fork 537464950 (.tip 537463652) (.tip 537464950)) (.fork 537465074 (.tip 537465062) (.tip 537465074)))))))) (.fork 537514022 (.fork 537467956 (.fork 537466036 (.fork 537465510 (.fork 537465316 (.fork 537465190 (.tip 537465076) (.fork 537465314 (.tip 537465190) (.tip 537465314))) (.fork 537465398 (.tip 537465316) (.fork 537465446 (.tip 537465398) (.tip 537465446)))) (.fork 537465910 (.fork 537465522 (.tip 537465510) (.fork 537465524 (.tip 537465522) (.tip 537465524))) (.fork 537466022 (.fork 537465958 (.tip 537465910) (.tip 537465958)) (.fork 537466034 (.tip 537466022) (.tip 537466034))))) (.fork 537466996 (.fork 537466276 (.fork 537466150 (.tip 537466036) (.fork 537466274 (.tip 537466150) (.tip 537466274))) (.fork 537466982 (.tip 537466276) (.fork 537466994 (.tip 537466982) (.tip 537466994)))) (.fork 537467442 (.fork 537467234 (.tip 537466996) (.fork 537467236 (.tip 537467234) (.tip 537467236))) (.fork 537467942 (.fork 537467444 (.tip 537467442) (.tip 537467444)) (.fork 537467954 (.tip 537467942) (.tip 537467954)))))) (.fork 537497812 (.fork 537482278 (.fork 537477734 (.fork 537468194 (.tip 537467956) (.fork 537468196 (.tip 537468194) (.tip 537468196))) (.fork 537481318 (.tip 537477734) (.fork 537481766 (.tip 537481318) (.tip 537481766)))) (.fork 537497702 (.fork 537497654 (.tip 537482278) (.fork 537497686 (.tip 537497654) (.tip 537497686))) (.fork 537497780 (.fork 537497778 (.tip 537497702) (.tip 537497778)) (.fork 537497810 (.tip 537497780) (.tip 537497810))))) (.fork 537499700 (.fork 537498662 (.fork 537497894 (.tip 537497812) (.fork 537497926 (.tip 537497894) (.tip 537497926))) (.fork 537498694 (.tip 537498662) (.fork 537499698 (.tip 537498694) (.tip 537499698)))) (.fork 537499938 (.fork 537499730 (.tip 537499700) (.fork 537499732 (.tip 537499730) (.tip 537499732))) (.fork 537499970 (.fork 537499940 (.tip 537499938) (.tip 537499940)) (.fork 537499972 (.tip 537499970) (.tip 537499972))))))) (.fork 537563414 (.fork 537530804 (.fork 537527220 (.fork 537527094 (.fork 537514054 (.tip 537514022) (.fork 537526902 (.tip 537514054) (.tip 537526902))) (.fork 537527142 (.tip 537527094) (.fork 537527218 (.tip 537527142) (.tip 537527218)))) (.fork 537530678 (.fork 537530486 (.tip 537527220) (.fork 537530550 (.tip 537530486) (.tip 537530550))) (.fork 537530790 (.fork 537530726 (.tip 537530678) (.tip 537530726)) (.fork 537530802 (.tip 537530790) (.tip 537530802))))) (.fork 537532722 (.fork 537531686 (.fork 537530934 (.tip 537530804) (.fork 537531446 (.tip 537530934) (.tip 537531446))) (.fork 537532470 (.tip 537531686) (.fork 537532710 (.tip 537532470) (.tip 537532710)))) (.fork 537546806 (.fork 537532724 (.tip 537532722) (.fork 537543222 (.tip 537532724) (.tip 537543222))) (.fork 537563190 (.fork 537547046 (.tip 537546806) (.tip 537547046)) (.fork 537563222 (.tip 537563190) (.tip 537563222)))))) (.fork 537596006 (.fork 537592374 (.fork 537563538 (.fork 537563430 (.tip 537563414) (.fork 537563462 (.tip 537563430) (.tip 537563462))) (.fork 537563540 (.tip 537563538) (.fork 537579542 (.tip 537563540) (.tip 537579542)))) (.fork 537592500 (.fork 537592422 (.tip 537592374) (.fork 537592498 (.tip 537592422) (.tip 537592498))) (.fork 537594420 (.fork 537594418 (.tip 537592500) (.tip 537594418)) (.fork 537595958 (.tip 537594420) (.tip 537595958))))) (.fork 537596324 (.fork 537596084 (.fork 537596070 (.tip 537596006) (.fork 537596082 (.tip 537596070) (.tip 537596082))) (.fork 537596198 (.tip 537596084) (.fork 537596322 (.tip 537596198) (.tip 537596322)))) (.fork 537597990 (.fork 537596454 (.tip 537596324) (.fork 537596966 (.tip 537596454) (.tip 537596966))) (.fork 537598004 (.fork 537598002 (.tip 537597990) (.tip 537598002)) (.fork 537598242 (.tip 537598004) (.tip 537598242)))))))))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem good50 : block50.vals = (chunk8201_50 ++ chunk8201_51 ++ chunk8201_52 ++ chunk8201_53 ++ chunk8201_54 ++ chunk8201_55 ++ chunk8201_56 ++ chunk8201_57).map Prod.fst := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def block58 : Keys := (.fork 537956758 (.fork 537729074 (.fork 537663796 (.fork 537658290 (.fork 537628820 (.fork 537628694 (.fork 537608742 (.tip 537598244) (.fork 537612326 (.tip 537608742) (.tip 537612326))) (.fork 537628742 (.fork 537628710 (.tip 537628694) (.tip 537628710)) (.fork 537628818 (.tip 537628742) (.tip 537628818)))) (.fork 537645062 (.fork 537630738 (.tip 537628820) (.fork 537630740 (.tip 537630738) (.tip 537630740))) (.fork 537658166 (.fork 537657974 (.tip 537645062) (.tip 537657974)) (.fork 537658214 (.tip 537658166) (.tip 537658214))))) (.fork 537661874 (.fork 537661622 (.fork 537658292 (.tip 537658290) (.fork 537661558 (.tip 537658292) (.tip 537661558))) (.fork 537661798 (.fork 537661750 (.tip 537661622) (.tip 537661750)) (.fork 537661862 (.tip 537661798) (.tip 537661862)))) (.fork 537662758 (.fork 537662006 (.fork 537661876 (.tip 537661874) (.tip 537661876)) (.fork 537662518 (.tip 537662006) (.tip 537662518))) (.fork 537663782 (.fork 537663542 (.tip 537662758) (.tip 537663542)) (.fork 537663794 (.tip 537663782) (.tip 537663794)))))) (.fork 537723570 (.fork 537694502 (.fork 537678118 (.fork 537674294 (.tip 537663796) (.fork 537677878 (.tip 537674294) (.tip 537677878))) (.fork 537694294 (.fork 537694262 (.tip 537678118) (.tip 537694262)) (.fork 537694486 (.tip 537694294) (.tip 537694486)))) (.fork 537694612 (.fork 537694534 (.tip 537694502) (.fork 537694610 (.tip 537694534) (.tip 537694610))) (.fork 537723446 (.fork 537710614 (.tip 537694612) (.tip 537710614)) (.fork 537723494 (.tip 537723446) (.tip 537723494))))) (.fork 537727154 (.fork 537725492 (.fork 537723572 (.tip 537723570) (.fork 537725490 (.tip 537723572) (.tip 537725490))) (.fork 537727078 (.fork 537727030 (.tip 537725492) (.tip 537727030)) (.fork 537727142 (.tip 537727078) (.tip 537727142)))) (.fork 537727396 (.fork 537727270 (.fork 537727156 (.tip 537727154) (.tip 537727156)) (.fork 537727394 (.tip 537727270) (.tip 537727394))) (.fork 537728038 (.fork 537727526 (.tip 537727396) (.tip 537727526)) (.fork 537729062 (.tip 537728038) (.tip 537729062))))))) (.fork 537922482 (.fork 537788982 (.fork 537759782 (.fork 537729316 (.fork 537729076 (.tip 537729074) (.fork 537729314 (.tip 537729076) (.tip 537729314))) (.fork 537743398 (.fork 537739814 (.tip 537729316) (.tip 537739814)) (.fork 537759766 (.tip 537743398) (.tip 537759766)))) (.fork 537759892 (.fork 537759814 (.tip 537759782) (.fork 537759890 (.tip 537759814) (.tip 537759890))) (.fork 537761812 (.fork 537761810 (.tip 537759892) (.tip 537761810)) (.fork 537776134 (.tip 537761812) (.tip 537776134))))) (.fork 537920246 (.fork 537825302 (.fork 537792566 (.tip 537788982) (.fork 537792806 (.tip 537792566) (.tip 537792806))) (.fork 537858086 (.fork 537854502 (.tip 537825302) (.tip 537854502)) (.fork 537890822 (.tip 537858086) (.tip 537890822)))) (.fork 537922230 (.fork 537920486 (.fork 537920438 (.tip 537920246) (.tip 537920438)) (.fork 537922166 (.tip 537920486) (.tip 537922166))) (.fork 537922406 (.fork 537922358 (.tip 537922230) (.tip 537922358)) (.fork 537922470 (.tip 537922406) (.tip 537922470)))))) (.fork 537926068 (.fork 537924790 (.fork 537924022 (.fork 537922484 (.tip 537922482) (.fork 537923830 (.tip 537922484) (.tip 537923830))) (.fork 537924278 (.fork 537924070 (.tip 537924022) (.tip 537924070)) (.fork 537924518 (.tip 537924278) (.tip 537924518)))) (.fork 537925942 (.fork 537925750 (.fork 537925030 (.tip 537924790) (.tip 537925030)) (.fork 537925814 (.tip 537925750) (.tip 537925814))) (.fork 537926054 (.fork 537925990 (.tip 537925942) (.tip 537925990)) (.fork 537926066 (.tip 537926054) (.tip 537926066))))) (.fork 537938486 (.fork 537926710 (.fork 537926198 (.tip 537926068) (.fork 537926438 (.tip 537926198) (.tip 537926438))) (.fork 537936566 (.fork 537926950 (.tip 537926710) (.tip 537926950)) (.fork 537936806 (.tip 537936566) (.tip 537936806)))) (.fork 537942070 (.fork 537940150 (.fork 537938726 (.tip 537938486) (.tip 537938726)) (.fork 537940390 (.tip 537940150) (.tip 537940390))) (.fork 537956534 (.fork 537942310 (.tip 537942070) (.tip 537942310)) (.fork 537956566 (.tip 537956534) (.tip 537956566)))))))) (.fork 538024324 (.fork 537989542 (.fork 537974806 (.fork 537958694 (.fork 537958454 (.fork 537956774 (.tip 537956758) (.fork 537956806 (.tip 537956774) (.tip 537956806))) (.fork 537958550 (.fork 537958486 (.tip 537958454) (.tip 537958486)) (.fork 537958678 (.tip 537958550) (.tip 537958678)))) (.fork 537958802 (.fork 537958726 (.tip 537958694) (.fork 537958790 (.tip 537958726) (.tip 537958790))) (.fork 537972886 (.fork 537958804 (.tip 537958802) (.tip 537958804)) (.fork 537973126 (.tip 537972886) (.tip 537973126))))) (.fork 537987750 (.fork 537985766 (.fork 537975046 (.tip 537974806) (.fork 537985718 (.tip 537975046) (.tip 537985718))) (.fork 537987638 (.fork 537985958 (.tip 537985766) (.tip 537985958)) (.fork 537987686 (.tip 537987638) (.tip 537987686)))) (.fork 537988002 (.fork 537987764 (.fork 537987762 (.tip 537987750) (.tip 537987762)) (.fork 537987878 (.tip 537987764) (.tip 537987878))) (.fork 537989302 (.fork 537988004 (.tip 537988002) (.tip 537988004)) (.fork 537989350 (.tip 537989302) (.tip 537989350)))))) (.fork 538004006 (.fork 537991348 (.fork 537991222 (.fork 537989798 (.tip 537989542) (.fork 537990310 (.tip 537989798) (.tip 537990310))) (.fork 537991334 (.fork 537991270 (.tip 537991222) (.tip 537991270)) (.fork 537991346 (.tip 537991334) (.tip 537991346)))) (.fork 537991588 (.fork 537991462 (.tip 537991348) (.fork 537991586 (.tip 537991462) (.tip 537991586))) (.fork 537992230 (.fork 537991718 (.tip 537991588) (.tip 537991718)) (.fork 538002086 (.tip 537992230) (.tip 538002086))))) (.fork 538023958 (.fork 538022038 (.fork 538005670 (.tip 538004006) (.fork 538007590 (.tip 538005670) (.tip 538007590))) (.fork 538022086 (.fork 538022054 (.tip 538022038) (.tip 538022054)) (.fork 538022278 (.tip 538022086) (.tip 538022278)))) (.fork 538024082 (.fork 538024006 (.fork 538023974 (.tip 538023958) (.tip 538023974)) (.fork 538024070 (.tip 538024006) (.tip 538024070))) (.fork 538024198 (.fork 538024084 (.tip 538024082) (.tip 538024084)) (.fork 538024322 (.tip 538024198) (.tip 538024322))))))) (.fork 538218646 (.fork 538089734 (.fork 538054838 (.fork 538051254 (.fork 538038406 (.tip 538024324) (.fork 538040326 (.tip 538038406) (.tip 538040326))) (.fork 538053174 (.fork 538051494 (.tip 538051254) (.tip 538051494)) (.fork 538053414 (.tip 538053174) (.tip 538053414)))) (.fork 538056998 (.fork 538055078 (.tip 538054838) (.fork 538056758 (.tip 538055078) (.tip 538056758))) (.fork 538087814 (.fork 538087574 (.tip 538056998) (.tip 538087574)) (.fork 538089494 (.tip 538087814) (.tip 538089494))))) (.fork 538182326 (.fork 538120358 (.fork 538116774 (.tip 538089734) (.fork 538118694 (.tip 538116774) (.tip 538118694))) (.fork 538153094 (.fork 538122278 (.tip 538120358) (.tip 538122278)) (.fork 538155014 (.tip 538153094) (.tip 538155014)))) (.fork 538185910 (.fork 538184246 (.fork 538182566 (.tip 538182326) (.tip 538182566)) (.fork 538184486 (.tip 538184246) (.tip 538184486))) (.fork 538187830 (.fork 538186150 (.tip 538185910) (.tip 538186150)) (.fork 538188070 (.tip 538187830) (.tip 538188070)))))) (.fork 538444722 (.fork 538253350 (.fork 538220806 (.fork 538218886 (.tip 538218646) (.fork 538220566 (.tip 538218886) (.tip 538220566))) (.fork 538249766 (.fork 538247846 (.tip 538220806) (.tip 538247846)) (.fork 538251430 (.tip 538249766) (.tip 538251430)))) (.fork 538444470 (.fork 538286086 (.fork 538284166 (.tip 538253350) (.tip 538284166)) (.fork 538444406 (.tip 538286086) (.tip 538444406))) (.fork 538444646 (.fork 538444598 (.tip 538444470) (.tip 538444598)) (.fork 538444710 (.tip 538444646) (.tip 538444710))))) (.fork 538448054 (.fork 538446630 (.fork 538444724 (.tip 538444722) (.fork 538446390 (.tip 538444724) (.tip 538446390))) (.fork 538446644 (.fork 538446642 (.tip 538446630) (.tip 538446642)) (.fork 538447990 (.tip 538446644) (.tip 538447990)))) (.fork 538448306 (.fork 538448230 (.fork 538448182 (.tip 538448054) (.tip 538448182)) (.fork 538448294 (.tip 538448230) (.tip 538448294))) (.fork 538448438 (.fork 538448308 (.tip 538448306) (.tip 538448308)) (.fork 538448678 (.tip 538448438) (.tip 538448678)))))))))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem good58 : block58.vals = (chunk8201_58 ++ chunk8201_59 ++ chunk8201_60 ++ chunk8201_61 ++ chunk8201_62 ++ chunk8201_63 ++ chunk8201_64 ++ chunk8201_65 ++ chunk8201_66).map Prod.fst := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def block67 : Keys := (.fork 539007062 (.fork 538515748 (.fork 538509926 (.fork 538480918 (.fork 538460726 (.fork 538450214 (.fork 538449190 (.tip 538448950) (.fork 538449974 (.tip 538449190) (.tip 538449974))) (.fork 538450226 (.tip 538450214) (.fork 538450228 (.tip 538450226) (.tip 538450228)))) (.fork 538464550 (.fork 538460966 (.tip 538460726) (.fork 538464310 (.tip 538460966) (.tip 538464310))) (.fork 538480726 (.fork 538480694 (.tip 538464550) (.tip 538480694)) (.fork 538480790 (.tip 538480726) (.tip 538480790))))) (.fork 538482710 (.fork 538481030 (.fork 538480934 (.tip 538480918) (.fork 538480966 (.tip 538480934) (.tip 538480966))) (.fork 538481042 (.tip 538481030) (.fork 538481044 (.tip 538481042) (.tip 538481044)))) (.fork 538482964 (.fork 538482950 (.tip 538482710) (.fork 538482962 (.tip 538482950) (.tip 538482962))) (.fork 538497286 (.fork 538497046 (.tip 538482964) (.tip 538497046)) (.fork 538509878 (.tip 538497286) (.tip 538509878)))))) (.fork 538513510 (.fork 538510244 (.fork 538510004 (.fork 538509990 (.tip 538509926) (.fork 538510002 (.tip 538509990) (.tip 538510002))) (.fork 538510118 (.tip 538510004) (.fork 538510242 (.tip 538510118) (.tip 538510242)))) (.fork 538511924 (.fork 538511910 (.tip 538510244) (.fork 538511922 (.tip 538511910) (.tip 538511922))) (.fork 538512164 (.fork 538512162 (.tip 538511924) (.tip 538512162)) (.fork 538513462 (.tip 538512164) (.tip 538513462))))) (.fork 538513828 (.fork 538513588 (.fork 538513574 (.tip 538513510) (.fork 538513586 (.tip 538513574) (.tip 538513586))) (.fork 538513702 (.tip 538513588) (.fork 538513826 (.tip 538513702) (.tip 538513826)))) (.fork 538515494 (.fork 538513958 (.tip 538513828) (.fork 538514470 (.tip 538513958) (.tip 538514470))) (.fork 538515508 (.fork 538515506 (.tip 538515494) (.tip 538515506)) (.fork 538515746 (.tip 538515508) (.tip 538515746))))))) (.fork 538677254 (.fork 538548242 (.fork 538546310 (.fork 538546198 (.fork 538526246 (.tip 538515748) (.fork 538529830 (.tip 538526246) (.tip 538529830))) (.fork 538546214 (.tip 538546198) (.fork 538546246 (.tip 538546214) (.tip 538546246)))) (.fork 538546438 (.fork 538546322 (.tip 538546310) (.fork 538546324 (.tip 538546322) (.tip 538546324))) (.fork 538546564 (.fork 538546562 (.tip 538546438) (.tip 538546562)) (.fork 538548230 (.tip 538546564) (.tip 538548230))))) (.fork 538575654 (.fork 538548484 (.fork 538548244 (.tip 538548242) (.fork 538548482 (.tip 538548244) (.tip 538548482))) (.fork 538562566 (.tip 538548484) (.fork 538575414 (.tip 538562566) (.tip 538575414)))) (.fork 538611734 (.fork 538578998 (.tip 538575654) (.fork 538579238 (.tip 538578998) (.tip 538579238))) (.fork 538640934 (.fork 538611974 (.tip 538611734) (.tip 538611974)) (.fork 538644518 (.tip 538640934) (.tip 538644518)))))) (.fork 538972406 (.fork 538743046 (.fork 538710070 (.fork 538706486 (.tip 538677254) (.fork 538706726 (.tip 538706486) (.tip 538706726))) (.fork 538710310 (.tip 538710070) (.fork 538742806 (.tip 538710310) (.tip 538742806)))) (.fork 538808326 (.fork 538772006 (.tip 538743046) (.fork 538775590 (.tip 538772006) (.tip 538775590))) (.fork 538970742 (.fork 538968822 (.tip 538808326) (.tip 538968822)) (.fork 538970982 (.tip 538970742) (.tip 538970982))))) (.fork 538974566 (.fork 538973366 (.fork 538972646 (.tip 538972406) (.fork 538972854 (.tip 538972646) (.tip 538972854))) (.fork 538973606 (.tip 538973366) (.fork 538974326 (.tip 538973606) (.tip 538974326)))) (.fork 538975526 (.fork 538974774 (.tip 538974566) (.fork 538975286 (.tip 538974774) (.tip 538975286))) (.fork 539005142 (.fork 539005110 (.tip 538975526) (.tip 539005110)) (.fork 539007030 (.tip 539005142) (.tip 539007030)))))))) (.fork 539755062 (.fork 539300006 (.fork 539105574 (.fork 539039846 (.fork 539037926 (.fork 539007270 (.tip 539007062) (.fork 539007302 (.tip 539007270) (.tip 539007302))) (.fork 539038374 (.tip 539037926) (.fork 539038886 (.tip 539038374) (.tip 539038886)))) (.fork 539101750 (.fork 539040806 (.tip 539039846) (.fork 539099830 (.tip 539040806) (.tip 539099830))) (.fork 539103654 (.fork 539103414 (.tip 539101750) (.tip 539103414)) (.fork 539105334 (.tip 539103654) (.tip 539105334))))) (.fork 539232822 (.fork 539168934 (.fork 539136150 (.tip 539105574) (.fork 539138070 (.tip 539136150) (.tip 539138070))) (.fork 539170854 (.tip 539168934) (.fork 539230902 (.tip 539170854) (.tip 539230902)))) (.fork 539236406 (.fork 539234486 (.tip 539232822) (.fork 539234726 (.tip 539234486) (.tip 539234726))) (.fork 539267222 (.fork 539236646 (.tip 539236406) (.tip 539236646)) (.fork 539269142 (.tip 539267222) (.tip 539269142)))))) (.fork 539558502 (.fork 539497014 (.fork 539493222 (.fork 539301926 (.tip 539300006) (.fork 539492982 (.tip 539301926) (.tip 539492982))) (.fork 539496566 (.tip 539493222) (.fork 539496806 (.tip 539496566) (.tip 539496806)))) (.fork 539529270 (.fork 539497526 (.tip 539497014) (.fork 539497766 (.tip 539497526) (.tip 539497766))) (.fork 539529510 (.fork 539529302 (.tip 539529270) (.tip 539529302)) (.fork 539529542 (.tip 539529510) (.tip 539529542))))) (.fork 539623990 (.fork 539563046 (.fork 539562086 (.tip 539558502) (.fork 539562534 (.tip 539562086) (.tip 539562534))) (.fork 539594790 (.tip 539563046) (.fork 539594822 (.tip 539594790) (.tip 539594822)))) (.fork 539660310 (.fork 539627574 (.tip 539623990) (.fork 539627814 (.tip 539627574) (.tip 539627814))) (.fork 539693094 (.fork 539689510 (.tip 539660310) (.tip 539689510)) (.fork 539725830 (.tip 539693094) (.tip 539725830))))))) (.fork 540541734 (.fork 540022838 (.fork 539856902 (.fork 539791382 (.fork 539758646 (.tip 539755062) (.fork 539758886 (.tip 539758646) (.tip 539758886))) (.fork 539820582 (.tip 539791382) (.fork 539824166 (.tip 539820582) (.tip 539824166)))) (.fork 540019254 (.fork 540017334 (.tip 539856902) (.fork 540017574 (.tip 540017334) (.tip 540017574))) (.fork 540020918 (.fork 540019494 (.tip 540019254) (.tip 540019494)) (.fork 540021158 (.tip 540020918) (.tip 540021158))))) (.fork 540082854 (.fork 540053894 (.fork 540023078 (.tip 540022838) (.fork 540053654 (.tip 540023078) (.tip 540053654))) (.fork 540055574 (.tip 540053894) (.fork 540055814 (.tip 540055574) (.tip 540055814)))) (.fork 540088358 (.fork 540084774 (.tip 540082854) (.fork 540086438 (.tip 540084774) (.tip 540086438))) (.fork 540121094 (.fork 540119174 (.tip 540088358) (.tip 540119174)) (.fork 540541494 (.tip 540121094) (.tip 540541494)))))) (.fork 541070006 (.fork 540610598 (.fork 540577814 (.fork 540545078 (.tip 540541734) (.fork 540545318 (.tip 540545078) (.tip 540545318))) (.fork 540578054 (.tip 540577814) (.fork 540607014 (.tip 540578054) (.tip 540607014)))) (.fork 541067894 (.fork 540643334 (.tip 540610598) (.fork 541065974 (.tip 540643334) (.tip 541065974))) (.fork 541069558 (.fork 541068134 (.tip 541067894) (.tip 541068134)) (.fork 541069798 (.tip 541069558) (.tip 541069798))))) (.fork 541072438 (.fork 541071478 (.fork 541070518 (.tip 541070006) (.fork 541070758 (.tip 541070518) (.tip 541070758))) (.fork 541071718 (.tip 541071478) (.fork 541071926 (.tip 541071718) (.tip 541071926)))) (.fork 541102294 (.fork 541072678 (.tip 541072438) (.fork 541102262 (.tip 541072678) (.tip 541102262))) (.fork 541104214 (.fork 541104182 (.tip 541102294) (.tip 541104182)) (.fork 541104422 (.tip 541104214) (.tip 541104422)))))))))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem good67 : block67.vals = (chunk8201_67 ++ chunk8201_68 ++ chunk8201_69 ++ chunk8201_70 ++ chunk8201_71 ++ chunk8201_72 ++ chunk8201_73 ++ chunk8201_74).map Prod.fst := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def block75 : Keys := (.fork 545331618 (.fork 542114726 (.fork 541593958 (.fork 541266086 (.fork 541198902 (.fork 541136038 (.fork 541135078 (.tip 541104454) (.fork 541135526 (.tip 541135078) (.tip 541135526))) (.fork 541137958 (.fork 541136998 (.tip 541136038) (.tip 541136998)) (.fork 541196982 (.tip 541137958) (.tip 541196982)))) (.fork 541202486 (.fork 541200566 (.tip 541198902) (.fork 541200806 (.tip 541200566) (.tip 541200806))) (.fork 541233302 (.fork 541202726 (.tip 541202486) (.tip 541202726)) (.fork 541235222 (.tip 541233302) (.tip 541235222))))) (.fork 541333798 (.fork 541329974 (.fork 541268006 (.tip 541266086) (.fork 541328054 (.tip 541268006) (.tip 541328054))) (.fork 541331878 (.fork 541331638 (.tip 541329974) (.tip 541331638)) (.fork 541333558 (.tip 541331878) (.tip 541333558)))) (.fork 541399078 (.fork 541366294 (.fork 541364374 (.tip 541333798) (.tip 541364374)) (.fork 541397158 (.tip 541366294) (.tip 541397158))) (.fork 541590374 (.fork 541590134 (.tip 541399078) (.tip 541590134)) (.fork 541593718 (.tip 541590374) (.tip 541593718)))))) (.fork 541721142 (.fork 541626694 (.fork 541594918 (.fork 541594166 (.tip 541593958) (.fork 541594678 (.tip 541594166) (.tip 541594678))) (.fork 541626454 (.fork 541626422 (.tip 541594918) (.tip 541626422)) (.fork 541626662 (.tip 541626454) (.tip 541626662)))) (.fork 541659686 (.fork 541655654 (.tip 541626694) (.fork 541659238 (.tip 541655654) (.tip 541659238))) (.fork 541691942 (.fork 541660198 (.tip 541659686) (.tip 541660198)) (.fork 541691974 (.tip 541691942) (.tip 541691974))))) (.fork 541852214 (.fork 541757462 (.fork 541724726 (.tip 541721142) (.fork 541724966 (.tip 541724726) (.tip 541724966))) (.fork 541790246 (.fork 541786662 (.tip 541757462) (.tip 541786662)) (.fork 541822982 (.tip 541790246) (.tip 541822982)))) (.fork 541917734 (.fork 541856038 (.fork 541855798 (.tip 541852214) (.tip 541855798)) (.fork 541888534 (.tip 541856038) (.tip 541888534))) (.fork 541954054 (.fork 541921318 (.tip 541917734) (.tip 541921318)) (.fork 542114486 (.tip 541954054) (.tip 542114486))))))) (.fork 545264310 (.fork 542185510 (.fork 542150806 (.fork 542118070 (.fork 542116406 (.tip 542114726) (.fork 542116646 (.tip 542116406) (.tip 542116646))) (.fork 542119990 (.fork 542118310 (.tip 542118070) (.tip 542118310)) (.fork 542120230 (.tip 542119990) (.tip 542120230)))) (.fork 542152966 (.fork 542151046 (.tip 542150806) (.fork 542152726 (.tip 542151046) (.tip 542152726))) (.fork 542181926 (.fork 542180006 (.tip 542152966) (.tip 542180006)) (.fork 542183590 (.tip 542181926) (.tip 542183590))))) (.fork 542674966 (.fork 542638646 (.fork 542216326 (.tip 542185510) (.fork 542218246 (.tip 542216326) (.tip 542218246))) (.fork 542642230 (.fork 542638886 (.tip 542638646) (.tip 542638886)) (.fork 542642470 (.tip 542642230) (.tip 542642470)))) (.fork 542740486 (.fork 542704166 (.fork 542675206 (.tip 542674966) (.tip 542675206)) (.fork 542707750 (.tip 542704166) (.tip 542707750))) (.fork 545264054 (.fork 545263862 (.tip 542740486) (.tip 545263862)) (.fork 545264102 (.tip 545264054) (.tip 545264102)))))) (.fork 545280182 (.fork 545266022 (.fork 545265062 (.fork 545264550 (.tip 545264310) (.fork 545264822 (.tip 545264550) (.tip 545264822))) (.fork 545265846 (.fork 545265782 (.tip 545265062) (.tip 545265782)) (.fork 545265974 (.tip 545265846) (.tip 545265974)))) (.fork 545266230 (.fork 545266098 (.fork 545266086 (.tip 545266022) (.tip 545266086)) (.fork 545266100 (.tip 545266098) (.tip 545266100))) (.fork 545266742 (.fork 545266470 (.tip 545266230) (.tip 545266470)) (.fork 545266982 (.tip 545266742) (.tip 545266982))))) (.fork 545329830 (.fork 545282342 (.fork 545280422 (.tip 545280182) (.fork 545282102 (.tip 545280422) (.tip 545282102))) (.fork 545329382 (.fork 545329334 (.tip 545282342) (.tip 545329334)) (.fork 545329574 (.tip 545329382) (.tip 545329574)))) (.fork 545331366 (.fork 545331254 (.fork 545330342 (.tip 545329830) (.tip 545330342)) (.fork 545331302 (.tip 545331254) (.tip 545331302))) (.fork 545331380 (.fork 545331378 (.tip 545331366) (.tip 545331378)) (.fork 545331494 (.tip 545331380) (.tip 545331494)))))))) (.fork 546310710 (.fork 545790006 (.fork 545527862 (.fork 545395110 (.fork 545332262 (.fork 545331620 (.tip 545331618) (.fork 545331750 (.tip 545331620) (.tip 545331750))) (.fork 545347622 (.fork 545345702 (.tip 545332262) (.tip 545345702)) (.fork 545394870 (.tip 545347622) (.tip 545394870)))) (.fork 545460390 (.fork 545396790 (.tip 545395110) (.fork 545397030 (.tip 545396790) (.tip 545397030))) (.fork 545525942 (.fork 545462310 (.tip 545460390) (.tip 545462310)) (.fork 545526182 (.tip 545525942) (.tip 545526182))))) (.fork 545788262 (.fork 545593382 (.fork 545528102 (.tip 545527862) (.fork 545591462 (.tip 545528102) (.tip 545591462))) (.fork 545788086 (.fork 545788022 (.tip 545593382) (.tip 545788022)) (.fork 545788214 (.tip 545788086) (.tip 545788214)))) (.fork 545788470 (.fork 545788338 (.fork 545788326 (.tip 545788262) (.tip 545788326)) (.fork 545788340 (.tip 545788338) (.tip 545788340))) (.fork 545788982 (.fork 545788710 (.tip 545788470) (.tip 545788710)) (.fork 545789222 (.tip 545788982) (.tip 545789222)))))) (.fork 545853990 (.fork 545853542 (.fork 545790260 (.fork 545790246 (.tip 545790006) (.fork 545790258 (.tip 545790246) (.tip 545790258))) (.fork 545804582 (.fork 545804342 (.tip 545790260) (.tip 545804342)) (.fork 545853494 (.tip 545804582) (.tip 545853494)))) (.fork 545853620 (.fork 545853606 (.tip 545853542) (.fork 545853618 (.tip 545853606) (.tip 545853618))) (.fork 545853858 (.fork 545853734 (.tip 545853620) (.tip 545853734)) (.fork 545853860 (.tip 545853858) (.tip 545853860))))) (.fork 545869862 (.fork 545855538 (.fork 545854502 (.tip 545853990) (.fork 545855526 (.tip 545854502) (.tip 545855526))) (.fork 545855778 (.fork 545855540 (.tip 545855538) (.tip 545855540)) (.fork 545855780 (.tip 545855778) (.tip 545855780)))) (.fork 546050102 (.fork 545919270 (.fork 545919030 (.tip 545869862) (.tip 545919030)) (.fork 545984550 (.tip 545919270) (.tip 545984550))) (.fork 546115622 (.fork 546050342 (.tip 546050102) (.tip 546050342)) (.fork 546308790 (.tip 546115622) (.tip 546308790))))))) (.fork 549458102 (.fork 546836774 (.fork 546347030 (.fork 546312614 (.fork 546310950 (.tip 546310710) (.fork 546312374 (.tip 546310950) (.tip 546312374))) (.fork 546314534 (.fork 546314294 (.tip 546312614) (.tip 546314294)) (.fork 546345110 (.tip 546314534) (.tip 546345110)))) (.fork 546379814 (.fork 546347270 (.tip 546347030) (.fork 546377894 (.tip 546347270) (.tip 546377894))) (.fork 546833190 (.fork 546832950 (.tip 546379814) (.tip 546832950)) (.fork 546836534 (.tip 546833190) (.tip 546836534))))) (.fork 547361190 (.fork 546898470 (.fork 546869270 (.tip 546836774) (.fork 546869510 (.tip 546869270) (.tip 546869510))) (.fork 546934790 (.fork 546902054 (.tip 546898470) (.tip 546902054)) (.fork 547360950 (.tip 546934790) (.tip 547360950)))) (.fork 547428390 (.fork 547363110 (.fork 547362870 (.tip 547361190) (.tip 547362870)) (.fork 547426470 (.tip 547363110) (.tip 547426470))) (.fork 547885350 (.fork 547885110 (.tip 547428390) (.tip 547885110)) (.fork 547950630 (.tip 547885350) (.tip 547950630)))))) (.fork 553652710 (.fork 549982502 (.fork 549460262 (.fork 549458342 (.tip 549458102) (.fork 549460022 (.tip 549458342) (.tip 549460022))) (.fork 549525542 (.fork 549523622 (.tip 549460262) (.tip 549523622)) (.fork 549982262 (.tip 549525542) (.tip 549982262)))) (.fork 553650806 (.fork 553648886 (.fork 550047782 (.tip 549982502) (.tip 550047782)) (.fork 553649126 (.tip 553648886) (.tip 553649126))) (.fork 553652470 (.fork 553651046 (.tip 553650806) (.tip 553651046)) (.fork 553652662 (.tip 553652470) (.tip 553652662))))) (.fork 553654694 (.fork 553654390 (.fork 553653430 (.tip 553652710) (.fork 553653670 (.tip 553653430) (.tip 553653670))) (.fork 553654582 (.fork 553654454 (.tip 553654390) (.tip 553654454)) (.fork 553654630 (.tip 553654582) (.tip 553654630)))) (.fork 553655590 (.fork 553654708 (.fork 553654706 (.tip 553654694) (.tip 553654706)) (.fork 553655350 (.tip 553654708) (.tip 553655350))) (.fork 553669030 (.fork 553668790 (.tip 553655590) (.tip 553668790)) (.fork 553670710 (.tip 553669030) (.tip 553670710)))))))))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem good75 : block75.vals = (chunk8201_75 ++ chunk8201_76 ++ chunk8201_77 ++ chunk8201_78 ++ chunk8201_79 ++ chunk8201_80 ++ chunk8201_81 ++ chunk8201_82 ++ chunk8201_83).map Prod.fst := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def block84 : Keys := (.fork 555290662 (.fork 554177830 (.fork 553750694 (.fork 553718182 (.fork 553687126 (.fork 553685414 (.fork 553685174 (.tip 553670950) (.fork 553685206 (.tip 553685174) (.tip 553685206))) (.fork 553685446 (.tip 553685414) (.fork 553687094 (.tip 553685446) (.tip 553687094)))) (.fork 553714406 (.fork 553687334 (.tip 553687126) (.fork 553687366 (.tip 553687334) (.tip 553687366))) (.fork 553717942 (.fork 553716326 (.tip 553714406) (.tip 553716326)) (.fork 553717990 (.tip 553717942) (.tip 553717990))))) (.fork 553719988 (.fork 553719910 (.fork 553718950 (.tip 553718182) (.fork 553719862 (.tip 553718950) (.tip 553719862))) (.fork 553719974 (.tip 553719910) (.fork 553719986 (.tip 553719974) (.tip 553719986)))) (.fork 553720228 (.fork 553720102 (.tip 553719988) (.fork 553720226 (.tip 553720102) (.tip 553720226))) (.fork 553734310 (.fork 553720870 (.tip 553720228) (.tip 553720870)) (.fork 553736230 (.tip 553734310) (.tip 553736230)))))) (.fork 553916710 (.fork 553785398 (.fork 553752646 (.fork 553750726 (.tip 553750694) (.fork 553752614 (.tip 553750726) (.tip 553752614))) (.fork 553783478 (.tip 553752646) (.fork 553783718 (.tip 553783478) (.tip 553783718)))) (.fork 553850918 (.fork 553785638 (.tip 553785398) (.fork 553848998 (.tip 553785638) (.tip 553848998))) (.fork 553914790 (.fork 553914550 (.tip 553850918) (.tip 553914550)) (.fork 553916470 (.tip 553914790) (.tip 553916470))))) (.fork 554176694 (.fork 554173046 (.fork 553980070 (.tip 553916710) (.fork 553981990 (.tip 553980070) (.tip 553981990))) (.fork 554173286 (.tip 554173046) (.fork 554176630 (.tip 554173286) (.tip 554176630)))) (.fork 554176934 (.fork 554176822 (.tip 554176694) (.fork 554176870 (.tip 554176822) (.tip 554176870))) (.fork 554176948 (.fork 554176946 (.tip 554176934) (.tip 554176946)) (.fork 554177590 (.tip 554176948) (.tip 554177590))))))) (.fork 554258470 (.fork 554242150 (.fork 554193190 (.fork 554178866 (.fork 554178614 (.tip 554177830) (.fork 554178854 (.tip 554178614) (.tip 554178854))) (.fork 554178868 (.tip 554178866) (.fork 554192950 (.tip 554178868) (.tip 554192950)))) (.fork 554209574 (.fork 554209334 (.tip 554193190) (.fork 554209366 (.tip 554209334) (.tip 554209366))) (.fork 554238566 (.fork 554209606 (.tip 554209574) (.tip 554209606)) (.fork 554242102 (.tip 554238566) (.tip 554242102))))) (.fork 554242468 (.fork 554242228 (.fork 554242214 (.tip 554242150) (.fork 554242226 (.tip 554242214) (.tip 554242226))) (.fork 554242342 (.tip 554242228) (.fork 554242466 (.tip 554242342) (.tip 554242466)))) (.fork 554244146 (.fork 554243110 (.tip 554242468) (.fork 554244134 (.tip 554243110) (.tip 554244134))) (.fork 554244386 (.fork 554244148 (.tip 554244146) (.tip 554244148)) (.fork 554244388 (.tip 554244386) (.tip 554244388)))))) (.fork 554702902 (.fork 554438710 (.fork 554307638 (.fork 554274854 (.tip 554258470) (.fork 554274886 (.tip 554274854) (.tip 554274886))) (.fork 554307878 (.tip 554307638) (.fork 554373158 (.tip 554307878) (.tip 554373158)))) (.fork 554697398 (.fork 554438950 (.tip 554438710) (.fork 554504230 (.tip 554438950) (.tip 554504230))) (.fork 554700982 (.fork 554699318 (.tip 554697398) (.tip 554699318)) (.fork 554701222 (.tip 554700982) (.tip 554701222))))) (.fork 554768422 (.fork 554735638 (.fork 554703142 (.tip 554702902) (.fork 554733718 (.tip 554703142) (.tip 554733718))) (.fork 554762918 (.tip 554735638) (.fork 554766502 (.tip 554762918) (.tip 554766502)))) (.fork 555225142 (.fork 554799238 (.tip 554768422) (.fork 555221558 (.tip 554799238) (.tip 555221558))) (.fork 555257878 (.fork 555225382 (.tip 555225142) (.tip 555225382)) (.fork 555287078 (.tip 555257878) (.tip 555287078)))))))) (.fork 570498086 (.fork 562565174 (.fork 557848630 (.fork 555815078 (.fork 555749798 (.fork 555323398 (.tip 555290662) (.fork 555749558 (.tip 555323398) (.tip 555749558))) (.fork 555751478 (.tip 555749798) (.fork 555751718 (.tip 555751478) (.tip 555751718)))) (.fork 556273958 (.fork 555816998 (.tip 555815078) (.fork 556273718 (.tip 555816998) (.tip 556273718))) (.fork 557846710 (.fork 556339238 (.tip 556273958) (.tip 556339238)) (.fork 557846950 (.tip 557846710) (.tip 557846950))))) (.fork 558436390 (.fork 557914150 (.fork 557848870 (.tip 557848630) (.fork 557912230 (.tip 557848870) (.tip 557912230))) (.fork 558370870 (.tip 557914150) (.fork 558371110 (.tip 558370870) (.tip 558371110)))) (.fork 562042934 (.fork 562041014 (.tip 558436390) (.fork 562041254 (.tip 562041014) (.tip 562041254))) (.fork 562106534 (.fork 562043174 (.tip 562042934) (.tip 562043174)) (.fork 562108454 (.tip 562106534) (.tip 562108454)))))) (.fork 570432054 (.fork 570429686 (.fork 570426102 (.fork 562565414 (.tip 562565174) (.fork 562630694 (.tip 562565414) (.tip 562630694))) (.fork 570428022 (.tip 570426102) (.fork 570428262 (.tip 570428022) (.tip 570428262)))) (.fork 570430646 (.fork 570429926 (.tip 570429686) (.fork 570430134 (.tip 570429926) (.tip 570430134))) (.fork 570431606 (.fork 570430886 (.tip 570430646) (.tip 570430886)) (.fork 570431846 (.tip 570431606) (.tip 570431846))))) (.fork 570464342 (.fork 570462390 (.fork 570432566 (.tip 570432054) (.fork 570432806 (.tip 570432566) (.tip 570432806))) (.fork 570462422 (.tip 570462390) (.fork 570464310 (.tip 570462422) (.tip 570464310)))) (.fork 570495206 (.fork 570464550 (.tip 570464342) (.fork 570464582 (.tip 570464550) (.tip 570464582))) (.fork 570496166 (.fork 570495654 (.tip 570495206) (.tip 570495654)) (.fork 570497126 (.tip 570496166) (.tip 570497126))))))) (.fork 570986790 (.fork 570693926 (.fork 570593430 (.fork 570560934 (.fork 570557110 (.tip 570498086) (.fork 570560694 (.tip 570557110) (.tip 570560694))) (.fork 570562614 (.tip 570560934) (.fork 570562854 (.tip 570562614) (.tip 570562854)))) (.fork 570688182 (.fork 570626214 (.tip 570593430) (.fork 570628134 (.tip 570626214) (.tip 570628134))) (.fork 570692006 (.fork 570691766 (.tip 570688182) (.tip 570691766)) (.fork 570693686 (.tip 570692006) (.tip 570693686))))) (.fork 570953846 (.fork 570759206 (.fork 570724502 (.tip 570693926) (.fork 570757286 (.tip 570724502) (.tip 570757286))) (.fork 570950262 (.tip 570759206) (.fork 570950502 (.tip 570950262) (.tip 570950502)))) (.fork 570954806 (.fork 570954086 (.tip 570953846) (.fork 570954294 (.tip 570954086) (.tip 570954294))) (.fork 570986550 (.fork 570955046 (.tip 570954806) (.tip 570955046)) (.fork 570986582 (.tip 570986550) (.tip 570986582)))))) (.fork 571215926 (.fork 571052102 (.fork 571019366 (.fork 570986822 (.tip 570986790) (.fork 571015782 (.tip 570986822) (.tip 571015782))) (.fork 571020326 (.tip 571019366) (.fork 571052070 (.tip 571020326) (.tip 571052070)))) (.fork 571085094 (.fork 571081270 (.tip 571052102) (.fork 571084854 (.tip 571081270) (.tip 571084854))) (.fork 571150374 (.fork 571117590 (.tip 571085094) (.tip 571117590)) (.fork 571212342 (.tip 571150374) (.tip 571212342))))) (.fork 571476534 (.fork 571281446 (.fork 571216166 (.tip 571215926) (.fork 571248662 (.tip 571216166) (.tip 571248662))) (.fork 571474614 (.tip 571281446) (.fork 571474854 (.tip 571474614) (.tip 571474854)))) (.fork 571478438 (.fork 571476774 (.tip 571476534) (.fork 571478198 (.tip 571476774) (.tip 571478198))) (.fork 571480358 (.fork 571480118 (.tip 571478438) (.tip 571480118)) (.fork 571510934 (.tip 571480358) (.tip 571510934)))))))))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem good84 : block84.vals = (chunk8201_84 ++ chunk8201_85 ++ chunk8201_86 ++ chunk8201_87 ++ chunk8201_88 ++ chunk8201_89 ++ chunk8201_90 ++ chunk8201_91).map Prod.fst := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def block92 : Keys := (.fork 605100070 (.fork 604051558 (.fork 587208758 (.fork 572035334 (.fork 571576454 (.fork 571540134 (.fork 571512854 (.tip 571511174) (.fork 571513094 (.tip 571512854) (.tip 571513094))) (.fork 571543718 (.fork 571542054 (.tip 571540134) (.tip 571542054)) (.fork 571545638 (.tip 571543718) (.tip 571545638)))) (.fork 571999014 (.fork 571578374 (.tip 571576454) (.fork 571998774 (.tip 571578374) (.tip 571998774))) (.fork 572002598 (.fork 572002358 (.tip 571999014) (.tip 572002358)) (.fork 572035094 (.tip 572002598) (.tip 572035094))))) (.fork 578820390 (.fork 572100614 (.fork 572064294 (.tip 572035334) (.fork 572067878 (.tip 572064294) (.tip 572067878))) (.fork 578818470 (.fork 578818230 (.tip 572100614) (.tip 578818230)) (.fork 578820150 (.tip 578818470) (.tip 578820150)))) (.fork 579342630 (.fork 578885670 (.fork 578883750 (.tip 578820390) (.tip 578883750)) (.fork 579342390 (.tip 578885670) (.tip 579342390))) (.fork 587206838 (.fork 579407910 (.tip 579342630) (.tip 579407910)) (.fork 587207078 (.tip 587206838) (.tip 587207078)))))) (.fork 603985318 (.fork 603980534 (.fork 587274278 (.fork 587208998 (.tip 587208758) (.fork 587272358 (.tip 587208998) (.tip 587272358))) (.fork 587731238 (.fork 587730998 (.tip 587274278) (.tip 587730998)) (.fork 587796518 (.tip 587731238) (.tip 587796518)))) (.fork 603984118 (.fork 603982454 (.tip 603980534) (.fork 603982694 (.tip 603982454) (.tip 603982694))) (.fork 603984566 (.fork 603984358 (.tip 603984118) (.tip 603984358)) (.fork 603985078 (.tip 603984566) (.tip 603985078))))) (.fork 604016854 (.fork 603986486 (.fork 603986038 (.tip 603985318) (.fork 603986278 (.tip 603986038) (.tip 603986278))) (.fork 603987238 (.fork 603986998 (.tip 603986486) (.tip 603986998)) (.fork 604016822 (.tip 603987238) (.tip 604016822)))) (.fork 604019014 (.fork 604018774 (.fork 604018742 (.tip 604016854) (.tip 604018742)) (.fork 604018982 (.tip 604018774) (.tip 604018982))) (.fork 604050086 (.fork 604049638 (.tip 604019014) (.tip 604049638)) (.fork 604050598 (.tip 604050086) (.tip 604050598))))))) (.fork 604570214 (.fork 604248358 (.fork 604147862 (.fork 604115126 (.fork 604052518 (.tip 604051558) (.fork 604111542 (.tip 604052518) (.tip 604111542))) (.fork 604117046 (.fork 604115366 (.tip 604115126) (.tip 604115366)) (.fork 604117286 (.tip 604117046) (.tip 604117286)))) (.fork 604242614 (.fork 604180646 (.tip 604147862) (.fork 604182566 (.tip 604180646) (.tip 604182566))) (.fork 604246438 (.fork 604246198 (.tip 604242614) (.tip 604246198)) (.fork 604248118 (.tip 604246438) (.tip 604248118))))) (.fork 604508518 (.fork 604313638 (.fork 604278934 (.tip 604248358) (.fork 604311718 (.tip 604278934) (.tip 604311718))) (.fork 604504934 (.fork 604504694 (.tip 604313638) (.tip 604504694)) (.fork 604508278 (.tip 604504934) (.tip 604508278)))) (.fork 604540982 (.fork 604509238 (.fork 604508726 (.tip 604508518) (.tip 604508726)) (.fork 604509478 (.tip 604509238) (.tip 604509478))) (.fork 604541222 (.fork 604541014 (.tip 604540982) (.tip 604541014)) (.fork 604541254 (.tip 604541222) (.tip 604541254)))))) (.fork 605029046 (.fork 604639526 (.fork 604606502 (.fork 604573798 (.tip 604570214) (.fork 604574758 (.tip 604573798) (.tip 604574758))) (.fork 604635702 (.fork 604606534 (.tip 604606502) (.tip 604606534)) (.fork 604639286 (.tip 604635702) (.tip 604639286)))) (.fork 604770358 (.fork 604704806 (.fork 604672022 (.tip 604639526) (.tip 604672022)) (.fork 604766774 (.tip 604704806) (.tip 604766774))) (.fork 604803094 (.fork 604770598 (.tip 604770358) (.tip 604770598)) (.fork 604835878 (.tip 604803094) (.tip 604835878))))) (.fork 605034790 (.fork 605031206 (.fork 605029286 (.tip 605029046) (.fork 605030966 (.tip 605029286) (.tip 605030966))) (.fork 605032870 (.fork 605032630 (.tip 605031206) (.tip 605032630)) (.fork 605034550 (.tip 605032870) (.tip 605034550)))) (.fork 605067526 (.fork 605065606 (.fork 605065366 (.tip 605034790) (.tip 605065366)) (.fork 605067286 (.tip 605065606) (.tip 605067286))) (.fork 605096486 (.fork 605094566 (.tip 605067526) (.tip 605094566)) (.fork 605098150 (.tip 605096486) (.tip 605098150)))))))) (.fork 671160738 (.fork 621350950 (.fork 612374582 (.fork 605589526 (.fork 605553206 (.fork 605130886 (.tip 605100070) (.fork 605132806 (.tip 605130886) (.tip 605132806))) (.fork 605556790 (.fork 605553446 (.tip 605553206) (.tip 605553446)) (.fork 605557030 (.tip 605556790) (.tip 605557030)))) (.fork 605622310 (.fork 605589766 (.tip 605589526) (.fork 605618726 (.tip 605589766) (.tip 605618726))) (.fork 612372662 (.fork 605655046 (.tip 605622310) (.tip 605655046)) (.fork 612372902 (.tip 612372662) (.tip 612372902))))) (.fork 620761270 (.fork 612440102 (.fork 612374822 (.tip 612374582) (.fork 612438182 (.tip 612374822) (.tip 612438182))) (.fork 612897062 (.fork 612896822 (.tip 612440102) (.tip 612896822)) (.fork 612962342 (.tip 612897062) (.tip 612962342)))) (.fork 620826790 (.fork 620763190 (.fork 620761510 (.tip 620761270) (.tip 620761510)) (.fork 620763430 (.tip 620763190) (.tip 620763430))) (.fork 621285430 (.fork 620828710 (.tip 620826790) (.tip 620828710)) (.fork 621285670 (.tip 621285430) (.tip 621285670)))))) (.fork 671096102 (.fork 671094966 (.fork 671093222 (.fork 671092982 (.tip 621350950) (.fork 671093174 (.tip 671092982) (.tip 671093174))) (.fork 671094182 (.fork 671093942 (.tip 671093222) (.tip 671093942)) (.fork 671094902 (.tip 671094182) (.tip 671094902)))) (.fork 671095206 (.fork 671095094 (.tip 671094966) (.fork 671095142 (.tip 671095094) (.tip 671095142))) (.fork 671095220 (.fork 671095218 (.tip 671095206) (.tip 671095218)) (.fork 671095862 (.tip 671095220) (.tip 671095862))))) (.fork 671158694 (.fork 671111222 (.fork 671109302 (.tip 671096102) (.fork 671109542 (.tip 671109302) (.tip 671109542))) (.fork 671158454 (.fork 671111462 (.tip 671111222) (.tip 671111462)) (.fork 671158502 (.tip 671158454) (.tip 671158502)))) (.fork 671160486 (.fork 671160374 (.fork 671159462 (.tip 671158694) (.tip 671159462)) (.fork 671160422 (.tip 671160374) (.tip 671160422))) (.fork 671160500 (.fork 671160498 (.tip 671160486) (.tip 671160498)) (.fork 671160614 (.tip 671160500) (.tip 671160614))))))) (.fork 671619380 (.fork 671357222 (.fork 671225910 (.fork 671174822 (.fork 671160740 (.tip 671160738) (.fork 671161382 (.tip 671160740) (.tip 671161382))) (.fork 671223990 (.fork 671176742 (.tip 671174822) (.tip 671176742)) (.fork 671224230 (.tip 671223990) (.tip 671224230)))) (.fork 671291430 (.fork 671226150 (.tip 671225910) (.fork 671289510 (.tip 671226150) (.tip 671289510))) (.fork 671355302 (.fork 671355062 (.tip 671291430) (.tip 671355062)) (.fork 671356982 (.tip 671355302) (.tip 671356982))))) (.fork 671617446 (.fork 671617142 (.fork 671420582 (.tip 671357222) (.fork 671422502 (.tip 671420582) (.tip 671422502))) (.fork 671617334 (.fork 671617206 (.tip 671617142) (.tip 671617206)) (.fork 671617382 (.tip 671617334) (.tip 671617382)))) (.fork 671618342 (.fork 671617460 (.fork 671617458 (.tip 671617446) (.tip 671617458)) (.fork 671618102 (.tip 671617460) (.tip 671618102))) (.fork 671619366 (.fork 671619126 (.tip 671618342) (.tip 671619126)) (.fork 671619378 (.tip 671619366) (.tip 671619378)))))) (.fork 671684898 (.fork 671682740 (.fork 671682614 (.fork 671633462 (.tip 671619380) (.fork 671633702 (.tip 671633462) (.tip 671633702))) (.fork 671682726 (.fork 671682662 (.tip 671682614) (.tip 671682662)) (.fork 671682738 (.tip 671682726) (.tip 671682738)))) (.fork 671683622 (.fork 671682978 (.fork 671682854 (.tip 671682740) (.tip 671682854)) (.fork 671682980 (.tip 671682978) (.tip 671682980))) (.fork 671684658 (.fork 671684646 (.tip 671683622) (.tip 671684646)) (.fork 671684660 (.tip 671684658) (.tip 671684660))))) (.fork 671879462 (.fork 671748150 (.fork 671684900 (.tip 671684898) (.fork 671698982 (.tip 671684900) (.tip 671698982))) (.fork 671813670 (.fork 671748390 (.tip 671748150) (.tip 671748390)) (.fork 671879222 (.tip 671813670) (.tip 671879222)))) (.fork 672139830 (.fork 672137910 (.fork 671944742 (.tip 671879462) (.tip 671944742)) (.fork 672138150 (.tip 672137910) (.tip 672138150))) (.fork 672141734 (.fork 672141494 (.tip 672139830) (.tip 672141494)) (.fork 672143414 (.tip 672141734) (.tip 672143414)))))))))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem good92 : block92.vals = (chunk8201_92 ++ chunk8201_93 ++ chunk8201_94 ++ chunk8201_95 ++ chunk8201_96 ++ chunk8201_97 ++ chunk8201_98 ++ chunk8201_99 ++ chunk8201_100).map Prod.fst := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def block101 : Keys := (.fork 805571126 (.fork 704647590 (.fork 675289142 (.fork 672731174 (.fork 672208934 (.fork 672176150 (.fork 672174230 (.tip 672143654) (.fork 672174470 (.tip 672174230) (.tip 672174470))) (.fork 672203430 (.tip 672176150) (.fork 672207014 (.tip 672203430) (.tip 672207014)))) (.fork 672665654 (.fork 672239750 (.tip 672208934) (.fork 672662070 (.tip 672239750) (.tip 672662070))) (.fork 672698390 (.fork 672665894 (.tip 672665654) (.tip 672665894)) (.fork 672727590 (.tip 672698390) (.tip 672727590))))) (.fork 673255590 (.fork 673190310 (.fork 672763910 (.tip 672731174) (.fork 673190070 (.tip 672763910) (.tip 673190070))) (.fork 673191990 (.tip 673190310) (.fork 673192230 (.tip 673191990) (.tip 673192230)))) (.fork 673714470 (.fork 673257510 (.tip 673255590) (.fork 673714230 (.tip 673257510) (.tip 673714230))) (.fork 675287222 (.fork 673779750 (.tip 673714470) (.tip 673779750)) (.fork 675287462 (.tip 675287222) (.tip 675287462)))))) (.fork 680005686 (.fork 675876902 (.fork 675354662 (.fork 675289382 (.tip 675289142) (.fork 675352742 (.tip 675289382) (.tip 675352742))) (.fork 675811382 (.tip 675354662) (.fork 675811622 (.tip 675811382) (.tip 675811622)))) (.fork 679483446 (.fork 679481526 (.tip 675876902) (.fork 679481766 (.tip 679481526) (.tip 679481766))) (.fork 679547046 (.fork 679483686 (.tip 679483446) (.tip 679483686)) (.fork 679548966 (.tip 679547046) (.tip 679548966))))) (.fork 687872294 (.fork 687870134 (.fork 680005926 (.tip 680005686) (.fork 680071206 (.tip 680005926) (.tip 680071206))) (.fork 687870374 (.tip 687870134) (.fork 687872054 (.tip 687870374) (.tip 687872054)))) (.fork 688394294 (.fork 687935654 (.tip 687872294) (.fork 687937574 (.tip 687935654) (.tip 687937574))) (.fork 688459814 (.fork 688394534 (.tip 688394294) (.tip 688394534)) (.fork 704647350 (.tip 688459814) (.tip 704647350))))))) (.fork 805312870 (.fork 738269222 (.fork 705171750 (.fork 704712870 (.fork 704649270 (.tip 704647590) (.fork 704649510 (.tip 704649270) (.tip 704649510))) (.fork 704714790 (.tip 704712870) (.fork 705171510 (.tip 704714790) (.tip 705171510)))) (.fork 738202022 (.fork 705237030 (.tip 705171750) (.fork 738201782 (.tip 705237030) (.tip 738201782))) (.fork 738203942 (.fork 738203702 (.tip 738202022) (.tip 738203702)) (.fork 738267302 (.tip 738203942) (.tip 738267302))))) (.fork 805309286 (.fork 738791462 (.fork 738725942 (.tip 738269222) (.fork 738726182 (.tip 738725942) (.tip 738726182))) (.fork 805307126 (.tip 738791462) (.fork 805309046 (.tip 805307126) (.tip 805309046)))) (.fork 805311158 (.fork 805310710 (.tip 805309286) (.fork 805310950 (.tip 805310710) (.tip 805310950))) (.fork 805311910 (.fork 805311670 (.tip 805311158) (.tip 805311670)) (.fork 805312630 (.tip 805311910) (.tip 805312630)))))) (.fork 805378150 (.fork 805345334 (.fork 805313830 (.fork 805313078 (.tip 805312870) (.fork 805313590 (.tip 805313078) (.tip 805313590))) (.fork 805343414 (.tip 805313830) (.fork 805343446 (.tip 805343414) (.tip 805343446)))) (.fork 805345606 (.fork 805345366 (.tip 805345334) (.fork 805345574 (.tip 805345366) (.tip 805345574))) (.fork 805376678 (.fork 805376230 (.tip 805345606) (.tip 805376230)) (.fork 805377190 (.tip 805376678) (.tip 805377190))))) (.fork 805443638 (.fork 805440054 (.fork 805379110 (.tip 805378150) (.fork 805438134 (.tip 805379110) (.tip 805438134))) (.fork 805441718 (.tip 805440054) (.fork 805441958 (.tip 805441718) (.tip 805441958)))) (.fork 805476374 (.fork 805443878 (.tip 805443638) (.fork 805474454 (.tip 805443878) (.tip 805474454))) (.fork 805509158 (.fork 805507238 (.tip 805476374) (.tip 805507238)) (.fork 805569206 (.tip 805509158) (.tip 805569206)))))))) (.fork 806421158 (.fork 805962294 (.fork 805835318 (.fork 805607446 (.fork 805574710 (.fork 805572790 (.tip 805571126) (.fork 805573030 (.tip 805572790) (.tip 805573030))) (.fork 805574950 (.tip 805574710) (.fork 805605526 (.tip 805574950) (.tip 805605526)))) (.fork 805831286 (.fork 805638310 (.tip 805607446) (.fork 805640230 (.tip 805638310) (.tip 805640230))) (.fork 805834870 (.fork 805831526 (.tip 805831286) (.tip 805831526)) (.fork 805835110 (.tip 805834870) (.tip 805835110))))) (.fork 805867846 (.fork 805867574 (.fork 805835830 (.tip 805835318) (.fork 805836070 (.tip 805835830) (.tip 805836070))) (.fork 805867606 (.tip 805867574) (.fork 805867814 (.tip 805867606) (.tip 805867814)))) (.fork 805900838 (.fork 805896806 (.tip 805867846) (.fork 805900390 (.tip 805896806) (.tip 805900390))) (.fork 805933094 (.fork 805901350 (.tip 805900838) (.tip 805901350)) (.fork 805933126 (.tip 805933094) (.tip 805933126)))))) (.fork 806195206 (.fork 806064134 (.fork 805998614 (.fork 805965878 (.tip 805962294) (.fork 805966118 (.tip 805965878) (.tip 805966118))) (.fork 806027814 (.tip 805998614) (.fork 806031398 (.tip 806027814) (.tip 806031398)))) (.fork 806097190 (.fork 806093366 (.tip 806064134) (.fork 806096950 (.tip 806093366) (.tip 806096950))) (.fork 806158886 (.fork 806129686 (.tip 806097190) (.tip 806129686)) (.fork 806162470 (.tip 806158886) (.tip 806162470))))) (.fork 806359462 (.fork 806357558 (.fork 806355638 (.tip 806195206) (.fork 806355878 (.tip 806355638) (.tip 806355878))) (.fork 806357798 (.tip 806357558) (.fork 806359222 (.tip 806357798) (.tip 806359222)))) (.fork 806391958 (.fork 806361142 (.tip 806359462) (.fork 806361382 (.tip 806361142) (.tip 806361382))) (.fork 806393878 (.fork 806392198 (.tip 806391958) (.tip 806392198)) (.fork 806394118 (.tip 806393878) (.tip 806394118))))))) (.fork 822089782 (.fork 806948902 (.fork 806879798 (.fork 806426662 (.fork 806423078 (.tip 806421158) (.fork 806424742 (.tip 806423078) (.tip 806424742))) (.fork 806457478 (.tip 806426662) (.fork 806459398 (.tip 806457478) (.tip 806459398)))) (.fork 806883622 (.fork 806880038 (.tip 806879798) (.fork 806883382 (.tip 806880038) (.tip 806883382))) (.fork 806916358 (.fork 806916118 (.tip 806883622) (.tip 806916118)) (.fork 806945318 (.tip 806916358) (.tip 806945318))))) (.fork 813764774 (.fork 813699494 (.fork 806981638 (.tip 806948902) (.fork 813699254 (.tip 806981638) (.tip 813699254))) (.fork 813701174 (.tip 813699494) (.fork 813701414 (.tip 813701174) (.tip 813701414)))) (.fork 814223654 (.fork 813766694 (.tip 813764774) (.fork 814223414 (.tip 813766694) (.tip 814223414))) (.fork 822087862 (.fork 814288934 (.tip 814223654) (.tip 814288934)) (.fork 822088102 (.tip 822087862) (.tip 822088102)))))) (.fork 940052534 (.fork 822677542 (.fork 822155302 (.fork 822090022 (.tip 822089782) (.fork 822153382 (.tip 822090022) (.tip 822153382))) (.fork 822612022 (.tip 822155302) (.fork 822612262 (.tip 822612022) (.tip 822612262)))) (.fork 939530294 (.fork 939528374 (.tip 822677542) (.fork 939528614 (.tip 939528374) (.tip 939528614))) (.fork 939593894 (.fork 939530534 (.tip 939530294) (.tip 939530534)) (.fork 939595814 (.tip 939593894) (.tip 939595814))))) (.fork 1073748598 (.fork 1073746678 (.fork 940052774 (.tip 940052534) (.fork 940118054 (.tip 940052774) (.tip 940118054))) (.fork 1073746870 (.tip 1073746678) (.fork 1073746918 (.tip 1073746870) (.tip 1073746918)))) (.fork 1073748914 (.fork 1073748662 (.tip 1073748598) (.fork 1073748838 (.tip 1073748662) (.tip 1073748838))) (.fork 1073762998 (.fork 1073748916 (.tip 1073748914) (.tip 1073748916)) (.fork 1073764918 (.tip 1073762998) (.tip 1073764918)))))))))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem good101 : block101.vals = (chunk8201_101 ++ chunk8201_102 ++ chunk8201_103 ++ chunk8201_104 ++ chunk8201_105 ++ chunk8201_106 ++ chunk8201_107 ++ chunk8201_108).map Prod.fst := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def block109 : Keys := (.fork 1076465702 (.fork 1074319654 (.fork 1073911862 (.fork 1073797414 (.fork 1073781170 (.fork 1073779894 (.fork 1073779126 (.tip 1073778934) (.fork 1073779382 (.tip 1073779126) (.tip 1073779382))) (.fork 1073781046 (.fork 1073780854 (.tip 1073779894) (.tip 1073780854)) (.fork 1073781094 (.tip 1073781046) (.tip 1073781094)))) (.fork 1073781814 (.fork 1073781172 (.tip 1073781170) (.fork 1073781302 (.tip 1073781172) (.tip 1073781302))) (.fork 1073795254 (.fork 1073782054 (.tip 1073781814) (.tip 1073782054)) (.fork 1073797174 (.tip 1073795254) (.tip 1073797174))))) (.fork 1073814196 (.fork 1073814070 (.fork 1073812150 (.tip 1073797414) (.fork 1073812198 (.tip 1073812150) (.tip 1073812198))) (.fork 1073814182 (.fork 1073814118 (.tip 1073814070) (.tip 1073814118)) (.fork 1073814194 (.tip 1073814182) (.tip 1073814194)))) (.fork 1073846566 (.fork 1073844406 (.fork 1073828518 (.tip 1073814196) (.tip 1073828518)) (.fork 1073846326 (.tip 1073844406) (.tip 1073846326))) (.fork 1073879606 (.fork 1073877686 (.tip 1073846566) (.tip 1073877686)) (.fork 1073909942 (.tip 1073879606) (.tip 1073909942)))))) (.fork 1074271156 (.fork 1074043174 (.fork 1074008758 (.fork 1073912102 (.tip 1073911862) (.fork 1073943206 (.tip 1073912102) (.tip 1073943206))) (.fork 1074041014 (.fork 1074010678 (.tip 1074008758) (.tip 1074010678)) (.fork 1074042934 (.tip 1074041014) (.tip 1074042934)))) (.fork 1074270902 (.fork 1074074278 (.tip 1074043174) (.fork 1074270838 (.tip 1074074278) (.tip 1074270838))) (.fork 1074271078 (.fork 1074271030 (.tip 1074270902) (.tip 1074271030)) (.fork 1074271154 (.tip 1074271078) (.tip 1074271154))))) (.fork 1074303412 (.fork 1074303094 (.fork 1074272822 (.tip 1074271156) (.fork 1074287158 (.tip 1074272822) (.tip 1074287158))) (.fork 1074303334 (.fork 1074303286 (.tip 1074303094) (.tip 1074303286)) (.fork 1074303410 (.tip 1074303334) (.tip 1074303410)))) (.fork 1074305078 (.fork 1074304054 (.fork 1074303542 (.tip 1074303412) (.tip 1074303542)) (.fork 1074304294 (.tip 1074304054) (.tip 1074304294))) (.fork 1074305332 (.fork 1074305330 (.tip 1074305078) (.tip 1074305330)) (.fork 1074319414 (.tip 1074305332) (.tip 1074319414))))))) (.fork 1074598438 (.fork 1074369062 (.fork 1074338356 (.fork 1074336422 (.fork 1074336310 (.tip 1074319654) (.fork 1074336358 (.tip 1074336310) (.tip 1074336358))) (.fork 1074336436 (.fork 1074336434 (.tip 1074336422) (.tip 1074336434)) (.fork 1074338354 (.tip 1074336436) (.tip 1074338354)))) (.fork 1074368614 (.fork 1074352678 (.tip 1074338356) (.fork 1074368566 (.tip 1074352678) (.tip 1074368566))) (.fork 1074368692 (.fork 1074368690 (.tip 1074368614) (.tip 1074368690)) (.fork 1074368806 (.tip 1074368692) (.tip 1074368806))))) (.fork 1074401846 (.fork 1074370612 (.fork 1074369574 (.tip 1074369062) (.fork 1074370610 (.tip 1074369574) (.tip 1074370610))) (.fork 1074370852 (.fork 1074370850 (.tip 1074370612) (.tip 1074370850)) (.fork 1074384934 (.tip 1074370852) (.tip 1074384934)))) (.fork 1074499622 (.fork 1074434342 (.fork 1074434102 (.tip 1074401846) (.tip 1074434102)) (.fork 1074467366 (.tip 1074434342) (.tip 1074467366))) (.fork 1074565174 (.fork 1074532918 (.tip 1074499622) (.tip 1074532918)) (.fork 1074565414 (.tip 1074565174) (.tip 1074565414)))))) (.fork 1075319590 (.fork 1074827686 (.fork 1074795430 (.fork 1074630694 (.tip 1074598438) (.fork 1074795190 (.tip 1074630694) (.tip 1074795190))) (.fork 1074797350 (.fork 1074797110 (.tip 1074795430) (.tip 1074797110)) (.fork 1074827446 (.tip 1074797350) (.tip 1074827446)))) (.fork 1074862630 (.fork 1074829606 (.fork 1074829366 (.tip 1074827686) (.tip 1074829366)) (.fork 1074860710 (.tip 1074829606) (.tip 1074860710))) (.fork 1074894886 (.fork 1074892966 (.tip 1074862630) (.tip 1074892966)) (.fork 1075319350 (.tip 1074894886) (.tip 1075319350))))) (.fork 1075876022 (.fork 1075384870 (.fork 1075351606 (.tip 1075319590) (.fork 1075351846 (.tip 1075351606) (.tip 1075351846))) (.fork 1075843766 (.fork 1075417126 (.tip 1075384870) (.tip 1075417126)) (.fork 1075845686 (.tip 1075843766) (.tip 1075845686)))) (.fork 1076367926 (.fork 1075878182 (.fork 1075877942 (.tip 1075876022) (.tip 1075877942)) (.fork 1075909286 (.tip 1075878182) (.tip 1075909286))) (.fork 1076400422 (.fork 1076400182 (.tip 1076367926) (.tip 1076400182)) (.fork 1076433446 (.tip 1076400422) (.tip 1076433446)))))))) (.fork 1342738726 (.fork 1091145766 (.fork 1082137142 (.fork 1078465078 (.fork 1077973174 (.fork 1077940918 (.tip 1076465702) (.fork 1077942838 (.tip 1077940918) (.tip 1077942838))) (.fork 1077975334 (.fork 1077975094 (.tip 1077973174) (.tip 1077975094)) (.fork 1078006438 (.tip 1077975334) (.tip 1078006438)))) (.fork 1078530598 (.fork 1078497334 (.tip 1078465078) (.fork 1078497574 (.tip 1078497334) (.tip 1078497574))) (.fork 1082135222 (.fork 1078562854 (.tip 1078530598) (.tip 1078562854)) (.fork 1082135462 (.tip 1082135222) (.tip 1082135462))))) (.fork 1090556086 (.fork 1082202662 (.fork 1082137382 (.tip 1082137142) (.fork 1082200742 (.tip 1082137382) (.tip 1082200742))) (.fork 1082659622 (.fork 1082659382 (.tip 1082202662) (.tip 1082659382)) (.fork 1082724902 (.tip 1082659622) (.tip 1082724902)))) (.fork 1090621606 (.fork 1090558006 (.fork 1090556326 (.tip 1090556086) (.tip 1090556326)) (.fork 1090558246 (.tip 1090558006) (.tip 1090558246))) (.fork 1091080246 (.fork 1090623526 (.tip 1090621606) (.tip 1090623526)) (.fork 1091080486 (.tip 1091080246) (.tip 1091080486)))))) (.fork 1140889654 (.fork 1107825206 (.fork 1107333302 (.fork 1107301046 (.tip 1091145766) (.fork 1107302966 (.tip 1107301046) (.tip 1107302966))) (.fork 1107335462 (.fork 1107335222 (.tip 1107333302) (.tip 1107335222)) (.fork 1107366566 (.tip 1107335462) (.tip 1107366566)))) (.fork 1107922982 (.fork 1107857462 (.tip 1107825206) (.fork 1107857702 (.tip 1107857462) (.tip 1107857702))) (.fork 1140857398 (.fork 1140855478 (.tip 1107922982) (.tip 1140855478)) (.fork 1140887734 (.tip 1140857398) (.tip 1140887734))))) (.fork 1342182070 (.fork 1141379638 (.fork 1140889894 (.tip 1140889654) (.fork 1140920998 (.tip 1140889894) (.tip 1140920998))) (.fork 1141412134 (.fork 1141411894 (.tip 1141379638) (.tip 1141411894)) (.fork 1141477414 (.tip 1141412134) (.tip 1141477414)))) (.fork 1342216486 (.fork 1342214326 (.fork 1342183990 (.tip 1342182070) (.tip 1342183990)) (.fork 1342216246 (.tip 1342214326) (.tip 1342216246))) (.fork 1342706230 (.fork 1342247590 (.tip 1342216486) (.tip 1342247590)) (.fork 1342738486 (.tip 1342706230) (.tip 1342738486))))))) (.fork 1610635318 (.fork 1610618278 (.fork 1610615730 (.fork 1610613494 (.fork 1342771750 (.tip 1342738726) (.fork 1342804006 (.tip 1342771750) (.tip 1342804006))) (.fork 1610615414 (.fork 1610613686 (.tip 1610613494) (.tip 1610613686)) (.fork 1610615654 (.tip 1610615414) (.tip 1610615654)))) (.fork 1610617270 (.fork 1610615732 (.tip 1610615730) (.fork 1610617078 (.tip 1610615732) (.tip 1610617078))) (.fork 1610617526 (.fork 1610617318 (.tip 1610617270) (.tip 1610617318)) (.fork 1610618038 (.tip 1610617526) (.tip 1610618038))))) (.fork 1610619316 (.fork 1610619190 (.fork 1610618998 (.tip 1610618278) (.fork 1610619062 (.tip 1610618998) (.tip 1610619062))) (.fork 1610619302 (.fork 1610619238 (.tip 1610619190) (.tip 1610619238)) (.fork 1610619314 (.tip 1610619302) (.tip 1610619314)))) (.fork 1610629814 (.fork 1610619958 (.fork 1610619446 (.tip 1610619316) (.tip 1610619446)) (.fork 1610620198 (.tip 1610619958) (.tip 1610620198))) (.fork 1610633398 (.fork 1610631734 (.tip 1610629814) (.tip 1610631734)) (.fork 1610633638 (.tip 1610633398) (.tip 1610633638)))))) (.fork 1610682550 (.fork 1610651942 (.fork 1610649814 (.fork 1610635558 (.tip 1610635318) (.fork 1610649782 (.tip 1610635558) (.tip 1610649782))) (.fork 1610651702 (.fork 1610650006 (.tip 1610649814) (.tip 1610650006)) (.fork 1610651734 (.tip 1610651702) (.tip 1610651734)))) (.fork 1610666134 (.fork 1610652050 (.fork 1610651974 (.tip 1610651942) (.tip 1610651974)) (.fork 1610652052 (.tip 1610652050) (.tip 1610652052))) (.fork 1610678966 (.fork 1610668054 (.tip 1610666134) (.tip 1610668054)) (.fork 1610680886 (.tip 1610678966) (.tip 1610680886))))) (.fork 1610684582 (.fork 1610683046 (.fork 1610682598 (.tip 1610682550) (.fork 1610682790 (.tip 1610682598) (.tip 1610682790))) (.fork 1610684470 (.fork 1610683558 (.tip 1610683046) (.tip 1610683558)) (.fork 1610684518 (.tip 1610684470) (.tip 1610684518)))) (.fork 1610684834 (.fork 1610684596 (.fork 1610684594 (.tip 1610684582) (.tip 1610684594)) (.fork 1610684710 (.tip 1610684596) (.tip 1610684710))) (.fork 1610685478 (.fork 1610684836 (.tip 1610684834) (.tip 1610684836)) (.fork 1610698918 (.tip 1610685478) (.tip 1610698918)))))))))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem good109 : block109.vals = (chunk8201_109 ++ chunk8201_110 ++ chunk8201_111 ++ chunk8201_112 ++ chunk8201_113 ++ chunk8201_114 ++ chunk8201_115 ++ chunk8201_116 ++ chunk8201_117).map Prod.fst := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def block118 : Keys := (.fork 1611667510 (.fork 1611190294 (.fork 1611137970 (.fork 1610875574 (.fork 1610748326 (.fork 1610744502 (.fork 1610715286 (.tip 1610700838) (.fork 1610717206 (.tip 1610715286) (.tip 1610717206))) (.fork 1610746422 (.tip 1610744502) (.fork 1610748086 (.tip 1610746422) (.tip 1610748086)))) (.fork 1610780822 (.fork 1610750006 (.tip 1610748326) (.fork 1610750246 (.tip 1610750006) (.tip 1610750246))) (.fork 1610813606 (.fork 1610782742 (.tip 1610780822) (.tip 1610782742)) (.fork 1610815526 (.tip 1610813606) (.tip 1610815526))))) (.fork 1610911894 (.fork 1610879398 (.fork 1610877494 (.tip 1610875574) (.fork 1610879158 (.tip 1610877494) (.tip 1610879158))) (.fork 1610881078 (.tip 1610879398) (.fork 1610881318 (.tip 1610881078) (.tip 1610881318)))) (.fork 1610946598 (.fork 1610913814 (.tip 1610911894) (.fork 1610944678 (.tip 1610913814) (.tip 1610944678))) (.fork 1611137846 (.fork 1611137654 (.tip 1610946598) (.tip 1611137654)) (.fork 1611137894 (.tip 1611137846) (.tip 1611137894)))))) (.fork 1611143462 (.fork 1611141542 (.fork 1611141302 (.fork 1611137972 (.tip 1611137970) (.fork 1611141238 (.tip 1611137972) (.tip 1611141238))) (.fork 1611141430 (.tip 1611141302) (.fork 1611141478 (.tip 1611141430) (.tip 1611141478)))) (.fork 1611141686 (.fork 1611141554 (.tip 1611141542) (.fork 1611141556 (.tip 1611141554) (.tip 1611141556))) (.fork 1611142438 (.fork 1611142198 (.tip 1611141686) (.tip 1611142198)) (.fork 1611143222 (.tip 1611142438) (.tip 1611143222))))) (.fork 1611173942 (.fork 1611153974 (.fork 1611143474 (.tip 1611143462) (.fork 1611143476 (.tip 1611143474) (.tip 1611143476))) (.fork 1611157558 (.tip 1611153974) (.fork 1611157798 (.tip 1611157558) (.tip 1611157798)))) (.fork 1611174182 (.fork 1611173974 (.tip 1611173942) (.fork 1611174166 (.tip 1611173974) (.tip 1611174166))) (.fork 1611174290 (.fork 1611174214 (.tip 1611174182) (.tip 1611174214)) (.fork 1611174292 (.tip 1611174290) (.tip 1611174292))))))) (.fork 1611239494 (.fork 1611207074 (.fork 1611205172 (.fork 1611203250 (.fork 1611203126 (.tip 1611190294) (.fork 1611203174 (.tip 1611203126) (.tip 1611203174))) (.fork 1611203252 (.tip 1611203250) (.fork 1611205170 (.tip 1611203252) (.tip 1611205170)))) (.fork 1611206822 (.fork 1611206710 (.tip 1611205172) (.fork 1611206758 (.tip 1611206710) (.tip 1611206758))) (.fork 1611206836 (.fork 1611206834 (.tip 1611206822) (.tip 1611206834)) (.fork 1611206950 (.tip 1611206836) (.tip 1611206950))))) (.fork 1611208756 (.fork 1611207718 (.fork 1611207076 (.tip 1611207074) (.fork 1611207206 (.tip 1611207076) (.tip 1611207206))) (.fork 1611208742 (.tip 1611207718) (.fork 1611208754 (.tip 1611208742) (.tip 1611208754)))) (.fork 1611219494 (.fork 1611208994 (.tip 1611208756) (.fork 1611208996 (.tip 1611208994) (.tip 1611208996))) (.fork 1611239446 (.fork 1611223078 (.tip 1611219494) (.tip 1611223078)) (.fork 1611239462 (.tip 1611239446) (.tip 1611239462)))))) (.fork 1611399734 (.fork 1611268662 (.fork 1611241490 (.fork 1611239570 (.tip 1611239494) (.fork 1611239572 (.tip 1611239570) (.tip 1611239572))) (.fork 1611241492 (.tip 1611241490) (.fork 1611255814 (.tip 1611241492) (.tip 1611255814)))) (.fork 1611304982 (.fork 1611272246 (.tip 1611268662) (.fork 1611272486 (.tip 1611272246) (.tip 1611272486))) (.fork 1611337766 (.fork 1611334182 (.tip 1611304982) (.tip 1611334182)) (.fork 1611370502 (.tip 1611337766) (.tip 1611370502))))) (.fork 1611501574 (.fork 1611436054 (.fork 1611403318 (.tip 1611399734) (.fork 1611403558 (.tip 1611403318) (.tip 1611403558))) (.fork 1611465254 (.tip 1611436054) (.fork 1611468838 (.tip 1611465254) (.tip 1611468838)))) (.fork 1611663926 (.fork 1611662006 (.tip 1611501574) (.fork 1611662246 (.tip 1611662006) (.tip 1611662246))) (.fork 1611665590 (.fork 1611664166 (.tip 1611663926) (.tip 1611664166)) (.fork 1611665830 (.tip 1611665590) (.tip 1611665830)))))))) (.fork 1615397414 (.fork 1612716326 (.fork 1612186406 (.fork 1611727526 (.fork 1611698566 (.fork 1611667750 (.tip 1611667510) (.fork 1611698326 (.tip 1611667750) (.tip 1611698326))) (.fork 1611700246 (.tip 1611698566) (.fork 1611700486 (.tip 1611700246) (.tip 1611700486)))) (.fork 1611733030 (.fork 1611729446 (.tip 1611727526) (.fork 1611731110 (.tip 1611729446) (.tip 1611731110))) (.fork 1611765766 (.fork 1611763846 (.tip 1611733030) (.tip 1611763846)) (.fork 1612186166 (.tip 1611765766) (.tip 1612186166))))) (.fork 1612255270 (.fork 1612222486 (.fork 1612189750 (.tip 1612186406) (.fork 1612189990 (.tip 1612189750) (.tip 1612189990))) (.fork 1612222726 (.tip 1612222486) (.fork 1612251686 (.tip 1612222726) (.tip 1612251686)))) (.fork 1612712502 (.fork 1612288006 (.tip 1612255270) (.fork 1612710582 (.tip 1612288006) (.tip 1612710582))) (.fork 1612714406 (.fork 1612714166 (.tip 1612712502) (.tip 1612714166)) (.fork 1612716086 (.tip 1612714406) (.tip 1612716086)))))) (.fork 1614809654 (.fork 1613238326 (.fork 1612779686 (.fork 1612746902 (.tip 1612716326) (.fork 1612748822 (.tip 1612746902) (.tip 1612748822))) (.fork 1612781606 (.tip 1612779686) (.fork 1613234742 (.tip 1612781606) (.tip 1613234742)))) (.fork 1613300262 (.fork 1613238566 (.tip 1613238326) (.fork 1613271062 (.tip 1613238566) (.tip 1613271062))) (.fork 1613336582 (.fork 1613303846 (.tip 1613300262) (.tip 1613303846)) (.fork 1614807734 (.tip 1613336582) (.tip 1614807734))))) (.fork 1614845974 (.fork 1614813238 (.fork 1614811318 (.tip 1614809654) (.fork 1614811558 (.tip 1614811318) (.tip 1614811558))) (.fork 1614813478 (.tip 1614813238) (.fork 1614844054 (.tip 1614813478) (.tip 1614844054)))) (.fork 1615331894 (.fork 1614876838 (.tip 1614845974) (.fork 1614878758 (.tip 1614876838) (.tip 1614878758))) (.fork 1615335718 (.fork 1615335478 (.tip 1615331894) (.tip 1615335478)) (.fork 1615368214 (.tip 1615335718) (.tip 1615368214))))))) (.fork 1644204182 (.fork 1627394470 (.fork 1619007782 (.fork 1619005622 (.fork 1615400998 (.tip 1615397414) (.fork 1615433734 (.tip 1615400998) (.tip 1615433734))) (.fork 1619005862 (.tip 1619005622) (.fork 1619007542 (.tip 1619005862) (.tip 1619007542)))) (.fork 1619529782 (.fork 1619071142 (.tip 1619007782) (.fork 1619073062 (.tip 1619071142) (.tip 1619073062))) (.fork 1619595302 (.fork 1619530022 (.tip 1619529782) (.tip 1619530022)) (.fork 1627394230 (.tip 1619595302) (.tip 1627394230))))) (.fork 1627918630 (.fork 1627459750 (.fork 1627396150 (.tip 1627394470) (.fork 1627396390 (.tip 1627396150) (.tip 1627396390))) (.fork 1627461670 (.tip 1627459750) (.fork 1627918390 (.tip 1627461670) (.tip 1627918390)))) (.fork 1644171446 (.fork 1627983910 (.tip 1627918630) (.fork 1644167862 (.tip 1627983910) (.tip 1644167862))) (.fork 1644173366 (.fork 1644171686 (.tip 1644171446) (.tip 1644171686)) (.fork 1644173606 (.tip 1644173366) (.tip 1644173606)))))) (.fork 1677758614 (.fork 1644728342 (.fork 1644692022 (.fork 1644236966 (.tip 1644204182) (.fork 1644238886 (.tip 1644236966) (.tip 1644238886))) (.fork 1644695606 (.tip 1644692022) (.fork 1644695846 (.tip 1644695606) (.tip 1644695846)))) (.fork 1677725878 (.fork 1644761126 (.tip 1644728342) (.fork 1677722294 (.tip 1644761126) (.tip 1677722294))) (.fork 1677727798 (.fork 1677726118 (.tip 1677725878) (.tip 1677726118)) (.fork 1677728038 (.tip 1677727798) (.tip 1677728038))))) (.fork 1678282774 (.fork 1678246454 (.fork 1677791398 (.tip 1677758614) (.fork 1677793318 (.tip 1677791398) (.tip 1677793318))) (.fork 1678250038 (.tip 1678246454) (.fork 1678250278 (.tip 1678250038) (.tip 1678250278)))) (.fork 1744834982 (.fork 1678315558 (.tip 1678282774) (.fork 1744834742 (.tip 1678315558) (.tip 1744834742))) (.fork 1744836902 (.fork 1744836662 (.tip 1744834982) (.tip 1744836662)) (.fork 1744900262 (.tip 1744836902) (.tip 1744900262)))))))))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem good118 : block118.vals = (chunk8201_118 ++ chunk8201_119 ++ chunk8201_120 ++ chunk8201_121 ++ chunk8201_122 ++ chunk8201_123 ++ chunk8201_124 ++ chunk8201_125).map Prod.fst := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def block126 : Keys := (.fork 2684490150 (.fork 2148537254 (.fork 2147554022 (.fork 1879119910 (.fork 1879052470 (.fork 1745424422 (.fork 1745358902 (.tip 1744902182) (.fork 1745359142 (.tip 1745358902) (.tip 1745359142))) (.fork 1879048886 (.tip 1745424422) (.fork 1879050806 (.tip 1879048886) (.tip 1879050806)))) (.fork 1879054630 (.fork 1879052710 (.tip 1879052470) (.fork 1879054390 (.tip 1879052710) (.tip 1879054390))) (.fork 1879087126 (.fork 1879085206 (.tip 1879054630) (.tip 1879085206)) (.fork 1879117990 (.tip 1879087126) (.tip 1879117990))))) (.fork 1879674886 (.fork 1879576870 (.fork 1879573046 (.tip 1879119910) (.fork 1879576630 (.tip 1879573046) (.tip 1879576630))) (.fork 1879638566 (.fork 1879609366 (.tip 1879576870) (.tip 1879609366)) (.fork 1879642150 (.tip 1879638566) (.tip 1879642150)))) (.fork 2147490422 (.fork 2147488502 (.tip 1879674886) (.fork 2147488742 (.tip 2147488502) (.tip 2147488742))) (.fork 2147522678 (.fork 2147490662 (.tip 2147490422) (.tip 2147490662)) (.fork 2147523638 (.tip 2147522678) (.tip 2147523638)))))) (.fork 2148045158 (.fork 2147750582 (.fork 2147621430 (.fork 2147555942 (.tip 2147554022) (.fork 2147619510 (.tip 2147555942) (.tip 2147619510))) (.fork 2147653686 (.tip 2147621430) (.fork 2147685030 (.tip 2147653686) (.tip 2147685030)))) (.fork 2147816102 (.fork 2147752502 (.tip 2147750582) (.fork 2147784758 (.tip 2147752502) (.tip 2147784758))) (.fork 2148012902 (.fork 2148012662 (.tip 2147816102) (.tip 2148012662)) (.fork 2148044918 (.tip 2148012902) (.tip 2148044918))))) (.fork 2148176166 (.fork 2148046118 (.fork 2148045366 (.tip 2148045158) (.fork 2148045878 (.tip 2148045366) (.tip 2148045878))) (.fork 2148143670 (.fork 2148078182 (.tip 2148046118) (.tip 2148078182)) (.fork 2148175926 (.tip 2148143670) (.tip 2148175926)))) (.fork 2148306998 (.fork 2148209190 (.tip 2148176166) (.fork 2148274742 (.tip 2148209190) (.tip 2148274742))) (.fork 2148340262 (.fork 2148307238 (.tip 2148306998) (.tip 2148307238)) (.fork 2148537014 (.tip 2148340262) (.tip 2148537014))))))) (.fork 2164298150 (.fork 2149093430 (.fork 2148571430 (.fork 2148569270 (.fork 2148538934 (.tip 2148537254) (.fork 2148539174 (.tip 2148538934) (.tip 2148539174))) (.fork 2148569510 (.tip 2148569270) (.fork 2148571190 (.tip 2148569510) (.tip 2148571190)))) (.fork 2148634790 (.fork 2148602534 (.tip 2148571430) (.fork 2148604454 (.tip 2148602534) (.tip 2148604454))) (.fork 2149061174 (.fork 2148636710 (.tip 2148634790) (.tip 2148636710)) (.fork 2149061414 (.tip 2149061174) (.tip 2149061414))))) (.fork 2155879206 (.fork 2149158950 (.fork 2149093670 (.tip 2149093430) (.fork 2149126694 (.tip 2149093670) (.tip 2149126694))) (.fork 2155877286 (.fork 2155877046 (.tip 2149158950) (.tip 2155877046)) (.fork 2155878966 (.tip 2155877286) (.tip 2155878966)))) (.fork 2156401206 (.fork 2155942566 (.tip 2155879206) (.fork 2155944486 (.tip 2155942566) (.tip 2155944486))) (.fork 2156466726 (.fork 2156401446 (.tip 2156401206) (.tip 2156401446)) (.fork 2164297910 (.tip 2156466726) (.tip 2164297910)))))) (.fork 2684360102 (.fork 2164822310 (.fork 2164363430 (.fork 2164299830 (.tip 2164298150) (.fork 2164300070 (.tip 2164299830) (.tip 2164300070))) (.fork 2164365350 (.tip 2164363430) (.fork 2164822070 (.tip 2164365350) (.tip 2164822070)))) (.fork 2684358902 (.fork 2164887590 (.tip 2164822310) (.fork 2684357238 (.tip 2164887590) (.tip 2684357238))) (.fork 2684359350 (.fork 2684359142 (.tip 2684358902) (.tip 2684359142)) (.fork 2684359862 (.tip 2684359350) (.tip 2684359862))))) (.fork 2684393558 (.fork 2684361270 (.fork 2684360822 (.tip 2684360102) (.fork 2684361062 (.tip 2684360822) (.tip 2684361062))) (.fork 2684362022 (.fork 2684361782 (.tip 2684361270) (.tip 2684361782)) (.fork 2684393526 (.tip 2684362022) (.tip 2684393526)))) (.fork 2684425382 (.fork 2684424422 (.tip 2684393558) (.fork 2684424870 (.tip 2684424422) (.tip 2684424870))) (.fork 2684427302 (.fork 2684426342 (.tip 2684425382) (.tip 2684426342)) (.fork 2684489910 (.tip 2684427302) (.tip 2684489910)))))))) (.fork 2685928230 (.fork 2685014310 (.fork 2684883062 (.fork 2684621222 (.fork 2684555430 (.fork 2684491830 (.tip 2684490150) (.fork 2684492070 (.tip 2684491830) (.tip 2684492070))) (.fork 2684557350 (.tip 2684555430) (.fork 2684620982 (.tip 2684557350) (.tip 2684620982)))) (.fork 2684686502 (.fork 2684622902 (.tip 2684621222) (.fork 2684623142 (.tip 2684622902) (.tip 2684623142))) (.fork 2684879478 (.fork 2684688422 (.tip 2684686502) (.tip 2684688422)) (.fork 2684879718 (.tip 2684879478) (.tip 2684879718))))) (.fork 2684916006 (.fork 2684884022 (.fork 2684883302 (.tip 2684883062) (.fork 2684883510 (.tip 2684883302) (.tip 2684883510))) (.fork 2684915766 (.fork 2684884262 (.tip 2684884022) (.tip 2684884262)) (.fork 2684915798 (.tip 2684915766) (.tip 2684915798)))) (.fork 2684949030 (.fork 2684916038 (.tip 2684916006) (.fork 2684948582 (.tip 2684916038) (.tip 2684948582))) (.fork 2685010486 (.fork 2684949542 (.tip 2684949030) (.tip 2684949542)) (.fork 2685014070 (.tip 2685010486) (.tip 2685014070)))))) (.fork 2685407654 (.fork 2685177878 (.fork 2685141558 (.fork 2685046806 (.tip 2685014310) (.fork 2685079590 (.tip 2685046806) (.tip 2685079590))) (.fork 2685145142 (.tip 2685141558) (.fork 2685145382 (.tip 2685145142) (.tip 2685145382)))) (.fork 2685404070 (.fork 2685210662 (.tip 2685177878) (.fork 2685403830 (.tip 2685210662) (.tip 2685403830))) (.fork 2685405990 (.fork 2685405750 (.tip 2685404070) (.tip 2685405750)) (.fork 2685407414 (.tip 2685405990) (.tip 2685407414))))) (.fork 2685469350 (.fork 2685440150 (.fork 2685409334 (.tip 2685407654) (.fork 2685409574 (.tip 2685409334) (.tip 2685409574))) (.fork 2685442070 (.fork 2685440390 (.tip 2685440150) (.tip 2685440390)) (.fork 2685442310 (.tip 2685442070) (.tip 2685442310)))) (.fork 2685474854 (.fork 2685471270 (.tip 2685469350) (.fork 2685472934 (.tip 2685471270) (.tip 2685472934))) (.fork 2685507590 (.fork 2685505670 (.tip 2685474854) (.tip 2685505670)) (.fork 2685927990 (.tip 2685507590) (.tip 2685927990))))))) (.fork 2818576806 (.fork 2692814886 (.fork 2685997094 (.fork 2685964310 (.fork 2685931574 (.tip 2685928230) (.fork 2685931814 (.tip 2685931574) (.tip 2685931814))) (.fork 2685964550 (.tip 2685964310) (.fork 2685993510 (.tip 2685964550) (.tip 2685993510)))) (.fork 2692747686 (.fork 2686029830 (.tip 2685997094) (.fork 2692747446 (.tip 2686029830) (.tip 2692747446))) (.fork 2692749606 (.fork 2692749366 (.tip 2692747686) (.tip 2692749366)) (.fork 2692812966 (.tip 2692749606) (.tip 2692812966))))) (.fork 2701138214 (.fork 2693337126 (.fork 2693271606 (.tip 2692814886) (.fork 2693271846 (.tip 2693271606) (.tip 2693271846))) (.fork 2701136294 (.fork 2701136054 (.tip 2693337126) (.tip 2701136054)) (.fork 2701137974 (.tip 2701136294) (.tip 2701137974)))) (.fork 2701660214 (.fork 2701201574 (.tip 2701138214) (.fork 2701203494 (.tip 2701201574) (.tip 2701203494))) (.fork 2701725734 (.fork 2701660454 (.tip 2701660214) (.tip 2701660454)) (.fork 2818576566 (.tip 2701725734) (.tip 2818576566)))))) (.fork 3221786678 (.fork 2819100966 (.fork 2818642086 (.fork 2818578486 (.tip 2818576806) (.fork 2818578726 (.tip 2818578486) (.tip 2818578726))) (.fork 2818644006 (.tip 2818642086) (.fork 2819100726 (.tip 2818644006) (.tip 2819100726)))) (.fork 3221232182 (.fork 2819166246 (.tip 2819100966) (.fork 3221230262 (.tip 2819166246) (.tip 3221230262))) (.fork 3221295782 (.fork 3221264438 (.tip 3221232182) (.tip 3221264438)) (.fork 3221754422 (.tip 3221295782) (.tip 3221754422))))) (.fork 3758166182 (.fork 3758100662 (.fork 3221786918 (.tip 3221786678) (.fork 3221819942 (.tip 3221786918) (.tip 3221819942))) (.fork 3758102582 (.fork 3758100902 (.tip 3758100662) (.tip 3758100902)) (.fork 3758102822 (.tip 3758102582) (.tip 3758102822)))) (.fork 3758624822 (.fork 3758168102 (.tip 3758166182) (.fork 3758621238 (.tip 3758168102) (.tip 3758621238))) (.fork 3758657558 (.fork 3758625062 (.tip 3758624822) (.tip 3758625062)) (.fork 3758690342 (.tip 3758657558) (.tip 3758690342)))))))))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem good126 : block126.vals = (chunk8201_126 ++ chunk8201_127 ++ chunk8201_128 ++ chunk8201_129 ++ chunk8201_130 ++ chunk8201_131 ++ chunk8201_132 ++ chunk8201_133 ++ chunk8201_134).map Prod.fst := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def tree : Keys := (Keys.fork 538448950 (Keys.fork 34378022 (Keys.fork 1626166 (Keys.fork 643174 block0 block8) (Keys.fork 8655782 block16 block24)) (Keys.fork 537199286 (Keys.fork 269522998 block33 block41) (Keys.fork 537598244 block50 block58))) (Keys.fork 672143654 (Keys.fork 553670950 (Keys.fork 541104454 block67 block75) (Keys.fork 571511174 block84 block92)) (Keys.fork 1610700838 (Keys.fork 1073778934 block101 block109) (Keys.fork 1744902182 block118 block126))))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc8_16 (a : List Item) : a ++ (chunk8201_8 ++ chunk8201_9 ++ chunk8201_10 ++ chunk8201_11 ++ chunk8201_12 ++ chunk8201_13 ++ chunk8201_14 ++ chunk8201_15) = (a ++ chunk8201_8 ++ chunk8201_9 ++ chunk8201_10 ++ chunk8201_11 ++ chunk8201_12 ++ chunk8201_13 ++ chunk8201_14 ++ chunk8201_15) := by simp only [← List.append_assoc]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc0_16 : ((chunk8201_0 ++ chunk8201_1 ++ chunk8201_2 ++ chunk8201_3 ++ chunk8201_4 ++ chunk8201_5 ++ chunk8201_6 ++ chunk8201_7) ++ (chunk8201_8 ++ chunk8201_9 ++ chunk8201_10 ++ chunk8201_11 ++ chunk8201_12 ++ chunk8201_13 ++ chunk8201_14 ++ chunk8201_15)) = (chunk8201_0 ++ chunk8201_1 ++ chunk8201_2 ++ chunk8201_3 ++ chunk8201_4 ++ chunk8201_5 ++ chunk8201_6 ++ chunk8201_7 ++ chunk8201_8 ++ chunk8201_9 ++ chunk8201_10 ++ chunk8201_11 ++ chunk8201_12 ++ chunk8201_13 ++ chunk8201_14 ++ chunk8201_15) := acc8_16 (chunk8201_0 ++ chunk8201_1 ++ chunk8201_2 ++ chunk8201_3 ++ chunk8201_4 ++ chunk8201_5 ++ chunk8201_6 ++ chunk8201_7)
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc16_24 (a : List Item) : a ++ (chunk8201_16 ++ chunk8201_17 ++ chunk8201_18 ++ chunk8201_19 ++ chunk8201_20 ++ chunk8201_21 ++ chunk8201_22 ++ chunk8201_23) = (a ++ chunk8201_16 ++ chunk8201_17 ++ chunk8201_18 ++ chunk8201_19 ++ chunk8201_20 ++ chunk8201_21 ++ chunk8201_22 ++ chunk8201_23) := by simp only [← List.append_assoc]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc24_33 (a : List Item) : a ++ (chunk8201_24 ++ chunk8201_25 ++ chunk8201_26 ++ chunk8201_27 ++ chunk8201_28 ++ chunk8201_29 ++ chunk8201_30 ++ chunk8201_31 ++ chunk8201_32) = (a ++ chunk8201_24 ++ chunk8201_25 ++ chunk8201_26 ++ chunk8201_27 ++ chunk8201_28 ++ chunk8201_29 ++ chunk8201_30 ++ chunk8201_31 ++ chunk8201_32) := by simp only [← List.append_assoc]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc16_33 (a : List Item) : a ++ ((chunk8201_16 ++ chunk8201_17 ++ chunk8201_18 ++ chunk8201_19 ++ chunk8201_20 ++ chunk8201_21 ++ chunk8201_22 ++ chunk8201_23) ++ (chunk8201_24 ++ chunk8201_25 ++ chunk8201_26 ++ chunk8201_27 ++ chunk8201_28 ++ chunk8201_29 ++ chunk8201_30 ++ chunk8201_31 ++ chunk8201_32)) = (a ++ chunk8201_16 ++ chunk8201_17 ++ chunk8201_18 ++ chunk8201_19 ++ chunk8201_20 ++ chunk8201_21 ++ chunk8201_22 ++ chunk8201_23 ++ chunk8201_24 ++ chunk8201_25 ++ chunk8201_26 ++ chunk8201_27 ++ chunk8201_28 ++ chunk8201_29 ++ chunk8201_30 ++ chunk8201_31 ++ chunk8201_32) :=
  (List.append_assoc a (chunk8201_16 ++ chunk8201_17 ++ chunk8201_18 ++ chunk8201_19 ++ chunk8201_20 ++ chunk8201_21 ++ chunk8201_22 ++ chunk8201_23) (chunk8201_24 ++ chunk8201_25 ++ chunk8201_26 ++ chunk8201_27 ++ chunk8201_28 ++ chunk8201_29 ++ chunk8201_30 ++ chunk8201_31 ++ chunk8201_32)).symm.trans
    ((congrArg (fun v : List Item => v ++ (chunk8201_24 ++ chunk8201_25 ++ chunk8201_26 ++ chunk8201_27 ++ chunk8201_28 ++ chunk8201_29 ++ chunk8201_30 ++ chunk8201_31 ++ chunk8201_32)) (acc16_24 a)).trans
      (acc24_33 (a ++ chunk8201_16 ++ chunk8201_17 ++ chunk8201_18 ++ chunk8201_19 ++ chunk8201_20 ++ chunk8201_21 ++ chunk8201_22 ++ chunk8201_23)))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc0_33 : (((chunk8201_0 ++ chunk8201_1 ++ chunk8201_2 ++ chunk8201_3 ++ chunk8201_4 ++ chunk8201_5 ++ chunk8201_6 ++ chunk8201_7) ++ (chunk8201_8 ++ chunk8201_9 ++ chunk8201_10 ++ chunk8201_11 ++ chunk8201_12 ++ chunk8201_13 ++ chunk8201_14 ++ chunk8201_15)) ++ ((chunk8201_16 ++ chunk8201_17 ++ chunk8201_18 ++ chunk8201_19 ++ chunk8201_20 ++ chunk8201_21 ++ chunk8201_22 ++ chunk8201_23) ++ (chunk8201_24 ++ chunk8201_25 ++ chunk8201_26 ++ chunk8201_27 ++ chunk8201_28 ++ chunk8201_29 ++ chunk8201_30 ++ chunk8201_31 ++ chunk8201_32))) = (chunk8201_0 ++ chunk8201_1 ++ chunk8201_2 ++ chunk8201_3 ++ chunk8201_4 ++ chunk8201_5 ++ chunk8201_6 ++ chunk8201_7 ++ chunk8201_8 ++ chunk8201_9 ++ chunk8201_10 ++ chunk8201_11 ++ chunk8201_12 ++ chunk8201_13 ++ chunk8201_14 ++ chunk8201_15 ++ chunk8201_16 ++ chunk8201_17 ++ chunk8201_18 ++ chunk8201_19 ++ chunk8201_20 ++ chunk8201_21 ++ chunk8201_22 ++ chunk8201_23 ++ chunk8201_24 ++ chunk8201_25 ++ chunk8201_26 ++ chunk8201_27 ++ chunk8201_28 ++ chunk8201_29 ++ chunk8201_30 ++ chunk8201_31 ++ chunk8201_32) := (congrArg (fun v : List Item => v ++ ((chunk8201_16 ++ chunk8201_17 ++ chunk8201_18 ++ chunk8201_19 ++ chunk8201_20 ++ chunk8201_21 ++ chunk8201_22 ++ chunk8201_23) ++ (chunk8201_24 ++ chunk8201_25 ++ chunk8201_26 ++ chunk8201_27 ++ chunk8201_28 ++ chunk8201_29 ++ chunk8201_30 ++ chunk8201_31 ++ chunk8201_32))) acc0_16).trans (acc16_33 (chunk8201_0 ++ chunk8201_1 ++ chunk8201_2 ++ chunk8201_3 ++ chunk8201_4 ++ chunk8201_5 ++ chunk8201_6 ++ chunk8201_7 ++ chunk8201_8 ++ chunk8201_9 ++ chunk8201_10 ++ chunk8201_11 ++ chunk8201_12 ++ chunk8201_13 ++ chunk8201_14 ++ chunk8201_15))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc33_41 (a : List Item) : a ++ (chunk8201_33 ++ chunk8201_34 ++ chunk8201_35 ++ chunk8201_36 ++ chunk8201_37 ++ chunk8201_38 ++ chunk8201_39 ++ chunk8201_40) = (a ++ chunk8201_33 ++ chunk8201_34 ++ chunk8201_35 ++ chunk8201_36 ++ chunk8201_37 ++ chunk8201_38 ++ chunk8201_39 ++ chunk8201_40) := by simp only [← List.append_assoc]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc41_50 (a : List Item) : a ++ (chunk8201_41 ++ chunk8201_42 ++ chunk8201_43 ++ chunk8201_44 ++ chunk8201_45 ++ chunk8201_46 ++ chunk8201_47 ++ chunk8201_48 ++ chunk8201_49) = (a ++ chunk8201_41 ++ chunk8201_42 ++ chunk8201_43 ++ chunk8201_44 ++ chunk8201_45 ++ chunk8201_46 ++ chunk8201_47 ++ chunk8201_48 ++ chunk8201_49) := by simp only [← List.append_assoc]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc33_50 (a : List Item) : a ++ ((chunk8201_33 ++ chunk8201_34 ++ chunk8201_35 ++ chunk8201_36 ++ chunk8201_37 ++ chunk8201_38 ++ chunk8201_39 ++ chunk8201_40) ++ (chunk8201_41 ++ chunk8201_42 ++ chunk8201_43 ++ chunk8201_44 ++ chunk8201_45 ++ chunk8201_46 ++ chunk8201_47 ++ chunk8201_48 ++ chunk8201_49)) = (a ++ chunk8201_33 ++ chunk8201_34 ++ chunk8201_35 ++ chunk8201_36 ++ chunk8201_37 ++ chunk8201_38 ++ chunk8201_39 ++ chunk8201_40 ++ chunk8201_41 ++ chunk8201_42 ++ chunk8201_43 ++ chunk8201_44 ++ chunk8201_45 ++ chunk8201_46 ++ chunk8201_47 ++ chunk8201_48 ++ chunk8201_49) :=
  (List.append_assoc a (chunk8201_33 ++ chunk8201_34 ++ chunk8201_35 ++ chunk8201_36 ++ chunk8201_37 ++ chunk8201_38 ++ chunk8201_39 ++ chunk8201_40) (chunk8201_41 ++ chunk8201_42 ++ chunk8201_43 ++ chunk8201_44 ++ chunk8201_45 ++ chunk8201_46 ++ chunk8201_47 ++ chunk8201_48 ++ chunk8201_49)).symm.trans
    ((congrArg (fun v : List Item => v ++ (chunk8201_41 ++ chunk8201_42 ++ chunk8201_43 ++ chunk8201_44 ++ chunk8201_45 ++ chunk8201_46 ++ chunk8201_47 ++ chunk8201_48 ++ chunk8201_49)) (acc33_41 a)).trans
      (acc41_50 (a ++ chunk8201_33 ++ chunk8201_34 ++ chunk8201_35 ++ chunk8201_36 ++ chunk8201_37 ++ chunk8201_38 ++ chunk8201_39 ++ chunk8201_40)))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc50_58 (a : List Item) : a ++ (chunk8201_50 ++ chunk8201_51 ++ chunk8201_52 ++ chunk8201_53 ++ chunk8201_54 ++ chunk8201_55 ++ chunk8201_56 ++ chunk8201_57) = (a ++ chunk8201_50 ++ chunk8201_51 ++ chunk8201_52 ++ chunk8201_53 ++ chunk8201_54 ++ chunk8201_55 ++ chunk8201_56 ++ chunk8201_57) := by simp only [← List.append_assoc]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc58_67 (a : List Item) : a ++ (chunk8201_58 ++ chunk8201_59 ++ chunk8201_60 ++ chunk8201_61 ++ chunk8201_62 ++ chunk8201_63 ++ chunk8201_64 ++ chunk8201_65 ++ chunk8201_66) = (a ++ chunk8201_58 ++ chunk8201_59 ++ chunk8201_60 ++ chunk8201_61 ++ chunk8201_62 ++ chunk8201_63 ++ chunk8201_64 ++ chunk8201_65 ++ chunk8201_66) := by simp only [← List.append_assoc]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc50_67 (a : List Item) : a ++ ((chunk8201_50 ++ chunk8201_51 ++ chunk8201_52 ++ chunk8201_53 ++ chunk8201_54 ++ chunk8201_55 ++ chunk8201_56 ++ chunk8201_57) ++ (chunk8201_58 ++ chunk8201_59 ++ chunk8201_60 ++ chunk8201_61 ++ chunk8201_62 ++ chunk8201_63 ++ chunk8201_64 ++ chunk8201_65 ++ chunk8201_66)) = (a ++ chunk8201_50 ++ chunk8201_51 ++ chunk8201_52 ++ chunk8201_53 ++ chunk8201_54 ++ chunk8201_55 ++ chunk8201_56 ++ chunk8201_57 ++ chunk8201_58 ++ chunk8201_59 ++ chunk8201_60 ++ chunk8201_61 ++ chunk8201_62 ++ chunk8201_63 ++ chunk8201_64 ++ chunk8201_65 ++ chunk8201_66) :=
  (List.append_assoc a (chunk8201_50 ++ chunk8201_51 ++ chunk8201_52 ++ chunk8201_53 ++ chunk8201_54 ++ chunk8201_55 ++ chunk8201_56 ++ chunk8201_57) (chunk8201_58 ++ chunk8201_59 ++ chunk8201_60 ++ chunk8201_61 ++ chunk8201_62 ++ chunk8201_63 ++ chunk8201_64 ++ chunk8201_65 ++ chunk8201_66)).symm.trans
    ((congrArg (fun v : List Item => v ++ (chunk8201_58 ++ chunk8201_59 ++ chunk8201_60 ++ chunk8201_61 ++ chunk8201_62 ++ chunk8201_63 ++ chunk8201_64 ++ chunk8201_65 ++ chunk8201_66)) (acc50_58 a)).trans
      (acc58_67 (a ++ chunk8201_50 ++ chunk8201_51 ++ chunk8201_52 ++ chunk8201_53 ++ chunk8201_54 ++ chunk8201_55 ++ chunk8201_56 ++ chunk8201_57)))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc33_67 (a : List Item) : a ++ (((chunk8201_33 ++ chunk8201_34 ++ chunk8201_35 ++ chunk8201_36 ++ chunk8201_37 ++ chunk8201_38 ++ chunk8201_39 ++ chunk8201_40) ++ (chunk8201_41 ++ chunk8201_42 ++ chunk8201_43 ++ chunk8201_44 ++ chunk8201_45 ++ chunk8201_46 ++ chunk8201_47 ++ chunk8201_48 ++ chunk8201_49)) ++ ((chunk8201_50 ++ chunk8201_51 ++ chunk8201_52 ++ chunk8201_53 ++ chunk8201_54 ++ chunk8201_55 ++ chunk8201_56 ++ chunk8201_57) ++ (chunk8201_58 ++ chunk8201_59 ++ chunk8201_60 ++ chunk8201_61 ++ chunk8201_62 ++ chunk8201_63 ++ chunk8201_64 ++ chunk8201_65 ++ chunk8201_66))) = (a ++ chunk8201_33 ++ chunk8201_34 ++ chunk8201_35 ++ chunk8201_36 ++ chunk8201_37 ++ chunk8201_38 ++ chunk8201_39 ++ chunk8201_40 ++ chunk8201_41 ++ chunk8201_42 ++ chunk8201_43 ++ chunk8201_44 ++ chunk8201_45 ++ chunk8201_46 ++ chunk8201_47 ++ chunk8201_48 ++ chunk8201_49 ++ chunk8201_50 ++ chunk8201_51 ++ chunk8201_52 ++ chunk8201_53 ++ chunk8201_54 ++ chunk8201_55 ++ chunk8201_56 ++ chunk8201_57 ++ chunk8201_58 ++ chunk8201_59 ++ chunk8201_60 ++ chunk8201_61 ++ chunk8201_62 ++ chunk8201_63 ++ chunk8201_64 ++ chunk8201_65 ++ chunk8201_66) :=
  (List.append_assoc a ((chunk8201_33 ++ chunk8201_34 ++ chunk8201_35 ++ chunk8201_36 ++ chunk8201_37 ++ chunk8201_38 ++ chunk8201_39 ++ chunk8201_40) ++ (chunk8201_41 ++ chunk8201_42 ++ chunk8201_43 ++ chunk8201_44 ++ chunk8201_45 ++ chunk8201_46 ++ chunk8201_47 ++ chunk8201_48 ++ chunk8201_49)) ((chunk8201_50 ++ chunk8201_51 ++ chunk8201_52 ++ chunk8201_53 ++ chunk8201_54 ++ chunk8201_55 ++ chunk8201_56 ++ chunk8201_57) ++ (chunk8201_58 ++ chunk8201_59 ++ chunk8201_60 ++ chunk8201_61 ++ chunk8201_62 ++ chunk8201_63 ++ chunk8201_64 ++ chunk8201_65 ++ chunk8201_66))).symm.trans
    ((congrArg (fun v : List Item => v ++ ((chunk8201_50 ++ chunk8201_51 ++ chunk8201_52 ++ chunk8201_53 ++ chunk8201_54 ++ chunk8201_55 ++ chunk8201_56 ++ chunk8201_57) ++ (chunk8201_58 ++ chunk8201_59 ++ chunk8201_60 ++ chunk8201_61 ++ chunk8201_62 ++ chunk8201_63 ++ chunk8201_64 ++ chunk8201_65 ++ chunk8201_66))) (acc33_50 a)).trans
      (acc50_67 (a ++ chunk8201_33 ++ chunk8201_34 ++ chunk8201_35 ++ chunk8201_36 ++ chunk8201_37 ++ chunk8201_38 ++ chunk8201_39 ++ chunk8201_40 ++ chunk8201_41 ++ chunk8201_42 ++ chunk8201_43 ++ chunk8201_44 ++ chunk8201_45 ++ chunk8201_46 ++ chunk8201_47 ++ chunk8201_48 ++ chunk8201_49)))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc0_67 : ((((chunk8201_0 ++ chunk8201_1 ++ chunk8201_2 ++ chunk8201_3 ++ chunk8201_4 ++ chunk8201_5 ++ chunk8201_6 ++ chunk8201_7) ++ (chunk8201_8 ++ chunk8201_9 ++ chunk8201_10 ++ chunk8201_11 ++ chunk8201_12 ++ chunk8201_13 ++ chunk8201_14 ++ chunk8201_15)) ++ ((chunk8201_16 ++ chunk8201_17 ++ chunk8201_18 ++ chunk8201_19 ++ chunk8201_20 ++ chunk8201_21 ++ chunk8201_22 ++ chunk8201_23) ++ (chunk8201_24 ++ chunk8201_25 ++ chunk8201_26 ++ chunk8201_27 ++ chunk8201_28 ++ chunk8201_29 ++ chunk8201_30 ++ chunk8201_31 ++ chunk8201_32))) ++ (((chunk8201_33 ++ chunk8201_34 ++ chunk8201_35 ++ chunk8201_36 ++ chunk8201_37 ++ chunk8201_38 ++ chunk8201_39 ++ chunk8201_40) ++ (chunk8201_41 ++ chunk8201_42 ++ chunk8201_43 ++ chunk8201_44 ++ chunk8201_45 ++ chunk8201_46 ++ chunk8201_47 ++ chunk8201_48 ++ chunk8201_49)) ++ ((chunk8201_50 ++ chunk8201_51 ++ chunk8201_52 ++ chunk8201_53 ++ chunk8201_54 ++ chunk8201_55 ++ chunk8201_56 ++ chunk8201_57) ++ (chunk8201_58 ++ chunk8201_59 ++ chunk8201_60 ++ chunk8201_61 ++ chunk8201_62 ++ chunk8201_63 ++ chunk8201_64 ++ chunk8201_65 ++ chunk8201_66)))) = (chunk8201_0 ++ chunk8201_1 ++ chunk8201_2 ++ chunk8201_3 ++ chunk8201_4 ++ chunk8201_5 ++ chunk8201_6 ++ chunk8201_7 ++ chunk8201_8 ++ chunk8201_9 ++ chunk8201_10 ++ chunk8201_11 ++ chunk8201_12 ++ chunk8201_13 ++ chunk8201_14 ++ chunk8201_15 ++ chunk8201_16 ++ chunk8201_17 ++ chunk8201_18 ++ chunk8201_19 ++ chunk8201_20 ++ chunk8201_21 ++ chunk8201_22 ++ chunk8201_23 ++ chunk8201_24 ++ chunk8201_25 ++ chunk8201_26 ++ chunk8201_27 ++ chunk8201_28 ++ chunk8201_29 ++ chunk8201_30 ++ chunk8201_31 ++ chunk8201_32 ++ chunk8201_33 ++ chunk8201_34 ++ chunk8201_35 ++ chunk8201_36 ++ chunk8201_37 ++ chunk8201_38 ++ chunk8201_39 ++ chunk8201_40 ++ chunk8201_41 ++ chunk8201_42 ++ chunk8201_43 ++ chunk8201_44 ++ chunk8201_45 ++ chunk8201_46 ++ chunk8201_47 ++ chunk8201_48 ++ chunk8201_49 ++ chunk8201_50 ++ chunk8201_51 ++ chunk8201_52 ++ chunk8201_53 ++ chunk8201_54 ++ chunk8201_55 ++ chunk8201_56 ++ chunk8201_57 ++ chunk8201_58 ++ chunk8201_59 ++ chunk8201_60 ++ chunk8201_61 ++ chunk8201_62 ++ chunk8201_63 ++ chunk8201_64 ++ chunk8201_65 ++ chunk8201_66) := (congrArg (fun v : List Item => v ++ (((chunk8201_33 ++ chunk8201_34 ++ chunk8201_35 ++ chunk8201_36 ++ chunk8201_37 ++ chunk8201_38 ++ chunk8201_39 ++ chunk8201_40) ++ (chunk8201_41 ++ chunk8201_42 ++ chunk8201_43 ++ chunk8201_44 ++ chunk8201_45 ++ chunk8201_46 ++ chunk8201_47 ++ chunk8201_48 ++ chunk8201_49)) ++ ((chunk8201_50 ++ chunk8201_51 ++ chunk8201_52 ++ chunk8201_53 ++ chunk8201_54 ++ chunk8201_55 ++ chunk8201_56 ++ chunk8201_57) ++ (chunk8201_58 ++ chunk8201_59 ++ chunk8201_60 ++ chunk8201_61 ++ chunk8201_62 ++ chunk8201_63 ++ chunk8201_64 ++ chunk8201_65 ++ chunk8201_66)))) acc0_33).trans (acc33_67 (chunk8201_0 ++ chunk8201_1 ++ chunk8201_2 ++ chunk8201_3 ++ chunk8201_4 ++ chunk8201_5 ++ chunk8201_6 ++ chunk8201_7 ++ chunk8201_8 ++ chunk8201_9 ++ chunk8201_10 ++ chunk8201_11 ++ chunk8201_12 ++ chunk8201_13 ++ chunk8201_14 ++ chunk8201_15 ++ chunk8201_16 ++ chunk8201_17 ++ chunk8201_18 ++ chunk8201_19 ++ chunk8201_20 ++ chunk8201_21 ++ chunk8201_22 ++ chunk8201_23 ++ chunk8201_24 ++ chunk8201_25 ++ chunk8201_26 ++ chunk8201_27 ++ chunk8201_28 ++ chunk8201_29 ++ chunk8201_30 ++ chunk8201_31 ++ chunk8201_32))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc67_75 (a : List Item) : a ++ (chunk8201_67 ++ chunk8201_68 ++ chunk8201_69 ++ chunk8201_70 ++ chunk8201_71 ++ chunk8201_72 ++ chunk8201_73 ++ chunk8201_74) = (a ++ chunk8201_67 ++ chunk8201_68 ++ chunk8201_69 ++ chunk8201_70 ++ chunk8201_71 ++ chunk8201_72 ++ chunk8201_73 ++ chunk8201_74) := by simp only [← List.append_assoc]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc75_84 (a : List Item) : a ++ (chunk8201_75 ++ chunk8201_76 ++ chunk8201_77 ++ chunk8201_78 ++ chunk8201_79 ++ chunk8201_80 ++ chunk8201_81 ++ chunk8201_82 ++ chunk8201_83) = (a ++ chunk8201_75 ++ chunk8201_76 ++ chunk8201_77 ++ chunk8201_78 ++ chunk8201_79 ++ chunk8201_80 ++ chunk8201_81 ++ chunk8201_82 ++ chunk8201_83) := by simp only [← List.append_assoc]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc67_84 (a : List Item) : a ++ ((chunk8201_67 ++ chunk8201_68 ++ chunk8201_69 ++ chunk8201_70 ++ chunk8201_71 ++ chunk8201_72 ++ chunk8201_73 ++ chunk8201_74) ++ (chunk8201_75 ++ chunk8201_76 ++ chunk8201_77 ++ chunk8201_78 ++ chunk8201_79 ++ chunk8201_80 ++ chunk8201_81 ++ chunk8201_82 ++ chunk8201_83)) = (a ++ chunk8201_67 ++ chunk8201_68 ++ chunk8201_69 ++ chunk8201_70 ++ chunk8201_71 ++ chunk8201_72 ++ chunk8201_73 ++ chunk8201_74 ++ chunk8201_75 ++ chunk8201_76 ++ chunk8201_77 ++ chunk8201_78 ++ chunk8201_79 ++ chunk8201_80 ++ chunk8201_81 ++ chunk8201_82 ++ chunk8201_83) :=
  (List.append_assoc a (chunk8201_67 ++ chunk8201_68 ++ chunk8201_69 ++ chunk8201_70 ++ chunk8201_71 ++ chunk8201_72 ++ chunk8201_73 ++ chunk8201_74) (chunk8201_75 ++ chunk8201_76 ++ chunk8201_77 ++ chunk8201_78 ++ chunk8201_79 ++ chunk8201_80 ++ chunk8201_81 ++ chunk8201_82 ++ chunk8201_83)).symm.trans
    ((congrArg (fun v : List Item => v ++ (chunk8201_75 ++ chunk8201_76 ++ chunk8201_77 ++ chunk8201_78 ++ chunk8201_79 ++ chunk8201_80 ++ chunk8201_81 ++ chunk8201_82 ++ chunk8201_83)) (acc67_75 a)).trans
      (acc75_84 (a ++ chunk8201_67 ++ chunk8201_68 ++ chunk8201_69 ++ chunk8201_70 ++ chunk8201_71 ++ chunk8201_72 ++ chunk8201_73 ++ chunk8201_74)))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc84_92 (a : List Item) : a ++ (chunk8201_84 ++ chunk8201_85 ++ chunk8201_86 ++ chunk8201_87 ++ chunk8201_88 ++ chunk8201_89 ++ chunk8201_90 ++ chunk8201_91) = (a ++ chunk8201_84 ++ chunk8201_85 ++ chunk8201_86 ++ chunk8201_87 ++ chunk8201_88 ++ chunk8201_89 ++ chunk8201_90 ++ chunk8201_91) := by simp only [← List.append_assoc]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc92_101 (a : List Item) : a ++ (chunk8201_92 ++ chunk8201_93 ++ chunk8201_94 ++ chunk8201_95 ++ chunk8201_96 ++ chunk8201_97 ++ chunk8201_98 ++ chunk8201_99 ++ chunk8201_100) = (a ++ chunk8201_92 ++ chunk8201_93 ++ chunk8201_94 ++ chunk8201_95 ++ chunk8201_96 ++ chunk8201_97 ++ chunk8201_98 ++ chunk8201_99 ++ chunk8201_100) := by simp only [← List.append_assoc]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc84_101 (a : List Item) : a ++ ((chunk8201_84 ++ chunk8201_85 ++ chunk8201_86 ++ chunk8201_87 ++ chunk8201_88 ++ chunk8201_89 ++ chunk8201_90 ++ chunk8201_91) ++ (chunk8201_92 ++ chunk8201_93 ++ chunk8201_94 ++ chunk8201_95 ++ chunk8201_96 ++ chunk8201_97 ++ chunk8201_98 ++ chunk8201_99 ++ chunk8201_100)) = (a ++ chunk8201_84 ++ chunk8201_85 ++ chunk8201_86 ++ chunk8201_87 ++ chunk8201_88 ++ chunk8201_89 ++ chunk8201_90 ++ chunk8201_91 ++ chunk8201_92 ++ chunk8201_93 ++ chunk8201_94 ++ chunk8201_95 ++ chunk8201_96 ++ chunk8201_97 ++ chunk8201_98 ++ chunk8201_99 ++ chunk8201_100) :=
  (List.append_assoc a (chunk8201_84 ++ chunk8201_85 ++ chunk8201_86 ++ chunk8201_87 ++ chunk8201_88 ++ chunk8201_89 ++ chunk8201_90 ++ chunk8201_91) (chunk8201_92 ++ chunk8201_93 ++ chunk8201_94 ++ chunk8201_95 ++ chunk8201_96 ++ chunk8201_97 ++ chunk8201_98 ++ chunk8201_99 ++ chunk8201_100)).symm.trans
    ((congrArg (fun v : List Item => v ++ (chunk8201_92 ++ chunk8201_93 ++ chunk8201_94 ++ chunk8201_95 ++ chunk8201_96 ++ chunk8201_97 ++ chunk8201_98 ++ chunk8201_99 ++ chunk8201_100)) (acc84_92 a)).trans
      (acc92_101 (a ++ chunk8201_84 ++ chunk8201_85 ++ chunk8201_86 ++ chunk8201_87 ++ chunk8201_88 ++ chunk8201_89 ++ chunk8201_90 ++ chunk8201_91)))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc67_101 (a : List Item) : a ++ (((chunk8201_67 ++ chunk8201_68 ++ chunk8201_69 ++ chunk8201_70 ++ chunk8201_71 ++ chunk8201_72 ++ chunk8201_73 ++ chunk8201_74) ++ (chunk8201_75 ++ chunk8201_76 ++ chunk8201_77 ++ chunk8201_78 ++ chunk8201_79 ++ chunk8201_80 ++ chunk8201_81 ++ chunk8201_82 ++ chunk8201_83)) ++ ((chunk8201_84 ++ chunk8201_85 ++ chunk8201_86 ++ chunk8201_87 ++ chunk8201_88 ++ chunk8201_89 ++ chunk8201_90 ++ chunk8201_91) ++ (chunk8201_92 ++ chunk8201_93 ++ chunk8201_94 ++ chunk8201_95 ++ chunk8201_96 ++ chunk8201_97 ++ chunk8201_98 ++ chunk8201_99 ++ chunk8201_100))) = (a ++ chunk8201_67 ++ chunk8201_68 ++ chunk8201_69 ++ chunk8201_70 ++ chunk8201_71 ++ chunk8201_72 ++ chunk8201_73 ++ chunk8201_74 ++ chunk8201_75 ++ chunk8201_76 ++ chunk8201_77 ++ chunk8201_78 ++ chunk8201_79 ++ chunk8201_80 ++ chunk8201_81 ++ chunk8201_82 ++ chunk8201_83 ++ chunk8201_84 ++ chunk8201_85 ++ chunk8201_86 ++ chunk8201_87 ++ chunk8201_88 ++ chunk8201_89 ++ chunk8201_90 ++ chunk8201_91 ++ chunk8201_92 ++ chunk8201_93 ++ chunk8201_94 ++ chunk8201_95 ++ chunk8201_96 ++ chunk8201_97 ++ chunk8201_98 ++ chunk8201_99 ++ chunk8201_100) :=
  (List.append_assoc a ((chunk8201_67 ++ chunk8201_68 ++ chunk8201_69 ++ chunk8201_70 ++ chunk8201_71 ++ chunk8201_72 ++ chunk8201_73 ++ chunk8201_74) ++ (chunk8201_75 ++ chunk8201_76 ++ chunk8201_77 ++ chunk8201_78 ++ chunk8201_79 ++ chunk8201_80 ++ chunk8201_81 ++ chunk8201_82 ++ chunk8201_83)) ((chunk8201_84 ++ chunk8201_85 ++ chunk8201_86 ++ chunk8201_87 ++ chunk8201_88 ++ chunk8201_89 ++ chunk8201_90 ++ chunk8201_91) ++ (chunk8201_92 ++ chunk8201_93 ++ chunk8201_94 ++ chunk8201_95 ++ chunk8201_96 ++ chunk8201_97 ++ chunk8201_98 ++ chunk8201_99 ++ chunk8201_100))).symm.trans
    ((congrArg (fun v : List Item => v ++ ((chunk8201_84 ++ chunk8201_85 ++ chunk8201_86 ++ chunk8201_87 ++ chunk8201_88 ++ chunk8201_89 ++ chunk8201_90 ++ chunk8201_91) ++ (chunk8201_92 ++ chunk8201_93 ++ chunk8201_94 ++ chunk8201_95 ++ chunk8201_96 ++ chunk8201_97 ++ chunk8201_98 ++ chunk8201_99 ++ chunk8201_100))) (acc67_84 a)).trans
      (acc84_101 (a ++ chunk8201_67 ++ chunk8201_68 ++ chunk8201_69 ++ chunk8201_70 ++ chunk8201_71 ++ chunk8201_72 ++ chunk8201_73 ++ chunk8201_74 ++ chunk8201_75 ++ chunk8201_76 ++ chunk8201_77 ++ chunk8201_78 ++ chunk8201_79 ++ chunk8201_80 ++ chunk8201_81 ++ chunk8201_82 ++ chunk8201_83)))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc101_109 (a : List Item) : a ++ (chunk8201_101 ++ chunk8201_102 ++ chunk8201_103 ++ chunk8201_104 ++ chunk8201_105 ++ chunk8201_106 ++ chunk8201_107 ++ chunk8201_108) = (a ++ chunk8201_101 ++ chunk8201_102 ++ chunk8201_103 ++ chunk8201_104 ++ chunk8201_105 ++ chunk8201_106 ++ chunk8201_107 ++ chunk8201_108) := by simp only [← List.append_assoc]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc109_118 (a : List Item) : a ++ (chunk8201_109 ++ chunk8201_110 ++ chunk8201_111 ++ chunk8201_112 ++ chunk8201_113 ++ chunk8201_114 ++ chunk8201_115 ++ chunk8201_116 ++ chunk8201_117) = (a ++ chunk8201_109 ++ chunk8201_110 ++ chunk8201_111 ++ chunk8201_112 ++ chunk8201_113 ++ chunk8201_114 ++ chunk8201_115 ++ chunk8201_116 ++ chunk8201_117) := by simp only [← List.append_assoc]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc101_118 (a : List Item) : a ++ ((chunk8201_101 ++ chunk8201_102 ++ chunk8201_103 ++ chunk8201_104 ++ chunk8201_105 ++ chunk8201_106 ++ chunk8201_107 ++ chunk8201_108) ++ (chunk8201_109 ++ chunk8201_110 ++ chunk8201_111 ++ chunk8201_112 ++ chunk8201_113 ++ chunk8201_114 ++ chunk8201_115 ++ chunk8201_116 ++ chunk8201_117)) = (a ++ chunk8201_101 ++ chunk8201_102 ++ chunk8201_103 ++ chunk8201_104 ++ chunk8201_105 ++ chunk8201_106 ++ chunk8201_107 ++ chunk8201_108 ++ chunk8201_109 ++ chunk8201_110 ++ chunk8201_111 ++ chunk8201_112 ++ chunk8201_113 ++ chunk8201_114 ++ chunk8201_115 ++ chunk8201_116 ++ chunk8201_117) :=
  (List.append_assoc a (chunk8201_101 ++ chunk8201_102 ++ chunk8201_103 ++ chunk8201_104 ++ chunk8201_105 ++ chunk8201_106 ++ chunk8201_107 ++ chunk8201_108) (chunk8201_109 ++ chunk8201_110 ++ chunk8201_111 ++ chunk8201_112 ++ chunk8201_113 ++ chunk8201_114 ++ chunk8201_115 ++ chunk8201_116 ++ chunk8201_117)).symm.trans
    ((congrArg (fun v : List Item => v ++ (chunk8201_109 ++ chunk8201_110 ++ chunk8201_111 ++ chunk8201_112 ++ chunk8201_113 ++ chunk8201_114 ++ chunk8201_115 ++ chunk8201_116 ++ chunk8201_117)) (acc101_109 a)).trans
      (acc109_118 (a ++ chunk8201_101 ++ chunk8201_102 ++ chunk8201_103 ++ chunk8201_104 ++ chunk8201_105 ++ chunk8201_106 ++ chunk8201_107 ++ chunk8201_108)))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc118_126 (a : List Item) : a ++ (chunk8201_118 ++ chunk8201_119 ++ chunk8201_120 ++ chunk8201_121 ++ chunk8201_122 ++ chunk8201_123 ++ chunk8201_124 ++ chunk8201_125) = (a ++ chunk8201_118 ++ chunk8201_119 ++ chunk8201_120 ++ chunk8201_121 ++ chunk8201_122 ++ chunk8201_123 ++ chunk8201_124 ++ chunk8201_125) := by simp only [← List.append_assoc]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc126_135 (a : List Item) : a ++ (chunk8201_126 ++ chunk8201_127 ++ chunk8201_128 ++ chunk8201_129 ++ chunk8201_130 ++ chunk8201_131 ++ chunk8201_132 ++ chunk8201_133 ++ chunk8201_134) = (a ++ chunk8201_126 ++ chunk8201_127 ++ chunk8201_128 ++ chunk8201_129 ++ chunk8201_130 ++ chunk8201_131 ++ chunk8201_132 ++ chunk8201_133 ++ chunk8201_134) := by simp only [← List.append_assoc]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc118_135 (a : List Item) : a ++ ((chunk8201_118 ++ chunk8201_119 ++ chunk8201_120 ++ chunk8201_121 ++ chunk8201_122 ++ chunk8201_123 ++ chunk8201_124 ++ chunk8201_125) ++ (chunk8201_126 ++ chunk8201_127 ++ chunk8201_128 ++ chunk8201_129 ++ chunk8201_130 ++ chunk8201_131 ++ chunk8201_132 ++ chunk8201_133 ++ chunk8201_134)) = (a ++ chunk8201_118 ++ chunk8201_119 ++ chunk8201_120 ++ chunk8201_121 ++ chunk8201_122 ++ chunk8201_123 ++ chunk8201_124 ++ chunk8201_125 ++ chunk8201_126 ++ chunk8201_127 ++ chunk8201_128 ++ chunk8201_129 ++ chunk8201_130 ++ chunk8201_131 ++ chunk8201_132 ++ chunk8201_133 ++ chunk8201_134) :=
  (List.append_assoc a (chunk8201_118 ++ chunk8201_119 ++ chunk8201_120 ++ chunk8201_121 ++ chunk8201_122 ++ chunk8201_123 ++ chunk8201_124 ++ chunk8201_125) (chunk8201_126 ++ chunk8201_127 ++ chunk8201_128 ++ chunk8201_129 ++ chunk8201_130 ++ chunk8201_131 ++ chunk8201_132 ++ chunk8201_133 ++ chunk8201_134)).symm.trans
    ((congrArg (fun v : List Item => v ++ (chunk8201_126 ++ chunk8201_127 ++ chunk8201_128 ++ chunk8201_129 ++ chunk8201_130 ++ chunk8201_131 ++ chunk8201_132 ++ chunk8201_133 ++ chunk8201_134)) (acc118_126 a)).trans
      (acc126_135 (a ++ chunk8201_118 ++ chunk8201_119 ++ chunk8201_120 ++ chunk8201_121 ++ chunk8201_122 ++ chunk8201_123 ++ chunk8201_124 ++ chunk8201_125)))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc101_135 (a : List Item) : a ++ (((chunk8201_101 ++ chunk8201_102 ++ chunk8201_103 ++ chunk8201_104 ++ chunk8201_105 ++ chunk8201_106 ++ chunk8201_107 ++ chunk8201_108) ++ (chunk8201_109 ++ chunk8201_110 ++ chunk8201_111 ++ chunk8201_112 ++ chunk8201_113 ++ chunk8201_114 ++ chunk8201_115 ++ chunk8201_116 ++ chunk8201_117)) ++ ((chunk8201_118 ++ chunk8201_119 ++ chunk8201_120 ++ chunk8201_121 ++ chunk8201_122 ++ chunk8201_123 ++ chunk8201_124 ++ chunk8201_125) ++ (chunk8201_126 ++ chunk8201_127 ++ chunk8201_128 ++ chunk8201_129 ++ chunk8201_130 ++ chunk8201_131 ++ chunk8201_132 ++ chunk8201_133 ++ chunk8201_134))) = (a ++ chunk8201_101 ++ chunk8201_102 ++ chunk8201_103 ++ chunk8201_104 ++ chunk8201_105 ++ chunk8201_106 ++ chunk8201_107 ++ chunk8201_108 ++ chunk8201_109 ++ chunk8201_110 ++ chunk8201_111 ++ chunk8201_112 ++ chunk8201_113 ++ chunk8201_114 ++ chunk8201_115 ++ chunk8201_116 ++ chunk8201_117 ++ chunk8201_118 ++ chunk8201_119 ++ chunk8201_120 ++ chunk8201_121 ++ chunk8201_122 ++ chunk8201_123 ++ chunk8201_124 ++ chunk8201_125 ++ chunk8201_126 ++ chunk8201_127 ++ chunk8201_128 ++ chunk8201_129 ++ chunk8201_130 ++ chunk8201_131 ++ chunk8201_132 ++ chunk8201_133 ++ chunk8201_134) :=
  (List.append_assoc a ((chunk8201_101 ++ chunk8201_102 ++ chunk8201_103 ++ chunk8201_104 ++ chunk8201_105 ++ chunk8201_106 ++ chunk8201_107 ++ chunk8201_108) ++ (chunk8201_109 ++ chunk8201_110 ++ chunk8201_111 ++ chunk8201_112 ++ chunk8201_113 ++ chunk8201_114 ++ chunk8201_115 ++ chunk8201_116 ++ chunk8201_117)) ((chunk8201_118 ++ chunk8201_119 ++ chunk8201_120 ++ chunk8201_121 ++ chunk8201_122 ++ chunk8201_123 ++ chunk8201_124 ++ chunk8201_125) ++ (chunk8201_126 ++ chunk8201_127 ++ chunk8201_128 ++ chunk8201_129 ++ chunk8201_130 ++ chunk8201_131 ++ chunk8201_132 ++ chunk8201_133 ++ chunk8201_134))).symm.trans
    ((congrArg (fun v : List Item => v ++ ((chunk8201_118 ++ chunk8201_119 ++ chunk8201_120 ++ chunk8201_121 ++ chunk8201_122 ++ chunk8201_123 ++ chunk8201_124 ++ chunk8201_125) ++ (chunk8201_126 ++ chunk8201_127 ++ chunk8201_128 ++ chunk8201_129 ++ chunk8201_130 ++ chunk8201_131 ++ chunk8201_132 ++ chunk8201_133 ++ chunk8201_134))) (acc101_118 a)).trans
      (acc118_135 (a ++ chunk8201_101 ++ chunk8201_102 ++ chunk8201_103 ++ chunk8201_104 ++ chunk8201_105 ++ chunk8201_106 ++ chunk8201_107 ++ chunk8201_108 ++ chunk8201_109 ++ chunk8201_110 ++ chunk8201_111 ++ chunk8201_112 ++ chunk8201_113 ++ chunk8201_114 ++ chunk8201_115 ++ chunk8201_116 ++ chunk8201_117)))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc67_135 (a : List Item) : a ++ ((((chunk8201_67 ++ chunk8201_68 ++ chunk8201_69 ++ chunk8201_70 ++ chunk8201_71 ++ chunk8201_72 ++ chunk8201_73 ++ chunk8201_74) ++ (chunk8201_75 ++ chunk8201_76 ++ chunk8201_77 ++ chunk8201_78 ++ chunk8201_79 ++ chunk8201_80 ++ chunk8201_81 ++ chunk8201_82 ++ chunk8201_83)) ++ ((chunk8201_84 ++ chunk8201_85 ++ chunk8201_86 ++ chunk8201_87 ++ chunk8201_88 ++ chunk8201_89 ++ chunk8201_90 ++ chunk8201_91) ++ (chunk8201_92 ++ chunk8201_93 ++ chunk8201_94 ++ chunk8201_95 ++ chunk8201_96 ++ chunk8201_97 ++ chunk8201_98 ++ chunk8201_99 ++ chunk8201_100))) ++ (((chunk8201_101 ++ chunk8201_102 ++ chunk8201_103 ++ chunk8201_104 ++ chunk8201_105 ++ chunk8201_106 ++ chunk8201_107 ++ chunk8201_108) ++ (chunk8201_109 ++ chunk8201_110 ++ chunk8201_111 ++ chunk8201_112 ++ chunk8201_113 ++ chunk8201_114 ++ chunk8201_115 ++ chunk8201_116 ++ chunk8201_117)) ++ ((chunk8201_118 ++ chunk8201_119 ++ chunk8201_120 ++ chunk8201_121 ++ chunk8201_122 ++ chunk8201_123 ++ chunk8201_124 ++ chunk8201_125) ++ (chunk8201_126 ++ chunk8201_127 ++ chunk8201_128 ++ chunk8201_129 ++ chunk8201_130 ++ chunk8201_131 ++ chunk8201_132 ++ chunk8201_133 ++ chunk8201_134)))) = (a ++ chunk8201_67 ++ chunk8201_68 ++ chunk8201_69 ++ chunk8201_70 ++ chunk8201_71 ++ chunk8201_72 ++ chunk8201_73 ++ chunk8201_74 ++ chunk8201_75 ++ chunk8201_76 ++ chunk8201_77 ++ chunk8201_78 ++ chunk8201_79 ++ chunk8201_80 ++ chunk8201_81 ++ chunk8201_82 ++ chunk8201_83 ++ chunk8201_84 ++ chunk8201_85 ++ chunk8201_86 ++ chunk8201_87 ++ chunk8201_88 ++ chunk8201_89 ++ chunk8201_90 ++ chunk8201_91 ++ chunk8201_92 ++ chunk8201_93 ++ chunk8201_94 ++ chunk8201_95 ++ chunk8201_96 ++ chunk8201_97 ++ chunk8201_98 ++ chunk8201_99 ++ chunk8201_100 ++ chunk8201_101 ++ chunk8201_102 ++ chunk8201_103 ++ chunk8201_104 ++ chunk8201_105 ++ chunk8201_106 ++ chunk8201_107 ++ chunk8201_108 ++ chunk8201_109 ++ chunk8201_110 ++ chunk8201_111 ++ chunk8201_112 ++ chunk8201_113 ++ chunk8201_114 ++ chunk8201_115 ++ chunk8201_116 ++ chunk8201_117 ++ chunk8201_118 ++ chunk8201_119 ++ chunk8201_120 ++ chunk8201_121 ++ chunk8201_122 ++ chunk8201_123 ++ chunk8201_124 ++ chunk8201_125 ++ chunk8201_126 ++ chunk8201_127 ++ chunk8201_128 ++ chunk8201_129 ++ chunk8201_130 ++ chunk8201_131 ++ chunk8201_132 ++ chunk8201_133 ++ chunk8201_134) :=
  (List.append_assoc a (((chunk8201_67 ++ chunk8201_68 ++ chunk8201_69 ++ chunk8201_70 ++ chunk8201_71 ++ chunk8201_72 ++ chunk8201_73 ++ chunk8201_74) ++ (chunk8201_75 ++ chunk8201_76 ++ chunk8201_77 ++ chunk8201_78 ++ chunk8201_79 ++ chunk8201_80 ++ chunk8201_81 ++ chunk8201_82 ++ chunk8201_83)) ++ ((chunk8201_84 ++ chunk8201_85 ++ chunk8201_86 ++ chunk8201_87 ++ chunk8201_88 ++ chunk8201_89 ++ chunk8201_90 ++ chunk8201_91) ++ (chunk8201_92 ++ chunk8201_93 ++ chunk8201_94 ++ chunk8201_95 ++ chunk8201_96 ++ chunk8201_97 ++ chunk8201_98 ++ chunk8201_99 ++ chunk8201_100))) (((chunk8201_101 ++ chunk8201_102 ++ chunk8201_103 ++ chunk8201_104 ++ chunk8201_105 ++ chunk8201_106 ++ chunk8201_107 ++ chunk8201_108) ++ (chunk8201_109 ++ chunk8201_110 ++ chunk8201_111 ++ chunk8201_112 ++ chunk8201_113 ++ chunk8201_114 ++ chunk8201_115 ++ chunk8201_116 ++ chunk8201_117)) ++ ((chunk8201_118 ++ chunk8201_119 ++ chunk8201_120 ++ chunk8201_121 ++ chunk8201_122 ++ chunk8201_123 ++ chunk8201_124 ++ chunk8201_125) ++ (chunk8201_126 ++ chunk8201_127 ++ chunk8201_128 ++ chunk8201_129 ++ chunk8201_130 ++ chunk8201_131 ++ chunk8201_132 ++ chunk8201_133 ++ chunk8201_134)))).symm.trans
    ((congrArg (fun v : List Item => v ++ (((chunk8201_101 ++ chunk8201_102 ++ chunk8201_103 ++ chunk8201_104 ++ chunk8201_105 ++ chunk8201_106 ++ chunk8201_107 ++ chunk8201_108) ++ (chunk8201_109 ++ chunk8201_110 ++ chunk8201_111 ++ chunk8201_112 ++ chunk8201_113 ++ chunk8201_114 ++ chunk8201_115 ++ chunk8201_116 ++ chunk8201_117)) ++ ((chunk8201_118 ++ chunk8201_119 ++ chunk8201_120 ++ chunk8201_121 ++ chunk8201_122 ++ chunk8201_123 ++ chunk8201_124 ++ chunk8201_125) ++ (chunk8201_126 ++ chunk8201_127 ++ chunk8201_128 ++ chunk8201_129 ++ chunk8201_130 ++ chunk8201_131 ++ chunk8201_132 ++ chunk8201_133 ++ chunk8201_134)))) (acc67_101 a)).trans
      (acc101_135 (a ++ chunk8201_67 ++ chunk8201_68 ++ chunk8201_69 ++ chunk8201_70 ++ chunk8201_71 ++ chunk8201_72 ++ chunk8201_73 ++ chunk8201_74 ++ chunk8201_75 ++ chunk8201_76 ++ chunk8201_77 ++ chunk8201_78 ++ chunk8201_79 ++ chunk8201_80 ++ chunk8201_81 ++ chunk8201_82 ++ chunk8201_83 ++ chunk8201_84 ++ chunk8201_85 ++ chunk8201_86 ++ chunk8201_87 ++ chunk8201_88 ++ chunk8201_89 ++ chunk8201_90 ++ chunk8201_91 ++ chunk8201_92 ++ chunk8201_93 ++ chunk8201_94 ++ chunk8201_95 ++ chunk8201_96 ++ chunk8201_97 ++ chunk8201_98 ++ chunk8201_99 ++ chunk8201_100)))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem acc0_135 : (((((chunk8201_0 ++ chunk8201_1 ++ chunk8201_2 ++ chunk8201_3 ++ chunk8201_4 ++ chunk8201_5 ++ chunk8201_6 ++ chunk8201_7) ++ (chunk8201_8 ++ chunk8201_9 ++ chunk8201_10 ++ chunk8201_11 ++ chunk8201_12 ++ chunk8201_13 ++ chunk8201_14 ++ chunk8201_15)) ++ ((chunk8201_16 ++ chunk8201_17 ++ chunk8201_18 ++ chunk8201_19 ++ chunk8201_20 ++ chunk8201_21 ++ chunk8201_22 ++ chunk8201_23) ++ (chunk8201_24 ++ chunk8201_25 ++ chunk8201_26 ++ chunk8201_27 ++ chunk8201_28 ++ chunk8201_29 ++ chunk8201_30 ++ chunk8201_31 ++ chunk8201_32))) ++ (((chunk8201_33 ++ chunk8201_34 ++ chunk8201_35 ++ chunk8201_36 ++ chunk8201_37 ++ chunk8201_38 ++ chunk8201_39 ++ chunk8201_40) ++ (chunk8201_41 ++ chunk8201_42 ++ chunk8201_43 ++ chunk8201_44 ++ chunk8201_45 ++ chunk8201_46 ++ chunk8201_47 ++ chunk8201_48 ++ chunk8201_49)) ++ ((chunk8201_50 ++ chunk8201_51 ++ chunk8201_52 ++ chunk8201_53 ++ chunk8201_54 ++ chunk8201_55 ++ chunk8201_56 ++ chunk8201_57) ++ (chunk8201_58 ++ chunk8201_59 ++ chunk8201_60 ++ chunk8201_61 ++ chunk8201_62 ++ chunk8201_63 ++ chunk8201_64 ++ chunk8201_65 ++ chunk8201_66)))) ++ ((((chunk8201_67 ++ chunk8201_68 ++ chunk8201_69 ++ chunk8201_70 ++ chunk8201_71 ++ chunk8201_72 ++ chunk8201_73 ++ chunk8201_74) ++ (chunk8201_75 ++ chunk8201_76 ++ chunk8201_77 ++ chunk8201_78 ++ chunk8201_79 ++ chunk8201_80 ++ chunk8201_81 ++ chunk8201_82 ++ chunk8201_83)) ++ ((chunk8201_84 ++ chunk8201_85 ++ chunk8201_86 ++ chunk8201_87 ++ chunk8201_88 ++ chunk8201_89 ++ chunk8201_90 ++ chunk8201_91) ++ (chunk8201_92 ++ chunk8201_93 ++ chunk8201_94 ++ chunk8201_95 ++ chunk8201_96 ++ chunk8201_97 ++ chunk8201_98 ++ chunk8201_99 ++ chunk8201_100))) ++ (((chunk8201_101 ++ chunk8201_102 ++ chunk8201_103 ++ chunk8201_104 ++ chunk8201_105 ++ chunk8201_106 ++ chunk8201_107 ++ chunk8201_108) ++ (chunk8201_109 ++ chunk8201_110 ++ chunk8201_111 ++ chunk8201_112 ++ chunk8201_113 ++ chunk8201_114 ++ chunk8201_115 ++ chunk8201_116 ++ chunk8201_117)) ++ ((chunk8201_118 ++ chunk8201_119 ++ chunk8201_120 ++ chunk8201_121 ++ chunk8201_122 ++ chunk8201_123 ++ chunk8201_124 ++ chunk8201_125) ++ (chunk8201_126 ++ chunk8201_127 ++ chunk8201_128 ++ chunk8201_129 ++ chunk8201_130 ++ chunk8201_131 ++ chunk8201_132 ++ chunk8201_133 ++ chunk8201_134))))) = (chunk8201_0 ++ chunk8201_1 ++ chunk8201_2 ++ chunk8201_3 ++ chunk8201_4 ++ chunk8201_5 ++ chunk8201_6 ++ chunk8201_7 ++ chunk8201_8 ++ chunk8201_9 ++ chunk8201_10 ++ chunk8201_11 ++ chunk8201_12 ++ chunk8201_13 ++ chunk8201_14 ++ chunk8201_15 ++ chunk8201_16 ++ chunk8201_17 ++ chunk8201_18 ++ chunk8201_19 ++ chunk8201_20 ++ chunk8201_21 ++ chunk8201_22 ++ chunk8201_23 ++ chunk8201_24 ++ chunk8201_25 ++ chunk8201_26 ++ chunk8201_27 ++ chunk8201_28 ++ chunk8201_29 ++ chunk8201_30 ++ chunk8201_31 ++ chunk8201_32 ++ chunk8201_33 ++ chunk8201_34 ++ chunk8201_35 ++ chunk8201_36 ++ chunk8201_37 ++ chunk8201_38 ++ chunk8201_39 ++ chunk8201_40 ++ chunk8201_41 ++ chunk8201_42 ++ chunk8201_43 ++ chunk8201_44 ++ chunk8201_45 ++ chunk8201_46 ++ chunk8201_47 ++ chunk8201_48 ++ chunk8201_49 ++ chunk8201_50 ++ chunk8201_51 ++ chunk8201_52 ++ chunk8201_53 ++ chunk8201_54 ++ chunk8201_55 ++ chunk8201_56 ++ chunk8201_57 ++ chunk8201_58 ++ chunk8201_59 ++ chunk8201_60 ++ chunk8201_61 ++ chunk8201_62 ++ chunk8201_63 ++ chunk8201_64 ++ chunk8201_65 ++ chunk8201_66 ++ chunk8201_67 ++ chunk8201_68 ++ chunk8201_69 ++ chunk8201_70 ++ chunk8201_71 ++ chunk8201_72 ++ chunk8201_73 ++ chunk8201_74 ++ chunk8201_75 ++ chunk8201_76 ++ chunk8201_77 ++ chunk8201_78 ++ chunk8201_79 ++ chunk8201_80 ++ chunk8201_81 ++ chunk8201_82 ++ chunk8201_83 ++ chunk8201_84 ++ chunk8201_85 ++ chunk8201_86 ++ chunk8201_87 ++ chunk8201_88 ++ chunk8201_89 ++ chunk8201_90 ++ chunk8201_91 ++ chunk8201_92 ++ chunk8201_93 ++ chunk8201_94 ++ chunk8201_95 ++ chunk8201_96 ++ chunk8201_97 ++ chunk8201_98 ++ chunk8201_99 ++ chunk8201_100 ++ chunk8201_101 ++ chunk8201_102 ++ chunk8201_103 ++ chunk8201_104 ++ chunk8201_105 ++ chunk8201_106 ++ chunk8201_107 ++ chunk8201_108 ++ chunk8201_109 ++ chunk8201_110 ++ chunk8201_111 ++ chunk8201_112 ++ chunk8201_113 ++ chunk8201_114 ++ chunk8201_115 ++ chunk8201_116 ++ chunk8201_117 ++ chunk8201_118 ++ chunk8201_119 ++ chunk8201_120 ++ chunk8201_121 ++ chunk8201_122 ++ chunk8201_123 ++ chunk8201_124 ++ chunk8201_125 ++ chunk8201_126 ++ chunk8201_127 ++ chunk8201_128 ++ chunk8201_129 ++ chunk8201_130 ++ chunk8201_131 ++ chunk8201_132 ++ chunk8201_133 ++ chunk8201_134) := (congrArg (fun v : List Item => v ++ ((((chunk8201_67 ++ chunk8201_68 ++ chunk8201_69 ++ chunk8201_70 ++ chunk8201_71 ++ chunk8201_72 ++ chunk8201_73 ++ chunk8201_74) ++ (chunk8201_75 ++ chunk8201_76 ++ chunk8201_77 ++ chunk8201_78 ++ chunk8201_79 ++ chunk8201_80 ++ chunk8201_81 ++ chunk8201_82 ++ chunk8201_83)) ++ ((chunk8201_84 ++ chunk8201_85 ++ chunk8201_86 ++ chunk8201_87 ++ chunk8201_88 ++ chunk8201_89 ++ chunk8201_90 ++ chunk8201_91) ++ (chunk8201_92 ++ chunk8201_93 ++ chunk8201_94 ++ chunk8201_95 ++ chunk8201_96 ++ chunk8201_97 ++ chunk8201_98 ++ chunk8201_99 ++ chunk8201_100))) ++ (((chunk8201_101 ++ chunk8201_102 ++ chunk8201_103 ++ chunk8201_104 ++ chunk8201_105 ++ chunk8201_106 ++ chunk8201_107 ++ chunk8201_108) ++ (chunk8201_109 ++ chunk8201_110 ++ chunk8201_111 ++ chunk8201_112 ++ chunk8201_113 ++ chunk8201_114 ++ chunk8201_115 ++ chunk8201_116 ++ chunk8201_117)) ++ ((chunk8201_118 ++ chunk8201_119 ++ chunk8201_120 ++ chunk8201_121 ++ chunk8201_122 ++ chunk8201_123 ++ chunk8201_124 ++ chunk8201_125) ++ (chunk8201_126 ++ chunk8201_127 ++ chunk8201_128 ++ chunk8201_129 ++ chunk8201_130 ++ chunk8201_131 ++ chunk8201_132 ++ chunk8201_133 ++ chunk8201_134))))) acc0_67).trans (acc67_135 (chunk8201_0 ++ chunk8201_1 ++ chunk8201_2 ++ chunk8201_3 ++ chunk8201_4 ++ chunk8201_5 ++ chunk8201_6 ++ chunk8201_7 ++ chunk8201_8 ++ chunk8201_9 ++ chunk8201_10 ++ chunk8201_11 ++ chunk8201_12 ++ chunk8201_13 ++ chunk8201_14 ++ chunk8201_15 ++ chunk8201_16 ++ chunk8201_17 ++ chunk8201_18 ++ chunk8201_19 ++ chunk8201_20 ++ chunk8201_21 ++ chunk8201_22 ++ chunk8201_23 ++ chunk8201_24 ++ chunk8201_25 ++ chunk8201_26 ++ chunk8201_27 ++ chunk8201_28 ++ chunk8201_29 ++ chunk8201_30 ++ chunk8201_31 ++ chunk8201_32 ++ chunk8201_33 ++ chunk8201_34 ++ chunk8201_35 ++ chunk8201_36 ++ chunk8201_37 ++ chunk8201_38 ++ chunk8201_39 ++ chunk8201_40 ++ chunk8201_41 ++ chunk8201_42 ++ chunk8201_43 ++ chunk8201_44 ++ chunk8201_45 ++ chunk8201_46 ++ chunk8201_47 ++ chunk8201_48 ++ chunk8201_49 ++ chunk8201_50 ++ chunk8201_51 ++ chunk8201_52 ++ chunk8201_53 ++ chunk8201_54 ++ chunk8201_55 ++ chunk8201_56 ++ chunk8201_57 ++ chunk8201_58 ++ chunk8201_59 ++ chunk8201_60 ++ chunk8201_61 ++ chunk8201_62 ++ chunk8201_63 ++ chunk8201_64 ++ chunk8201_65 ++ chunk8201_66))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem treeOK : tree.vals = leftIds := by
  have eq : rows8201 = (((((chunk8201_0 ++ chunk8201_1 ++ chunk8201_2 ++ chunk8201_3 ++ chunk8201_4 ++ chunk8201_5 ++ chunk8201_6 ++ chunk8201_7) ++ (chunk8201_8 ++ chunk8201_9 ++ chunk8201_10 ++ chunk8201_11 ++ chunk8201_12 ++ chunk8201_13 ++ chunk8201_14 ++ chunk8201_15)) ++ ((chunk8201_16 ++ chunk8201_17 ++ chunk8201_18 ++ chunk8201_19 ++ chunk8201_20 ++ chunk8201_21 ++ chunk8201_22 ++ chunk8201_23) ++ (chunk8201_24 ++ chunk8201_25 ++ chunk8201_26 ++ chunk8201_27 ++ chunk8201_28 ++ chunk8201_29 ++ chunk8201_30 ++ chunk8201_31 ++ chunk8201_32))) ++ (((chunk8201_33 ++ chunk8201_34 ++ chunk8201_35 ++ chunk8201_36 ++ chunk8201_37 ++ chunk8201_38 ++ chunk8201_39 ++ chunk8201_40) ++ (chunk8201_41 ++ chunk8201_42 ++ chunk8201_43 ++ chunk8201_44 ++ chunk8201_45 ++ chunk8201_46 ++ chunk8201_47 ++ chunk8201_48 ++ chunk8201_49)) ++ ((chunk8201_50 ++ chunk8201_51 ++ chunk8201_52 ++ chunk8201_53 ++ chunk8201_54 ++ chunk8201_55 ++ chunk8201_56 ++ chunk8201_57) ++ (chunk8201_58 ++ chunk8201_59 ++ chunk8201_60 ++ chunk8201_61 ++ chunk8201_62 ++ chunk8201_63 ++ chunk8201_64 ++ chunk8201_65 ++ chunk8201_66)))) ++ ((((chunk8201_67 ++ chunk8201_68 ++ chunk8201_69 ++ chunk8201_70 ++ chunk8201_71 ++ chunk8201_72 ++ chunk8201_73 ++ chunk8201_74) ++ (chunk8201_75 ++ chunk8201_76 ++ chunk8201_77 ++ chunk8201_78 ++ chunk8201_79 ++ chunk8201_80 ++ chunk8201_81 ++ chunk8201_82 ++ chunk8201_83)) ++ ((chunk8201_84 ++ chunk8201_85 ++ chunk8201_86 ++ chunk8201_87 ++ chunk8201_88 ++ chunk8201_89 ++ chunk8201_90 ++ chunk8201_91) ++ (chunk8201_92 ++ chunk8201_93 ++ chunk8201_94 ++ chunk8201_95 ++ chunk8201_96 ++ chunk8201_97 ++ chunk8201_98 ++ chunk8201_99 ++ chunk8201_100))) ++ (((chunk8201_101 ++ chunk8201_102 ++ chunk8201_103 ++ chunk8201_104 ++ chunk8201_105 ++ chunk8201_106 ++ chunk8201_107 ++ chunk8201_108) ++ (chunk8201_109 ++ chunk8201_110 ++ chunk8201_111 ++ chunk8201_112 ++ chunk8201_113 ++ chunk8201_114 ++ chunk8201_115 ++ chunk8201_116 ++ chunk8201_117)) ++ ((chunk8201_118 ++ chunk8201_119 ++ chunk8201_120 ++ chunk8201_121 ++ chunk8201_122 ++ chunk8201_123 ++ chunk8201_124 ++ chunk8201_125) ++ (chunk8201_126 ++ chunk8201_127 ++ chunk8201_128 ++ chunk8201_129 ++ chunk8201_130 ++ chunk8201_131 ++ chunk8201_132 ++ chunk8201_133 ++ chunk8201_134))))) := acc0_135.symm
  rw [leftIds,eq]
  exact (combineKeys 538448950 (combineKeys 34378022 (combineKeys 1626166 (combineKeys 643174 good0 good8) (combineKeys 8655782 good16 good24)) (combineKeys 537199286 (combineKeys 269522998 good33 good41) (combineKeys 537598244 good50 good58))) (combineKeys 672143654 (combineKeys 553670950 (combineKeys 541104454 good67 good75) (combineKeys 571511174 good84 good92)) (combineKeys 1610700838 (combineKeys 1073778934 good101 good109) (combineKeys 1744902182 good118 good126))))
def rightK0 : List (List N) := [[1, 2, 4, 7, 8], [1, 2, 4, 7, 11], [1, 2, 4, 7, 14], [1, 2, 4, 7, 16], [1, 2, 4, 7, 19], [1, 2, 4, 7, 21], [1, 2, 4, 7, 22], [1, 2, 4, 7, 25], [1, 2, 4, 7, 26], [1, 2, 4, 7, 28], [1, 2, 4, 7, 31], [1, 2, 4, 8, 11], [1, 2, 4, 8, 19], [1, 2, 4, 11, 14], [1, 2, 4, 11, 16], [1, 2, 4, 11, 19], [1, 2, 4, 11, 21], [1, 2, 4, 11, 22], [1, 2, 4, 11, 25], [1, 2, 4, 11, 26], [1, 2, 4, 11, 28], [1, 2, 4, 11, 31], [1, 2, 4, 14, 19], [1, 2, 4, 16, 19], [1, 2, 4, 19, 21], [1, 2, 4, 19, 22], [1, 2, 4, 19, 25], [1, 2, 4, 19, 26], [1, 2, 4, 19, 28], [1, 2, 4, 19, 31], [1, 2, 7, 8, 11], [1, 2, 7, 8, 14], [1, 2, 7, 8, 16], [1, 2, 7, 8, 19], [1, 2, 7, 8, 21], [1, 2, 7, 8, 22], [1, 2, 7, 8, 25], [1, 2, 7, 8, 26], [1, 2, 7, 8, 28], [1, 2, 7, 8, 31], [1, 2, 7, 11, 16], [1, 2, 7, 14, 16], [1, 2, 7, 16, 19], [1, 2, 7, 16, 21], [1, 2, 7, 16, 22], [1, 2, 7, 16, 25], [1, 2, 7, 16, 26], [1, 2, 7, 16, 28], [1, 2, 7, 16, 31], [1, 2, 8, 11, 14], [1, 2, 8, 11, 16], [1, 2, 8, 11, 19], [1, 2, 8, 11, 21], [1, 2, 8, 11, 22], [1, 2, 8, 11, 25], [1, 2, 8, 11, 26], [1, 2, 8, 11, 28], [1, 2, 8, 11, 31], [1, 2, 8, 14, 19], [1, 2, 8, 16, 19], [1, 2, 8, 19, 21], [1, 2, 8, 19, 22], [1, 2, 8, 19, 25], [1, 2, 8, 19, 26], [1, 2, 8, 19, 28], [1, 2, 8, 19, 31], [1, 2, 11, 14, 16], [1, 2, 11, 16, 19], [1, 2, 11, 16, 21], [1, 2, 11, 16, 22], [1, 2, 11, 16, 25], [1, 2, 11, 16, 26], [1, 2, 11, 16, 28], [1, 2, 11, 16, 31], [1, 2, 14, 16, 19], [1, 2, 16, 19, 21], [1, 2, 16, 19, 22], [1, 2, 16, 19, 25], [1, 2, 16, 19, 26], [1, 2, 16, 19, 28], [1, 2, 16, 19, 31], [1, 4, 7, 8, 11], [1, 4, 7, 8, 19], [1, 4, 7, 11, 16], [1, 4, 7, 16, 19], [1, 4, 8, 11, 19], [1, 4, 11, 16, 19], [1, 7, 8, 11, 16], [1, 7, 8, 16, 19], [1, 8, 11, 16, 19], [2, 4, 7, 8, 11], [2, 4, 7, 8, 19], [2, 4, 7, 11, 16], [2, 4, 7, 16, 19], [2, 4, 8, 11, 19], [2, 4, 11, 16, 19], [2, 7, 8, 11, 16], [2, 7, 8, 16, 19], [2, 8, 11, 16, 19]]
def leftK0 : List (List N) := [[5, 6, 9, 12], [5, 6, 9, 15], [5, 6, 9, 29], [5, 6, 12, 15]]
def leftK1 : List (List N) := [[5, 6, 12, 29], [5, 6, 15, 29], [5, 9, 10, 12], [5, 9, 10, 15]]
def leftK2 : List (List N) := [[5, 9, 10, 29], [5, 9, 12, 15], [5, 9, 12, 17], [5, 9, 12, 18]]
def leftK3 : List (List N) := [[5, 9, 12, 20], [5, 9, 12, 23], [5, 9, 12, 24], [5, 9, 12, 27]]
def leftK4 : List (List N) := [[5, 9, 12, 29], [5, 9, 12, 30], [5, 9, 15, 17], [5, 9, 15, 18]]
def leftK5 : List (List N) := [[5, 9, 15, 20], [5, 9, 15, 23], [5, 9, 15, 24], [5, 9, 15, 27]]
def leftK6 : List (List N) := [[5, 9, 15, 29], [5, 9, 15, 30], [5, 9, 17, 29], [5, 9, 18, 29]]
def leftK7 : List (List N) := [[5, 9, 20, 29], [5, 9, 23, 29], [5, 9, 24, 29], [5, 9, 27, 29]]
def leftK8 : List (List N) := [[5, 9, 29, 30], [5, 10, 12, 15], [5, 10, 12, 29], [5, 10, 15, 29]]
def leftK9 : List (List N) := [[5, 12, 15, 17], [5, 12, 15, 18], [5, 12, 15, 20], [5, 12, 15, 23]]
def leftK10 : List (List N) := [[5, 12, 15, 24], [5, 12, 15, 27], [5, 12, 15, 29], [5, 12, 15, 30]]
def leftK11 : List (List N) := [[5, 12, 17, 29], [5, 12, 18, 29], [5, 12, 20, 29], [5, 12, 23, 29]]
def leftK12 : List (List N) := [[5, 12, 24, 29], [5, 12, 27, 29], [5, 12, 29, 30], [5, 15, 17, 29]]
def leftK13 : List (List N) := [[5, 15, 18, 29], [5, 15, 20, 29], [5, 15, 23, 29], [5, 15, 24, 29]]
def leftK14 : List (List N) := [[5, 15, 27, 29], [5, 15, 29, 30], [6, 9, 12, 15], [6, 9, 12, 29]]
def leftK15 : List (List N) := [[6, 9, 15, 29], [6, 12, 15, 29], [9, 10, 12, 15], [9, 10, 12, 29]]
def leftK16 : List (List N) := [[9, 10, 15, 29], [9, 12, 15, 17], [9, 12, 15, 18], [9, 12, 15, 20]]
def leftK17 : List (List N) := [[9, 12, 15, 23], [9, 12, 15, 24], [9, 12, 15, 27], [9, 12, 15, 29]]
def leftK18 : List (List N) := [[9, 12, 15, 30], [9, 12, 17, 29], [9, 12, 18, 29], [9, 12, 20, 29]]
def leftK19 : List (List N) := [[9, 12, 23, 29], [9, 12, 24, 29], [9, 12, 27, 29], [9, 12, 29, 30]]
def leftK20 : List (List N) := [[9, 15, 17, 29], [9, 15, 18, 29], [9, 15, 20, 29], [9, 15, 23, 29]]
def leftK21 : List (List N) := [[9, 15, 24, 29], [9, 15, 27, 29], [9, 15, 29, 30], [10, 12, 15, 29]]
def leftK22 : List (List N) := [[12, 15, 17, 29], [12, 15, 18, 29], [12, 15, 20, 29], [12, 15, 23, 29]]
def leftK23 : List (List N) := [[12, 15, 24, 29], [12, 15, 27, 29], [12, 15, 29, 30]]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem leftOK0 : pool 8201 false 4 = (leftK0 ++ leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9 ++ leftK10 ++ leftK11 ++ leftK12 ++ leftK13 ++ leftK14 ++ leftK15 ++ leftK16 ++ leftK17 ++ leftK18 ++ leftK19 ++ leftK20 ++ leftK21 ++ leftK22 ++ leftK23) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem rightOK0 : pool 8201 true 5 = rightK0 := by decide +kernel
def rightK1 : List (List N) := [[1, 2, 4, 7], [1, 2, 4, 11], [1, 2, 4, 19], [1, 2, 7, 8], [1, 2, 7, 16], [1, 2, 8, 11], [1, 2, 8, 19], [1, 2, 11, 16], [1, 2, 16, 19]]
def leftK24 : List (List N) := [[5, 6, 9, 10, 12], [5, 6, 9, 10, 15], [5, 6, 9, 10, 29], [5, 6, 9, 12, 15], [5, 6, 9, 12, 17], [5, 6, 9, 12, 18], [5, 6, 9, 12, 20], [5, 6, 9, 12, 23], [5, 6, 9, 12, 24], [5, 6, 9, 12, 27], [5, 6, 9, 12, 29], [5, 6, 9, 12, 30], [5, 6, 9, 15, 17], [5, 6, 9, 15, 18], [5, 6, 9, 15, 20], [5, 6, 9, 15, 23], [5, 6, 9, 15, 24], [5, 6, 9, 15, 27], [5, 6, 9, 15, 29], [5, 6, 9, 15, 30], [5, 6, 9, 17, 29], [5, 6, 9, 18, 29], [5, 6, 9, 20, 29], [5, 6, 9, 23, 29], [5, 6, 9, 24, 29], [5, 6, 9, 27, 29], [5, 6, 9, 29, 30], [5, 6, 10, 12, 15], [5, 6, 10, 12, 29], [5, 6, 10, 15, 29], [5, 6, 12, 15, 17], [5, 6, 12, 15, 18], [5, 6, 12, 15, 20], [5, 6, 12, 15, 23], [5, 6, 12, 15, 24], [5, 6, 12, 15, 27], [5, 6, 12, 15, 29], [5, 6, 12, 15, 30], [5, 6, 12, 17, 29], [5, 6, 12, 18, 29], [5, 6, 12, 20, 29], [5, 6, 12, 23, 29], [5, 6, 12, 24, 29], [5, 6, 12, 27, 29]]
def leftK25 : List (List N) := [[5, 6, 12, 29, 30], [5, 6, 15, 17, 29], [5, 6, 15, 18, 29], [5, 6, 15, 20, 29], [5, 6, 15, 23, 29], [5, 6, 15, 24, 29], [5, 6, 15, 27, 29], [5, 6, 15, 29, 30], [5, 9, 10, 12, 15], [5, 9, 10, 12, 17], [5, 9, 10, 12, 18], [5, 9, 10, 12, 20], [5, 9, 10, 12, 23], [5, 9, 10, 12, 24], [5, 9, 10, 12, 27], [5, 9, 10, 12, 29], [5, 9, 10, 12, 30], [5, 9, 10, 15, 17], [5, 9, 10, 15, 18], [5, 9, 10, 15, 20], [5, 9, 10, 15, 23], [5, 9, 10, 15, 24], [5, 9, 10, 15, 27], [5, 9, 10, 15, 29], [5, 9, 10, 15, 30], [5, 9, 10, 17, 29], [5, 9, 10, 18, 29], [5, 9, 10, 20, 29], [5, 9, 10, 23, 29], [5, 9, 10, 24, 29], [5, 9, 10, 27, 29], [5, 9, 10, 29, 30], [5, 9, 12, 15, 17], [5, 9, 12, 15, 18], [5, 9, 12, 15, 20], [5, 9, 12, 15, 23], [5, 9, 12, 15, 24], [5, 9, 12, 15, 27], [5, 9, 12, 15, 30], [5, 9, 12, 17, 18], [5, 9, 12, 17, 20], [5, 9, 12, 17, 23], [5, 9, 12, 17, 24], [5, 9, 12, 17, 27]]
def leftK26 : List (List N) := [[5, 9, 12, 17, 29], [5, 9, 12, 17, 30], [5, 9, 12, 18, 20], [5, 9, 12, 18, 23], [5, 9, 12, 18, 24], [5, 9, 12, 18, 27], [5, 9, 12, 18, 29], [5, 9, 12, 18, 30], [5, 9, 12, 20, 23], [5, 9, 12, 20, 24], [5, 9, 12, 20, 27], [5, 9, 12, 20, 29], [5, 9, 12, 20, 30], [5, 9, 12, 23, 24], [5, 9, 12, 23, 27], [5, 9, 12, 23, 29], [5, 9, 12, 23, 30], [5, 9, 12, 24, 27], [5, 9, 12, 24, 29], [5, 9, 12, 24, 30], [5, 9, 12, 27, 29], [5, 9, 12, 27, 30], [5, 9, 12, 29, 30], [5, 9, 15, 17, 18], [5, 9, 15, 17, 20], [5, 9, 15, 17, 23], [5, 9, 15, 17, 24], [5, 9, 15, 17, 27], [5, 9, 15, 17, 29], [5, 9, 15, 17, 30], [5, 9, 15, 18, 20], [5, 9, 15, 18, 23], [5, 9, 15, 18, 24], [5, 9, 15, 18, 27], [5, 9, 15, 18, 29], [5, 9, 15, 18, 30], [5, 9, 15, 20, 23], [5, 9, 15, 20, 24], [5, 9, 15, 20, 27], [5, 9, 15, 20, 29], [5, 9, 15, 20, 30], [5, 9, 15, 23, 24], [5, 9, 15, 23, 27], [5, 9, 15, 23, 29]]
def leftK27 : List (List N) := [[5, 9, 15, 23, 30], [5, 9, 15, 24, 27], [5, 9, 15, 24, 29], [5, 9, 15, 24, 30], [5, 9, 15, 27, 29], [5, 9, 15, 27, 30], [5, 9, 15, 29, 30], [5, 9, 17, 18, 29], [5, 9, 17, 20, 29], [5, 9, 17, 23, 29], [5, 9, 17, 24, 29], [5, 9, 17, 27, 29], [5, 9, 17, 29, 30], [5, 9, 18, 20, 29], [5, 9, 18, 23, 29], [5, 9, 18, 24, 29], [5, 9, 18, 27, 29], [5, 9, 18, 29, 30], [5, 9, 20, 23, 29], [5, 9, 20, 24, 29], [5, 9, 20, 27, 29], [5, 9, 20, 29, 30], [5, 9, 23, 24, 29], [5, 9, 23, 27, 29], [5, 9, 23, 29, 30], [5, 9, 24, 27, 29], [5, 9, 24, 29, 30], [5, 9, 27, 29, 30], [5, 10, 12, 15, 17], [5, 10, 12, 15, 18], [5, 10, 12, 15, 20], [5, 10, 12, 15, 23], [5, 10, 12, 15, 24], [5, 10, 12, 15, 27], [5, 10, 12, 15, 29], [5, 10, 12, 15, 30], [5, 10, 12, 17, 29], [5, 10, 12, 18, 29], [5, 10, 12, 20, 29], [5, 10, 12, 23, 29], [5, 10, 12, 24, 29], [5, 10, 12, 27, 29], [5, 10, 12, 29, 30], [5, 10, 15, 17, 29]]
def leftK28 : List (List N) := [[5, 10, 15, 18, 29], [5, 10, 15, 20, 29], [5, 10, 15, 23, 29], [5, 10, 15, 24, 29], [5, 10, 15, 27, 29], [5, 10, 15, 29, 30], [5, 12, 15, 17, 18], [5, 12, 15, 17, 20], [5, 12, 15, 17, 23], [5, 12, 15, 17, 24], [5, 12, 15, 17, 27], [5, 12, 15, 17, 29], [5, 12, 15, 17, 30], [5, 12, 15, 18, 20], [5, 12, 15, 18, 23], [5, 12, 15, 18, 24], [5, 12, 15, 18, 27], [5, 12, 15, 18, 29], [5, 12, 15, 18, 30], [5, 12, 15, 20, 23], [5, 12, 15, 20, 24], [5, 12, 15, 20, 27], [5, 12, 15, 20, 29], [5, 12, 15, 20, 30], [5, 12, 15, 23, 24], [5, 12, 15, 23, 27], [5, 12, 15, 23, 29], [5, 12, 15, 23, 30], [5, 12, 15, 24, 27], [5, 12, 15, 24, 29], [5, 12, 15, 24, 30], [5, 12, 15, 27, 29], [5, 12, 15, 27, 30], [5, 12, 15, 29, 30], [5, 12, 17, 18, 29], [5, 12, 17, 20, 29], [5, 12, 17, 23, 29], [5, 12, 17, 24, 29], [5, 12, 17, 27, 29], [5, 12, 17, 29, 30], [5, 12, 18, 20, 29], [5, 12, 18, 23, 29], [5, 12, 18, 24, 29], [5, 12, 18, 27, 29]]
def leftK29 : List (List N) := [[5, 12, 18, 29, 30], [5, 12, 20, 23, 29], [5, 12, 20, 24, 29], [5, 12, 20, 27, 29], [5, 12, 20, 29, 30], [5, 12, 23, 24, 29], [5, 12, 23, 27, 29], [5, 12, 23, 29, 30], [5, 12, 24, 27, 29], [5, 12, 24, 29, 30], [5, 12, 27, 29, 30], [5, 15, 17, 18, 29], [5, 15, 17, 20, 29], [5, 15, 17, 23, 29], [5, 15, 17, 24, 29], [5, 15, 17, 27, 29], [5, 15, 17, 29, 30], [5, 15, 18, 20, 29], [5, 15, 18, 23, 29], [5, 15, 18, 24, 29], [5, 15, 18, 27, 29], [5, 15, 18, 29, 30], [5, 15, 20, 23, 29], [5, 15, 20, 24, 29], [5, 15, 20, 27, 29], [5, 15, 20, 29, 30], [5, 15, 23, 24, 29], [5, 15, 23, 27, 29], [5, 15, 23, 29, 30], [5, 15, 24, 27, 29], [5, 15, 24, 29, 30], [5, 15, 27, 29, 30], [6, 9, 10, 12, 15], [6, 9, 10, 12, 29], [6, 9, 10, 15, 29], [6, 9, 12, 15, 17], [6, 9, 12, 15, 18], [6, 9, 12, 15, 20], [6, 9, 12, 15, 23], [6, 9, 12, 15, 24], [6, 9, 12, 15, 27], [6, 9, 12, 15, 29], [6, 9, 12, 15, 30], [6, 9, 12, 17, 29]]
def leftK30 : List (List N) := [[6, 9, 12, 18, 29], [6, 9, 12, 20, 29], [6, 9, 12, 23, 29], [6, 9, 12, 24, 29], [6, 9, 12, 27, 29], [6, 9, 12, 29, 30], [6, 9, 15, 17, 29], [6, 9, 15, 18, 29], [6, 9, 15, 20, 29], [6, 9, 15, 23, 29], [6, 9, 15, 24, 29], [6, 9, 15, 27, 29], [6, 9, 15, 29, 30], [6, 10, 12, 15, 29], [6, 12, 15, 17, 29], [6, 12, 15, 18, 29], [6, 12, 15, 20, 29], [6, 12, 15, 23, 29], [6, 12, 15, 24, 29], [6, 12, 15, 27, 29], [6, 12, 15, 29, 30], [9, 10, 12, 15, 17], [9, 10, 12, 15, 18], [9, 10, 12, 15, 20], [9, 10, 12, 15, 23], [9, 10, 12, 15, 24], [9, 10, 12, 15, 27], [9, 10, 12, 15, 29], [9, 10, 12, 15, 30], [9, 10, 12, 17, 29], [9, 10, 12, 18, 29], [9, 10, 12, 20, 29], [9, 10, 12, 23, 29], [9, 10, 12, 24, 29], [9, 10, 12, 27, 29], [9, 10, 12, 29, 30], [9, 10, 15, 17, 29], [9, 10, 15, 18, 29], [9, 10, 15, 20, 29], [9, 10, 15, 23, 29], [9, 10, 15, 24, 29], [9, 10, 15, 27, 29], [9, 10, 15, 29, 30], [9, 12, 15, 17, 18]]
def leftK31 : List (List N) := [[9, 12, 15, 17, 20], [9, 12, 15, 17, 23], [9, 12, 15, 17, 24], [9, 12, 15, 17, 27], [9, 12, 15, 17, 29], [9, 12, 15, 17, 30], [9, 12, 15, 18, 20], [9, 12, 15, 18, 23], [9, 12, 15, 18, 24], [9, 12, 15, 18, 27], [9, 12, 15, 18, 29], [9, 12, 15, 18, 30], [9, 12, 15, 20, 23], [9, 12, 15, 20, 24], [9, 12, 15, 20, 27], [9, 12, 15, 20, 29], [9, 12, 15, 20, 30], [9, 12, 15, 23, 24], [9, 12, 15, 23, 27], [9, 12, 15, 23, 29], [9, 12, 15, 23, 30], [9, 12, 15, 24, 27], [9, 12, 15, 24, 29], [9, 12, 15, 24, 30], [9, 12, 15, 27, 29], [9, 12, 15, 27, 30], [9, 12, 15, 29, 30], [9, 12, 17, 18, 29], [9, 12, 17, 20, 29], [9, 12, 17, 23, 29], [9, 12, 17, 24, 29], [9, 12, 17, 27, 29], [9, 12, 17, 29, 30], [9, 12, 18, 20, 29], [9, 12, 18, 23, 29], [9, 12, 18, 24, 29], [9, 12, 18, 27, 29], [9, 12, 18, 29, 30], [9, 12, 20, 23, 29], [9, 12, 20, 24, 29], [9, 12, 20, 27, 29], [9, 12, 20, 29, 30], [9, 12, 23, 24, 29], [9, 12, 23, 27, 29]]
def leftK32 : List (List N) := [[9, 12, 23, 29, 30], [9, 12, 24, 27, 29], [9, 12, 24, 29, 30], [9, 12, 27, 29, 30], [9, 15, 17, 18, 29], [9, 15, 17, 20, 29], [9, 15, 17, 23, 29], [9, 15, 17, 24, 29], [9, 15, 17, 27, 29], [9, 15, 17, 29, 30], [9, 15, 18, 20, 29], [9, 15, 18, 23, 29], [9, 15, 18, 24, 29], [9, 15, 18, 27, 29], [9, 15, 18, 29, 30], [9, 15, 20, 23, 29], [9, 15, 20, 24, 29], [9, 15, 20, 27, 29], [9, 15, 20, 29, 30], [9, 15, 23, 24, 29], [9, 15, 23, 27, 29], [9, 15, 23, 29, 30], [9, 15, 24, 27, 29], [9, 15, 24, 29, 30], [9, 15, 27, 29, 30], [10, 12, 15, 17, 29], [10, 12, 15, 18, 29], [10, 12, 15, 20, 29], [10, 12, 15, 23, 29], [10, 12, 15, 24, 29], [10, 12, 15, 27, 29], [10, 12, 15, 29, 30], [12, 15, 17, 18, 29], [12, 15, 17, 20, 29], [12, 15, 17, 23, 29], [12, 15, 17, 24, 29], [12, 15, 17, 27, 29], [12, 15, 17, 29, 30], [12, 15, 18, 20, 29], [12, 15, 18, 23, 29], [12, 15, 18, 24, 29], [12, 15, 18, 27, 29], [12, 15, 18, 29, 30], [12, 15, 20, 23, 29]]
def leftK33 : List (List N) := [[12, 15, 20, 24, 29], [12, 15, 20, 27, 29], [12, 15, 20, 29, 30], [12, 15, 23, 24, 29], [12, 15, 23, 27, 29], [12, 15, 23, 29, 30], [12, 15, 24, 27, 29], [12, 15, 24, 29, 30], [12, 15, 27, 29, 30]]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem leftOK1 : pool 8201 false 5 = (leftK24 ++ leftK25 ++ leftK26 ++ leftK27 ++ leftK28 ++ leftK29 ++ leftK30 ++ leftK31 ++ leftK32 ++ leftK33) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem rightOK1 : pool 8201 true 4 = rightK1 := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem groupOK : iso8201.all (fun t => decide (Rule 8201 t)) := by decide +kernel
def clues0 := refs25 396 23 0x45800024a000112006e89000045800024a000112001e890004d6401421200450c000083800cc2800020e001f0900008280054140042080404040403000a820100000000c00021000040400000004000008
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece0 : Segment leftIds iso8201 (grid leftK0 rightK0) clues0 := fromIndex treeOK (by decide +kernel)
def clues1 := refs25 396 24 0x89000049c00022600010900008200000000000100002240001270000898000424000208040404040404000089000049c00022600010900008200808080808100002240001270000898000424000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece1 : Segment leftIds iso8201 (grid leftK1 rightK0) clues1 := fromIndex treeOK (by decide +kernel)
def clues2 := refs25 396 41 0x200002584800743000aa0e0023080011838025460013a0c000506003983018180401220c001904030003030000030000000102058022c1c04040c04001104010000004100c040408080808080e000705003f83818181818181818181c01760a000004020000840081800080010140002c400010b0012848005420005618003d050000820000424000208020201000a828000008080c00021002020200020000000008
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece2 : Segment leftIds iso8201 (grid leftK2 rightK0) clues2 := fromIndex treeOK (by decide +kernel)
def clues3 := refs25 396 16 0x8a80004bc00025e000127000089800042400020800000000000400008a80004bc00025e0001270000898000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece3 : Segment leftIds iso8201 (grid leftK3 rightK0) clues3 := fromIndex treeOK (by decide +kernel)
def clues4 := refs25 396 29 0x3610000858009424002a10002b0c001e82800041000021200010401010080054140000040406000108010101000100000000040000588006a160037080000840014c1800020a003d050000820000424000208060606060604000382010100400021006040606060404040408
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece4 : Segment leftIds iso8201 (grid leftK4 rightK0) clues4 := fromIndex treeOK (by decide +kernel)
def clues5 := refs25 396 16 0x8a80004bc00025e000127000089800042400020804040404040400008a80004bc00025e0001270000898000424000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece5 : Segment leftIds iso8201 (grid leftK5 rightK0) clues5 := fromIndex treeOK (by decide +kernel)
def clues6 := refs25 396 25 0x162001a85800d424002a10000107005984800042000020e00b7070003820101004000210060406060604040404080002b0002441800320802020600000000000000000600060600000600000002041600088200800000208060202040404040407000382810000808000000181818181818181808080808080808085800021002020600020004000008
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece6 : Segment leftIds iso8201 (grid leftK6 rightK0) clues6 := fromIndex treeOK (by decide +kernel)
def clues7 := refs25 396 24 0x89000049c00022600010900008200000000000100002240001270000898000424000208040404040404000089000049c00022600010900008200808080808100002240001270000898000424000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece7 : Segment leftIds iso8201 (grid leftK7 rightK0) clues7 := fromIndex treeOK (by decide +kernel)
def clues8 := refs25 396 36 0x5885018001818000018000000082801420e02020602000882008000142120602020200038280000001818181818181818080808080808080848003e08000108000101030001000200040012c24022a3a001f0902000001c1401da1a0015040006828000420080000c304000089800049c00022600010900008200000000000100002240001270000898000424000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece8 : Segment leftIds iso8201 (grid leftK8 rightK0) clues8 := fromIndex treeOK (by decide +kernel)
def clues9 := refs25 396 25 0xb10012c24022a3a001f0902000001c1401da1a0015040006828000420080000c304000089800049c00022600010900008200000000000100002240001270000898000424000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece9 : Segment leftIds iso8201 (grid leftK9 rightK0) clues9 := fromIndex treeOK (by decide +kernel)
def clues10 := refs25 396 23 0x45800024a000112006e89000045800024a000112001e890004d6401421200450c000083800cc2800020e001f0900008280054140042080404040403000a820100000000c00021000040400000004000008
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece10 : Segment leftIds iso8201 (grid leftK10 rightK0) clues10 := fromIndex treeOK (by decide +kernel)
def clues11 := refs25 396 12 0x8d80004bc00025e00012f00009780004bc00025e0001270000898000424000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece11 : Segment leftIds iso8201 (grid leftK11 rightK0) clues11 := fromIndex treeOK (by decide +kernel)
def clues12 := refs25 396 16 0x8c00004bc00025e00012f000097800049c00022600010900008200000000000100002240001270000898000424000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece12 : Segment leftIds iso8201 (grid leftK12 rightK0) clues12 := fromIndex treeOK (by decide +kernel)
def clues13 := refs25 396 12 0x8d80004bc00025e00012f00009780004bc00025e0001270000898000424000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece13 : Segment leftIds iso8201 (grid leftK13 rightK0) clues13 := fromIndex treeOK (by decide +kernel)
def clues14 := refs25 396 26 0x22a00012f000097800049c000226000109000082008101010101014009612001d0c002a838008c20003e120600000f838003c1804040c0c0c0c0c0c0c10000b0600008401818080818100002280001270000898000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece14 : Segment leftIds iso8201 (grid leftK14 rightK0) clues14 := fromIndex treeOK (by decide +kernel)
def clues15 := refs25 396 37 0x11a000091800044400021000e1080000001143000020e00330a0000838007c2400020a0015050010820101010100c002a08040000000300008400800101000000010000024009612001d0c002a838008c20003e120600000f838003c1804040c0c0c0c0c0c0c10000b0600008401818080818100002280001270000898000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece15 : Segment leftIds iso8201 (grid leftK15 rightK0) clues15 := fromIndex treeOK (by decide +kernel)
def clues16 := refs25 396 24 0x8d000048c000222000108000c848000588009612001d0c002a838008c20003e120600000f838003c1804040c0c0c0c0c0c0c10000b0600008401818080818100002280001270000898000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece16 : Segment leftIds iso8201 (grid leftK16 rightK0) clues16 := fromIndex treeOK (by decide +kernel)
def clues17 := refs25 396 24 0x978031cc80002340001230000888000420020a1000011a0000918000444000210001909002584800743000aa0e002308000f8481800003e0e000f06010103030303030303040003c1000021002020606020206020208
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece17 : Segment leftIds iso8201 (grid leftK17 rightK0) clues17 := fromIndex treeOK (by decide +kernel)
def clues18 := refs25 396 23 0x800009612001d0c002a838008c20003e120600000f838003c1804040c0c0c0c0c0c0c10000b06000084018180808181000023400012f00009780004bc00025e0001270000898000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece18 : Segment leftIds iso8201 (grid leftK18 rightK0) clues18 := fromIndex treeOK (by decide +kernel)
def clues19 := refs25 396 12 0x8d80004bc00025e00012f00009780004bc00025e0001270000898000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece19 : Segment leftIds iso8201 (grid leftK19 rightK0) clues19 := fromIndex treeOK (by decide +kernel)
def clues20 := refs25 396 12 0x8d80004bc00025e00012f00009780004bc00025e0001270000898000424000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece20 : Segment leftIds iso8201 (grid leftK20 rightK0) clues20 := fromIndex treeOK (by decide +kernel)
def clues21 := refs25 396 21 0x12000009780004bc00025e00012f0000918000444000210001909002584800743000aa0e002308000f8481800003e0e000f06010103030303030303040003c1000021002020606020206020208
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece21 : Segment leftIds iso8201 (grid leftK21 rightK0) clues21 := fromIndex treeOK (by decide +kernel)
def clues22 := refs25 396 26 0xac000910600b682818001818000018000000082801160e020206020008820080002561206020202000382800001000080800000018181818181818180808080808080808600002100202060002000406000089000049c00022600010900008200000000000100002240001270000898000424000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece22 : Segment leftIds iso8201 (grid leftK22 rightK0) clues22 := fromIndex treeOK (by decide +kernel)
def clues23 := refs25 297 21 0x12200008f800043c00020e013b07000091000047c00021e000107004283802541000320802020600000000000000000600060600000600000002041600088200800000208060202040404040407000382810000808000000181818181818181808080808080808085800021002020600020004000008
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece23 : Segment leftIds iso8201 (grid leftK23 rightK0) clues23 := fromIndex treeOK (by decide +kernel)
def clues24 := refs25 396 22 0xc04040804000000080c0c0c0808080c0800040404000400000032013308000088000046c00021a01d30d00009180004440002100013500012918000c4000760a001f050000000202020202020204800042008000008080800010e0000898000424000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece24 : Segment leftIds iso8201 (grid leftK24 rightK1) clues24 := fromIndex treeOK (by decide +kernel)
def clues25 := refs25 396 31 0x944200002340001110000840079c200242100001230000888070c440002460001110000840012444009210000111002d88808180808180808180820000210004b07002c8481010101010101010102000b6100602020402000000060606060606060606100013820080808000c000210000104000000000002000041c000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece25 : Segment leftIds iso8201 (grid leftK25 rightK1) clues25 := fromIndex treeOK (by decide +kernel)
def clues26 := refs25 396 30 0x60e00591b00758d00004440072200023120037880000420000208000000000004000082000044c000212000104000101010001000000010101010106801441000026a007b14002c84801242000060e001308001a8901818181818181400621400010900078481818181010101818000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece26 : Segment leftIds iso8201 (grid leftK26 rightK1) clues26 := fromIndex treeOK (by decide +kernel)
def clues27 := refs25 396 32 0x48840000420000222000108002d84004842000960e00012c00868900274500c040408040800ad0c0101010001020001c140c0c0c04008d0a020303030202020302010101010201020108001b4200c04040c04040c040e0001040303030303030303030101010101068012c40016624009111000183801fc1408000004000117000089800042400020804040404040404040400000000000d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece27 : Segment leftIds iso8201 (grid leftK27 rightK1) clues27 := fromIndex treeOK (by decide +kernel)
def clues28 := refs25 396 19 0x444026a56000135004888801142401462200010800378c800d490000258000107000082010000010100000001010101010300002140001270000898000424000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece28 : Segment leftIds iso8201 (grid leftK28 rightK1) clues28 := fromIndex treeOK (by decide +kernel)
def clues29 := refs25 396 24 0x89000049c000226000109000082000000000001000021800012f000097800049c0002260001090000820101010101010004a10002523000188000cc240c0c0c0c0c0c0c0c0c100005060000828180808180c000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece29 : Segment leftIds iso8201 (grid leftK29 rightK1) clues29 := fromIndex treeOK (by decide +kernel)
def clues30 := refs25 396 27 0x43c033a4a00011700cf93000180808100800000020000210004d06000e82000044400000004000f0400020000020200000002020202020202078012c40016a22003309007e88803fc1c00022e0001130000848000410040404040408000116000089800042400020802060202060202060206060606060d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece30 : Segment leftIds iso8201 (grid leftK30 rightK1) clues30 := fromIndex treeOK (by decide +kernel)
def clues31 := refs25 396 19 0x948c004a5800a3110000840024c1c004a22006b08001a8d80004b000020e0001040301010301010301030303030306000046400025e0001270000898000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece31 : Segment leftIds iso8201 (grid leftK31 rightK1) clues31 := fromIndex treeOK (by decide +kernel)
def clues32 := refs25 396 20 0x878000424033a1200011400009780004bc000246000111000084001244400921000011100248880818080818080818082000960e00012c0000820000000860a000400000404000000000602020402000000060606060606060606020202020202020202040404040404042a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece32 : Segment leftIds iso8201 (grid leftK32 rightK1) clues32 := fromIndex treeOK (by decide +kernel)
def clues33 := refs25 81 9 0x2020200020000000700038281818180800020806060604040406040202020204020402040000000000150000820180808180808180810101010103000020806060606060606060602020202020d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece33 : Segment leftIds iso8201 (grid leftK33 rightK1) clues33 := fromIndex treeOK (by decide +kernel)
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem gridOK : certified 8201 3 leftIds iso8201 ((clues0 ++ clues1 ++ clues2 ++ clues3 ++ clues4 ++ clues5 ++ clues6 ++ clues7 ++ clues8 ++ clues9 ++ clues10 ++ clues11 ++ clues12 ++ clues13 ++ clues14 ++ clues15 ++ clues16 ++ clues17 ++ clues18 ++ clues19 ++ clues20 ++ clues21 ++ clues22 ++ clues23) ++ (clues24 ++ clues25 ++ clues26 ++ clues27 ++ clues28 ++ clues29 ++ clues30 ++ clues31 ++ clues32 ++ clues33)) := by
  refine ⟨groupOK,?_⟩
  rw [menu,if_neg (by decide),if_neg (by decide),if_pos (by decide)]
  unfold options
  rw [leftOK0,rightOK0,leftOK1,rightOK1]
  exact joinGrid (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together piece0 piece1) piece2) piece3) piece4) piece5) piece6) piece7) piece8) piece9) piece10) piece11) piece12) piece13) piece14) piece15) piece16) piece17) piece18) piece19) piece20) piece21) piece22) piece23) (together (together (together (together (together (together (together (together (together piece24 piece25) piece26) piece27) piece28) piece29) piece30) piece31) piece32) piece33)

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem route8201 : RoutedChart 8201 3 :=
  completeChart _ _ _ _ _ (by decide) pass8201 gridOK
end Q6TwoAxis.Mid25.D8201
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj fr
  obtain ⟨r,inc,p,E,ct,hE,db⟩ := fr
  have h : HasChart z := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inc
    rcases inc with rfl
    · exact reached (by decide) (by decide) D8201.route8201 z ⟨inj,adj⟩ p E ct hE db
  obtain ⟨f,hf,t,ht,occ,pin⟩ := h
  have m : t.1 ∈ hosts25.map Prod.fst := List.mem_map.mpr ⟨t,ht,rfl⟩
  exact ⟨f,hf.bd,hf.inj,hf.link,t.1,m,occ⟩
