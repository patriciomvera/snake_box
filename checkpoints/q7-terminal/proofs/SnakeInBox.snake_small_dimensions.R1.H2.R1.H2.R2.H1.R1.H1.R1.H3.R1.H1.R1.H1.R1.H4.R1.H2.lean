import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def rows105 : List Item := [
(169878,11,0x6bd097adb,[]),
(186006,8,0x94ad8,[]),
(235158,8,0x9735ddebd6,[]),
(4363926,8,0xd6fbdd6e78,[]),
(33724054,8,0x1ad7ab397ad8,[]),
(67278486,8,0x39e9d2d8,[]),
(16816022,11,0x3fd8f6bb,[]),
(16817814,8,0x11,[]),
(16881302,8,0x0,[]),
(17340054,8,0x7e95,[]),
(50370198,8,0xb4a53,[]),
(2164299414,8,0xac633,[]),
(399254,11,0x3ff56f7fb,[]),
(401046,8,0x579d75ffee76b8,[]),
(407190,8,0x3d6b52b8,[]),
(464534,8,0xcff9dbffb5,[]),
(923286,8,0xaf3abff6b8,[]),
(2496150,8,0x39e5ff5fe7ad8,[]),
(33953430,8,0x7ad6af3bde7af6b52b8,[]),
(268834454,8,0xb573feed77ff6b8,[]),
(2147882646,8,0x3b6af3b7b52b8,[]),
(8525718,11,0x1cb433d6f7fb,[]),
(8527510,8,0x6bdc6fad8,[7360359988295410025]),
(8541846,8,0x96b9cd4ad8,[]),
(8590998,8,0x1aff35edafd6,[]),
(9049750,8,0x6bda5fad8,[]),
(12719766,8,0x7372eef58,[]),
(42079894,8,0xd7b5ee765a5fad8,[6348211156618086761,7216253596312576361]),
(75634326,8,0x73dde6dbde52d8,[]),
(2156009110,8,0x27af2f8bd4ad8,[]),
(16914326,11,0x7b7fb,[]),
(16916118,8,0x12,[]),
(16930454,8,0x12,[]),
(16979606,8,0x0,[]),
(17438358,8,0xffbd6,[]),
(21108374,8,0xfef73,[]),
(50468502,8,0x2ffebffd6,[]),
(84022934,8,0xbffa96,[]),
(2164397718,8,0x7a56,[]),
(134354838,11,0x1f0bb7d6,[]),
(134356630,8,0x39e6fad8,[]),
(134362774,8,0x39e97ad8,[]),
(134370966,8,0x94ad8,[]),
(134420118,8,0x6b9ebb7d6,[]),
(134878870,8,0x73d46fad8,[]),
(136451734,8,0xe7a5c6fad8,[]),
(138548886,8,0x39dbf1d3e76b8,[]),
(167909014,8,0x2bcf6a746fad8,[5807779201333627241]),
(201463446,8,0x39e9d2d8,[]),
(402790038,8,0x1af4ad8,[]),
(2281838230,8,0x2bcf4ad8,[]),
(1073878934,11,0xf6f7fb,[]),
(1073880726,8,0x256b4a78,[]),
(1073895062,8,0x33b6ee78,[]),
(1073944214,8,0x33bbb773,[]),
(1074402966,8,0xcf69f5f6b8,[]),
(1078072982,8,0x19dffadaee78,[]),
(1107433110,8,0x2b3d6eb6b4a78,[]),
(1140987542,8,0xceff76ee78,[]),
(3221362326,8,0x9e776b4a78,[]),
(25171862,11,0x33d6f7fb,[]),
(25173654,8,0x11,[]),
(25237142,8,0x0,[]),
(25695894,8,0xff7b5,[]),
(58726038,8,0xdfee53,[]),
(2172655254,8,0x5abbada33,[]),
(142612374,11,0x8c5b0,[]),
(142614166,8,0xe73bc776b8,[]),
(142620310,8,0x11e46b8,[]),
(142677654,8,0x1ccf3bcf3bb5,[]),
(143136406,8,0x73b4776b8,[]),
(144709270,8,0xe7a5c6fad8,[]),
(176166550,8,0x39de52b8,[]),
(411047574,8,0x19ec6b8,[]),
(2290095766,8,0x739de46b8,[]),
(151000982,11,0xfbbbb5,[]),
(151002774,8,0x11,[]),
(151008918,8,0x11,[]),
(151066262,8,0x0,[]),
(151525014,8,0x3ed,[]),
(153097878,8,0xffbd6,[]),
(184555158,8,0xeff695,[]),
(419436182,8,0xeff635,[]),
(2298484374,8,0x7635,[]),
(671094678,11,0x8c9d0,[]),
(671096470,8,0x35e97ad8,[]),
(671110806,8,0x94ad8,[]),
(671159958,8,0x35ebafd6,[]),
(671618710,8,0x35ea7ad8,[]),
(675288726,8,0x158c678,[]),
(704648854,8,0x35e97ad8,[]),
(738203286,8,0x1cf52d8,[]),
(2818578070,8,0x1af4ad8,[]),
(17172374,11,0xfab7fb,[]),
(17174166,8,0x6f3b7a39ac,[]),
(17180310,8,0x177ffbce,[]),
(50726550,8,0x6f3d7a39ac,[]),
(285607574,8,0x758d,[]),
(2164655766,8,0x1b7a39ac,[]),
(537266070,11,0xfb79db,[]),
(537274006,8,0x1ee59d8,[]),
(537282198,8,0x396a3798,[]),
(570820246,8,0xcb79d8,[]),
(604374678,8,0xcb71d8,[]),
(805701270,8,0x59d8,[]),
(17958806,11,0x7b7fb,[]),
(17960598,8,0x3ddbb9ac,[]),
(17966742,8,0x5dfffdfbce,[]),
(17974934,8,0x17fcffdb4fad,[]),
(51512982,8,0xefb7febb9ac,[]),
(85067414,8,0xefb7fdbb9ac,[]),
(2165442198,8,0x1b3939ac,[]),
(135399318,11,0xb75ed,[]),
(135401110,8,0x32cee75b8,[]),
(135407254,8,0xf6bfc9d9d8,[]),
(135415446,8,0x7e76ff1b8,[]),
(135464598,8,0x1cdbb9ac,[]),
(135923350,8,0x2cee75b8,[]),
(137496214,8,0xcb39b8,[]),
(139593366,8,0x566ee75b8,[]),
(168953494,8,0x19de4ecef39b8,[]),
(202507926,8,0x4ecee75b8,[]),
(403834518,8,0xcb39b8,[]),
(2282882710,8,0x32ceeb9b8,[]),
(1074923414,11,0x1fff5bb,[]),
(1074925206,8,0x1acb4ffbe75b8,[]),
(1074931350,8,0xeeb769add8,[9478318448995211625]),
(1074939542,8,0xeeb769fdb8,[9478283264623122793]),
(1108477590,8,0x36d69bbefe75b8,[]),
(1142032022,8,0x37f69bbefe75b8,[]),
(3222406806,8,0x65b6b4dd3e75b8,[4333967424472260969,254981596512524649]),
(151127958,11,0x3fd6,[]),
(151135894,8,0xf4bd6,[]),
(151144086,8,0x951b6,[]),
(151193238,8,0x5dcd,[]),
(153224854,8,0x64bd6,[]),
(155322006,8,0x1b4eb9ac,[]),
(184682134,8,0x19c9d3d6,[]),
(218236566,8,0x193a3596,[]),
(419563158,8,0x3256,[]),
(553781142,11,0x7f9db,[]),
(553782934,8,0x33d6,[]),
(553789078,8,0xf2fd6,[]),
(553797270,8,0x951b6,[]),
(553846422,8,0x3ce,[]),
(554305174,8,0x33d6,[]),
(555878038,8,0x33d6,[]),
(557975190,8,0xd6d1cc,[]),
(587335318,8,0x33d6,[]),
(620889750,8,0xca3596,[]),
(822216342,8,0x3256,[]),
(2701264534,8,0xca3596,[]),
(1090652054,11,0x7f5bb,[]),
(1090653846,8,0xd9f5ac,[]),
(1090659990,8,0x93bfb75773,[]),
(1090668182,8,0x5f7ad,[]),
(1090717334,8,0x3ad,[]),
(1091176086,8,0x6f5ac,[]),
(1092748950,8,0xe751ac,[]),
(1094846102,8,0xd9f5ac,[]),
(1124206230,8,0x1b3a39ac,[]),
(1157760662,8,0xd9f5ac,[]),
(1359087254,8,0x758d,[]),
(3238135446,8,0xda39ac,[]),
(1610745750,11,0x3eeebb9bb,[]),
(1610753686,8,0x9add8,[]),
(1610761878,8,0x2db8,[]),
(1610811030,8,0x28ea36f4751ac,[]),
(1612842646,8,0x24b751b8,[]),
(1614939798,8,0x159d1d75b9b8,[]),
(1644299926,8,0x651dca39b8,[]),
(1677854358,8,0x28ea39b8,[]),
(1879180950,8,0x294751b8,[]),
(26216342,11,0x3eecf5bb,[11830041879913904233,14000178765475698793]),
(26218134,8,0xdeb9ac,[]),
(26224278,8,0x173f4fce,[]),
(26281622,8,0x9f5cd,[]),
(26740374,8,0x6f3feeb9ac,[]),
(28313238,8,0xef39ac,[]),
(59770518,8,0x1abf39ac,[4333967427634897257]),
(294651542,8,0x1d38cd8d,[]),
(2173699734,8,0x1cd8b9ac,[]),
(152045462,11,0x75ed,[]),
(152047254,8,0x1bdbb9ac,[]),
(152053398,8,0x4e72afbce,[]),
(152110742,8,0x5dcd,[]),
(152569494,8,0x3feeb9ac,[]),
(154142358,8,0xef39ac,[]),
(185599638,8,0x37febb9ac,[]),
(420480662,8,0x169c58d,[]),
(2299528854,8,0xd8b9ac,[]),
(554698646,11,0xff9db,[]),
(554700438,8,0x8c9d3,[]),
(554706582,8,0xedbb73,[]),
(554714774,8,0x45bfdb773,[]),
(554763926,8,0x3ce,[]),
(555222678,8,0xeaf9cc,[]),
(556795542,8,0x1db93b73,[]),
(558892694,8,0x3eedbb73,[]),
(588252822,8,0xedd653,[]),
(621807254,8,0x76e33,[]),
(823133846,8,0x3b7593b73,[]),
(2702182038,8,0x76e33,[]),
(672139158,11,0x79ee,[]),
(672140950,8,0x79d8,[]),
(672147094,8,0xad9d8,[]),
(672155286,8,0x2d39c5b8,[]),
(672204438,8,0x779cc,[]),
(672663190,8,0x166f9d8,[]),
(674236054,8,0x79d8,[]),
(676333206,8,0x1c6c5d8,[]),
(705693334,8,0x79d8,[]),
(739247766,8,0x79d8,[]),
(940574358,8,0x59d8,[]),
(2819622550,8,0xb79d8,[]),
(1611663254,11,0x2eebb9bb,[]),
(1611665046,8,0x9c5d3939b8,[]),
(1611671190,8,0x19dadd8,[]),
(1611728534,8,0x39bbbb773,[]),
(1612187286,8,0x2d5badd75b9b8,[]),
(1613760150,8,0x24b72db8,[]),
(1645217430,8,0x12badd25b9b8,[]),
(1880098454,8,0x6773bc56e92db8,[]),
(3759146646,8,0xcbab15ba4b8b9b8,[]),
(687867798,11,0x3fd6,[]),
(687875734,8,0xf4bd6,[]),
(687883926,8,0x951b6,[]),
(687933078,8,0x3ce,[]),
(689964694,8,0x33d6,[]),
(692061846,8,0xd6d1cc,[]),
(721421974,8,0x33d6,[]),
(754976406,8,0xca3596,[]),
(956302998,8,0x3256,[]),
(1627391894,11,0x2eebb9bb,[]),
(1627393686,8,0x8c5b3,[]),
(1627399830,8,0x24edbb73,[]),
(1627457174,8,0x5dcd,[]),
(1627915926,8,0xda39ac,[]),
(1629488790,8,0x1cddb773,[]),
(1660946070,8,0xe6ee53,[]),
(1895827094,8,0x39bb8b773,[]),
(3774875286,8,0x28e6ee33,[]),
(687997846,10,0x3ce,[]),
(688013974,8,0x4a56,[]),
(721552022,8,0xf314e,[]),
(755106454,8,0x6298e,[]),
(1224868758,10,0x356e,[]),
(1224876694,8,0x24b639ca,[]),
(1224884886,8,0xb677ad,[]),
(1258422934,8,0x7574639ca,[]),
(1291977366,8,0x3ad5d1cc,[]),
(1493303958,8,0x639ca,[]),
(688128918,10,0x2fce,[]),
(688136854,8,0xaf794e,[]),
(688145046,8,0x63235,[]),
(688194198,8,0x794e,[]),
(690225814,8,0x13f314e,[]),
(692322966,8,0x294e,[]),
(721683094,8,0xcf314e,[]),
(755237526,8,0x6298e,[]),
(956564118,8,0x5314e,[]),
(1627653014,10,0x741cb,[]),
(1627654806,8,0x28d539cc,[]),
(1627660950,8,0xdadca,[]),
(1627669142,8,0x1acb6f6b,[]),
(1661207190,8,0x1cbbb5ca,[]),
(1896088214,8,0x3b6bbb5ca,[]),
(3775136406,8,0x72dca,[]),
(1761608598,10,0xbb56e,[]),
(1761624726,8,0xa52a33,[]),
(1761673878,8,0x39ca,[]),
(1765802646,8,0x39ca,[]),
(1795162774,8,0x639ca,[]),
(1828717206,8,0x539cc,[])]
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem pass105 : rows105.all (routeTest 105) := by decide +kernel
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
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def iso105 : List Nat := [1530900852477891055175872160316646010690936063784440064, 1385783832008018416201096534951902764123875563907109123, 1286720610713398786848501623946400250303266814739140869, 1234482107871761836259080363863493923955523837418328326, 1530900852477531365737186836795318132733217603450245376, 1385783832007658726762411211430574886166157103572914435, 1286720610713039097409816300425072372345548354404946181, 1234482107871402146820395040342166045997805377084133638, 1530804487568174846533248043246226578850134311142214144, 1287009705442547412776373975157658545825672072665811461, 1385494737278869790273224183740644468601470305980434947, 1234578472781478044901704480933913355796325590060550662, 1530804487567815157094562719724898700892415850808019456, 1287009705442187723337688651636330667867953612331616773, 1385494737278510100834538860219316590643751845646240259, 1234578472781118355463019157412585477838607129726355974, 1529451041471011278576686140956149044131415009773801504, 1387233643014898192800282554312399730683396617917747235, 1238831540892401166056638421944984823634086999450243110, 1282371177692759457050943565864909350624703652707225637, 1529451041470651589138000817434821166173696549439606816, 1387233643014538503361597230791071852725678157583552547, 1238831540892041476617953098423656945676368539116048422, 1282371177692399767612258242343581472666985192373030949, 1529306494106436965612749965350519896370212380810463296, 1239072453166691687663198714621033403236091381055801414, 1386992730740607671193722261636351151081392236312184899, 1282515725057333770014879741470538498385906281670559813, 1529306494106077276174064641829192018412493920476268608, 1239072453166331998224513391099705525278372920721606726, 1386992730740247981755036938115023273123673775977990211, 1282515725056974080576194417949210620428187821336365125, 1526455054547535516735689985164735679171571149110297120, 1291359138463186742573932033239149445504235234697724453, 1241827527815876927897634577736398188593930860113740326, 1378245682244470907277294086938159635803865035927241251, 1526455054547175827297004661643407801213852688776102432, 1291359138462827053135246709717821567546516774363529765, 1241827527815517238458949254215070310636212399779545638, 1378245682244111217838608763416831757846146575593046563, 1526406872092677412414377926629525963251170272789184832, 1241972075180451240861570753342027336355133489077076294, 1291214591098612429609995857633520297743032605734388037, 1378293864699329011598606145473369351724265912248353091, 1526406872092317722975692603108198085293451812454990144, 1241972075180091551422885429820699458397415028742881606, 1291214591098252740171310534112192419785314145400193349, 1378293864698969322159920821952041473766547451914158403]
def leftIds := rows105.map Prod.fst
def rightK : List (List N) := [[1, 2, 4, 7, 8], [1, 2, 4, 7, 11], [1, 2, 4, 7, 13], [1, 2, 4, 7, 14], [1, 2, 4, 7, 16], [1, 2, 4, 7, 19], [1, 2, 4, 7, 21], [1, 2, 4, 7, 22], [1, 2, 4, 7, 25], [1, 2, 4, 7, 26], [1, 2, 4, 7, 28], [1, 2, 4, 7, 31]]
def leftK0 : List (List N) := [[9, 10, 12, 15, 17], [9, 10, 12, 15, 18], [9, 10, 12, 15, 20], [9, 10, 12, 15, 23]]
def leftK1 : List (List N) := [[9, 10, 12, 15, 24], [9, 10, 12, 15, 27], [9, 10, 12, 15, 29], [9, 10, 12, 15, 30]]
def leftK2 : List (List N) := [[9, 10, 12, 17, 18], [9, 10, 12, 17, 20], [9, 10, 12, 17, 23], [9, 10, 12, 17, 24]]
def leftK3 : List (List N) := [[9, 10, 12, 17, 27], [9, 10, 12, 17, 29], [9, 10, 12, 17, 30], [9, 10, 12, 18, 20]]
def leftK4 : List (List N) := [[9, 10, 12, 18, 23], [9, 10, 12, 18, 24], [9, 10, 12, 18, 27], [9, 10, 12, 18, 29]]
def leftK5 : List (List N) := [[9, 10, 12, 18, 30], [9, 10, 12, 20, 23], [9, 10, 12, 20, 24], [9, 10, 12, 20, 27]]
def leftK6 : List (List N) := [[9, 10, 12, 20, 29], [9, 10, 12, 20, 30], [9, 10, 12, 23, 24], [9, 10, 12, 23, 27]]
def leftK7 : List (List N) := [[9, 10, 12, 23, 29], [9, 10, 12, 23, 30], [9, 10, 12, 24, 27], [9, 10, 12, 24, 29]]
def leftK8 : List (List N) := [[9, 10, 12, 24, 30], [9, 10, 12, 27, 29], [9, 10, 12, 27, 30], [9, 10, 12, 29, 30]]
def leftK9 : List (List N) := [[9, 10, 15, 17, 18], [9, 10, 15, 17, 20], [9, 10, 15, 17, 23], [9, 10, 15, 17, 24]]
def leftK10 : List (List N) := [[9, 10, 15, 17, 27], [9, 10, 15, 17, 29], [9, 10, 15, 17, 30], [9, 10, 15, 18, 20]]
def leftK11 : List (List N) := [[9, 10, 15, 18, 23], [9, 10, 15, 18, 24], [9, 10, 15, 18, 27], [9, 10, 15, 18, 29]]
def leftK12 : List (List N) := [[9, 10, 15, 18, 30], [9, 10, 15, 20, 23], [9, 10, 15, 20, 24], [9, 10, 15, 20, 27]]
def leftK13 : List (List N) := [[9, 10, 15, 20, 29], [9, 10, 15, 20, 30], [9, 10, 15, 23, 24], [9, 10, 15, 23, 27]]
def leftK14 : List (List N) := [[9, 10, 15, 23, 29], [9, 10, 15, 23, 30], [9, 10, 15, 24, 27], [9, 10, 15, 24, 29]]
def leftK15 : List (List N) := [[9, 10, 15, 24, 30], [9, 10, 15, 27, 29], [9, 10, 15, 27, 30], [9, 10, 15, 29, 30]]
def leftK16 : List (List N) := [[9, 10, 17, 18, 20], [9, 10, 17, 18, 23], [9, 10, 17, 18, 24], [9, 10, 17, 18, 27]]
def leftK17 : List (List N) := [[9, 10, 17, 18, 29], [9, 10, 17, 18, 30], [9, 10, 17, 20, 23], [9, 10, 17, 20, 24]]
def leftK18 : List (List N) := [[9, 10, 17, 20, 27], [9, 10, 17, 20, 29], [9, 10, 17, 20, 30], [9, 10, 17, 23, 24]]
def leftK19 : List (List N) := [[9, 10, 17, 23, 27], [9, 10, 17, 23, 29], [9, 10, 17, 23, 30], [9, 10, 17, 24, 27]]
def leftK20 : List (List N) := [[9, 10, 17, 24, 29], [9, 10, 17, 24, 30], [9, 10, 17, 27, 29], [9, 10, 17, 27, 30]]
def leftK21 : List (List N) := [[9, 10, 17, 29, 30], [9, 10, 18, 20, 23], [9, 10, 18, 20, 24], [9, 10, 18, 20, 27]]
def leftK22 : List (List N) := [[9, 10, 18, 20, 29], [9, 10, 18, 20, 30], [9, 10, 18, 23, 24], [9, 10, 18, 23, 27]]
def leftK23 : List (List N) := [[9, 10, 18, 23, 29], [9, 10, 18, 23, 30], [9, 10, 18, 24, 27], [9, 10, 18, 24, 29]]
def leftK24 : List (List N) := [[9, 10, 18, 24, 30], [9, 10, 18, 27, 29], [9, 10, 18, 27, 30], [9, 10, 18, 29, 30]]
def leftK25 : List (List N) := [[9, 10, 20, 23, 24], [9, 10, 20, 23, 27], [9, 10, 20, 23, 29], [9, 10, 20, 23, 30]]
def leftK26 : List (List N) := [[9, 10, 20, 24, 27], [9, 10, 20, 24, 29], [9, 10, 20, 24, 30], [9, 10, 20, 27, 29]]
def leftK27 : List (List N) := [[9, 10, 20, 27, 30], [9, 10, 20, 29, 30], [9, 10, 23, 24, 27], [9, 10, 23, 24, 29]]
def leftK28 : List (List N) := [[9, 10, 23, 24, 30], [9, 10, 23, 27, 29], [9, 10, 23, 27, 30], [9, 10, 23, 29, 30]]
def leftK29 : List (List N) := [[9, 10, 24, 27, 29], [9, 10, 24, 27, 30], [9, 10, 24, 29, 30], [9, 10, 27, 29, 30]]
def leftK30 : List (List N) := [[9, 12, 15, 17, 18], [9, 12, 15, 17, 20], [9, 12, 15, 17, 23], [9, 12, 15, 17, 24]]
def leftK31 : List (List N) := [[9, 12, 15, 17, 27], [9, 12, 15, 17, 29], [9, 12, 15, 17, 30], [9, 12, 15, 18, 20]]
def leftK32 : List (List N) := [[9, 12, 15, 18, 23], [9, 12, 15, 18, 24], [9, 12, 15, 18, 27], [9, 12, 15, 18, 29]]
def leftK33 : List (List N) := [[9, 12, 15, 18, 30], [9, 12, 15, 20, 23], [9, 12, 15, 20, 24], [9, 12, 15, 20, 27]]
def leftK34 : List (List N) := [[9, 12, 15, 20, 29], [9, 12, 15, 20, 30], [9, 12, 15, 23, 24], [9, 12, 15, 23, 27]]
def leftK35 : List (List N) := [[9, 12, 15, 23, 29], [9, 12, 15, 23, 30], [9, 12, 15, 24, 27], [9, 12, 15, 24, 29]]
def leftK36 : List (List N) := [[9, 12, 15, 24, 30], [9, 12, 15, 27, 29], [9, 12, 15, 27, 30], [9, 12, 15, 29, 30]]
def leftK37 : List (List N) := [[9, 12, 17, 18, 20], [9, 12, 17, 18, 23], [9, 12, 17, 18, 24], [9, 12, 17, 18, 27]]
def leftK38 : List (List N) := [[9, 12, 17, 18, 29], [9, 12, 17, 18, 30], [9, 12, 17, 20, 23], [9, 12, 17, 20, 24]]
def leftK39 : List (List N) := [[9, 12, 17, 20, 27], [9, 12, 17, 20, 29], [9, 12, 17, 20, 30], [9, 12, 17, 23, 24]]
def leftK40 : List (List N) := [[9, 12, 17, 23, 27], [9, 12, 17, 23, 29], [9, 12, 17, 23, 30], [9, 12, 17, 24, 27]]
def leftK41 : List (List N) := [[9, 12, 17, 24, 29], [9, 12, 17, 24, 30], [9, 12, 17, 27, 29], [9, 12, 17, 27, 30]]
def leftK42 : List (List N) := [[9, 12, 17, 29, 30], [9, 12, 18, 20, 23], [9, 12, 18, 20, 24], [9, 12, 18, 20, 27]]
def leftK43 : List (List N) := [[9, 12, 18, 20, 29], [9, 12, 18, 20, 30], [9, 12, 18, 23, 24], [9, 12, 18, 23, 27]]
def leftK44 : List (List N) := [[9, 12, 18, 23, 29], [9, 12, 18, 23, 30], [9, 12, 18, 24, 27], [9, 12, 18, 24, 29]]
def leftK45 : List (List N) := [[9, 12, 18, 24, 30], [9, 12, 18, 27, 29], [9, 12, 18, 27, 30], [9, 12, 18, 29, 30]]
def leftK46 : List (List N) := [[9, 12, 20, 23, 24], [9, 12, 20, 23, 27], [9, 12, 20, 23, 29], [9, 12, 20, 23, 30]]
def leftK47 : List (List N) := [[9, 12, 20, 24, 27], [9, 12, 20, 24, 29], [9, 12, 20, 24, 30], [9, 12, 20, 27, 29]]
def leftK48 : List (List N) := [[9, 12, 20, 27, 30], [9, 12, 20, 29, 30], [9, 12, 23, 24, 27], [9, 12, 23, 24, 29]]
def leftK49 : List (List N) := [[9, 12, 23, 24, 30], [9, 12, 23, 27, 29], [9, 12, 23, 27, 30], [9, 12, 23, 29, 30]]
def leftK50 : List (List N) := [[9, 12, 24, 27, 29], [9, 12, 24, 27, 30], [9, 12, 24, 29, 30], [9, 12, 27, 29, 30]]
def leftK51 : List (List N) := [[9, 15, 17, 18, 20], [9, 15, 17, 18, 23], [9, 15, 17, 18, 24], [9, 15, 17, 18, 27]]
def leftK52 : List (List N) := [[9, 15, 17, 18, 29], [9, 15, 17, 18, 30], [9, 15, 17, 20, 23], [9, 15, 17, 20, 24]]
def leftK53 : List (List N) := [[9, 15, 17, 20, 27], [9, 15, 17, 20, 29], [9, 15, 17, 20, 30], [9, 15, 17, 23, 24]]
def leftK54 : List (List N) := [[9, 15, 17, 23, 27], [9, 15, 17, 23, 29], [9, 15, 17, 23, 30], [9, 15, 17, 24, 27]]
def leftK55 : List (List N) := [[9, 15, 17, 24, 29], [9, 15, 17, 24, 30], [9, 15, 17, 27, 29], [9, 15, 17, 27, 30]]
def leftK56 : List (List N) := [[9, 15, 17, 29, 30], [9, 15, 18, 20, 23], [9, 15, 18, 20, 24], [9, 15, 18, 20, 27]]
def leftK57 : List (List N) := [[9, 15, 18, 20, 29], [9, 15, 18, 20, 30], [9, 15, 18, 23, 24], [9, 15, 18, 23, 27]]
def leftK58 : List (List N) := [[9, 15, 18, 23, 29], [9, 15, 18, 23, 30], [9, 15, 18, 24, 27], [9, 15, 18, 24, 29]]
def leftK59 : List (List N) := [[9, 15, 18, 24, 30], [9, 15, 18, 27, 29], [9, 15, 18, 27, 30], [9, 15, 18, 29, 30]]
def leftK60 : List (List N) := [[9, 15, 20, 23, 24], [9, 15, 20, 23, 27], [9, 15, 20, 23, 29], [9, 15, 20, 23, 30]]
def leftK61 : List (List N) := [[9, 15, 20, 24, 27], [9, 15, 20, 24, 29], [9, 15, 20, 24, 30], [9, 15, 20, 27, 29]]
def leftK62 : List (List N) := [[9, 15, 20, 27, 30], [9, 15, 20, 29, 30], [9, 15, 23, 24, 27], [9, 15, 23, 24, 29]]
def leftK63 : List (List N) := [[9, 15, 23, 24, 30], [9, 15, 23, 27, 29], [9, 15, 23, 27, 30], [9, 15, 23, 29, 30]]
def leftK64 : List (List N) := [[9, 15, 24, 27, 29], [9, 15, 24, 27, 30], [9, 15, 24, 29, 30], [9, 15, 27, 29, 30]]
def leftK65 : List (List N) := [[9, 17, 18, 20, 23], [9, 17, 18, 20, 24], [9, 17, 18, 20, 27], [9, 17, 18, 20, 29]]
def leftK66 : List (List N) := [[9, 17, 18, 20, 30], [9, 17, 18, 23, 24], [9, 17, 18, 23, 27], [9, 17, 18, 23, 29]]
def leftK67 : List (List N) := [[9, 17, 18, 23, 30], [9, 17, 18, 24, 27], [9, 17, 18, 24, 29], [9, 17, 18, 24, 30]]
def leftK68 : List (List N) := [[9, 17, 18, 27, 29], [9, 17, 18, 27, 30], [9, 17, 18, 29, 30], [9, 17, 20, 23, 24]]
def leftK69 : List (List N) := [[9, 17, 20, 23, 27], [9, 17, 20, 23, 29], [9, 17, 20, 23, 30], [9, 17, 20, 24, 27]]
def leftK70 : List (List N) := [[9, 17, 20, 24, 29], [9, 17, 20, 24, 30], [9, 17, 20, 27, 29], [9, 17, 20, 27, 30]]
def leftK71 : List (List N) := [[9, 17, 20, 29, 30], [9, 17, 23, 24, 27], [9, 17, 23, 24, 29], [9, 17, 23, 24, 30]]
def leftK72 : List (List N) := [[9, 17, 23, 27, 29], [9, 17, 23, 27, 30], [9, 17, 23, 29, 30], [9, 17, 24, 27, 29]]
def leftK73 : List (List N) := [[9, 17, 24, 27, 30], [9, 17, 24, 29, 30], [9, 17, 27, 29, 30], [9, 18, 20, 23, 24]]
def leftK74 : List (List N) := [[9, 18, 20, 23, 27], [9, 18, 20, 23, 29], [9, 18, 20, 23, 30], [9, 18, 20, 24, 27]]
def leftK75 : List (List N) := [[9, 18, 20, 24, 29], [9, 18, 20, 24, 30], [9, 18, 20, 27, 29], [9, 18, 20, 27, 30]]
def leftK76 : List (List N) := [[9, 18, 20, 29, 30], [9, 18, 23, 24, 27], [9, 18, 23, 24, 29], [9, 18, 23, 24, 30]]
def leftK77 : List (List N) := [[9, 18, 23, 27, 29], [9, 18, 23, 27, 30], [9, 18, 23, 29, 30], [9, 18, 24, 27, 29]]
def leftK78 : List (List N) := [[9, 18, 24, 27, 30], [9, 18, 24, 29, 30], [9, 18, 27, 29, 30], [9, 20, 23, 24, 27]]
def leftK79 : List (List N) := [[9, 20, 23, 24, 29], [9, 20, 23, 24, 30], [9, 20, 23, 27, 29], [9, 20, 23, 27, 30]]
def leftK80 : List (List N) := [[9, 20, 23, 29, 30], [9, 20, 24, 27, 29], [9, 20, 24, 27, 30], [9, 20, 24, 29, 30]]
def leftK81 : List (List N) := [[9, 20, 27, 29, 30], [9, 23, 24, 27, 29], [9, 23, 24, 27, 30], [9, 23, 24, 29, 30]]
def leftK82 : List (List N) := [[9, 23, 27, 29, 30], [9, 24, 27, 29, 30], [10, 12, 15, 17, 18], [10, 12, 15, 17, 20]]
def leftK83 : List (List N) := [[10, 12, 15, 17, 23], [10, 12, 15, 17, 24], [10, 12, 15, 17, 27], [10, 12, 15, 17, 29]]
def leftK84 : List (List N) := [[10, 12, 15, 17, 30], [10, 12, 15, 18, 20], [10, 12, 15, 18, 23], [10, 12, 15, 18, 24]]
def leftK85 : List (List N) := [[10, 12, 15, 18, 27], [10, 12, 15, 18, 29], [10, 12, 15, 18, 30], [10, 12, 15, 20, 23]]
def leftK86 : List (List N) := [[10, 12, 15, 20, 24], [10, 12, 15, 20, 27], [10, 12, 15, 20, 29], [10, 12, 15, 20, 30]]
def leftK87 : List (List N) := [[10, 12, 15, 23, 24], [10, 12, 15, 23, 27], [10, 12, 15, 23, 29], [10, 12, 15, 23, 30]]
def leftK88 : List (List N) := [[10, 12, 15, 24, 27], [10, 12, 15, 24, 29], [10, 12, 15, 24, 30], [10, 12, 15, 27, 29]]
def leftK89 : List (List N) := [[10, 12, 15, 27, 30], [10, 12, 15, 29, 30], [10, 12, 17, 18, 20], [10, 12, 17, 18, 23]]
def leftK90 : List (List N) := [[10, 12, 17, 18, 24], [10, 12, 17, 18, 27], [10, 12, 17, 18, 29], [10, 12, 17, 18, 30]]
def leftK91 : List (List N) := [[10, 12, 17, 20, 23], [10, 12, 17, 20, 24], [10, 12, 17, 20, 27], [10, 12, 17, 20, 29]]
def leftK92 : List (List N) := [[10, 12, 17, 20, 30], [10, 12, 17, 23, 24], [10, 12, 17, 23, 27], [10, 12, 17, 23, 29]]
def leftK93 : List (List N) := [[10, 12, 17, 23, 30], [10, 12, 17, 24, 27], [10, 12, 17, 24, 29], [10, 12, 17, 24, 30]]
def leftK94 : List (List N) := [[10, 12, 17, 27, 29], [10, 12, 17, 27, 30], [10, 12, 17, 29, 30], [10, 12, 18, 20, 23]]
def leftK95 : List (List N) := [[10, 12, 18, 20, 24], [10, 12, 18, 20, 27], [10, 12, 18, 20, 29], [10, 12, 18, 20, 30]]
def leftK96 : List (List N) := [[10, 12, 18, 23, 24], [10, 12, 18, 23, 27], [10, 12, 18, 23, 29], [10, 12, 18, 23, 30]]
def leftK97 : List (List N) := [[10, 12, 18, 24, 27], [10, 12, 18, 24, 29], [10, 12, 18, 24, 30], [10, 12, 18, 27, 29]]
def leftK98 : List (List N) := [[10, 12, 18, 27, 30], [10, 12, 18, 29, 30], [10, 12, 20, 23, 24], [10, 12, 20, 23, 27]]
def leftK99 : List (List N) := [[10, 12, 20, 23, 29], [10, 12, 20, 23, 30], [10, 12, 20, 24, 27], [10, 12, 20, 24, 29]]
def leftK100 : List (List N) := [[10, 12, 20, 24, 30], [10, 12, 20, 27, 29], [10, 12, 20, 27, 30], [10, 12, 20, 29, 30]]
def leftK101 : List (List N) := [[10, 12, 23, 24, 27], [10, 12, 23, 24, 29], [10, 12, 23, 24, 30], [10, 12, 23, 27, 29]]
def leftK102 : List (List N) := [[10, 12, 23, 27, 30], [10, 12, 23, 29, 30], [10, 12, 24, 27, 29], [10, 12, 24, 27, 30]]
def leftK103 : List (List N) := [[10, 12, 24, 29, 30], [10, 12, 27, 29, 30], [10, 15, 17, 18, 20], [10, 15, 17, 18, 23]]
def leftK104 : List (List N) := [[10, 15, 17, 18, 24], [10, 15, 17, 18, 27], [10, 15, 17, 18, 29], [10, 15, 17, 18, 30]]
def leftK105 : List (List N) := [[10, 15, 17, 20, 23], [10, 15, 17, 20, 24], [10, 15, 17, 20, 27], [10, 15, 17, 20, 29]]
def leftK106 : List (List N) := [[10, 15, 17, 20, 30], [10, 15, 17, 23, 24], [10, 15, 17, 23, 27], [10, 15, 17, 23, 29]]
def leftK107 : List (List N) := [[10, 15, 17, 23, 30], [10, 15, 17, 24, 27], [10, 15, 17, 24, 29], [10, 15, 17, 24, 30]]
def leftK108 : List (List N) := [[10, 15, 17, 27, 29], [10, 15, 17, 27, 30], [10, 15, 17, 29, 30], [10, 15, 18, 20, 23]]
def leftK109 : List (List N) := [[10, 15, 18, 20, 24], [10, 15, 18, 20, 27], [10, 15, 18, 20, 29], [10, 15, 18, 20, 30]]
def leftK110 : List (List N) := [[10, 15, 18, 23, 24], [10, 15, 18, 23, 27], [10, 15, 18, 23, 29], [10, 15, 18, 23, 30]]
def leftK111 : List (List N) := [[10, 15, 18, 24, 27], [10, 15, 18, 24, 29], [10, 15, 18, 24, 30], [10, 15, 18, 27, 29]]
def leftK112 : List (List N) := [[10, 15, 18, 27, 30], [10, 15, 18, 29, 30], [10, 15, 20, 23, 24], [10, 15, 20, 23, 27]]
def leftK113 : List (List N) := [[10, 15, 20, 23, 29], [10, 15, 20, 23, 30], [10, 15, 20, 24, 27], [10, 15, 20, 24, 29]]
def leftK114 : List (List N) := [[10, 15, 20, 24, 30], [10, 15, 20, 27, 29], [10, 15, 20, 27, 30], [10, 15, 20, 29, 30]]
def leftK115 : List (List N) := [[10, 15, 23, 24, 27], [10, 15, 23, 24, 29], [10, 15, 23, 24, 30], [10, 15, 23, 27, 29]]
def leftK116 : List (List N) := [[10, 15, 23, 27, 30], [10, 15, 23, 29, 30], [10, 15, 24, 27, 29], [10, 15, 24, 27, 30]]
def leftK117 : List (List N) := [[10, 15, 24, 29, 30], [10, 15, 27, 29, 30], [10, 17, 18, 20, 23], [10, 17, 18, 20, 24]]
def leftK118 : List (List N) := [[10, 17, 18, 20, 27], [10, 17, 18, 20, 29], [10, 17, 18, 20, 30], [10, 17, 18, 23, 24]]
def leftK119 : List (List N) := [[10, 17, 18, 23, 27], [10, 17, 18, 23, 29], [10, 17, 18, 23, 30], [10, 17, 18, 24, 27]]
def leftK120 : List (List N) := [[10, 17, 18, 24, 29], [10, 17, 18, 24, 30], [10, 17, 18, 27, 29], [10, 17, 18, 27, 30]]
def leftK121 : List (List N) := [[10, 17, 18, 29, 30], [10, 17, 20, 23, 24], [10, 17, 20, 23, 27], [10, 17, 20, 23, 29]]
def leftK122 : List (List N) := [[10, 17, 20, 23, 30], [10, 17, 20, 24, 27], [10, 17, 20, 24, 29], [10, 17, 20, 24, 30]]
def leftK123 : List (List N) := [[10, 17, 20, 27, 29], [10, 17, 20, 27, 30], [10, 17, 20, 29, 30], [10, 17, 23, 24, 27]]
def leftK124 : List (List N) := [[10, 17, 23, 24, 29], [10, 17, 23, 24, 30], [10, 17, 23, 27, 29], [10, 17, 23, 27, 30]]
def leftK125 : List (List N) := [[10, 17, 23, 29, 30], [10, 17, 24, 27, 29], [10, 17, 24, 27, 30], [10, 17, 24, 29, 30]]
def leftK126 : List (List N) := [[10, 17, 27, 29, 30], [10, 18, 20, 23, 24], [10, 18, 20, 23, 27], [10, 18, 20, 23, 29]]
def leftK127 : List (List N) := [[10, 18, 20, 23, 30], [10, 18, 20, 24, 27], [10, 18, 20, 24, 29], [10, 18, 20, 24, 30]]
def leftK128 : List (List N) := [[10, 18, 20, 27, 29], [10, 18, 20, 27, 30], [10, 18, 20, 29, 30], [10, 18, 23, 24, 27]]
def leftK129 : List (List N) := [[10, 18, 23, 24, 29], [10, 18, 23, 24, 30], [10, 18, 23, 27, 29], [10, 18, 23, 27, 30]]
def leftK130 : List (List N) := [[10, 18, 23, 29, 30], [10, 18, 24, 27, 29], [10, 18, 24, 27, 30], [10, 18, 24, 29, 30]]
def leftK131 : List (List N) := [[10, 18, 27, 29, 30], [10, 20, 23, 24, 27], [10, 20, 23, 24, 29], [10, 20, 23, 24, 30]]
def leftK132 : List (List N) := [[10, 20, 23, 27, 29], [10, 20, 23, 27, 30], [10, 20, 23, 29, 30], [10, 20, 24, 27, 29]]
def leftK133 : List (List N) := [[10, 20, 24, 27, 30], [10, 20, 24, 29, 30], [10, 20, 27, 29, 30], [10, 23, 24, 27, 29]]
def leftK134 : List (List N) := [[10, 23, 24, 27, 30], [10, 23, 24, 29, 30], [10, 23, 27, 29, 30], [10, 24, 27, 29, 30]]
def leftK135 : List (List N) := [[12, 15, 17, 18, 20], [12, 15, 17, 18, 23], [12, 15, 17, 18, 24], [12, 15, 17, 18, 27]]
def leftK136 : List (List N) := [[12, 15, 17, 18, 29], [12, 15, 17, 18, 30], [12, 15, 17, 20, 23], [12, 15, 17, 20, 24]]
def leftK137 : List (List N) := [[12, 15, 17, 20, 27], [12, 15, 17, 20, 29], [12, 15, 17, 20, 30], [12, 15, 17, 23, 24]]
def leftK138 : List (List N) := [[12, 15, 17, 23, 27], [12, 15, 17, 23, 29], [12, 15, 17, 23, 30], [12, 15, 17, 24, 27]]
def leftK139 : List (List N) := [[12, 15, 17, 24, 29], [12, 15, 17, 24, 30], [12, 15, 17, 27, 29], [12, 15, 17, 27, 30]]
def leftK140 : List (List N) := [[12, 15, 17, 29, 30], [12, 15, 18, 20, 23], [12, 15, 18, 20, 24], [12, 15, 18, 20, 27]]
def leftK141 : List (List N) := [[12, 15, 18, 20, 29], [12, 15, 18, 20, 30], [12, 15, 18, 23, 24], [12, 15, 18, 23, 27]]
def leftK142 : List (List N) := [[12, 15, 18, 23, 29], [12, 15, 18, 23, 30], [12, 15, 18, 24, 27], [12, 15, 18, 24, 29]]
def leftK143 : List (List N) := [[12, 15, 18, 24, 30], [12, 15, 18, 27, 29], [12, 15, 18, 27, 30], [12, 15, 18, 29, 30]]
def leftK144 : List (List N) := [[12, 15, 20, 23, 24], [12, 15, 20, 23, 27], [12, 15, 20, 23, 29], [12, 15, 20, 23, 30]]
def leftK145 : List (List N) := [[12, 15, 20, 24, 27], [12, 15, 20, 24, 29], [12, 15, 20, 24, 30], [12, 15, 20, 27, 29]]
def leftK146 : List (List N) := [[12, 15, 20, 27, 30], [12, 15, 20, 29, 30], [12, 15, 23, 24, 27], [12, 15, 23, 24, 29]]
def leftK147 : List (List N) := [[12, 15, 23, 24, 30], [12, 15, 23, 27, 29], [12, 15, 23, 27, 30], [12, 15, 23, 29, 30]]
def leftK148 : List (List N) := [[12, 15, 24, 27, 29], [12, 15, 24, 27, 30], [12, 15, 24, 29, 30], [12, 15, 27, 29, 30]]
def leftK149 : List (List N) := [[12, 17, 18, 20, 23], [12, 17, 18, 20, 24], [12, 17, 18, 20, 27], [12, 17, 18, 20, 29]]
def leftK150 : List (List N) := [[12, 17, 18, 20, 30], [12, 17, 18, 23, 24], [12, 17, 18, 23, 27], [12, 17, 18, 23, 29]]
def leftK151 : List (List N) := [[12, 17, 18, 23, 30], [12, 17, 18, 24, 27], [12, 17, 18, 24, 29], [12, 17, 18, 24, 30]]
def leftK152 : List (List N) := [[12, 17, 18, 27, 29], [12, 17, 18, 27, 30], [12, 17, 18, 29, 30], [12, 17, 20, 23, 24]]
def leftK153 : List (List N) := [[12, 17, 20, 23, 27], [12, 17, 20, 23, 29], [12, 17, 20, 23, 30], [12, 17, 20, 24, 27]]
def leftK154 : List (List N) := [[12, 17, 20, 24, 29], [12, 17, 20, 24, 30], [12, 17, 20, 27, 29], [12, 17, 20, 27, 30]]
def leftK155 : List (List N) := [[12, 17, 20, 29, 30], [12, 17, 23, 24, 27], [12, 17, 23, 24, 29], [12, 17, 23, 24, 30]]
def leftK156 : List (List N) := [[12, 17, 23, 27, 29], [12, 17, 23, 27, 30], [12, 17, 23, 29, 30], [12, 17, 24, 27, 29]]
def leftK157 : List (List N) := [[12, 17, 24, 27, 30], [12, 17, 24, 29, 30], [12, 17, 27, 29, 30], [12, 18, 20, 23, 24]]
def leftK158 : List (List N) := [[12, 18, 20, 23, 27], [12, 18, 20, 23, 29], [12, 18, 20, 23, 30], [12, 18, 20, 24, 27]]
def leftK159 : List (List N) := [[12, 18, 20, 24, 29], [12, 18, 20, 24, 30], [12, 18, 20, 27, 29], [12, 18, 20, 27, 30]]
def leftK160 : List (List N) := [[12, 18, 20, 29, 30], [12, 18, 23, 24, 27], [12, 18, 23, 24, 29], [12, 18, 23, 24, 30]]
def leftK161 : List (List N) := [[12, 18, 23, 27, 29], [12, 18, 23, 27, 30], [12, 18, 23, 29, 30], [12, 18, 24, 27, 29]]
def leftK162 : List (List N) := [[12, 18, 24, 27, 30], [12, 18, 24, 29, 30], [12, 18, 27, 29, 30], [12, 20, 23, 24, 27]]
def leftK163 : List (List N) := [[12, 20, 23, 24, 29], [12, 20, 23, 24, 30], [12, 20, 23, 27, 29], [12, 20, 23, 27, 30]]
def leftK164 : List (List N) := [[12, 20, 23, 29, 30], [12, 20, 24, 27, 29], [12, 20, 24, 27, 30], [12, 20, 24, 29, 30]]
def leftK165 : List (List N) := [[12, 20, 27, 29, 30], [12, 23, 24, 27, 29], [12, 23, 24, 27, 30], [12, 23, 24, 29, 30]]
def leftK166 : List (List N) := [[12, 23, 27, 29, 30], [12, 24, 27, 29, 30], [15, 17, 18, 20, 23], [15, 17, 18, 20, 24]]
def leftK167 : List (List N) := [[15, 17, 18, 20, 27], [15, 17, 18, 20, 29], [15, 17, 18, 20, 30], [15, 17, 18, 23, 24]]
def leftK168 : List (List N) := [[15, 17, 18, 23, 27], [15, 17, 18, 23, 29], [15, 17, 18, 23, 30], [15, 17, 18, 24, 27]]
def leftK169 : List (List N) := [[15, 17, 18, 24, 29], [15, 17, 18, 24, 30], [15, 17, 18, 27, 29], [15, 17, 18, 27, 30]]
def leftK170 : List (List N) := [[15, 17, 18, 29, 30], [15, 17, 20, 23, 24], [15, 17, 20, 23, 27], [15, 17, 20, 23, 29]]
def leftK171 : List (List N) := [[15, 17, 20, 23, 30], [15, 17, 20, 24, 27], [15, 17, 20, 24, 29], [15, 17, 20, 24, 30]]
def leftK172 : List (List N) := [[15, 17, 20, 27, 29], [15, 17, 20, 27, 30], [15, 17, 20, 29, 30], [15, 17, 23, 24, 27]]
def leftK173 : List (List N) := [[15, 17, 23, 24, 29], [15, 17, 23, 24, 30], [15, 17, 23, 27, 29], [15, 17, 23, 27, 30]]
def leftK174 : List (List N) := [[15, 17, 23, 29, 30], [15, 17, 24, 27, 29], [15, 17, 24, 27, 30], [15, 17, 24, 29, 30]]
def leftK175 : List (List N) := [[15, 17, 27, 29, 30], [15, 18, 20, 23, 24], [15, 18, 20, 23, 27], [15, 18, 20, 23, 29]]
def leftK176 : List (List N) := [[15, 18, 20, 23, 30], [15, 18, 20, 24, 27], [15, 18, 20, 24, 29], [15, 18, 20, 24, 30]]
def leftK177 : List (List N) := [[15, 18, 20, 27, 29], [15, 18, 20, 27, 30], [15, 18, 20, 29, 30], [15, 18, 23, 24, 27]]
def leftK178 : List (List N) := [[15, 18, 23, 24, 29], [15, 18, 23, 24, 30], [15, 18, 23, 27, 29], [15, 18, 23, 27, 30]]
def leftK179 : List (List N) := [[15, 18, 23, 29, 30], [15, 18, 24, 27, 29], [15, 18, 24, 27, 30], [15, 18, 24, 29, 30]]
def leftK180 : List (List N) := [[15, 18, 27, 29, 30], [15, 20, 23, 24, 27], [15, 20, 23, 24, 29], [15, 20, 23, 24, 30]]
def leftK181 : List (List N) := [[15, 20, 23, 27, 29], [15, 20, 23, 27, 30], [15, 20, 23, 29, 30], [15, 20, 24, 27, 29]]
def leftK182 : List (List N) := [[15, 20, 24, 27, 30], [15, 20, 24, 29, 30], [15, 20, 27, 29, 30], [15, 23, 24, 27, 29]]
def leftK183 : List (List N) := [[15, 23, 24, 27, 30], [15, 23, 24, 29, 30], [15, 23, 27, 29, 30], [15, 24, 27, 29, 30]]
def leftK184 : List (List N) := [[17, 18, 20, 23, 24], [17, 18, 20, 23, 27], [17, 18, 20, 23, 29], [17, 18, 20, 23, 30]]
def leftK185 : List (List N) := [[17, 18, 20, 24, 27], [17, 18, 20, 24, 29], [17, 18, 20, 24, 30], [17, 18, 20, 27, 29]]
def leftK186 : List (List N) := [[17, 18, 20, 27, 30], [17, 18, 20, 29, 30], [17, 18, 23, 24, 27], [17, 18, 23, 24, 29]]
def leftK187 : List (List N) := [[17, 18, 23, 24, 30], [17, 18, 23, 27, 29], [17, 18, 23, 27, 30], [17, 18, 23, 29, 30]]
def leftK188 : List (List N) := [[17, 18, 24, 27, 29], [17, 18, 24, 27, 30], [17, 18, 24, 29, 30], [17, 18, 27, 29, 30]]
def leftK189 : List (List N) := [[17, 20, 23, 24, 27], [17, 20, 23, 24, 29], [17, 20, 23, 24, 30], [17, 20, 23, 27, 29]]
def leftK190 : List (List N) := [[17, 20, 23, 27, 30], [17, 20, 23, 29, 30], [17, 20, 24, 27, 29], [17, 20, 24, 27, 30]]
def leftK191 : List (List N) := [[17, 20, 24, 29, 30], [17, 20, 27, 29, 30], [17, 23, 24, 27, 29], [17, 23, 24, 27, 30]]
def leftK192 : List (List N) := [[17, 23, 24, 29, 30], [17, 23, 27, 29, 30], [17, 24, 27, 29, 30], [18, 20, 23, 24, 27]]
def leftK193 : List (List N) := [[18, 20, 23, 24, 29], [18, 20, 23, 24, 30], [18, 20, 23, 27, 29], [18, 20, 23, 27, 30]]
def leftK194 : List (List N) := [[18, 20, 23, 29, 30], [18, 20, 24, 27, 29], [18, 20, 24, 27, 30], [18, 20, 24, 29, 30]]
def leftK195 : List (List N) := [[18, 20, 27, 29, 30], [18, 23, 24, 27, 29], [18, 23, 24, 27, 30], [18, 23, 24, 29, 30]]
def leftK196 : List (List N) := [[18, 23, 27, 29, 30], [18, 24, 27, 29, 30], [20, 23, 24, 27, 29], [20, 23, 24, 27, 30]]
def leftK197 : List (List N) := [[20, 23, 24, 29, 30], [20, 23, 27, 29, 30], [20, 24, 27, 29, 30], [23, 24, 27, 29, 30]]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem leftOK : pool 105 false 5 = (leftK0 ++ leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9 ++ leftK10 ++ leftK11 ++ leftK12 ++ leftK13 ++ leftK14 ++ leftK15 ++ leftK16 ++ leftK17 ++ leftK18 ++ leftK19 ++ leftK20 ++ leftK21 ++ leftK22 ++ leftK23 ++ leftK24 ++ leftK25 ++ leftK26 ++ leftK27 ++ leftK28 ++ leftK29 ++ leftK30 ++ leftK31 ++ leftK32 ++ leftK33 ++ leftK34 ++ leftK35 ++ leftK36 ++ leftK37 ++ leftK38 ++ leftK39 ++ leftK40 ++ leftK41 ++ leftK42 ++ leftK43 ++ leftK44 ++ leftK45 ++ leftK46 ++ leftK47 ++ leftK48 ++ leftK49 ++ leftK50 ++ leftK51 ++ leftK52 ++ leftK53 ++ leftK54 ++ leftK55 ++ leftK56 ++ leftK57 ++ leftK58 ++ leftK59 ++ leftK60 ++ leftK61 ++ leftK62 ++ leftK63 ++ leftK64 ++ leftK65 ++ leftK66 ++ leftK67 ++ leftK68 ++ leftK69 ++ leftK70 ++ leftK71 ++ leftK72 ++ leftK73 ++ leftK74 ++ leftK75 ++ leftK76 ++ leftK77 ++ leftK78 ++ leftK79 ++ leftK80 ++ leftK81 ++ leftK82 ++ leftK83 ++ leftK84 ++ leftK85 ++ leftK86 ++ leftK87 ++ leftK88 ++ leftK89 ++ leftK90 ++ leftK91 ++ leftK92 ++ leftK93 ++ leftK94 ++ leftK95 ++ leftK96 ++ leftK97 ++ leftK98 ++ leftK99 ++ leftK100 ++ leftK101 ++ leftK102 ++ leftK103 ++ leftK104 ++ leftK105 ++ leftK106 ++ leftK107 ++ leftK108 ++ leftK109 ++ leftK110 ++ leftK111 ++ leftK112 ++ leftK113 ++ leftK114 ++ leftK115 ++ leftK116 ++ leftK117 ++ leftK118 ++ leftK119 ++ leftK120 ++ leftK121 ++ leftK122 ++ leftK123 ++ leftK124 ++ leftK125 ++ leftK126 ++ leftK127 ++ leftK128 ++ leftK129 ++ leftK130 ++ leftK131 ++ leftK132 ++ leftK133 ++ leftK134 ++ leftK135 ++ leftK136 ++ leftK137 ++ leftK138 ++ leftK139 ++ leftK140 ++ leftK141 ++ leftK142 ++ leftK143 ++ leftK144 ++ leftK145 ++ leftK146 ++ leftK147 ++ leftK148 ++ leftK149 ++ leftK150 ++ leftK151 ++ leftK152 ++ leftK153 ++ leftK154 ++ leftK155 ++ leftK156 ++ leftK157 ++ leftK158 ++ leftK159 ++ leftK160 ++ leftK161 ++ leftK162 ++ leftK163 ++ leftK164 ++ leftK165 ++ leftK166 ++ leftK167 ++ leftK168 ++ leftK169 ++ leftK170 ++ leftK171 ++ leftK172 ++ leftK173 ++ leftK174 ++ leftK175 ++ leftK176 ++ leftK177 ++ leftK178 ++ leftK179 ++ leftK180 ++ leftK181 ++ leftK182 ++ leftK183 ++ leftK184 ++ leftK185 ++ leftK186 ++ leftK187 ++ leftK188 ++ leftK189 ++ leftK190 ++ leftK191 ++ leftK192 ++ leftK193 ++ leftK194 ++ leftK195 ++ leftK196 ++ leftK197) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem rightOK : pool 105 true 5 = rightK := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem groupOK : iso105.all (fun t => decide (Rule 105 t)) := by decide +kernel
def clues0 := refs25 48 1 0x606164406243206062432060404461426040430260404301240020236020220360202204210000000342200003422002f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece0 : Segment leftIds iso105 (grid leftK0 rightK) clues0 := by decide +kernel
def clues1 := refs25 48 1 0x626360606061646060616462404043404044414040444143202022212420202124202020030200040100000401000002f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece1 : Segment leftIds iso105 (grid leftK1 rightK) clues1 := by decide +kernel
def clues2 := refs25 48 4 0x818080818080808180808080000100010000000100000000b800041c00020e001000000010000007
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece2 : Segment leftIds iso105 (grid leftK2 rightK) clues2 := by decide +kernel
def clues3 := refs25 48 5 0x10000820404000000000001800020840504040405040404050404000100000001000000010000010101010101c
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece3 : Segment leftIds iso105 (grid leftK3 rightK) clues3 := by decide +kernel
def clues4 := refs25 48 5 0x30a000c85800041400020820402020402020204020202020200d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece4 : Segment leftIds iso105 (grid leftK4 rightK) clues4 := by decide +kernel
def clues5 := refs25 48 7 0x1010004000208404040404004000483800042c00060830305030503030305030300a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece5 : Segment leftIds iso105 (grid leftK5 rightK) clues5 := by decide +kernel
def clues6 := refs25 48 5 0x30300100008214140c0c0c0c0c01800020800002000200000002000000000302000401000004010000050505050501c
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece6 : Segment leftIds iso105 (grid leftK6 rightK) clues6 := by decide +kernel
def clues7 := refs25 48 2 0x621610301010301010103010101000002000200000002000000040504040405040404050404023
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece7 : Segment leftIds iso105 (grid leftK7 rightK) clues7 := by decide +kernel
def clues8 := refs25 48 1 0x3030503050303030503030302040202040202020402020200010000000100000001000004050404040504040405040402f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece8 : Segment leftIds iso105 (grid leftK8 rightK) clues8 := by decide +kernel
def clues9 := refs25 48 5 0x20000008288889490909094909090949090909088888888908888889088888080808880878000208222222222204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece9 : Segment leftIds iso105 (grid leftK9 rightK) clues9 := by decide +kernel
def clues10 := refs25 48 4 0xc85909080400020812020202120202021202020242222222224222222242222242424242421c
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece10 : Segment leftIds iso105 (grid leftK10 rightK) clues10 := by decide +kernel
def clues11 := refs25 48 7 0xc848484848c8484848c848482c000208000104010100800041c00020e120202021202020207
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece11 : Segment leftIds iso105 (grid leftK11 rightK) clues11 := by decide +kernel
def clues12 := refs25 48 7 0x48480400020832121212121205000182008c8c8c948c9481800060832020222124202021242020202020222022211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece12 : Segment leftIds iso105 (grid leftK12 rightK) clues12 := by decide +kernel
def clues13 := refs25 48 5 0x321212121232121212321212524242425242424252424242170000858c80000060832323252325205
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece13 : Segment leftIds iso105 (grid leftK13 rightK) clues13 := by decide +kernel
def clues14 := refs25 48 7 0x14948040002083232525252525206000082008c8c8c8c8c81400020a422222222242222222422222020202220210
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece14 : Segment leftIds iso105 (grid leftK14 rightK) clues14 := by decide +kernel
def clues15 := refs25 48 3 0xc8c848484848c8484848c848494909090949090909490909084808080848080808480808089000060832323252325205
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece15 : Segment leftIds iso105 (grid leftK15 rightK) clues15 := by decide +kernel
def clues16 := refs25 48 3 0x282020a020a0202020a020202030000608020202220a2a0a0a022202020000200028080808200000000a0a0a2a0a2a1d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece16 : Segment leftIds iso105 (grid leftK16 rightK) clues16 := by decide +kernel
def clues17 := refs25 48 1 0x18000018181818000000005c3c3c3c3c3c5c3c3c3c5c3c022002020a0a0a28020202202200000008082a08000022002f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece17 : Segment leftIds iso105 (grid leftK17 rightK) clues17 := by decide +kernel
def clues18 := refs25 48 10 0x200010400000005414000208180000028288888006000006060606000002c000208222222222204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece18 : Segment leftIds iso105 (grid leftK18 rightK) clues18 := by decide +kernel
def clues19 := refs25 48 6 0x420e0017050000821280000060c2200000000002200000022004a2222224a4a4a4a2214
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece19 : Segment leftIds iso105 (grid leftK19 rightK) clues19 := by decide +kernel
def clues20 := refs25 48 7 0xc000212000104111111110000000000040000424000208222222222204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece20 : Segment leftIds iso105 (grid leftK20 rightK) clues20 := by decide +kernel
def clues21 := refs25 48 5 0x5e2200000000002200000022000c00018208080812080812121212080808080f978f8f8f8f84c000208202020202004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece21 : Segment leftIds iso105 (grid leftK21 rightK) clues21 := by decide +kernel
def clues22 := refs25 48 8 0x101010010001c109090409040400a00010424242424240200004140002081a0202021a1a1a1a02020202020c
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece22 : Segment leftIds iso105 (grid leftK22 rightK) clues22 := by decide +kernel
def clues23 := refs25 48 9 0x200000083068686808080814000208201a1a1a1a1a05000182080800880080808081c000208202020202004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece23 : Segment leftIds iso105 (grid leftK23 rightK) clues23 := by decide +kernel
def clues24 := refs25 48 9 0x2020010000820808080800c006208000109000082000241400060802200202020205
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece24 : Segment leftIds iso105 (grid leftK24 rightK) clues24 := by decide +kernel
def clues25 := refs25 48 5 0x20000200020000000200000000c0001820b8b03030303030b0303030b030080808880888480006080e2e0e0e0e0e05
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece25 : Segment leftIds iso105 (grid leftK25 rightK) clues25 := by decide +kernel
def clues26 := refs25 48 9 0x1000182000008000801000321620200100008200000808080808018000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece26 : Segment leftIds iso105 (grid leftK26 rightK) clues26 := by decide +kernel
def clues27 := refs25 48 7 0x8080040002080200002000200000002000000020202020201100008288888080808880818000208222222222204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece27 : Segment leftIds iso105 (grid leftK27 rightK) clues27 := by decide +kernel
def clues28 := refs25 48 8 0xd8608800000208020202022222222222080000820080808080c00060802020222022205
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece28 : Segment leftIds iso105 (grid leftK28 rightK) clues28 := by decide +kernel
def clues29 := refs25 48 5 0x202200000000002200000022000c0001820080000800080000000800000000880080808084800060802020222022205
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece29 : Segment leftIds iso105 (grid leftK29 rightK) clues29 := by decide +kernel
def clues30 := refs25 48 7 0x150d0d0d150d01400660854000002820d0d1111111511111115111111150505050d05050d050000208343434343404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece30 : Segment leftIds iso105 (grid leftK30 rightK) clues30 := by decide +kernel
def clues31 := refs25 48 6 0xa8a8020001042a2a2a2a018001c20000608040404140404041404040414543434343434543434345416
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece31 : Segment leftIds iso105 (grid leftK31 rightK) clues31 := by decide +kernel
def clues32 := refs25 48 4 0x28209090911090911018000a08240404340404441404044414444444544444445444444454141414341414341e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece32 : Segment leftIds iso105 (grid leftK32 rightK) clues32 := by decide +kernel
def clues33 := refs25 48 5 0x9070001820505050901010101010901010109034000208040404140404041404040414141414140f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece33 : Segment leftIds iso105 (grid leftK33 rightK) clues33 := by decide +kernel
def clues34 := refs25 48 8 0xa0202020a0202020a040000410000208040404040404000182911109090911090901c000208444444444404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece34 : Segment leftIds iso105 (grid leftK34 rightK) clues34 := by decide +kernel
def clues35 := refs25 48 7 0x14108848488806000104000082150d0d0d0d0d150d0d0d150d0909090909040000a081414143414143406
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece35 : Segment leftIds iso105 (grid leftK35 rightK) clues35 := by decide +kernel
def clues36 := refs25 48 3 0x11111115111111151111111501010105010101050101010505c000a082404040404042404040424042424244424244412
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece36 : Segment leftIds iso105 (grid leftK36 rightK) clues36 := by decide +kernel
def clues37 := refs25 48 5 0x1010104a2a2a2a2a4a2a2a2a4a2a2a1838181838181818381818181a0000830202020400c000208080808080804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece37 : Segment leftIds iso105 (grid leftK37 rightK) clues37 := by decide +kernel
def clues38 := refs25 48 5 0x10500008202040202020202020404040404030000a081030101038181818301010101c1c1c3c1c1c3c12
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece38 : Segment leftIds iso105 (grid leftK38 rightK) clues38 := by decide +kernel
def clues39 := refs25 48 3 0xd0d05050c050707070e0505050c0505050d07070f0705050d050d040404060f0606040d0404094000208343434343404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece39 : Segment leftIds iso105 (grid leftK39 rightK) clues39 := by decide +kernel
def clues40 := refs25 48 7 0x17170040002085c5c5c5c5c040000858404170d0d0d171717170d0d0d0d034000208101010101004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece40 : Segment leftIds iso105 (grid leftK40 rightK) clues40 := by decide +kernel
def clues41 := refs25 48 8 0x1c83800cc1400020810000012820d000000208341010101034101010341010343434343410
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece41 : Segment leftIds iso105 (grid leftK41 rightK) clues41 := by decide +kernel
def clues42 := refs25 48 7 0xd0d0040002082e4e3434343434060000820b8b938b8b8100002163030583058585858303030300b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece42 : Segment leftIds iso105 (grid leftK42 rightK) clues42 := by decide +kernel
def clues43 := refs25 48 5 0x30300100008216160c0c0c0c0c0180002083a1a1a1a1a3a1a1a1a3a1a1a10301010301010103010101058585858581c
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece43 : Segment leftIds iso105 (grid leftK43 rightK) clues43 := by decide +kernel
def clues44 := refs25 48 7 0x14103c7c28282868282868100001040f0f1f0f0f02000041000020810301010301010103010101010100d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece44 : Segment leftIds iso105 (grid leftK44 rightK) clues44 := by decide +kernel
def clues45 := refs25 48 6 0x62160001040000820c0c040c04040c0404040c040404040403c000208303030303004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece45 : Segment leftIds iso105 (grid leftK45 rightK) clues45 := by decide +kernel
def clues46 := refs25 48 10 0x20a0001040a00000042c282828040001040a0000004100002080c0c0c0c0c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece46 : Segment leftIds iso105 (grid leftK46 rightK) clues46 := by decide +kernel
def clues47 := refs25 48 8 0x18000004438003a0830301414300400008205050c0c0c0c0c018000208141414141404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece47 : Segment leftIds iso105 (grid leftK47 rightK) clues47 := by decide +kernel
def clues48 := refs25 48 9 0x1414143003000082050505050c01000020834341414141414060000820d0d0d0d0d010000a081414143414143406
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece48 : Segment leftIds iso105 (grid leftK48 rightK) clues48 := by decide +kernel
def clues49 := refs25 48 9 0x2b0b1a1a0080004106868686868080005041a0a0a1a018000410000208141414141404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece49 : Segment leftIds iso105 (grid leftK49 rightK) clues49 := by decide +kernel
def clues50 := refs25 48 7 0x2410000208141430103010103010101030101010341010000082050c0500800060a1414143414143406
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece50 : Segment leftIds iso105 (grid leftK50 rightK) clues50 := by decide +kernel
def clues51 := refs25 48 4 0x2d2525252d2525252d252525040c0404040c0404040c04040b8000410000e0e422a2a2a2a2a2a2a4242420a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece51 : Segment leftIds iso105 (grid leftK51 rightK) clues51 := by decide +kernel
def clues52 := refs25 48 5 0x1050000820f0f131313171313131713131317108a8a8a8a8a8a8a90909090908680002083c3c3c3c3c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece52 : Segment leftIds iso105 (grid leftK52 rightK) clues52 := by decide +kernel
def clues53 := refs25 48 4 0x830005c10000216425442424a5c4a4a42544242543c3c3c3c3c3c3c5454545417
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece53 : Segment leftIds iso105 (grid leftK53 rightK) clues53 := by decide +kernel
def clues54 := refs25 48 3 0x1090911114911313169311111491111111151313131711111115149090909692929294909090894000208424242424204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece54 : Segment leftIds iso105 (grid leftK54 rightK) clues54 := by decide +kernel
def clues55 := refs25 48 8 0x2a2a008000410a8a8a8a8a808000509000083909090951090909501c000208424242424204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece55 : Segment leftIds iso105 (grid leftK55 rightK) clues55 := by decide +kernel
def clues56 := refs25 48 3 0x15150040002085242424252424242524242424858484848584848485848480e0e1e0e0e0e1e0e0e0e1e0e545454545428
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece56 : Segment leftIds iso105 (grid leftK56 rightK) clues56 := by decide +kernel
def clues57 := refs25 48 3 0x13939793939397939393979391111115111111151111111505c0002163a3a3a523a3a3a3a525252520b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece57 : Segment leftIds iso105 (grid leftK57 rightK) clues57 := by decide +kernel
def clues58 := refs25 48 8 0x29290080004107474a4a4a4a4a40c000104212121211d1d1d1d1d040000424000208424242424204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece58 : Segment leftIds iso105 (grid leftK58 rightK) clues58 := by decide +kernel
def clues59 := refs25 48 7 0x41c00020e42424252424242060000820000424000208525252525204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece59 : Segment leftIds iso105 (grid leftK59 rightK) clues59 := by decide +kernel
def clues60 := refs25 48 9 0x190b00008280004108888888806000104220000004100002082c2c2c2c2c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece60 : Segment leftIds iso105 (grid leftK60 rightK) clues60 := by decide +kernel
def clues61 := refs25 48 7 0x4100002120001042a2a2a2a01800041c00020e444444544444445407
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece61 : Segment leftIds iso105 (grid leftK61 rightK) clues61 := by decide +kernel
def clues62 := refs25 48 7 0x42c00321652520100008211111494949494818000208444444444404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece62 : Segment leftIds iso105 (grid leftK62 rightK) clues62 := by decide +kernel
def clues63 := refs25 48 7 0x41c00020e525244445244444452440900008211111494949494818000208444444444404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece63 : Segment leftIds iso105 (grid leftK63 rightK) clues63 := by decide +kernel
def clues64 := refs25 48 4 0x2829115111111151111111514909090949090909490909090951090909506c000a0a444452444444524407
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece64 : Segment leftIds iso105 (grid leftK64 rightK) clues64 := by decide +kernel
def clues65 := refs25 48 7 0x12860202020f0a82020f0a8202c000a0a08080818080808180700008206060202020202018000208181818181804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece65 : Segment leftIds iso105 (grid leftK65 rightK) clues65 := by decide +kernel
def clues66 := refs25 48 7 0xa8a8a8a82060202020602020206020203c0002082a000004821292928a8a8a8a928a8a8a8280002084a4a4a4a4a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece66 : Segment leftIds iso105 (grid leftK66 rightK) clues66 := by decide +kernel
def clues67 := refs25 48 7 0x128a8a8a8a928a8a8a928a8a82c0016080001050404040415020000424000208080808080804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece67 : Segment leftIds iso105 (grid leftK67 rightK) clues67 := by decide +kernel
def clues68 := refs25 48 6 0x54545454060001090000820f0f0a82020202020a8202020a820a8a8a8a8a8480002083c3c3c3c3c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece68 : Segment leftIds iso105 (grid leftK68 rightK) clues68 := by decide +kernel
def clues69 := refs25 48 8 0x2e2e008000410b8b8b8b8060007080001820606170f0f0f0f0f170f0f0f17030000208181818181804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece69 : Segment leftIds iso105 (grid leftK69 rightK) clues69 := by decide +kernel
def clues70 := refs25 48 8 0x1c83800cc1400020818000012820f0000002083c181818183c1818183c18183c3c3c3c3c10
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece70 : Segment leftIds iso105 (grid leftK70 rightK) clues70 := by decide +kernel
def clues71 := refs25 48 7 0xf0f0040002084a4a3c3c3c3c3c06000082171712929292928180002084a5c4a4a4a5c4a4a4a5c4a4a5c5c5c5c5c10
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece71 : Segment leftIds iso105 (grid leftK71 rightK) clues71 := by decide +kernel
def clues72 := refs25 48 6 0xa0a4a4a4a5c4a4a4a5c070000821717129292929281800020842100000083c2a08003422005c5c5c5c5c10
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece72 : Segment leftIds iso105 (grid leftK72 rightK) clues72 := by decide +kernel
def clues73 := refs25 48 1 0x4e4e5e4e4e4e5e4e4e4e5e4e425442424a5c4a4a4254424234101010183c1818103410102200000008082a08000022002f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece73 : Segment leftIds iso105 (grid leftK73 rightK) clues73 := by decide +kernel
def clues74 := refs25 48 7 0x78f8040002082e1e1e3e1e1e050001821212038b8f838383879383838793838b8383838384c000208484848484804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece74 : Segment leftIds iso105 (grid leftK74 rightK) clues74 := by decide +kernel
def clues75 := refs25 48 8 0x2c2c008000410b0b0b0b0b008000509000083921212161212121601c000208484848484804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece75 : Segment leftIds iso105 (grid leftK75 rightK) clues75 := by decide +kernel
def clues76 := refs25 48 9 0x5858010000821616161616010003a1200030700008206868e8080002081a1a1a1a1a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece76 : Segment leftIds iso105 (grid leftK76 rightK) clues76 := by decide +kernel
def clues77 := refs25 48 4 0xb858e8e8e868686868e8686868e86868340002082200000000002200000022003a3a3a3a3a10
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece77 : Segment leftIds iso105 (grid leftK77 rightK) clues77 := by decide +kernel
def clues78 := refs25 48 3 0xa0000006082c0c0c0c0c0c2c0c0c0c2c0c0a0a0a220a0a0a0a222222220000280028282828000000000a280a0a0a0a29
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece78 : Segment leftIds iso105 (grid leftK78 rightK) clues78 := by decide +kernel
def clues79 := refs25 48 7 0x303030300c0002120001041616161606060606060400004240002082c2c2c2c2c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece79 : Segment leftIds iso105 (grid leftK79 rightK) clues79 := by decide +kernel
def clues80 := refs25 48 6 0x58181818181858181818581816000705000082070e040e04040e0e0e0e040404040d0380002081c1c381c1c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece80 : Segment leftIds iso105 (grid leftK80 rightK) clues80 := by decide +kernel
def clues81 := refs25 48 3 0x707070d070707070d0d0d0d02c000a0a4c4c4c544c4c4c4c545454545a4242425a5a5a5a424242424254424242541d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece81 : Segment leftIds iso105 (grid leftK81 rightK) clues81 := by decide +kernel
def clues82 := refs25 48 5 0x564210000000342200003422004c4c5a4c4c4c5a4c4c4c5a4c1800018209918d958d8d8d8d81c000208262646262604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece82 : Segment leftIds iso105 (grid leftK82 rightK) clues82 := by decide +kernel
def clues83 := refs25 48 5 0x1636464656464646564646465646060616060606160606061606190000820985858d858581400060806260606060605
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece83 : Segment leftIds iso105 (grid leftK83 rightK) clues83 := by decide +kernel
def clues84 := refs25 48 5 0x163646465646464656464646564606263606060616460606164619000082159585858d8585818000208565656565604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece84 : Segment leftIds iso105 (grid leftK84 rightK) clues84 := by decide +kernel
def clues85 := refs25 48 9 0x3636010000820002c100002165600000182098d958d8d8d8d81800060806260606060605
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece85 : Segment leftIds iso105 (grid leftK85 rightK) clues85 := by decide +kernel
def clues86 := refs25 48 10 0x8c8c8c0400010423232323018009414002e0e00010413000001c14000208262646262604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece86 : Segment leftIds iso105 (grid leftK86 rightK) clues86 := by decide +kernel
def clues87 := refs25 48 8 0x188585858040002080606061616161616070000820181804000a0a060616060606160607
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece87 : Segment leftIds iso105 (grid leftK87 rightK) clues87 := by decide +kernel
def clues88 := refs25 48 5 0x560000018209918d958d8d8d8d81c00020806061606060616060606160646465646464656464646564626264626261c
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece88 : Segment leftIds iso105 (grid leftK88 rightK) clues88 := by decide +kernel
def clues89 := refs25 48 5 0x1636010000820985858d85858140006081a0a0a0a1a0a0a0a1a0a0a0a4858484848584848485848480626060606061d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece89 : Segment leftIds iso105 (grid leftK89 rightK) clues89 := by decide +kernel
def clues90 := refs25 48 7 0x7424002a0c000b0500078210100a100a0a0a0a0a0a024000208404040404004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece90 : Segment leftIds iso105 (grid leftK90 rightK) clues90 := by decide +kernel
def clues91 := refs25 48 7 0x3030307030303070303030702c000216505050020000828e0e0e0e14010000208383838383804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece91 : Segment leftIds iso105 (grid leftK91 rightK) clues91 := by decide +kernel
def clues92 := refs25 48 3 0x14140040002084c4c4c5c4c4c4c5c4c4c4c5c5a4a4a4a5a4a4a4a5a4a4a4a405040404050404040504040505050505028
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece92 : Segment leftIds iso105 (grid leftK92 rightK) clues92 := by decide +kernel
def clues93 := refs25 48 5 0x40404646564646465646464656460d00008214141010101010018000208405040404050404040504040505050505010
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece93 : Segment leftIds iso105 (grid leftK93 rightK) clues93 := by decide +kernel
def clues94 := refs25 48 6 0xa0a404040504040405007000082141410101010100180002084e4e5e4e4e4e5e4e4e4e5e4e505050505010
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece94 : Segment leftIds iso105 (grid leftK94 rightK) clues94 := by decide +kernel
def clues95 := refs25 48 1 0x464656464e4e5e4e46465646464646504e4e4e5846464650564040405e484848564040404050404048584848405040402f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece95 : Segment leftIds iso105 (grid leftK95 rightK) clues95 := by decide +kernel
def clues96 := refs25 48 7 0x1595804000208560000068480024140002163e563e3e3e3e3e3e565656560b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece96 : Segment leftIds iso105 (grid leftK96 rightK) clues96 := by decide +kernel
def clues97 := refs25 48 7 0x418000212000104202000800041c00020e564040405640404007
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece97 : Segment leftIds iso105 (grid leftK97 rightK) clues97 := by decide +kernel
def clues98 := refs25 48 7 0x1595959580c0002120001042b2b2b2b2b0200004140002082e2e462e2e2e2e2e46464646460c
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece98 : Segment leftIds iso105 (grid leftK98 rightK) clues98 := by decide +kernel
def clues99 := refs25 48 7 0xb8b804000208000705282828281717231717171717232323070000424000208505050505004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece99 : Segment leftIds iso105 (grid leftK99 rightK) clues99 := by decide +kernel
def clues100 := refs25 48 7 0x41c00020e5046464650040000830000424000208464646464604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece100 : Segment leftIds iso105 (grid leftK100 rightK) clues100 := by decide +kernel
def clues101 := refs25 48 8 0x2b2b0080004108c8c8cacacacacac0e000104232300800142400020e464656464646564607
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece101 : Segment leftIds iso105 (grid leftK101 rightK) clues101 := by decide +kernel
def clues102 := refs25 48 7 0x159580400020846465656565656060000821191919191810000a0a56404040564040405640404040504040405011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece102 : Segment leftIds iso105 (grid leftK102 rightK) clues102 := by decide +kernel
def clues103 := refs25 48 3 0x11941191919411919194024000a0a3a1a1a1a1a3a1a1a1a3a1a1a28482828482828284828282846465646464656461f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece103 : Segment leftIds iso105 (grid leftK103 rightK) clues103 := by decide +kernel
def clues104 := refs25 48 6 0x20800010a00008584848482828282828282824000208121212121204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece104 : Segment leftIds iso105 (grid leftK104 rightK) clues104 := by decide +kernel
def clues105 := refs25 48 4 0x2820c848484848c8484848c8484860e06060e0606060e0606060b0b0b130b0b13078000a081c1c1c3c1c1c3c06
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece105 : Segment leftIds iso105 (grid leftK105 rightK) clues105 := by decide +kernel
def clues106 := refs25 48 9 0x16360100008205858d8585810000216320000008396968c8c8c8100002085a5a5a5a5a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece106 : Segment leftIds iso105 (grid leftK106 rightK) clues106 := by decide +kernel
def clues107 := refs25 48 9 0x3232010000820c8c8c8c80c00361400030700008204848c808000208121212121204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece107 : Segment leftIds iso105 (grid leftK107 rightK) clues107 := by decide +kernel
def clues108 := refs25 48 6 0x2e1632323212121212321212123212120d000082078f8c8c8c8c8c8180002081e1e3e1e1e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece108 : Segment leftIds iso105 (grid leftK108 rightK) clues108 := by decide +kernel
def clues109 := refs25 48 7 0x17978040002085e5e5e5e5e040000830005c10000216365e36365e5e5e5e363636360b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece109 : Segment leftIds iso105 (grid leftK109 rightK) clues109 := by decide +kernel
def clues110 := refs25 48 1 0x161636161e1e1e3e16161636161616321e1e3a1e16163216321212121a3a1a1a12321212123612123e1a1a1a361212122f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece110 : Segment leftIds iso105 (grid leftK110 rightK) clues110 := by decide +kernel
def clues111 := refs25 48 7 0x4848480800561636361236121236121212360a00008204848d8d8d8d8d818000208121212121204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece111 : Segment leftIds iso105 (grid leftK111 rightK) clues111 := by decide +kernel
def clues112 := refs25 48 5 0x36361236121236121212361212120d00008205858383858383838383858585858d8d8d8d8d848000208161616161604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece112 : Segment leftIds iso105 (grid leftK112 rightK) clues112 := by decide +kernel
def clues113 := refs25 48 8 0x707008000410000e0a3636360e0e160e0e0e0e0e1616160d000082058d8d8d8d8d814000208161636161604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece113 : Segment leftIds iso105 (grid leftK113 rightK) clues113 := by decide +kernel
def clues114 := refs25 48 9 0x3636010000820d8d8d8d80c003610000307000082058585858d810000208161616161604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece114 : Segment leftIds iso105 (grid leftK114 rightK) clues114 := by decide +kernel
def clues115 := refs25 48 8 0x18858001410642c2c64060001040000820c8c8585858585818000208323232323204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece115 : Segment leftIds iso105 (grid leftK115 rightK) clues115 := by decide +kernel
def clues116 := refs25 48 8 0x2820c85858c80c0002080001040b0b0b0b0b02000241000020812361212361212123612121232120d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece116 : Segment leftIds iso105 (grid leftK116 rightK) clues116 := by decide +kernel
def clues117 := refs25 48 5 0x16163602000082058d8580800060a2848282848282828482828281a480a0a3e0a0a283e0a0a28161616321616321e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece117 : Segment leftIds iso105 (grid leftK117 rightK) clues117 := by decide +kernel
def clues118 := refs25 48 7 0x410000208484828482828482828284828282828280f000082028292121212120180002080a0a0a0a0a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece118 : Segment leftIds iso105 (grid leftK118 rightK) clues118 := by decide +kernel
def clues119 := refs25 48 7 0x41c00020e1a1a1a0a0a0a1a0a0a0a090000820a06868686868140006080a280a0a0a0a05
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece119 : Segment leftIds iso105 (grid leftK119 rightK) clues119 := by decide +kernel
def clues120 := refs25 48 7 0xa0a0a0a00c0002120001040505050514141414140400004240002080a0a0a0a0a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece120 : Segment leftIds iso105 (grid leftK120 rightK) clues120 := by decide +kernel
def clues121 := refs25 48 5 0x2800000182028a02828282814000a082c0c0c3c0c0c4c1c0c0c4c1c4c4c4c5c4c4c4c5c4c4c4c5c1c1c1c3c1c1c3c1e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece121 : Segment leftIds iso105 (grid leftK121 rightK) clues121 := by decide +kernel
def clues122 := refs25 48 6 0x581818181818581818185818160001040000820e0e060e06060e0606060e060606060603c000208383838383804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece122 : Segment leftIds iso105 (grid leftK122 rightK) clues122 := by decide +kernel
def clues123 := refs25 48 7 0x410000208383818381818381818183818181818180f00008212928e0e0e0e0e0180002084a4a4a4a4a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece123 : Segment leftIds iso105 (grid leftK123 rightK) clues123 := by decide +kernel
def clues124 := refs25 48 8 0x820000410949402000107000083969696929292969292928240002085a5a5a5a5a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece124 : Segment leftIds iso105 (grid leftK124 rightK) clues124 := by decide +kernel
def clues125 := refs25 48 7 0x16968040002082a0808082a085a5a5a5a5a0a001182080a80400060808082008080808082020202002200202020211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece125 : Segment leftIds iso105 (grid leftK125 rightK) clues125 := by decide +kernel
def clues126 := refs25 48 7 0x17978080808a8a8a8a8a808080808340002083e3e5e5e5e5e5e0600008200024140006083e5e3e3e3e3e05
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece126 : Segment leftIds iso105 (grid leftK126 rightK) clues126 := by decide +kernel
def clues127 := refs25 48 7 0x178000006083e5e3e3e3e3e0500008300004240002085e4848485e4848485e48484848480d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece127 : Segment leftIds iso105 (grid leftK127 rightK) clues127 := by decide +kernel
def clues128 := refs25 48 7 0x1212121792121217921212028000208000109000082068697979797978180002081a1a1a1a1a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece128 : Segment leftIds iso105 (grid leftK128 rightK) clues128 := by decide +kernel
def clues129 := refs25 48 7 0xc42c7c7c020001041f1f1f1f1f0200004100002081a3e1a1a3e1a1a1a3e1a1a1a1a1a0d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece129 : Segment leftIds iso105 (grid leftK129 rightK) clues129 := by decide +kernel
def clues130 := refs25 48 3 0xf8f804000208564040405e48484856404040124002023e0a0a2836020220022002020a0a0a28020202203e3e3e3e3e28
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece130 : Segment leftIds iso105 (grid leftK130 rightK) clues130 := by decide +kernel
def clues131 := refs25 48 6 0x5c246c24247c3434346c24242418000304171717170717070707070480004240002082e2e2e2e2e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece131 : Segment leftIds iso105 (grid leftK131 rightK) clues131 := by decide +kernel
def clues132 := refs25 48 6 0x1c1c1c1c0600010900008200024140006084058404058585858404040400e2e0e0e0e0e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece132 : Segment leftIds iso105 (grid leftK132 rightK) clues132 := by decide +kernel
def clues133 := refs25 48 1 0x3a1212123a3a3a3a121212124e4e564e4e4e4e4e565656564e4e4e584e4e4e584e4e4e585640404056404040564040402f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece133 : Segment leftIds iso105 (grid leftK133 rightK) clues133 := by decide +kernel
def clues134 := refs25 48 3 0x78d87878787878d8d8d8d848d84848d8484848d84848485800060a1240020236020220360202201e1e1e3a1e1e3a12
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece134 : Segment leftIds iso105 (grid leftK134 rightK) clues134 := by decide +kernel
def clues135 := refs25 48 5 0x3a3838583858383838583838380c0001820282020a020a0202020a0202020e8e8e968e968480006080a0a0a2a0a2a05
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece135 : Segment leftIds iso105 (grid leftK135 rightK) clues135 := by decide +kernel
def clues136 := refs25 48 5 0x262404040404042404040424040c00018207070b03030303030b0303030b0301898181818184c0002081c1c1c1c1c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece136 : Segment leftIds iso105 (grid leftK136 rightK) clues136 := by decide +kernel
def clues137 := refs25 48 6 0x80808080600010b0e0e0e0e0e0200004100002082424244c4c4c4c4c24242424040404040410
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece137 : Segment leftIds iso105 (grid leftK137 rightK) clues137 := by decide +kernel
def clues138 := refs25 48 7 0x13130040002080001082626262626020000410000208240404040404240404042404242424242410
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece138 : Segment leftIds iso105 (grid leftK138 rightK) clues138 := by decide +kernel
def clues139 := refs25 48 7 0x101010100c000212000104121212120202020202040000424000208242424242404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece139 : Segment leftIds iso105 (grid leftK139 rightK) clues139 := by decide +kernel
def clues140 := refs25 48 7 0xb8901010101010901010109010300006084e4e0e2e0e0e0e0e0700008213800000e0826264e264e4e4e4e2626260a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece140 : Segment leftIds iso105 (grid leftK140 rightK) clues140 := by decide +kernel
def clues141 := refs25 48 7 0x414000208060626264e264e4e4e4e26262626260e0002828787818187818140002081e1e1e1e1e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece141 : Segment leftIds iso105 (grid leftK141 rightK) clues141 := by decide +kernel
def clues142 := refs25 48 8 0x8280004100036082606061e061e1e1e1e08000182098981898181818181c000208262626262604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece142 : Segment leftIds iso105 (grid leftK142 rightK) clues142 := by decide +kernel
def clues143 := refs25 48 9 0x2626010000820989898980c006208000109000082000241400060806260606060605
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece143 : Segment leftIds iso105 (grid leftK143 rightK) clues143 := by decide +kernel
def clues144 := refs25 48 1 0x62606060e0e0e2e06060626240404040c0c2c0c04042404060606240e2c0e0e06240606040426042e0c0c0c260404042f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece144 : Segment leftIds iso105 (grid leftK144 rightK) clues144 := by decide +kernel
def clues145 := refs25 48 9 0x40401000182010109810981000321626260100008201010989898989818000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece145 : Segment leftIds iso105 (grid leftK145 rightK) clues145 := by decide +kernel
def clues146 := refs25 48 7 0x9898040002080604042604260404042604040426262626261100008289090181818901818000208242424242404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece146 : Segment leftIds iso105 (grid leftK146 rightK) clues146 := by decide +kernel
def clues147 := refs25 48 8 0xd8609000000208060606062424242424080000820181818180c00060806060624062405
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece147 : Segment leftIds iso105 (grid leftK147 rightK) clues147 := by decide +kernel
def clues148 := refs25 48 5 0x262404040404042404040424040c0001820181010981098101010981010101898181818184800060806060624062405
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece148 : Segment leftIds iso105 (grid leftK148 rightK) clues148 := by decide +kernel
def clues149 := refs25 48 6 0x707018189c385c1818705c1818701a00010b0001820e0e0e0e160e16018000208383838383804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece149 : Segment leftIds iso105 (grid leftK149 rightK) clues149 := by decide +kernel
def clues150 := refs25 48 5 0x5858010000820296161616160140006085a4a4a4a5a4a4a4a5a4a4a4a3a0a0a2a1a4a0a0a1a4a0a0a0a0a0a2a0a2a1d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece150 : Segment leftIds iso105 (grid leftK150 rightK) clues150 := by decide +kernel
def clues151 := refs25 48 7 0x2020e868686868e8686868e868683400060808080808280828060000820a0a0202020202018000208282828282804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece151 : Segment leftIds iso105 (grid leftK151 rightK) clues151 := by decide +kernel
def clues152 := refs25 48 7 0x2020040002082828080808080806000082070702020a020a0202020a0202020a0a0a0a0a0480002081c1c1c1c1c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece152 : Segment leftIds iso105 (grid leftK152 rightK) clues152 := by decide +kernel
def clues153 := refs25 48 8 0x83800041c3818181838080001040000820e0e0303030303018000208383838383804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece153 : Segment leftIds iso105 (grid leftK153 rightK) clues153 := by decide +kernel
def clues154 := refs25 48 9 0x310b1c1c008000410383870707070700c0001040e000001c140002081c1c381c1c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece154 : Segment leftIds iso105 (grid leftK154 rightK) clues154 := by decide +kernel
def clues155 := refs25 48 7 0x7070040002081c1c1c1c1c0400008200004240002084c4c4c5c4c4c4c5c4c4c4c5c5c5c5c5c0f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece155 : Segment leftIds iso105 (grid leftK155 rightK) clues155 := by decide +kernel
def clues156 := refs25 48 5 0x5c4c4c4c5c4c4c4c5c0800008300004240002083c181818183c1818183c18184c4c4c4c4c10
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece156 : Segment leftIds iso105 (grid leftK156 rightK) clues156 := by decide +kernel
def clues157 := refs25 48 5 0x141414301830181818181818303030300f00008213938505050f0f0f0f0f0505050505050c0400002084e4e4e4e4e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece157 : Segment leftIds iso105 (grid leftK157 rightK) clues157 := by decide +kernel
def clues158 := refs25 48 9 0x2505000b8380004105c0000070500008216160b8b938b8b818000208585858585804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece158 : Segment leftIds iso105 (grid leftK158 rightK) clues158 := by decide +kernel
def clues159 := refs25 48 9 0x585858020000821616161600c00020e0001072c2727272c0200004100002084e4e4e4e4e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece159 : Segment leftIds iso105 (grid leftK159 rightK) clues159 := by decide +kernel
def clues160 := refs25 48 9 0x4e4e010000820f9393939393814002e161e000000820f8f87878f87878180002083e3e3e3e3e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece160 : Segment leftIds iso105 (grid leftK160 rightK) clues160 := by decide +kernel
def clues161 := refs25 48 6 0x3a0e000307000082078787878f8100002084850484848484848505050501e1e1e1e1e10
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece161 : Segment leftIds iso105 (grid leftK161 rightK) clues161 := by decide +kernel
def clues162 := refs25 48 1 0xc0c2e0c2e0c0c0c2e0c0c0c46465e465e5e5e5e464646464646465046464650464646505e4848485e4848485e4848482f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece162 : Segment leftIds iso105 (grid leftK162 rightK) clues162 := by decide +kernel
def clues163 := refs25 48 6 0x22e0c0c010000820b8b83030303030180002082e2e2e2e2e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece163 : Segment leftIds iso105 (grid leftK163 rightK) clues163 := by decide +kernel
def clues164 := refs25 48 1 0x40446142e0c0c3826040430464646504e4e4e5846464650141430141c1c1c38141414300c0c2e0c2e0c0c0c2e0c0c0c2f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece164 : Segment leftIds iso105 (grid leftK164 rightK) clues164 := by decide +kernel
def clues165 := refs25 48 3 0xb8303030981010101c0066080404260426040404260404040e260e0e0e0e0e0e262626262c0404042c2c2c2c04040422
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece165 : Segment leftIds iso105 (grid leftK165 rightK) clues165 := by decide +kernel
def clues166 := refs25 48 3 0x38000006080838280848180808481808080e0e1e4c0e2c3a0e0e2c3a0e0404461426040430260404300e0e0e2c0e2c29
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece166 : Segment leftIds iso105 (grid leftK166 rightK) clues166 := by decide +kernel
def clues167 := refs25 48 3 0xe921612121216121212161212060e06060e0606060e06060602020a020a0202020a0202020900006083a3a3a5a3a5a05
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece167 : Segment leftIds iso105 (grid leftK167 rightK) clues167 := by decide +kernel
def clues168 := refs25 48 9 0x3a0000008296968e8e8e968e8180002083a3a5a5a5a5a5a06000082028e8e8e8e8e8140006080a0a0a2a0a2a05
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece168 : Segment leftIds iso105 (grid leftK168 rightK) clues168 := by decide +kernel
def clues169 := refs25 48 6 0x22e2a2a0100008202828a8a8a8a8a8180002080a0a0a0a0a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece169 : Segment leftIds iso105 (grid leftK169 rightK) clues169 := by decide +kernel
def clues170 := refs25 48 10 0x1400000304050505150515028008c18002e0a4c000000821313131313010000a082c2c2c4c2c2c4c06
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece170 : Segment leftIds iso105 (grid leftK170 rightK) clues170 := by decide +kernel
def clues171 := refs25 48 10 0x5858020001041e1e16161616160300004107878787878080005041e0e0e1e0180004100002081c1c1c1c1c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece171 : Segment leftIds iso105 (grid leftK171 rightK) clues171 := by decide +kernel
def clues172 := refs25 48 10 0x7878020001041e1e1e1e1e0200014107838387806000104000082169687070707070180002085a5a5a5a5a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece172 : Segment leftIds iso105 (grid leftK172 rightK) clues172 := by decide +kernel
def clues173 := refs25 48 8 0x262626010000410989802000509000083969693131693131316930240002085a5a5a5a5a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece173 : Segment leftIds iso105 (grid leftK173 rightK) clues173 := by decide +kernel
def clues174 := refs25 48 3 0x13130040002084444445c5c5c5c5c44444444524a4a4a4a4a4a4a525252524a5c4a4a4a5c4a4a4a5c4a4a4c4c4c4c4c28
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece174 : Segment leftIds iso105 (grid leftK174 rightK) clues174 := by decide +kernel
def clues175 := refs25 48 5 0x1e1e0e0e1e0e0e0e1e0e0e0e1e0e44445244444452444444524419000082038387878787878180002080e0e0e0e0e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece175 : Segment leftIds iso105 (grid leftK175 rightK) clues175 := by decide +kernel
def clues176 := refs25 48 7 0x17978383878383838783838387838340002084e4e4e5e5e5e5e5e070000821393804000a0a4e4e5e4e4e4e5e4e07
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece176 : Segment leftIds iso105 (grid leftK176 rightK) clues176 := by decide +kernel
def clues177 := refs25 48 7 0x17979393979393939793939397938340002084e4e5e5e5e5e5e060000820e8e93939393938180002083a3a3a3a3a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece177 : Segment leftIds iso105 (grid leftK177 rightK) clues177 := by decide +kernel
def clues178 := refs25 48 8 0x1b8400004100002083a3a1e1e1e1e1e060000820e8e8e8e8e810000a081e1e1e3a1e1e3a06
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece178 : Segment leftIds iso105 (grid leftK178 rightK) clues178 := by decide +kernel
def clues179 := refs25 48 3 0x78780400020816163e163e3e3e3e161616161a3e1a1a3e1a1a1a3e1a1a1a321a1a1a1a1a1a1a323232321e1e1e1e1e28
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece179 : Segment leftIds iso105 (grid leftK179 rightK) clues179 := by decide +kernel
def clues180 := refs25 48 8 0x282038585858c85858c81c00020a2c2c0e0e0e2c0e0600008203838b0b0b0b0b0180002080e0e0e0e0e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece180 : Segment leftIds iso105 (grid leftK180 rightK) clues180 := by decide +kernel
def clues181 := refs25 48 7 0xb0b0040002080e0e0e0e2c2c2c2c2c080000820383838380c000608240c0c0c0c0c0c0c242424240e0e0e2c0e2c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece181 : Segment leftIds iso105 (grid leftK181 rightK) clues181 := by decide +kernel
def clues182 := refs25 48 3 0x183030b830b8303030b830303018b81818b8b8b8b81818181860000608444452444c4c5a4c4444524406060624062411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece182 : Segment leftIds iso105 (grid leftK182 rightK) clues182 := by decide +kernel
def clues183 := refs25 48 3 0x189038b0383818901818585858c87878e8785858c85854001a0a060616440624320606243206060616440e2c3a0e13
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece183 : Segment leftIds iso105 (grid leftK183 rightK) clues183 := by decide +kernel
def clues184 := refs25 48 1 0xe2e3e0e0e0e1e4e0e0e1e4e2c0c0c3c0c0c4c1c0c0c4c1c3a0a0a2a1a4a0a0a1a4a0a0a0838280848180808481808082f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece184 : Segment leftIds iso105 (grid leftK184 rightK) clues184 := by decide +kernel
def clues185 := refs25 48 1 0x818080808180808081808084858484848584848485848481838181838181818381818180808280828080808280808082f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece185 : Segment leftIds iso105 (grid leftK185 rightK) clues185 := by decide +kernel
def clues186 := refs25 48 3 0x28e0e160e160e0e0e160e0e0e0a120a0a120a0a0a120a0a0a06000020a4a2a2a2a2a4a2a2a2a4a2a2a0a0a0a2a0a10
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece186 : Segment leftIds iso105 (grid leftK186 rightK) clues186 := by decide +kernel
def clues187 := refs25 48 3 0xe8e868686868e8686868e86869692929296929292969292928682828286828282868282828900006083a3a3a5a3a5a05
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece187 : Segment leftIds iso105 (grid leftK187 rightK) clues187 := by decide +kernel
def clues188 := refs25 48 5 0x282a08080808082a0808082a080c0001820282020a020a0202020a020202028a028282828480006080a0a0a2a0a2a05
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece188 : Segment leftIds iso105 (grid leftK188 rightK) clues188 := by decide +kernel
def clues189 := refs25 48 3 0x170f0f0f0f0f170f0f0f170f02c000a084c4c4c5c4c4c4c5c4c4c4c5c0c0c0c1c0c0c0c1c0c0c0c1c1c1c1c3c1c1c3c1e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece189 : Segment leftIds iso105 (grid leftK189 rightK) clues189 := by decide +kernel
def clues190 := refs25 48 5 0x504160606060606160606061606161616261616260900024100002081838181838181818381818183c180d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece190 : Segment leftIds iso105 (grid leftK190 rightK) clues190 := by decide +kernel
def clues191 := refs25 48 7 0x7070e0080002081c381c020001828707070f07070f018000a0a5a4a4a4a5a4a4a4a5a4a4a4a4a5c4a4a4a5c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece191 : Segment leftIds iso105 (grid leftK191 rightK) clues191 := by decide +kernel
def clues192 := refs25 48 5 0x4c5c4c4c4c5c4c4c4c5c090002829792860202020f0a82020f0a8213131693131316930500006083e5e3e3e3e3e05
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece192 : Segment leftIds iso105 (grid leftK192 rightK) clues192 := by decide +kernel
def clues193 := refs25 48 5 0x2e4e01000082078f8383878383838783838387839393979393939793939397938b8b938b8b8780002081e1e3e1e1e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece193 : Segment leftIds iso105 (grid leftK193 rightK) clues193 := by decide +kernel
def clues194 := refs25 48 5 0x2e00000182038b83838383814000a0a4e4e4e584e4e4e584e4e4e585e4848485e4848485e4848484858484848581d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece194 : Segment leftIds iso105 (grid leftK194 rightK) clues194 := by decide +kernel
def clues195 := refs25 48 6 0x9c9cbc9c9c9cbc9c9c9cbc9c16000904000082078f868f86868f8686868f8686868e8683c0002081e1e3e1e1e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece195 : Segment leftIds iso105 (grid leftK195 rightK) clues195 := by decide +kernel
def clues196 := refs25 48 4 0x2820b8b03030303030b0303030b03069202828f82828a0f82828a0787878e87878e87c0006080e2e0e0e0e0e05
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece196 : Segment leftIds iso105 (grid leftK196 rightK) clues196 := by decide +kernel
def clues197 := refs25 48 3 0x383030b830b8303030b8303030300006080e0e1e4c0e2c3a0e0e2c3a0e0c0c4e1c2e0c0c382e0c0c380e0e0e2c0e2c1d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece197 : Segment leftIds iso105 (grid leftK197 rightK) clues197 := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem gridOK : certified 105 4 leftIds iso105 (clues0 ++ clues1 ++ clues2 ++ clues3 ++ clues4 ++ clues5 ++ clues6 ++ clues7 ++ clues8 ++ clues9 ++ clues10 ++ clues11 ++ clues12 ++ clues13 ++ clues14 ++ clues15 ++ clues16 ++ clues17 ++ clues18 ++ clues19 ++ clues20 ++ clues21 ++ clues22 ++ clues23 ++ clues24 ++ clues25 ++ clues26 ++ clues27 ++ clues28 ++ clues29 ++ clues30 ++ clues31 ++ clues32 ++ clues33 ++ clues34 ++ clues35 ++ clues36 ++ clues37 ++ clues38 ++ clues39 ++ clues40 ++ clues41 ++ clues42 ++ clues43 ++ clues44 ++ clues45 ++ clues46 ++ clues47 ++ clues48 ++ clues49 ++ clues50 ++ clues51 ++ clues52 ++ clues53 ++ clues54 ++ clues55 ++ clues56 ++ clues57 ++ clues58 ++ clues59 ++ clues60 ++ clues61 ++ clues62 ++ clues63 ++ clues64 ++ clues65 ++ clues66 ++ clues67 ++ clues68 ++ clues69 ++ clues70 ++ clues71 ++ clues72 ++ clues73 ++ clues74 ++ clues75 ++ clues76 ++ clues77 ++ clues78 ++ clues79 ++ clues80 ++ clues81 ++ clues82 ++ clues83 ++ clues84 ++ clues85 ++ clues86 ++ clues87 ++ clues88 ++ clues89 ++ clues90 ++ clues91 ++ clues92 ++ clues93 ++ clues94 ++ clues95 ++ clues96 ++ clues97 ++ clues98 ++ clues99 ++ clues100 ++ clues101 ++ clues102 ++ clues103 ++ clues104 ++ clues105 ++ clues106 ++ clues107 ++ clues108 ++ clues109 ++ clues110 ++ clues111 ++ clues112 ++ clues113 ++ clues114 ++ clues115 ++ clues116 ++ clues117 ++ clues118 ++ clues119 ++ clues120 ++ clues121 ++ clues122 ++ clues123 ++ clues124 ++ clues125 ++ clues126 ++ clues127 ++ clues128 ++ clues129 ++ clues130 ++ clues131 ++ clues132 ++ clues133 ++ clues134 ++ clues135 ++ clues136 ++ clues137 ++ clues138 ++ clues139 ++ clues140 ++ clues141 ++ clues142 ++ clues143 ++ clues144 ++ clues145 ++ clues146 ++ clues147 ++ clues148 ++ clues149 ++ clues150 ++ clues151 ++ clues152 ++ clues153 ++ clues154 ++ clues155 ++ clues156 ++ clues157 ++ clues158 ++ clues159 ++ clues160 ++ clues161 ++ clues162 ++ clues163 ++ clues164 ++ clues165 ++ clues166 ++ clues167 ++ clues168 ++ clues169 ++ clues170 ++ clues171 ++ clues172 ++ clues173 ++ clues174 ++ clues175 ++ clues176 ++ clues177 ++ clues178 ++ clues179 ++ clues180 ++ clues181 ++ clues182 ++ clues183 ++ clues184 ++ clues185 ++ clues186 ++ clues187 ++ clues188 ++ clues189 ++ clues190 ++ clues191 ++ clues192 ++ clues193 ++ clues194 ++ clues195 ++ clues196 ++ clues197) := by
  refine ⟨groupOK,?_⟩
  have eq : menu 105 4 = grid (leftK0 ++ leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9 ++ leftK10 ++ leftK11 ++ leftK12 ++ leftK13 ++ leftK14 ++ leftK15 ++ leftK16 ++ leftK17 ++ leftK18 ++ leftK19 ++ leftK20 ++ leftK21 ++ leftK22 ++ leftK23 ++ leftK24 ++ leftK25 ++ leftK26 ++ leftK27 ++ leftK28 ++ leftK29 ++ leftK30 ++ leftK31 ++ leftK32 ++ leftK33 ++ leftK34 ++ leftK35 ++ leftK36 ++ leftK37 ++ leftK38 ++ leftK39 ++ leftK40 ++ leftK41 ++ leftK42 ++ leftK43 ++ leftK44 ++ leftK45 ++ leftK46 ++ leftK47 ++ leftK48 ++ leftK49 ++ leftK50 ++ leftK51 ++ leftK52 ++ leftK53 ++ leftK54 ++ leftK55 ++ leftK56 ++ leftK57 ++ leftK58 ++ leftK59 ++ leftK60 ++ leftK61 ++ leftK62 ++ leftK63 ++ leftK64 ++ leftK65 ++ leftK66 ++ leftK67 ++ leftK68 ++ leftK69 ++ leftK70 ++ leftK71 ++ leftK72 ++ leftK73 ++ leftK74 ++ leftK75 ++ leftK76 ++ leftK77 ++ leftK78 ++ leftK79 ++ leftK80 ++ leftK81 ++ leftK82 ++ leftK83 ++ leftK84 ++ leftK85 ++ leftK86 ++ leftK87 ++ leftK88 ++ leftK89 ++ leftK90 ++ leftK91 ++ leftK92 ++ leftK93 ++ leftK94 ++ leftK95 ++ leftK96 ++ leftK97 ++ leftK98 ++ leftK99 ++ leftK100 ++ leftK101 ++ leftK102 ++ leftK103 ++ leftK104 ++ leftK105 ++ leftK106 ++ leftK107 ++ leftK108 ++ leftK109 ++ leftK110 ++ leftK111 ++ leftK112 ++ leftK113 ++ leftK114 ++ leftK115 ++ leftK116 ++ leftK117 ++ leftK118 ++ leftK119 ++ leftK120 ++ leftK121 ++ leftK122 ++ leftK123 ++ leftK124 ++ leftK125 ++ leftK126 ++ leftK127 ++ leftK128 ++ leftK129 ++ leftK130 ++ leftK131 ++ leftK132 ++ leftK133 ++ leftK134 ++ leftK135 ++ leftK136 ++ leftK137 ++ leftK138 ++ leftK139 ++ leftK140 ++ leftK141 ++ leftK142 ++ leftK143 ++ leftK144 ++ leftK145 ++ leftK146 ++ leftK147 ++ leftK148 ++ leftK149 ++ leftK150 ++ leftK151 ++ leftK152 ++ leftK153 ++ leftK154 ++ leftK155 ++ leftK156 ++ leftK157 ++ leftK158 ++ leftK159 ++ leftK160 ++ leftK161 ++ leftK162 ++ leftK163 ++ leftK164 ++ leftK165 ++ leftK166 ++ leftK167 ++ leftK168 ++ leftK169 ++ leftK170 ++ leftK171 ++ leftK172 ++ leftK173 ++ leftK174 ++ leftK175 ++ leftK176 ++ leftK177 ++ leftK178 ++ leftK179 ++ leftK180 ++ leftK181 ++ leftK182 ++ leftK183 ++ leftK184 ++ leftK185 ++ leftK186 ++ leftK187 ++ leftK188 ++ leftK189 ++ leftK190 ++ leftK191 ++ leftK192 ++ leftK193 ++ leftK194 ++ leftK195 ++ leftK196 ++ leftK197) rightK := by
    rw [menu,if_neg (by decide),if_neg (by decide),if_neg (by decide),options,leftOK,rightOK]
    rfl
  rw [eq]
  exact (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together piece0 piece1) piece2) piece3) piece4) piece5) piece6) piece7) piece8) piece9) piece10) piece11) piece12) piece13) piece14) piece15) piece16) piece17) piece18) piece19) piece20) piece21) piece22) piece23) piece24) piece25) piece26) piece27) piece28) piece29) piece30) piece31) piece32) piece33) piece34) piece35) piece36) piece37) piece38) piece39) piece40) piece41) piece42) piece43) piece44) piece45) piece46) piece47) piece48) piece49) piece50) piece51) piece52) piece53) piece54) piece55) piece56) piece57) piece58) piece59) piece60) piece61) piece62) piece63) piece64) piece65) piece66) piece67) piece68) piece69) piece70) piece71) piece72) piece73) piece74) piece75) piece76) piece77) piece78) piece79) piece80) piece81) piece82) piece83) piece84) piece85) piece86) piece87) piece88) piece89) piece90) piece91) piece92) piece93) piece94) piece95) piece96) piece97) piece98) piece99) piece100) piece101) piece102) piece103) piece104) piece105) piece106) piece107) piece108) piece109) piece110) piece111) piece112) piece113) piece114) piece115) piece116) piece117) piece118) piece119) piece120) piece121) piece122) piece123) piece124) piece125) piece126) piece127) piece128) piece129) piece130) piece131) piece132) piece133) piece134) piece135) piece136) piece137) piece138) piece139) piece140) piece141) piece142) piece143) piece144) piece145) piece146) piece147) piece148) piece149) piece150) piece151) piece152) piece153) piece154) piece155) piece156) piece157) piece158) piece159) piece160) piece161) piece162) piece163) piece164) piece165) piece166) piece167) piece168) piece169) piece170) piece171) piece172) piece173) piece174) piece175) piece176) piece177) piece178) piece179) piece180) piece181) piece182) piece183) piece184) piece185) piece186) piece187) piece188) piece189) piece190) piece191) piece192) piece193) piece194) piece195) piece196) piece197)

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem route105 : RoutedChart 105 4 :=
  completeChart _ _ _ _ _ (by decide) pass105 gridOK
end Q6TwoAxis.Mid25.D105
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
def chunk32790_0 : List Item := [
(27625,10,0xdee3a,[]),
(76777,10,0x7b4e,[]),
(535529,10,0x7b4e,[]),
(4205545,10,0x10e7b4e,[]),
(33565673,10,0x7b4e,[]),
(67120105,10,0x3ce,[]),
(2147494889,10,0x3ce,[]),
(84969,10,0x1df73bceeffa,[]),
(543721,10,0x39eef29a,[]),
(2116585,10,0x1eef19df6ffa,[]),
(4213737,10,0x10a423a,[]),
(33573865,10,0x39eef29a,[]),
(67128297,10,0x10,[]),
(268454889,10,0x8423a,[]),
(2147503081,10,0x6323a,[]),
(2147552233,10,0x18e,[]),
(2148010985,10,0x18e,[]),
(2149583849,10,0x18e,[]),
(2151681001,10,0x18e,[]),
(2181041129,10,0x18e,[]),
(2214595561,10,0x18e,[]),
(2415922153,10,0x5b518698e,[]),
(2147566569,10,0x11f6fddb719a,[]),
(2148025321,10,0x2318719a,[]),
(2151695337,10,0x2318719a,[]),
(2181055465,10,0x8719a,[]),
(2214609897,10,0x230ef18b,[]),
(92905,8,0x22cd522a,[]),
(551657,8,0x148634a,[]),
(4221673,8,0x118634a,[]),
(33581801,8,0x334a,[]),
(67136233,8,0x118638c,[]),
(600809,8,0x33ca,[]),
(4270825,8,0x318a,[]),
(33630953,8,0x18a,[]),
(67185385,8,0x2b8c,[]),
(2147560169,8,0x318a,[]),
(2632425,8,0x18a,[]),
(4729577,8,0x330a,[]),
(34089705,8,0x18a,[]),
(67644137,8,0x38c,[]),
(268970729,8,0x34a,[]),
(2148018921,8,0x18a,[]),
(37759721,8,0x18a,[]),
(71314153,8,0x38c,[]),
(2151688937,8,0x18a,[]),
(100674281,8,0x38c,[]),
(2181049065,8,0x18a,[]),
(335555305,8,0x318a,[]),
(2214603497,8,0x38c,[]),
(609001,8,0x155ee38c,[]),
(2181865,8,0x15dc73cc,[4366420256408113430]),
(4279017,8,0x2bdc73ac,[]),
(33639145,8,0x15eab8c,[]),
(67193577,8,0x235ef78c,[])]
def chunk32790_1 : List Item := [
(268520169,8,0x2fbbd99aa5e2a,[]),
(2147568361,8,0x638c,[]),
(2640617,8,0x330c778c,[]),
(4737769,8,0x218af78c,[]),
(34097897,8,0xaf78c,[]),
(67652329,8,0x11af78c,[]),
(268978921,8,0x8334a,[]),
(2148027113,8,0x38c,[]),
(6310633,8,0x431dc730c,[]),
(35670761,8,0x778c,[]),
(69225193,8,0x330c778c,[]),
(270551785,8,0x118334a,[]),
(2149599977,8,0x38c,[]),
(37767913,8,0xaf78c,[]),
(71322345,8,0x11af78c,[]),
(272648937,8,0x2318334a,[]),
(2151697129,8,0x38c,[]),
(100682473,8,0xaf78c,[]),
(302009065,8,0x8334a,[]),
(2181057257,8,0x38c,[]),
(335563497,8,0x1052bac,[]),
(2214611689,8,0x38c,[]),
(2415938281,8,0x334a,[]),
(2148076265,8,0x14c,[]),
(2149649129,8,0x14c,[]),
(2151746281,8,0x14c,[]),
(2181106409,8,0x14c,[]),
(2214660841,8,0x2b8c,[]),
(2415987433,8,0x18a,[]),
(2150107881,8,0x14c,[]),
(2152205033,8,0x14c,[]),
(2181565161,8,0x14c,[]),
(2215119593,8,0x38c,[]),
(2416446185,8,0x18a,[]),
(2153777897,8,0x14c,[]),
(2183138025,8,0x14c,[]),
(2216692457,8,0x38c,[]),
(2418019049,8,0x18a,[]),
(2185235177,8,0x14c,[]),
(2218789609,8,0x38c,[]),
(2420116201,8,0x18a,[]),
(2248149737,8,0x38c,[]),
(2449476329,8,0x18a,[]),
(2483030761,8,0x14c,[]),
(2148090601,8,0xd770cf770a,[]),
(2151760617,8,0x1aeb36a,[]),
(2181120745,8,0x1a8b22a,[]),
(2214675177,8,0x8c7b652b8c,[]),
(2150122217,8,0x18a,[]),
(2152219369,8,0x330a,[]),
(2181579497,8,0x18a,[]),
(2215133929,8,0x1182b8c,[]),
(2416460521,8,0x118334a,[]),
(2185249513,8,0x18a,[]),
(2218803945,8,0x23182b8c,[])]
def chunk32790_2 : List Item := [
(2248164073,8,0x82b8c,[]),
(2483045097,8,0x18a,[]),
(93033,7,0x9ce37,[]),
(551785,7,0x46bcb5697,[]),
(4221801,7,0x9ce37,[]),
(33581929,7,0x4f54b4e57,[]),
(67136361,7,0x9ce37,[]),
(2147511145,7,0x13,[]),
(2147560297,7,0xe7b4a,[]),
(2148019049,7,0x7b4a,[]),
(2151689065,7,0x27ee334a,[]),
(2181049193,7,0x7b4a,[]),
(2214603625,7,0x12b7b8c,[]),
(2147568489,7,0x5ef1af78c,[]),
(2148027241,7,0x11af78c,[]),
(2149600105,7,0x18d461a9778c,[]),
(2151697257,7,0x11af78c,[]),
(2181057385,7,0xaf78c,[]),
(2214611817,7,0x11af78c,[]),
(2415938409,7,0x2ac,[]),
(617065,7,0x33ed76bcb5697,[14074458116039413910]),
(4287081,7,0xdf7bb9ce37,[]),
(33647209,7,0x1e9ebdab4e57,[]),
(67201641,7,0x3b29ce37,[]),
(2147576425,7,0x13,[]),
(2648681,7,0x39ecfad8d5a57,[]),
(4745833,7,0x29ca5637,[]),
(34105961,7,0x2bcb5697,[]),
(67660393,7,0x2bcb5697,[]),
(268986985,7,0x294ad637,[]),
(2148035177,7,0x15,[]),
(37775977,7,0x9ce37,[]),
(71330409,7,0x9ce37,[]),
(2151705193,7,0x13,[]),
(100690537,7,0x579cb5697,[]),
(2181065321,7,0x13,[]),
(335571561,7,0x9ce37,[]),
(2214619753,7,0x13,[]),
(2148084329,7,0xa7b4a,[]),
(2151754345,7,0xc6474a,[]),
(2181114473,7,0x34a,[]),
(2214668905,7,0x38c,[]),
(2150115945,7,0x7b4a,[]),
(2152213097,7,0xc474a,[]),
(2181573225,7,0x7b4a,[]),
(2215127657,7,0x38c,[]),
(2416454249,7,0x7b4a,[]),
(2185243241,7,0x34a,[]),
(2218797673,7,0x38c,[]),
(2248157801,7,0x38c,[]),
(2483038825,7,0x218a,[]),
(2148092521,7,0x7aeaee38c,[]),
(2149665385,7,0xd5e5e5638c,[]),
(2151762537,7,0xc762aee38c,[]),
(2181122665,7,0x11bab8c,[])]
def chunk32790_3 : List Item := [
(2214677097,7,0x11af78c,[]),
(2416003689,7,0x2b5bd62c,[]),
(2150124137,7,0x185638c,[]),
(2152221289,7,0xaee38c,[]),
(2181581417,7,0x5638c,[]),
(2215135849,7,0x230ee38c,[]),
(2416462441,7,0x15ad62c,[]),
(2153794153,7,0x115638c,[]),
(2183154281,7,0x1a5638c,[]),
(2216708713,7,0x2318638c,[]),
(2418035305,7,0x35186a4c,[]),
(2185251433,7,0x5638c,[]),
(2218805865,7,0x230ee38c,[]),
(2420132457,7,0x15ad62c,[]),
(2248165993,7,0x8638c,[]),
(2449492585,7,0x1a86a4c,[]),
(2483047017,7,0x15ad62c,[]),
(158185,9,0x1b,[]),
(207337,9,0x3daf777f,[]),
(666089,9,0x77b94,[]),
(4336105,9,0xde95af777f,[]),
(33696233,9,0x0,[]),
(67250665,9,0x77794,[]),
(2147625449,9,0x18a,[]),
(215529,9,0x18f6fad,[]),
(674281,9,0xf63ad,[]),
(2247145,9,0x63ad,[]),
(4344297,9,0xde3ad,[]),
(33704425,9,0x0,[]),
(67258857,9,0x63ad,[]),
(268585449,9,0x3ad,[]),
(2147633641,9,0x0,[]),
(2147682793,9,0x18d,[]),
(2148141545,9,0x18d,[]),
(2149714409,9,0x18d,[]),
(2151811561,9,0x18d,[]),
(2181171689,9,0x0,[]),
(2214726121,9,0x18d,[]),
(2416052713,9,0x698d,[]),
(2147697129,9,0x734b,[]),
(2148155881,9,0x734b,[]),
(2151825897,9,0x734b,[]),
(2181186025,9,0x734b,[]),
(2214740457,9,0x72cb,[]),
(223465,8,0x56149,[]),
(682217,8,0xac2b09,[]),
(4352233,8,0xac2b09,[]),
(33712361,8,0x1cb334a,[]),
(67266793,8,0x66189,[]),
(731369,8,0x1eb33ca,[]),
(4401385,8,0x39ed318a,[]),
(33761513,8,0xf598a,[]),
(67315945,8,0x278c,[]),
(2147690729,8,0x18a,[]),
(2762985,8,0xf598a,[])]
def chunk32790_4 : List Item := [
(4860137,8,0x39ed330a,[]),
(34220265,8,0xf598a,[]),
(67774697,8,0x38c,[]),
(269101289,8,0x34a,[]),
(2148149481,8,0x18a,[]),
(37890281,8,0x39ed318a,[]),
(71444713,8,0x9c730c,[]),
(2151819497,8,0x18a,[]),
(100804841,8,0x38c,[]),
(2181179625,8,0x18a,[]),
(335685865,8,0xc53149,[]),
(2214734057,8,0x38c,[]),
(739561,8,0x3189,[]),
(2312425,8,0x3189,[]),
(4409577,8,0x3189,[]),
(33769705,8,0x278c,[]),
(67324137,8,0x3189,[]),
(268650729,8,0x2989,[]),
(2147698921,8,0x9,[]),
(2771177,8,0x3189,[]),
(4868329,8,0x3189,[]),
(34228457,8,0x38c,[]),
(67782889,8,0x83189,[]),
(269109481,8,0x2989,[]),
(2148157673,8,0x9,[]),
(6441193,8,0x3189,[]),
(35801321,8,0x38c,[]),
(69355753,8,0x3189,[]),
(270682345,8,0x2989,[]),
(2149730537,8,0x9,[]),
(37898473,8,0x9c73ac,[]),
(71452905,8,0x83189,[]),
(272779497,8,0x2989,[]),
(2151827689,8,0x9,[]),
(100813033,8,0x38c,[]),
(302139625,8,0x6989,[]),
(2181187817,8,0x38c,[]),
(335694057,8,0x3189,[]),
(2214742249,8,0x9,[]),
(2416068841,8,0x309,[]),
(2148206825,8,0x12c,[]),
(2149779689,8,0x12c,[]),
(2151876841,8,0x12c,[]),
(2181236969,8,0x14c,[]),
(2214791401,8,0x12c,[]),
(2416117993,8,0x149,[]),
(2150238441,8,0x12c,[]),
(2152335593,8,0x12c,[]),
(2181695721,8,0x14c,[]),
(2215250153,8,0x12c,[]),
(2416576745,8,0x149,[]),
(2153908457,8,0x12c,[]),
(2183268585,8,0x14c,[]),
(2216823017,8,0x12c,[]),
(2418149609,8,0x149,[])]
def chunk32790_5 : List Item := [
(2185365737,8,0x14c,[]),
(2218920169,8,0x12c,[]),
(2420246761,8,0x149,[]),
(2248280297,8,0x38c,[]),
(2449606889,8,0x18a,[]),
(2483161321,8,0x189,[]),
(2148221161,8,0x149,[]),
(2151891177,8,0x149,[]),
(2181251305,8,0x149,[]),
(2214805737,8,0x189,[]),
(2150252777,8,0x149,[]),
(2152349929,8,0x149,[]),
(2181710057,8,0x149,[]),
(2215264489,8,0x189,[]),
(2416591081,8,0x149,[]),
(2185380073,8,0x149,[]),
(2218934505,8,0x189,[]),
(2248294633,8,0x189,[]),
(2483175657,8,0x149,[]),
(223593,7,0x52dad5a57,[]),
(682345,7,0x4adce5a97,[]),
(4352361,7,0x1ce677a9ea57,[]),
(33712489,7,0x2daa5a57,[]),
(67266921,7,0x2dce5a97,[]),
(2147641705,7,0x62d2,[]),
(2147690857,7,0xe7b4a,[]),
(2148149609,7,0x7b4a,[]),
(2151819625,7,0x1ee334a,[]),
(2181179753,7,0x7b4a,[]),
(2214734185,7,0x12b7b8c,[]),
(2147699049,7,0xe63a9,[]),
(2148157801,7,0x1c863a9,[]),
(2149730665,7,0xe6189,[]),
(2151827817,7,0x1c863a9,[]),
(2181187945,7,0xd778c,[]),
(2214742377,7,0xe63a9,[]),
(2416068969,7,0x3a9,[]),
(747625,7,0xefadce5a97,[]),
(4417641,7,0xd6f0a46f1a52137,[]),
(33777769,7,0x52dad5a57,[]),
(67332201,7,0x4adce5a97,[]),
(2147706985,7,0xac6148,[]),
(2779241,7,0xcfad8d5a57,[]),
(4876393,7,0x8c7759ee389c7297,[]),
(34236521,7,0x4adce5a97,[]),
(67790953,7,0x62dce5a97,[]),
(269117545,7,0xa52dad5a57,[]),
(2148165737,7,0x22d4,[]),
(37906537,7,0x146635c66a57,[]),
(71460969,7,0x9771c4f297,[]),
(2151835753,7,0xac2b08,[]),
(100821097,7,0x2dce5a97,[]),
(2181195881,7,0x2ca,[]),
(335702121,7,0x169da57,[]),
(2214750313,7,0x22d4,[])]
def chunk32790_6 : List Item := [
(2148214889,7,0x53dec734a,[]),
(2151884905,7,0x219ec734a,[]),
(2181245033,7,0xf734a,[]),
(2214799465,7,0x38c,[]),
(2150246505,7,0x634a,[]),
(2152343657,7,0xa634a,[]),
(2181703785,7,0xc734a,[]),
(2215258217,7,0x38c,[]),
(2416584809,7,0x34a,[]),
(2185373801,7,0x14c734a,[]),
(2218928233,7,0x4b8c,[]),
(2248288361,7,0x38c,[]),
(2483169385,7,0x218a,[]),
(2148223081,7,0x7189,[]),
(2149795945,7,0x7189,[]),
(2151893097,7,0xc7189,[]),
(2181253225,7,0x38c,[]),
(2214807657,7,0x7189,[]),
(2416134249,7,0x5589,[]),
(2150254697,7,0x7189,[]),
(2152351849,7,0x7189,[]),
(2181711977,7,0x38c,[]),
(2215266409,7,0x87189,[]),
(2416593001,7,0x5589,[]),
(2153924713,7,0x7189,[]),
(2183284841,7,0x38c,[]),
(2216839273,7,0x7189,[]),
(2418165865,7,0x6189,[]),
(2185381993,7,0x778c,[]),
(2218936425,7,0x87189,[]),
(2420263017,7,0x5589,[]),
(2248296553,7,0x38c,[]),
(2449623145,7,0x6989,[]),
(2483177577,7,0x5589,[]),
(8415721,9,0x31a86a59,[]),
(8464873,9,0x96bdddf9d9,[]),
(8923625,9,0x38ef7299,[]),
(12593641,9,0x1af777bd29d9,[]),
(41953769,9,0x1e77b52,[]),
(75508201,9,0x38eef299,[]),
(2155882985,9,0x30e66a59,[]),
(2155940329,9,0x18d,[]),
(2156399081,9,0x18d,[]),
(2157971945,9,0x18d,[]),
(2189429225,9,0x18d,[]),
(2424310249,9,0x10ce98d,[]),
(8481001,8,0xcc6a8acd249,[]),
(8939753,8,0x1486329,[]),
(41969897,8,0x188334a,[]),
(8988905,8,0x1ed33ca,[]),
(12658921,8,0x39ed318a,[]),
(42019049,8,0x1ed33ca,[]),
(75573481,8,0x4f3cc,[]),
(2155948265,8,0x318a,[]),
(11020521,8,0xc418a,[])]
def chunk32790_7 : List Item := [
(13117673,8,0x188330a,[]),
(42477801,8,0x1ed418a,[]),
(76032233,8,0x38c,[]),
(277358825,8,0x34a,[]),
(2156407017,8,0x18a,[]),
(46147817,8,0x18d418a,[]),
(79702249,8,0x38c,[]),
(2160077033,8,0x18a,[]),
(109062377,8,0x38c,[]),
(2189437161,8,0x18a,[]),
(343943401,8,0x31062b29,[]),
(2222991593,8,0x38c,[]),
(2156464361,8,0x12c,[]),
(2158037225,8,0x12c,[]),
(2189494505,8,0x14c,[]),
(2424375529,8,0x3149,[]),
(2158495977,8,0x12c,[]),
(2189953257,8,0x14c,[]),
(2424834281,8,0x3149,[]),
(2162165993,8,0x12c,[]),
(2191526121,8,0x14c,[]),
(2225080553,8,0x12c,[]),
(2426407145,8,0x3149,[]),
(2256537833,8,0x38c,[]),
(2457864425,8,0x18a,[]),
(8481129,7,0x1bccf71,[]),
(8939881,7,0x6b3de57b4,[]),
(41970025,7,0x1ed5bd2,[]),
(2155899241,7,0x0,[]),
(2155948393,7,0x7b4a,[]),
(2156407145,7,0x7b4a,[]),
(2160077161,7,0x1ee334a,[]),
(2189437289,7,0x7b4a,[]),
(2222991721,7,0x7b8c,[]),
(9005161,7,0x1acf71c4f794,[]),
(42035305,7,0x3da67b52,[]),
(2155964521,7,0x0,[]),
(11036777,7,0x19f634986352,[]),
(42494057,7,0x3d8e2b94,[]),
(277375081,7,0x158cab31,[]),
(2156423273,7,0x0,[]),
(109078633,7,0x31c82794,[]),
(2189453417,7,0x0,[]),
(2156472425,7,0x34a,[]),
(2160142441,7,0x734a,[]),
(2189502569,7,0xf734a,[]),
(2223057001,7,0x38c,[]),
(2158504041,7,0x634a,[]),
(2160601193,7,0xc474a,[]),
(2189961321,7,0xc734a,[]),
(2223515753,7,0x38c,[]),
(2424842345,7,0x34a,[]),
(2193631337,7,0xc734a,[]),
(2227185769,7,0x38c,[]),
(2256545897,7,0x38c,[])]
def chunk32790_8 : List Item := [
(2491426921,7,0x218a,[]),
(16804329,9,0x1bd4e59,[]),
(16853481,9,0x3a5eeeff9,[]),
(17312233,9,0x3aef3a99,[]),
(20982249,9,0x418aeeff9,[]),
(50342377,9,0x1e779d2,[]),
(83896809,9,0x3aeaba99,[]),
(2164271593,9,0x36e63a59,[]),
(2164328937,9,0x18d,[]),
(2164787689,9,0x18d,[]),
(2166360553,9,0x18d,[]),
(2197817833,9,0x18d,[]),
(2432698857,9,0xad98d,[]),
(16869609,8,0x1455249,[]),
(17328361,8,0x149,[]),
(50358505,8,0x18a,[]),
(17377513,8,0x33ca,[]),
(21047529,8,0x318a,[]),
(50407657,8,0x18a,[]),
(83962089,8,0x12c,[]),
(2164336873,8,0x318a,[]),
(19409129,8,0x18a,[]),
(21506281,8,0x318a,[]),
(50866409,8,0x18a,[]),
(84420841,8,0x12c,[]),
(285747433,8,0x12a,[]),
(2164795625,8,0x18a,[]),
(54536425,8,0x18a,[]),
(88090857,8,0x12c,[]),
(2168465641,8,0x18a,[]),
(117450985,8,0x14c,[]),
(2197825769,8,0x18a,[]),
(352332009,8,0x83149,[]),
(2231380201,8,0x12c,[]),
(2164852969,8,0x12c,[]),
(2166425833,8,0x12c,[]),
(2197883113,8,0x14c,[]),
(2432764137,8,0x149,[]),
(2166884585,8,0x12c,[]),
(2198341865,8,0x14c,[]),
(2433222889,8,0x149,[]),
(2170554601,8,0x12c,[]),
(2199914729,8,0x14c,[]),
(2233469161,8,0x12c,[]),
(2434795753,8,0x149,[]),
(2264926441,8,0x12c,[]),
(2466253033,8,0x18a,[]),
(16869737,7,0x6b3494e92ace37,[]),
(17328489,7,0x335b5697,[]),
(50358633,7,0x6a74b4e57,[]),
(2164287849,7,0x9ca71,[]),
(2164337001,7,0xb7b4a,[]),
(2164795753,7,0xb7b4a,[]),
(2168465769,7,0x4e7ee334a,[]),
(2197825897,7,0x7b4a,[])]
def chunk32790_9 : List Item := [
(2231380329,7,0x12b7b8c,[]),
(17393769,7,0x339f6bb5b5697,[]),
(50423913,7,0x1af4fd4b4e57,[]),
(2164353129,7,0xa4a7495671,[]),
(19425385,7,0x6514b5a57,[]),
(50882665,7,0x15b5697,[]),
(285763689,7,0xcd295a5637,[]),
(2164811881,7,0xadab4,[]),
(117467241,7,0x2b1b5697,[]),
(2197842025,7,0x13a5a72,[]),
(2164861033,7,0x218a,[]),
(2168531049,7,0x118a18a,[]),
(2197891177,7,0x218a,[]),
(2231445609,7,0x38c,[]),
(2166892649,7,0x218a,[]),
(2168989801,7,0x218a,[]),
(2198349929,7,0x218a,[]),
(2231904361,7,0x38c,[]),
(2433230953,7,0x34a,[]),
(2202019945,7,0x218a,[]),
(2235574377,7,0x38c,[]),
(2264934505,7,0x38c,[]),
(2499815529,7,0x8218a,[]),
(134244841,9,0x18d4259,[]),
(134293993,9,0x97bbcaf9d9,[]),
(134752745,9,0x3b8ef7299,[10503401579883053590]),
(136325609,9,0x3cef3a59,[]),
(138422761,9,0x7bb0629d9,[]),
(167782889,9,0x1e779d2,[]),
(201337321,9,0x38eef299,[]),
(402663913,9,0x7b4e83a59,[]),
(2281712105,9,0x30e63a59,[]),
(2281769449,9,0x18d,[]),
(2282228201,9,0x18d,[]),
(2283801065,9,0x18d,[]),
(2315258345,9,0x18d,[]),
(2550139369,9,0xac18d,[]),
(134308329,9,0x31e5772b,[]),
(134767081,9,0x185772b,[]),
(136339945,9,0x8772b,[]),
(167797225,9,0x20b,[]),
(402678249,9,0x772b,[]),
(2281726441,9,0xb,[]),
(2281775593,9,0xf514b,[1282008663958274582]),
(2282234345,9,0x614b,[1280038339121299990]),
(2283807209,9,0x14b,[]),
(2285904361,9,0x14b,[]),
(2315264489,9,0xb,[]),
(2348818921,9,0x2f06714b,[]),
(2550145513,9,0x14b,[]),
(134310121,8,0x19455249,[]),
(134768873,8,0xa4149,[]),
(136341737,8,0xc4149,[]),
(167799017,8,0x31cb418a,[]),
(402680041,8,0x9c149,[])]
def chunk32790_10 : List Item := [
(134818025,8,0x1eb33ca,[]),
(136390889,8,0xf598a,[]),
(138488041,8,0x35ee318a,[]),
(167848169,8,0xf598a,[]),
(201402601,8,0x5278c,[]),
(402729193,8,0x312a,[]),
(2281777385,8,0x318a,[]),
(136849641,8,0x1eb418a,[]),
(138946793,8,0x188330a,[]),
(168306921,8,0x1eb418a,[]),
(201861353,8,0x38c,[]),
(403187945,8,0x6412a,[]),
(2282236137,8,0x18a,[]),
(140519657,8,0xc418a,[]),
(169879785,8,0x1eb418a,[]),
(203434217,8,0x38c,[]),
(404760809,8,0x6412a,[]),
(2283809001,8,0x18a,[]),
(171976937,8,0x18e418a,[]),
(205531369,8,0x638c,[]),
(406857961,8,0x6412a,[]),
(2285906153,8,0x18a,[]),
(234891497,8,0x38c,[]),
(436218089,8,0x18a,[]),
(2315266281,8,0x18a,[]),
(469772521,8,0x3216ab149,[]),
(2348820713,8,0x38c,[]),
(2550147305,8,0x6412a,[]),
(2282293481,8,0x12c,[]),
(2283866345,8,0x12c,[]),
(2315323625,8,0x14c,[]),
(2550204649,8,0x3149,[]),
(2284325097,8,0x12c,[]),
(2315782377,8,0x14c,[]),
(2550663401,8,0x3149,[]),
(2287995113,8,0x12c,[]),
(2317355241,8,0x14c,[]),
(2350909673,8,0x12c,[]),
(2552236265,8,0x3149,[]),
(2382366953,8,0x38c,[]),
(2583693545,8,0x18a,[]),
(134832361,8,0x628ac5149,[5963500477666853654,3793326208709723414]),
(136405225,8,0x2949,[]),
(167862505,8,0x1ea5d2a,[5821637089404683030]),
(402743529,8,0x149,[]),
(2281791721,8,0x149,[]),
(136863977,8,0x2b09,[]),
(168321257,8,0x612a,[5819666764567708438]),
(403202281,8,0x149,[]),
(2282250473,8,0x149,[]),
(140533993,8,0x149,[]),
(169894121,8,0x12a,[]),
(203448553,8,0x149,[]),
(404775145,8,0x149,[]),
(2283823337,8,0x149,[])]
def chunk32790_11 : List Item := [
(234905833,8,0x418a83149,[]),
(436232425,8,0x12a,[]),
(2315280617,8,0x12a,[]),
(2550161641,8,0x149,[]),
(2282299625,8,0x612a,[]),
(2283872489,8,0x12a,[]),
(2285969641,8,0x12a,[]),
(2315329769,8,0x798a,[5821637087257215766]),
(2348884201,8,0x2ae9,[]),
(2550210793,8,0x12a,[]),
(2284331241,8,0x12a,[]),
(2286428393,8,0x12a,[]),
(2315788521,8,0x618a,[]),
(2349342953,8,0x149,[]),
(2550669545,8,0x12a,[]),
(2288001257,8,0x12a,[]),
(2317361385,8,0x18a,[]),
(2350915817,8,0x149,[]),
(2552242409,8,0x12a,[]),
(2319458537,8,0x18a,[]),
(2353012969,8,0x149,[]),
(2554339561,8,0x12a,[]),
(2382373097,8,0xbc18a,[]),
(2583699689,8,0x12a,[]),
(2617254121,8,0x149,[]),
(134310249,7,0x15a72559d637,[]),
(134769001,7,0x569c8cabcb5697,[]),
(136341865,7,0x72369da57,[]),
(167799145,7,0x396a5a57,[]),
(402680169,7,0x46b59d637,[]),
(2281728361,7,0xad2b1,[]),
(2281777513,7,0xe7b4a,[]),
(2282236265,7,0xe7b4a,[7364724690700702870]),
(2283809129,7,0xe7b4a,[]),
(2285906281,7,0x1ee334a,[]),
(2315266409,7,0xe7b4a,[]),
(2348820841,7,0x12b7b8c,[]),
(2550147433,7,0x14b7b4a,[]),
(2281791849,7,0x2f7c2b29,[]),
(2282250601,7,0x318c2b29,[]),
(2283823465,7,0xc2b29,[]),
(2315280745,7,0x8274a,[]),
(2550161769,7,0xc2b29,[]),
(134834281,7,0x15a725e8f6bcb5697,[14074458115905196694,11904283846948066454]),
(136407145,7,0xe459cf73d69da57,[]),
(167864425,7,0x73d69da57,[]),
(402745449,7,0x46b59d637,[]),
(2281793641,7,0xaceb1,[]),
(136865897,7,0x7298f7114b5a57,[]),
(168323177,7,0xe62bcb5697,[11904283846914577558]),
(403204201,7,0x15a4a95a5637,[]),
(2282252393,7,0x2b8e5ab4,[]),
(140535913,7,0xe2b98cce37,[]),
(169896041,7,0x3169da57,[]),
(203450473,7,0xe3398cce37,[])]
def chunk32790_12 : List Item := [
(404777065,7,0x169da57,[]),
(2283825257,7,0xb4ed2,[]),
(234907753,7,0xe579cb5697,[]),
(436234345,7,0x169da57,[]),
(2315282537,7,0x16e52d2,[]),
(2550163561,7,0xaceb1,[]),
(2282301545,7,0x7b58e218a,[]),
(2283874409,7,0x7b58e218a,[]),
(2285971561,7,0x8fb58e218a,[]),
(2315331689,7,0x3dae218a,[]),
(2348886121,7,0x38c,[]),
(2550212713,7,0x34a,[]),
(2284333161,7,0x18e218a,[]),
(2286430313,7,0x18e218a,[]),
(2315790441,7,0x18e218a,[]),
(2349344873,7,0x38c,[]),
(2550671465,7,0x7b4a,[]),
(2288003177,7,0x18e218a,[]),
(2317363305,7,0x18e218a,[]),
(2350917737,7,0x7b8c,[]),
(2552244329,7,0x34a,[]),
(2319460457,7,0x18e218a,[]),
(2353014889,7,0x238c,[]),
(2554341481,7,0x34a,[]),
(2382375017,7,0x38c,[]),
(2583701609,7,0x34a,[]),
(2617256041,7,0x218a,[]),
(2282315881,7,0x6298a2149,[]),
(2283888745,7,0x2149,[]),
(2315346025,7,0x5f4a,[5821637087257199510]),
(2550227049,7,0x2149,[]),
(2284347497,7,0x2149,[]),
(2315804777,7,0xc234a,[]),
(2550685801,7,0x2149,[]),
(2288017513,7,0x2149,[]),
(2317377641,7,0x34a,[]),
(2350932073,7,0x329,[]),
(2552258665,7,0x2149,[]),
(2382389353,7,0x20c83149,[]),
(2583715945,7,0x34a,[]),
(32169,6,0x0,[]),
(81321,6,0x0,[]),
(540073,6,0x0,[]),
(4210089,6,0xcc61e,[]),
(33570217,6,0x0,[]),
(67124649,6,0x0,[]),
(2147499433,6,0x0,[]),
(89513,6,0x0,[]),
(548265,6,0x0,[]),
(2121129,6,0x0,[]),
(4218281,6,0x6630,[]),
(33578409,6,0x0,[]),
(67132841,6,0x0,[]),
(268459433,6,0x0,[]),
(2147507625,6,0x0,[])]
def chunk32790_13 : List Item := [
(2147556777,6,0x0,[]),
(2148015529,6,0x0,[]),
(2149588393,6,0x0,[]),
(2151685545,6,0x209,[]),
(2181045673,6,0x0,[]),
(2214600105,6,0x0,[]),
(2415926697,6,0x0,[]),
(2147571113,6,0x379,[]),
(2148029865,6,0x0,[]),
(2151699881,6,0x6630,[]),
(2181060009,6,0x0,[]),
(2214614441,6,0x0,[]),
(97449,6,0x1b,[]),
(556201,6,0x0,[]),
(4226217,6,0x6630,[]),
(33586345,6,0x0,[]),
(67140777,6,0x0,[]),
(605353,6,0x0,[]),
(4275369,6,0x6f5e,[]),
(33635497,6,0x0,[]),
(67189929,6,0x0,[]),
(2147564713,6,0x0,[]),
(2636969,6,0x0,[]),
(4734121,6,0x461e,[]),
(34094249,6,0x0,[]),
(67648681,6,0x0,[]),
(268975273,6,0x0,[]),
(2148023465,6,0x0,[]),
(37764265,6,0xd461e,[]),
(71318697,6,0x230,[]),
(2151693481,6,0x6630,[]),
(100678825,6,0x0,[]),
(2181053609,6,0x0,[]),
(335559849,6,0x0,[]),
(2214608041,6,0x0,[]),
(613545,6,0x0,[]),
(2186409,6,0x1b,[]),
(4283561,6,0x15ca7bf,[]),
(33643689,6,0x0,[]),
(67198121,6,0x0,[]),
(268524713,6,0x0,[]),
(2147572905,6,0x338,[]),
(2645161,6,0x0,[]),
(4742313,6,0x6630,[]),
(34102441,6,0x0,[]),
(67656873,6,0x0,[]),
(268983465,6,0x0,[]),
(2148031657,6,0x0,[]),
(6315177,6,0x6630,[]),
(35675305,6,0x0,[]),
(69229737,6,0x0,[]),
(270556329,6,0x0,[]),
(2149604521,6,0x0,[]),
(37772457,6,0xd3630,[]),
(71326889,6,0x230,[])]
def chunk32790_14 : List Item := [
(272653481,6,0x230,[]),
(2151701673,6,0x230,[]),
(100687017,6,0x0,[]),
(302013609,6,0x0,[]),
(2181061801,6,0x0,[]),
(335568041,6,0x0,[]),
(2214616233,6,0x0,[]),
(2415942825,6,0x0,[]),
(2148080809,6,0x0,[]),
(2149653673,6,0x0,[]),
(2151750825,6,0x5729,[]),
(2181110953,6,0x0,[]),
(2214665385,6,0x0,[]),
(2415991977,6,0x0,[]),
(2150112425,6,0x0,[]),
(2152209577,6,0x209,[]),
(2181569705,6,0x0,[]),
(2215124137,6,0x0,[]),
(2416450729,6,0x0,[]),
(2153782441,6,0x209,[]),
(2183142569,6,0x0,[]),
(2216697001,6,0x0,[]),
(2418023593,6,0x0,[]),
(2185239721,6,0x209,[]),
(2218794153,6,0x209,[]),
(2420120745,6,0x209,[]),
(2248154281,6,0x0,[]),
(2449480873,6,0x0,[]),
(2483035305,6,0x0,[]),
(2148095145,6,0x3b8,[]),
(2151765161,6,0xcaf29,[]),
(2181125289,6,0x0,[]),
(2214679721,6,0x3b9,[]),
(2150126761,6,0x0,[]),
(2152223913,6,0x6630,[]),
(2181584041,6,0x0,[]),
(2215138473,6,0x0,[]),
(2416465065,6,0x0,[]),
(2185254057,6,0x2e30,[]),
(2218808489,6,0x230,[]),
(2248168617,6,0x0,[]),
(2483049641,6,0x0,[]),
(97577,6,0x0,[]),
(556329,6,0x0,[]),
(4226345,6,0x4617,[]),
(33586473,6,0x0,[]),
(67140905,6,0x0,[]),
(2147515689,6,0x0,[]),
(2147564841,6,0x0,[]),
(2148023593,6,0x0,[]),
(2151693609,6,0x0,[]),
(2181053737,6,0x0,[]),
(2214608169,6,0x0,[]),
(2147573033,6,0x0,[]),
(2148031785,6,0x0,[])]
def chunk32790_15 : List Item := [
(2149604649,6,0x0,[]),
(2151701801,6,0x209,[]),
(2181061929,6,0x0,[]),
(2214616361,6,0x0,[]),
(2415942953,6,0x0,[]),
(621609,6,0x0,[]),
(4291625,6,0x4677,[]),
(33651753,6,0x0,[]),
(67206185,6,0x0,[]),
(2147580969,6,0x0,[]),
(2653225,6,0x0,[]),
(4750377,6,0x6630,[]),
(34110505,6,0x0,[]),
(67664937,6,0x0,[]),
(268991529,6,0x0,[]),
(2148039721,6,0x0,[]),
(37780521,6,0x4617,[]),
(71334953,6,0x4617,[]),
(2151709737,6,0x230,[]),
(100695081,6,0x0,[]),
(2181069865,6,0x0,[]),
(335576105,6,0x0,[]),
(2214624297,6,0x0,[]),
(2148088873,6,0x0,[]),
(2151758889,6,0x0,[]),
(2181119017,6,0x0,[]),
(2214673449,6,0x0,[]),
(2150120489,6,0x0,[]),
(2152217641,6,0x0,[]),
(2181577769,6,0x0,[]),
(2215132201,6,0x0,[]),
(2416458793,6,0x0,[]),
(2185247785,6,0x0,[]),
(2218802217,6,0x0,[]),
(2248162345,6,0x0,[]),
(2483043369,6,0x0,[]),
(2148097065,6,0x0,[]),
(2149669929,6,0x0,[]),
(2151767081,6,0x5729,[]),
(2181127209,6,0x0,[]),
(2214681641,6,0x0,[]),
(2416008233,6,0x0,[]),
(2150128681,6,0x0,[]),
(2152225833,6,0x209,[]),
(2181585961,6,0x0,[]),
(2215140393,6,0x0,[]),
(2416466985,6,0x0,[]),
(2153798697,6,0x209,[]),
(2183158825,6,0x0,[]),
(2216713257,6,0x0,[]),
(2418039849,6,0x0,[]),
(2185255977,6,0x209,[]),
(2218810409,6,0x209,[]),
(2420137001,6,0x209,[]),
(2248170537,6,0x0,[])]
def chunk32790_16 : List Item := [
(2449497129,6,0x0,[]),
(2483051561,6,0x0,[]),
(1076649,6,0x0,[]),
(1125801,6,0x0,[]),
(1584553,6,0x0,[]),
(3157417,6,0x0,[]),
(5254569,6,0x0,[]),
(34614697,6,0x0,[]),
(68169129,6,0x0,[]),
(269495721,6,0x0,[]),
(2148543913,6,0x0,[]),
(1133993,6,0x1b1,[]),
(1592745,6,0x11,[]),
(3165609,6,0x0,[]),
(5262761,6,0x139e7ad,[9486148815393824854]),
(34622889,6,0x0,[]),
(68177321,6,0x0,[]),
(269503913,6,0x0,[]),
(2148552105,6,0x0,[]),
(2148601257,6,0x3b1,[280580070815998038]),
(2149060009,6,0x0,[]),
(2150632873,6,0x0,[]),
(2152730025,6,0x13d,[262847147283226710]),
(2182090153,6,0x0,[]),
(2215644585,6,0x0,[]),
(2416971177,6,0x0,[]),
(1140137,6,0x23b,[]),
(1598889,6,0x11,[]),
(3171753,6,0x0,[]),
(5268905,6,0x3799ef31,[]),
(34629033,6,0x0,[]),
(68183465,6,0x0,[]),
(269510057,6,0x0,[]),
(2148558249,6,0x0,[]),
(2148607401,6,0x0,[]),
(2149066153,6,0x0,[]),
(2150639017,6,0x0,[]),
(2152736169,6,0x4f29,[]),
(2182096297,6,0x0,[]),
(2215650729,6,0x0,[]),
(2416977321,6,0x0,[]),
(2148615593,6,0x1b1,[]),
(2149074345,6,0x11,[]),
(2150647209,6,0x0,[]),
(2152744361,6,0x12d,[]),
(2182104489,6,0x0,[]),
(2215658921,6,0x0,[]),
(2416985513,6,0x0,[]),
(1141929,6,0x5f31,[]),
(1600681,6,0x18,[]),
(3173545,6,0x0,[]),
(5270697,6,0xc6731,[]),
(34630825,6,0x0,[]),
(68185257,6,0x0,[]),
(269511849,6,0x0,[])]
def chunk32790_17 : List Item := [
(1649833,6,0x0,[]),
(3222697,6,0x0,[]),
(5319849,6,0x0,[]),
(34679977,6,0x0,[]),
(68234409,6,0x0,[]),
(269561001,6,0x0,[]),
(2148609193,6,0x0,[]),
(3681449,6,0x0,[]),
(5778601,6,0x0,[]),
(35138729,6,0x0,[]),
(68693161,6,0x0,[]),
(270019753,6,0x0,[]),
(2149067945,6,0x0,[]),
(7351465,6,0x0,[]),
(36711593,6,0x0,[]),
(70266025,6,0x0,[]),
(271592617,6,0x0,[]),
(2150640809,6,0x0,[]),
(38808745,6,0x0,[]),
(72363177,6,0x0,[]),
(273689769,6,0x0,[]),
(2152737961,6,0x0,[]),
(101723305,6,0x0,[]),
(303049897,6,0x0,[]),
(2182098089,6,0x0,[]),
(336604329,6,0x0,[]),
(2215652521,6,0x0,[]),
(2416979113,6,0x0,[]),
(1658025,6,0xca7cd,[]),
(3230889,6,0x7d3b,[]),
(5328041,6,0x9e52d,[]),
(34688169,6,0x6eed,[]),
(68242601,6,0x1b1,[]),
(269569193,6,0x1b1,[]),
(2148617385,6,0x1b1,[]),
(3689641,6,0x18,[]),
(5786793,6,0x10ee52d,[]),
(35146921,6,0x18,[]),
(68701353,6,0x331,[]),
(270027945,6,0x11,[]),
(2149076137,6,0x18,[]),
(7359657,6,0x652d,[]),
(36719785,6,0x0,[]),
(70274217,6,0x0,[]),
(271600809,6,0x0,[]),
(2150649001,6,0x0,[]),
(38816937,6,0x373d4d2d,[]),
(72371369,6,0x8652d,[]),
(273697961,6,0x652d,[]),
(2152746153,6,0x652d,[]),
(101731497,6,0x0,[]),
(303058089,6,0x0,[]),
(2182106281,6,0x0,[]),
(336612521,6,0x0,[]),
(2215660713,6,0x0,[])]
def chunk32790_18 : List Item := [
(2416987305,6,0x0,[]),
(2149125289,6,0x0,[]),
(2150698153,6,0x0,[]),
(2152795305,6,0x0,[]),
(2182155433,6,0x0,[]),
(2215709865,6,0x0,[]),
(2417036457,6,0x0,[]),
(2151156905,6,0x0,[]),
(2153254057,6,0x0,[]),
(2182614185,6,0x0,[]),
(2216168617,6,0x0,[]),
(2417495209,6,0x0,[]),
(2154826921,6,0x0,[]),
(2184187049,6,0x0,[]),
(2217741481,6,0x0,[]),
(2419068073,6,0x0,[]),
(2186284201,6,0x0,[]),
(2219838633,6,0x0,[]),
(2421165225,6,0x0,[]),
(2249198761,6,0x0,[]),
(2450525353,6,0x0,[]),
(2484079785,6,0x0,[]),
(1664169,6,0xfeffe,[]),
(3237033,6,0x3fb,[]),
(5334185,6,0xca77f,[]),
(34694313,6,0x3fb,[]),
(68248745,6,0x5f31,[]),
(269575337,6,0x23b,[]),
(2148623529,6,0x6f31,[]),
(3695785,6,0x18,[]),
(5792937,6,0x194e53f,[]),
(35153065,6,0x18,[]),
(68707497,6,0x331,[]),
(270034089,6,0x11,[]),
(2149082281,6,0x18,[]),
(7365801,6,0xca77f,[]),
(36725929,6,0x0,[]),
(70280361,6,0x0,[]),
(271606953,6,0x0,[]),
(2150655145,6,0x0,[]),
(38823081,6,0x9a77f,[]),
(72377513,6,0x6731,[]),
(273704105,6,0xde731,[]),
(2152752297,6,0x6731,[]),
(101737641,6,0x0,[]),
(303064233,6,0x0,[]),
(2182112425,6,0x0,[]),
(336618665,6,0x0,[]),
(2215666857,6,0x0,[]),
(2416993449,6,0x0,[]),
(2149131433,6,0x0,[]),
(2150704297,6,0x0,[]),
(2152801449,6,0x0,[]),
(2182161577,6,0x0,[]),
(2215716009,6,0x0,[2514365485404555606])]
def chunk32790_19 : List Item := [
(2417042601,6,0x0,[]),
(2151163049,6,0x0,[]),
(2153260201,6,0x0,[]),
(2182620329,6,0x0,[]),
(2216174761,6,0x0,[]),
(2417501353,6,0x0,[]),
(2154833065,6,0x0,[]),
(2184193193,6,0x0,[]),
(2217747625,6,0x0,[]),
(2419074217,6,0x0,[]),
(2186290345,6,0x0,[]),
(2219844777,6,0x0,[]),
(2421171369,6,0x0,[]),
(2249204905,6,0x0,[]),
(2450531497,6,0x0,[]),
(2484085929,6,0x0,[]),
(2149139625,6,0x12d,[]),
(2150712489,6,0x1bb,[]),
(2152809641,6,0x12d,[]),
(2182169769,6,0x12d,[]),
(2215724201,6,0x1b1,[]),
(2417050793,6,0x1b1,[]),
(2151171241,6,0x18,[]),
(2153268393,6,0x12d,[]),
(2182628521,6,0x18,[]),
(2216182953,6,0x331,[]),
(2417509545,6,0x11,[]),
(2154841257,6,0x12d,[]),
(2184201385,6,0x0,[]),
(2217755817,6,0x0,[]),
(2419082409,6,0x0,[]),
(2186298537,6,0x4d2d,[]),
(2219852969,6,0x12d,[]),
(2421179561,6,0x12d,[]),
(2249213097,6,0x0,[]),
(2450539689,6,0x0,[]),
(2484094121,6,0x0,[]),
(1142057,6,0x0,[]),
(1600809,6,0x1e,[]),
(3173673,6,0x0,[]),
(5270825,6,0x4677,[]),
(34630953,6,0x0,[]),
(68185385,6,0x0,[]),
(269511977,6,0x0,[]),
(2148560169,6,0x0,[]),
(2148609321,6,0x0,[]),
(2149068073,6,0x0,[]),
(2150640937,6,0x0,[]),
(2152738089,6,0x0,[]),
(2182098217,6,0x0,[]),
(2215652649,6,0x0,[]),
(2416979241,6,0x0,[]),
(2148617513,6,0x17,[]),
(2149076265,6,0x11,[]),
(2150649129,6,0x0,[])]
def chunk32790_20 : List Item := [
(2152746281,6,0xc4f29,[262777328294862934]),
(2182106409,6,0x0,[]),
(2215660841,6,0x0,[]),
(2416987433,6,0x0,[]),
(2148623657,6,0x0,[]),
(2149082409,6,0x11,[]),
(2150655273,6,0x0,[]),
(2152752425,6,0x4f29,[]),
(2182112553,6,0x0,[]),
(2215666985,6,0x0,[]),
(2416993577,6,0x0,[]),
(1666089,6,0x1e,[]),
(3238953,6,0x0,[]),
(5336105,6,0x4677,[]),
(34696233,6,0x0,[]),
(68250665,6,0x17,[]),
(269577257,6,0x0,[]),
(2148625449,6,0x0,[]),
(3697705,6,0x1e,[]),
(5794857,6,0xce637,[]),
(35154985,6,0x1e,[]),
(68709417,6,0x17,[]),
(270036009,6,0x17,[]),
(2149084201,6,0x0,[]),
(7367721,6,0x277,[]),
(36727849,6,0x0,[]),
(70282281,6,0x0,[]),
(271608873,6,0x0,[]),
(2150657065,6,0x0,[]),
(38825001,6,0x4677,[]),
(72379433,6,0x4677,[]),
(273706025,6,0x4677,[]),
(2152754217,6,0x233,[]),
(101739561,6,0x0,[]),
(303066153,6,0x0,[]),
(2182114345,6,0x0,[]),
(336620585,6,0x0,[]),
(2215668777,6,0x0,[]),
(2416995369,6,0x0,[]),
(2149133353,6,0x0,[]),
(2150706217,6,0x0,[]),
(2152803369,6,0x0,[]),
(2182163497,6,0x0,[]),
(2215717929,6,0x0,[]),
(2417044521,6,0x0,[]),
(2151164969,6,0x0,[]),
(2153262121,6,0x0,[]),
(2182622249,6,0x0,[]),
(2216176681,6,0x0,[]),
(2417503273,6,0x0,[]),
(2154834985,6,0x0,[]),
(2184195113,6,0x0,[]),
(2217749545,6,0x0,[]),
(2419076137,6,0x0,[]),
(2186292265,6,0x0,[])]
def chunk32790_21 : List Item := [
(2219846697,6,0x0,[]),
(2421173289,6,0x0,[]),
(2249206825,6,0x0,[]),
(2450533417,6,0x0,[]),
(2484087849,6,0x0,[]),
(2149141545,6,0x7b29,[]),
(2150714409,6,0x137,[]),
(2152811561,6,0xdcf29,[]),
(2182171689,6,0x17,[]),
(2215726121,6,0x17,[]),
(2417052713,6,0x17,[]),
(2151173161,6,0x18,[]),
(2153270313,6,0x86329,[]),
(2182630441,6,0x18,[]),
(2216184873,6,0x9,[]),
(2417511465,6,0x9,[]),
(2154843177,6,0x329,[]),
(2184203305,6,0x0,[]),
(2217757737,6,0x0,[]),
(2419084329,6,0x0,[]),
(2186300457,6,0xc5e69,[]),
(2219854889,6,0x4329,[]),
(2421181481,6,0x329,[]),
(2249215017,6,0x0,[]),
(2450541609,6,0x0,[]),
(2484096041,6,0x0,[]),
(2149147689,6,0x329,[]),
(2150720553,6,0x0,[]),
(2152817705,6,0x4f29,[]),
(2182177833,6,0x0,[]),
(2215732265,6,0x17,[]),
(2417058857,6,0x0,[]),
(2151179305,6,0x18,[]),
(2153276457,6,0x6b29,[]),
(2182636585,6,0x18,[]),
(2216191017,6,0x9,[]),
(2417517609,6,0x9,[]),
(2154849321,6,0x4f29,[]),
(2184209449,6,0x0,[]),
(2217763881,6,0x0,[]),
(2419090473,6,0x0,[]),
(2186306601,6,0x269,[]),
(2219861033,6,0x4f29,[]),
(2421187625,6,0x329,[]),
(2249221161,6,0x0,[]),
(2450547753,6,0x0,[]),
(2484102185,6,0x0,[]),
(1337769,6,0x1fcff31,[]),
(1386921,6,0x0,[]),
(1845673,6,0x0,[]),
(5515689,6,0x0,[]),
(34875817,6,0x0,[]),
(68430249,6,0x0,[]),
(2148805033,6,0x0,[]),
(1395113,6,0xae7ad,[])]
def chunk32790_22 : List Item := [
(1853865,6,0xae7ad,[]),
(3426729,6,0x1cee52d,[]),
(5523881,6,0x1aae7ad,[]),
(34884009,6,0x3ad,[]),
(68438441,6,0xd,[]),
(269765033,6,0xd,[]),
(2148813225,6,0xd,[]),
(2148862377,6,0x0,[]),
(2149321129,6,0x0,[]),
(2150893993,6,0x0,[]),
(2152991145,6,0x0,[]),
(2182351273,6,0x0,[]),
(2215905705,6,0x0,[]),
(2417232297,6,0x0,[]),
(2148876713,6,0xb,[]),
(2149335465,6,0xb,[]),
(2153005481,6,0xb,[]),
(2182365609,6,0x179deab,[]),
(2215920041,6,0xb,[]),
(1403049,6,0x5d28,[]),
(1861801,6,0x128,[]),
(5531817,6,0x128,[]),
(34891945,6,0x7d28,[]),
(68446377,6,0x328,[]),
(1910953,6,0x0,[]),
(5580969,6,0x0,[]),
(34941097,6,0x0,[]),
(68495529,6,0x0,[]),
(2148870313,6,0x0,[]),
(3942569,6,0x0,[]),
(6039721,6,0x0,[]),
(35399849,6,0x0,[]),
(68954281,6,0x0,[]),
(270280873,6,0x0,[]),
(2149329065,6,0x0,[]),
(39069865,6,0x0,[]),
(72624297,6,0x0,[]),
(2152999081,6,0x0,[]),
(101984425,6,0x0,[]),
(2182359209,6,0x0,[]),
(336865449,6,0x0,[]),
(2215913641,6,0x0,[]),
(1919145,6,0x12d,[]),
(3492009,6,0x12d,[]),
(5589161,6,0x12d,[]),
(34949289,6,0x12d,[]),
(68503721,6,0x12d,[]),
(269830313,6,0x12d,[]),
(2148878505,6,0x12d,[]),
(3950761,6,0x12d,[]),
(6047913,6,0x12d,[]),
(35408041,6,0x12d,[]),
(68962473,6,0x12d,[]),
(270289065,6,0x12d,[]),
(2149337257,6,0x12d,[])]
def chunk32790_23 : List Item := [
(7620777,6,0x12d,[]),
(36980905,6,0x12d,[]),
(70535337,6,0x12d,[]),
(271861929,6,0x12d,[]),
(2150910121,6,0x12d,[]),
(39078057,6,0x12d,[]),
(72632489,6,0x12d,[]),
(273959081,6,0x12d,[]),
(2153007273,6,0x12d,[]),
(101992617,6,0x12d,[]),
(303319209,6,0x12d,[]),
(2182367401,6,0x12d,[]),
(336873641,6,0x12d,[]),
(2215921833,6,0xd,[]),
(2417248425,6,0xd,[]),
(2149386409,6,0x0,[]),
(2150959273,6,0x0,[]),
(2153056425,6,0x0,[]),
(2182416553,6,0x0,[]),
(2215970985,6,0x0,[]),
(2417297577,6,0x0,[]),
(2151418025,6,0x0,[]),
(2153515177,6,0x0,[]),
(2182875305,6,0x0,[]),
(2216429737,6,0x0,[]),
(2417756329,6,0x0,[]),
(2155088041,6,0x0,[]),
(2184448169,6,0x0,[]),
(2218002601,6,0x0,[]),
(2419329193,6,0x0,[]),
(2186545321,6,0x0,[]),
(2220099753,6,0x0,[]),
(2421426345,6,0x0,[]),
(2249459881,6,0x0,[]),
(2450786473,6,0x0,[]),
(2484340905,6,0x0,[]),
(2149400745,6,0xb,[]),
(2153070761,6,0xb,[]),
(2182430889,6,0xb,[]),
(2215985321,6,0xb,[]),
(2151432361,6,0xb,[]),
(2153529513,6,0xb,[]),
(2182889641,6,0xb,[]),
(2216444073,6,0xb,[]),
(2417770665,6,0xb,[]),
(2186559657,6,0xb,[]),
(2220114089,6,0xb,[]),
(2249474217,6,0xb,[]),
(2484355241,6,0xb,[]),
(1403177,6,0x17,[]),
(1861929,6,0x237,[]),
(5531945,6,0x379de637,[]),
(34892073,6,0x17,[]),
(68446505,6,0x17,[]),
(2148821289,6,0x0,[])]
def chunk32790_24 : List Item := [
(2148870441,6,0x0,[]),
(2149329193,6,0x0,[]),
(2152999209,6,0x0,[]),
(2182359337,6,0x0,[]),
(2215913769,6,0x0,[]),
(2148878633,6,0xaf729,[]),
(2149337385,6,0xaf729,[]),
(2150910249,6,0x18e7729,[]),
(2153007401,6,0xaf729,[]),
(2182367529,6,0x2e9,[]),
(2215921961,6,0x2a9,[]),
(2417248553,6,0x2a9,[]),
(1927209,6,0x3b7,[]),
(5597225,6,0xda517,[]),
(34957353,6,0x17,[]),
(68511785,6,0x17,[]),
(2148886569,6,0x0,[]),
(3958825,6,0x946bd7,[]),
(6055977,6,0x7528,[]),
(35416105,6,0x237,[]),
(68970537,6,0x237,[]),
(270297129,6,0x237,[]),
(2149345321,6,0x331,[]),
(39086121,6,0x9a517,[]),
(72640553,6,0x6517,[]),
(2153015337,6,0x128,[]),
(102000681,6,0x17,[]),
(2182375465,6,0x0,[]),
(336881705,6,0x17,[]),
(2215929897,6,0x0,[]),
(2149394473,6,0x0,[]),
(2153064489,6,0x0,[]),
(2182424617,6,0x0,[]),
(2215979049,6,0x0,[]),
(2151426089,6,0x0,[]),
(2153523241,6,0x0,[]),
(2182883369,6,0x0,[]),
(2216437801,6,0x0,[]),
(2417764393,6,0x0,[]),
(2186553385,6,0x0,[]),
(2220107817,6,0x0,[]),
(2249467945,6,0x0,[]),
(2484348969,6,0x0,[]),
(2149402665,6,0x9,[]),
(2150975529,6,0x9,[]),
(2153072681,6,0x9,[]),
(2182432809,6,0x9,[]),
(2215987241,6,0x9,[]),
(2417313833,6,0x9,[]),
(2151434281,6,0x9,[]),
(2153531433,6,0x2a9,[]),
(2182891561,6,0x9,[]),
(2216445993,6,0x9,[]),
(2417772585,6,0x9,[]),
(2155104297,6,0x9,[])]
def chunk32790_25 : List Item := [
(2184464425,6,0x9,[]),
(2218018857,6,0x9,[]),
(2419345449,6,0x9,[]),
(2186561577,6,0x9,[]),
(2220116009,6,0x9,[]),
(2421442601,6,0x9,[]),
(2249476137,6,0x9,[]),
(2450802729,6,0x9,[]),
(2484357161,6,0x9,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def rows32790 := chunk32790_0 ++ chunk32790_1 ++ chunk32790_2 ++ chunk32790_3 ++ chunk32790_4 ++ chunk32790_5 ++ chunk32790_6 ++ chunk32790_7 ++ chunk32790_8 ++ chunk32790_9 ++ chunk32790_10 ++ chunk32790_11 ++ chunk32790_12 ++ chunk32790_13 ++ chunk32790_14 ++ chunk32790_15 ++ chunk32790_16 ++ chunk32790_17 ++ chunk32790_18 ++ chunk32790_19 ++ chunk32790_20 ++ chunk32790_21 ++ chunk32790_22 ++ chunk32790_23 ++ chunk32790_24 ++ chunk32790_25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_0 : chunk32790_0.all (routeTest 32790) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_1 : chunk32790_1.all (routeTest 32790) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_2 : chunk32790_2.all (routeTest 32790) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_3 : chunk32790_3.all (routeTest 32790) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_4 : chunk32790_4.all (routeTest 32790) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_5 : chunk32790_5.all (routeTest 32790) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_6 : chunk32790_6.all (routeTest 32790) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_7 : chunk32790_7.all (routeTest 32790) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_8 : chunk32790_8.all (routeTest 32790) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_9 : chunk32790_9.all (routeTest 32790) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_10 : chunk32790_10.all (routeTest 32790) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_11 : chunk32790_11.all (routeTest 32790) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_12 : chunk32790_12.all (routeTest 32790) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_13 : chunk32790_13.all (routeTest 32790) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_14 : chunk32790_14.all (routeTest 32790) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_15 : chunk32790_15.all (routeTest 32790) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_16 : chunk32790_16.all (routeTest 32790) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_17 : chunk32790_17.all (routeTest 32790) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_18 : chunk32790_18.all (routeTest 32790) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_19 : chunk32790_19.all (routeTest 32790) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_20 : chunk32790_20.all (routeTest 32790) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_21 : chunk32790_21.all (routeTest 32790) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_22 : chunk32790_22.all (routeTest 32790) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_23 : chunk32790_23.all (routeTest 32790) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_24 : chunk32790_24.all (routeTest 32790) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok32790_25 : chunk32790_25.all (routeTest 32790) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
private theorem joinRows32790 {l r : List Item}
    (a : l.all (routeTest 32790)) (b : r.all (routeTest 32790)) :
    (l ++ r).all (routeTest 32790) := by
  rw [List.all_append, a, b]
  rfl

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem pass32790 : rows32790.all (routeTest 32790) :=
  (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 ok32790_0 ok32790_1) ok32790_2) ok32790_3) ok32790_4) ok32790_5) ok32790_6) ok32790_7) ok32790_8) ok32790_9) ok32790_10) ok32790_11) ok32790_12) ok32790_13) ok32790_14) ok32790_15) ok32790_16) ok32790_17) ok32790_18) ok32790_19) ok32790_20) ok32790_21) ok32790_22) ok32790_23) ok32790_24) ok32790_25)
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25.D32790
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def iso32790 : List Nat := [1530900852477891055175872160316646010690936063784440064, 1530804487568174846533248043246226578850134311142214144, 1529451041471011278576686140956149044131415009773801504, 1529306494106436965612749965350519896370212380810463296, 1526455054547535516735689985164735679171571149110297120, 1526406872092677412414377926629525963251170272789184832]
def leftIds := rows32790.map Prod.fst
def rightK : List (List N) := [[7, 8, 11, 13, 14], [7, 8, 11, 13, 16], [7, 8, 11, 13, 19], [7, 8, 11, 13, 21], [7, 8, 11, 13, 22], [7, 8, 11, 13, 25], [7, 8, 11, 13, 26], [7, 8, 11, 13, 28], [7, 8, 11, 13, 31], [7, 8, 11, 14, 16], [7, 8, 11, 14, 19], [7, 8, 11, 14, 21], [7, 8, 11, 14, 22], [7, 8, 11, 14, 25], [7, 8, 11, 14, 26], [7, 8, 11, 14, 28], [7, 8, 11, 14, 31], [7, 8, 11, 16, 31], [7, 8, 11, 19, 31], [7, 8, 11, 21, 31], [7, 8, 11, 22, 31], [7, 8, 11, 25, 31], [7, 8, 11, 26, 31], [7, 8, 11, 28, 31], [7, 8, 13, 14, 16], [7, 8, 13, 14, 19], [7, 8, 13, 14, 21], [7, 8, 13, 14, 22], [7, 8, 13, 14, 25], [7, 8, 13, 14, 26], [7, 8, 13, 14, 28], [7, 8, 13, 14, 31], [7, 8, 13, 16, 31], [7, 8, 13, 19, 31], [7, 8, 13, 21, 31], [7, 8, 13, 22, 31], [7, 8, 13, 25, 31], [7, 8, 13, 26, 31], [7, 8, 13, 28, 31], [7, 8, 14, 16, 31], [7, 8, 14, 19, 31], [7, 8, 14, 21, 31], [7, 8, 14, 22, 31], [7, 8, 14, 25, 31], [7, 8, 14, 26, 31], [7, 8, 14, 28, 31], [7, 11, 13, 14, 16], [7, 11, 13, 14, 19], [7, 11, 13, 14, 21], [7, 11, 13, 14, 22], [7, 11, 13, 14, 25], [7, 11, 13, 14, 26], [7, 11, 13, 14, 28], [7, 11, 13, 16, 19], [7, 11, 13, 16, 21], [7, 11, 13, 16, 22], [7, 11, 13, 16, 25], [7, 11, 13, 16, 26], [7, 11, 13, 16, 28], [7, 11, 13, 16, 31], [7, 11, 13, 19, 21], [7, 11, 13, 19, 22], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26], [7, 11, 13, 19, 28], [7, 11, 13, 19, 31], [7, 11, 13, 21, 22], [7, 11, 13, 21, 25], [7, 11, 13, 21, 26], [7, 11, 13, 21, 28], [7, 11, 13, 21, 31], [7, 11, 13, 22, 25], [7, 11, 13, 22, 26], [7, 11, 13, 22, 28], [7, 11, 13, 22, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 28], [7, 11, 13, 25, 31], [7, 11, 13, 26, 28], [7, 11, 13, 26, 31], [7, 11, 13, 28, 31], [7, 11, 14, 16, 19], [7, 11, 14, 16, 21], [7, 11, 14, 16, 22], [7, 11, 14, 16, 25], [7, 11, 14, 16, 26], [7, 11, 14, 16, 28], [7, 11, 14, 16, 31], [7, 11, 14, 19, 21], [7, 11, 14, 19, 22], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 28], [7, 11, 14, 19, 31], [7, 11, 14, 21, 22], [7, 11, 14, 21, 25], [7, 11, 14, 21, 26], [7, 11, 14, 21, 28], [7, 11, 14, 21, 31], [7, 11, 14, 22, 25], [7, 11, 14, 22, 26], [7, 11, 14, 22, 28], [7, 11, 14, 22, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 28], [7, 11, 14, 25, 31], [7, 11, 14, 26, 28], [7, 11, 14, 26, 31], [7, 11, 14, 28, 31], [7, 11, 16, 19, 31], [7, 11, 16, 21, 31], [7, 11, 16, 22, 31], [7, 11, 16, 25, 31], [7, 11, 16, 26, 31], [7, 11, 16, 28, 31], [7, 11, 19, 21, 31], [7, 11, 19, 22, 31], [7, 11, 19, 25, 31], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 22, 31], [7, 11, 21, 25, 31], [7, 11, 21, 26, 31], [7, 11, 21, 28, 31], [7, 11, 22, 25, 31], [7, 11, 22, 26, 31], [7, 11, 22, 28, 31], [7, 11, 25, 26, 31], [7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 14, 16, 19], [7, 13, 14, 16, 21], [7, 13, 14, 16, 22], [7, 13, 14, 16, 25], [7, 13, 14, 16, 26], [7, 13, 14, 16, 28], [7, 13, 14, 16, 31], [7, 13, 14, 19, 21], [7, 13, 14, 19, 22], [7, 13, 14, 19, 25], [7, 13, 14, 19, 26], [7, 13, 14, 19, 28], [7, 13, 14, 19, 31], [7, 13, 14, 21, 22], [7, 13, 14, 21, 25], [7, 13, 14, 21, 26], [7, 13, 14, 21, 28], [7, 13, 14, 21, 31], [7, 13, 14, 22, 25], [7, 13, 14, 22, 26], [7, 13, 14, 22, 28], [7, 13, 14, 22, 31], [7, 13, 14, 25, 26], [7, 13, 14, 25, 28], [7, 13, 14, 25, 31], [7, 13, 14, 26, 28], [7, 13, 14, 26, 31], [7, 13, 14, 28, 31], [7, 13, 16, 19, 31], [7, 13, 16, 21, 31], [7, 13, 16, 22, 31], [7, 13, 16, 25, 31], [7, 13, 16, 26, 31], [7, 13, 16, 28, 31], [7, 13, 19, 21, 31], [7, 13, 19, 22, 31], [7, 13, 19, 25, 31], [7, 13, 19, 26, 31], [7, 13, 19, 28, 31], [7, 13, 21, 22, 31], [7, 13, 21, 25, 31], [7, 13, 21, 26, 31], [7, 13, 21, 28, 31], [7, 13, 22, 25, 31], [7, 13, 22, 26, 31], [7, 13, 22, 28, 31], [7, 13, 25, 26, 31], [7, 13, 25, 28, 31], [7, 13, 26, 28, 31], [7, 14, 16, 19, 31], [7, 14, 16, 21, 31], [7, 14, 16, 22, 31], [7, 14, 16, 25, 31], [7, 14, 16, 26, 31], [7, 14, 16, 28, 31], [7, 14, 19, 21, 31], [7, 14, 19, 22, 31], [7, 14, 19, 25, 31], [7, 14, 19, 26, 31], [7, 14, 19, 28, 31], [7, 14, 21, 22, 31], [7, 14, 21, 25, 31], [7, 14, 21, 26, 31], [7, 14, 21, 28, 31], [7, 14, 22, 25, 31], [7, 14, 22, 26, 31], [7, 14, 22, 28, 31], [7, 14, 25, 26, 31], [7, 14, 25, 28, 31], [7, 14, 26, 28, 31], [8, 11, 13, 14, 16], [8, 11, 13, 14, 19], [8, 11, 13, 14, 21], [8, 11, 13, 14, 22], [8, 11, 13, 14, 25], [8, 11, 13, 14, 26], [8, 11, 13, 14, 28], [8, 11, 13, 14, 31], [8, 11, 13, 16, 31], [8, 11, 13, 19, 31], [8, 11, 13, 21, 31], [8, 11, 13, 22, 31], [8, 11, 13, 25, 31], [8, 11, 13, 26, 31], [8, 11, 13, 28, 31], [8, 11, 14, 16, 31], [8, 11, 14, 19, 31], [8, 11, 14, 21, 31], [8, 11, 14, 22, 31], [8, 11, 14, 25, 31], [8, 11, 14, 26, 31], [8, 11, 14, 28, 31], [8, 13, 14, 16, 31], [8, 13, 14, 19, 31], [8, 13, 14, 21, 31], [8, 13, 14, 22, 31], [8, 13, 14, 25, 31], [8, 13, 14, 26, 31], [8, 13, 14, 28, 31], [11, 13, 14, 16, 19], [11, 13, 14, 16, 21], [11, 13, 14, 16, 22], [11, 13, 14, 16, 25], [11, 13, 14, 16, 26], [11, 13, 14, 16, 28], [11, 13, 14, 16, 31], [11, 13, 14, 19, 21], [11, 13, 14, 19, 22], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 28], [11, 13, 14, 19, 31], [11, 13, 14, 21, 22], [11, 13, 14, 21, 25], [11, 13, 14, 21, 26], [11, 13, 14, 21, 28], [11, 13, 14, 21, 31], [11, 13, 14, 22, 25], [11, 13, 14, 22, 26], [11, 13, 14, 22, 28], [11, 13, 14, 22, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 28], [11, 13, 14, 25, 31], [11, 13, 14, 26, 28], [11, 13, 14, 26, 31], [11, 13, 14, 28, 31], [11, 13, 16, 19, 31], [11, 13, 16, 21, 31], [11, 13, 16, 22, 31], [11, 13, 16, 25, 31], [11, 13, 16, 26, 31], [11, 13, 16, 28, 31], [11, 13, 19, 21, 31], [11, 13, 19, 22, 31], [11, 13, 19, 25, 31], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 22, 31], [11, 13, 21, 25, 31], [11, 13, 21, 26, 31], [11, 13, 21, 28, 31], [11, 13, 22, 25, 31], [11, 13, 22, 26, 31], [11, 13, 22, 28, 31], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 31], [11, 14, 16, 21, 31], [11, 14, 16, 22, 31], [11, 14, 16, 25, 31], [11, 14, 16, 26, 31], [11, 14, 16, 28, 31], [11, 14, 19, 21, 31], [11, 14, 19, 22, 31], [11, 14, 19, 25, 31], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 22, 31], [11, 14, 21, 25, 31], [11, 14, 21, 26, 31], [11, 14, 21, 28, 31], [11, 14, 22, 25, 31], [11, 14, 22, 26, 31], [11, 14, 22, 28, 31], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [13, 14, 16, 19, 31], [13, 14, 16, 21, 31], [13, 14, 16, 22, 31], [13, 14, 16, 25, 31], [13, 14, 16, 26, 31], [13, 14, 16, 28, 31], [13, 14, 19, 21, 31], [13, 14, 19, 22, 31], [13, 14, 19, 25, 31], [13, 14, 19, 26, 31], [13, 14, 19, 28, 31], [13, 14, 21, 22, 31], [13, 14, 21, 25, 31], [13, 14, 21, 26, 31], [13, 14, 21, 28, 31], [13, 14, 22, 25, 31], [13, 14, 22, 26, 31], [13, 14, 22, 28, 31], [13, 14, 25, 26, 31], [13, 14, 25, 28, 31], [13, 14, 26, 28, 31]]
def leftK0 : List (List N) := [[0, 3, 5, 6, 9]]
def leftK1 : List (List N) := [[0, 3, 5, 6, 10]]
def leftK2 : List (List N) := [[0, 3, 5, 6, 12]]
def leftK3 : List (List N) := [[0, 3, 5, 6, 17]]
def leftK4 : List (List N) := [[0, 3, 5, 6, 18]]
def leftK5 : List (List N) := [[0, 3, 5, 6, 20]]
def leftK6 : List (List N) := [[0, 3, 5, 6, 23]]
def leftK7 : List (List N) := [[0, 3, 5, 6, 24]]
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
theorem leftOK : pool 32790 false 5 = (leftK0 ++ leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9 ++ leftK10 ++ leftK11 ++ leftK12 ++ leftK13 ++ leftK14 ++ leftK15 ++ leftK16 ++ leftK17 ++ leftK18 ++ leftK19 ++ leftK20 ++ leftK21 ++ leftK22) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem rightOK : pool 32790 true 5 = rightK := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem groupOK : iso32790.all (fun t => decide (Rule 32790 t)) := by decide +kernel
def clues0 := refs25 320 28 0xbf838028464005e1000270800938e000044c026a2a00a10b00008a803cc5000e22a000107002383002043000560c0063070013828008c10002a0e020000168400000080008000018000212000104010000000000028000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece0 : Segment leftIds iso32790 (grid leftK0 rightK) clues0 := by decide +kernel
def clues1 := refs25 320 27 0x18c5400061801030a001486800e45001965c00510700148a802949400aa10004b0c0042850002c14006e14004d06040200800b4100002120001040003828000c10100808080600010504040202018000424000208080808080804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece1 : Segment leftIds iso32790 (grid leftK1 rightK) clues1 := by decide +kernel
end Q6TwoAxis.Mid25.D32790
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
namespace Q6TwoAxis.Mid25.D32790
open Stabilizer Cert26.L.Pair25
def subR2_0 : List (List N) := [[7, 8, 11, 13, 14], [7, 8, 11, 13, 16], [7, 8, 11, 13, 19], [7, 8, 11, 13, 21], [7, 8, 11, 13, 22], [7, 8, 11, 13, 25], [7, 8, 11, 13, 26], [7, 8, 11, 13, 28], [7, 8, 11, 13, 31], [7, 8, 11, 14, 16], [7, 8, 11, 14, 19], [7, 8, 11, 14, 21], [7, 8, 11, 14, 22], [7, 8, 11, 14, 25], [7, 8, 11, 14, 26], [7, 8, 11, 14, 28], [7, 8, 11, 14, 31], [7, 8, 11, 16, 31], [7, 8, 11, 19, 31], [7, 8, 11, 21, 31], [7, 8, 11, 22, 31], [7, 8, 11, 25, 31], [7, 8, 11, 26, 31], [7, 8, 11, 28, 31], [7, 8, 13, 14, 16], [7, 8, 13, 14, 19], [7, 8, 13, 14, 21], [7, 8, 13, 14, 22], [7, 8, 13, 14, 25], [7, 8, 13, 14, 26], [7, 8, 13, 14, 28], [7, 8, 13, 14, 31], [7, 8, 13, 16, 31], [7, 8, 13, 19, 31], [7, 8, 13, 21, 31], [7, 8, 13, 22, 31], [7, 8, 13, 25, 31], [7, 8, 13, 26, 31], [7, 8, 13, 28, 31], [7, 8, 14, 16, 31], [7, 8, 14, 19, 31], [7, 8, 14, 21, 31], [7, 8, 14, 22, 31], [7, 8, 14, 25, 31], [7, 8, 14, 26, 31], [7, 8, 14, 28, 31], [7, 11, 13, 14, 16], [7, 11, 13, 14, 19], [7, 11, 13, 14, 21], [7, 11, 13, 14, 22], [7, 11, 13, 14, 25], [7, 11, 13, 14, 26], [7, 11, 13, 14, 28], [7, 11, 13, 16, 19], [7, 11, 13, 16, 21], [7, 11, 13, 16, 22], [7, 11, 13, 16, 25], [7, 11, 13, 16, 26], [7, 11, 13, 16, 28], [7, 11, 13, 16, 31], [7, 11, 13, 19, 21], [7, 11, 13, 19, 22], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26]]
def bits2_0 := refs25 64 6 0x5212001f0d000787018182818281818182828282828282838000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p2_0 : Segment leftIds iso32790 (grid leftK2 subR2_0) bits2_0 := by decide +kernel
def subR2_1 : List (List N) := [[7, 11, 13, 19, 28], [7, 11, 13, 19, 31], [7, 11, 13, 21, 22], [7, 11, 13, 21, 25], [7, 11, 13, 21, 26], [7, 11, 13, 21, 28], [7, 11, 13, 21, 31], [7, 11, 13, 22, 25], [7, 11, 13, 22, 26], [7, 11, 13, 22, 28], [7, 11, 13, 22, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 28], [7, 11, 13, 25, 31], [7, 11, 13, 26, 28], [7, 11, 13, 26, 31], [7, 11, 13, 28, 31], [7, 11, 14, 16, 19], [7, 11, 14, 16, 21], [7, 11, 14, 16, 22], [7, 11, 14, 16, 25], [7, 11, 14, 16, 26], [7, 11, 14, 16, 28], [7, 11, 14, 16, 31], [7, 11, 14, 19, 21], [7, 11, 14, 19, 22], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 28], [7, 11, 14, 19, 31], [7, 11, 14, 21, 22], [7, 11, 14, 21, 25], [7, 11, 14, 21, 26], [7, 11, 14, 21, 28], [7, 11, 14, 21, 31], [7, 11, 14, 22, 25], [7, 11, 14, 22, 26], [7, 11, 14, 22, 28], [7, 11, 14, 22, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 28], [7, 11, 14, 25, 31], [7, 11, 14, 26, 28], [7, 11, 14, 26, 31], [7, 11, 14, 28, 31], [7, 11, 16, 19, 31], [7, 11, 16, 21, 31], [7, 11, 16, 22, 31], [7, 11, 16, 25, 31], [7, 11, 16, 26, 31], [7, 11, 16, 28, 31], [7, 11, 19, 21, 31], [7, 11, 19, 22, 31], [7, 11, 19, 25, 31], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 22, 31], [7, 11, 21, 25, 31], [7, 11, 21, 26, 31], [7, 11, 21, 28, 31], [7, 11, 22, 25, 31], [7, 11, 22, 26, 31], [7, 11, 22, 28, 31], [7, 11, 25, 26, 31]]
def bits2_1 := refs25 64 9 0x106000082001341000020e00010900008201818282828282818000208060a0a0a06060606060a060a0b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p2_1 : Segment leftIds iso32790 (grid leftK2 subR2_1) bits2_1 := by decide +kernel
def subR2_2 : List (List N) := [[7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 14, 16, 19], [7, 13, 14, 16, 21], [7, 13, 14, 16, 22], [7, 13, 14, 16, 25], [7, 13, 14, 16, 26], [7, 13, 14, 16, 28], [7, 13, 14, 16, 31], [7, 13, 14, 19, 21], [7, 13, 14, 19, 22], [7, 13, 14, 19, 25], [7, 13, 14, 19, 26], [7, 13, 14, 19, 28], [7, 13, 14, 19, 31], [7, 13, 14, 21, 22], [7, 13, 14, 21, 25], [7, 13, 14, 21, 26], [7, 13, 14, 21, 28], [7, 13, 14, 21, 31], [7, 13, 14, 22, 25], [7, 13, 14, 22, 26], [7, 13, 14, 22, 28], [7, 13, 14, 22, 31], [7, 13, 14, 25, 26], [7, 13, 14, 25, 28], [7, 13, 14, 25, 31], [7, 13, 14, 26, 28], [7, 13, 14, 26, 31], [7, 13, 14, 28, 31], [7, 13, 16, 19, 31], [7, 13, 16, 21, 31], [7, 13, 16, 22, 31], [7, 13, 16, 25, 31], [7, 13, 16, 26, 31], [7, 13, 16, 28, 31], [7, 13, 19, 21, 31], [7, 13, 19, 22, 31], [7, 13, 19, 25, 31], [7, 13, 19, 26, 31], [7, 13, 19, 28, 31], [7, 13, 21, 22, 31], [7, 13, 21, 25, 31], [7, 13, 21, 26, 31], [7, 13, 21, 28, 31], [7, 13, 22, 25, 31], [7, 13, 22, 26, 31], [7, 13, 22, 28, 31], [7, 13, 25, 26, 31], [7, 13, 25, 28, 31], [7, 13, 26, 28, 31], [7, 14, 16, 19, 31], [7, 14, 16, 21, 31], [7, 14, 16, 22, 31], [7, 14, 16, 25, 31], [7, 14, 16, 26, 31], [7, 14, 16, 28, 31], [7, 14, 19, 21, 31], [7, 14, 19, 22, 31], [7, 14, 19, 25, 31], [7, 14, 19, 26, 31], [7, 14, 19, 28, 31], [7, 14, 21, 22, 31], [7, 14, 21, 25, 31]]
def bits2_2 := refs25 64 11 0x182818182818140032080a06010014850009c100c0c02000109000082028282818181818181c0002080a0a0a0a0a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p2_2 : Segment leftIds iso32790 (grid leftK2 subR2_2) bits2_2 := by decide +kernel
def subR2_3 : List (List N) := [[7, 14, 21, 26, 31], [7, 14, 21, 28, 31], [7, 14, 22, 25, 31], [7, 14, 22, 26, 31], [7, 14, 22, 28, 31], [7, 14, 25, 26, 31], [7, 14, 25, 28, 31], [7, 14, 26, 28, 31], [8, 11, 13, 14, 16], [8, 11, 13, 14, 19], [8, 11, 13, 14, 21], [8, 11, 13, 14, 22], [8, 11, 13, 14, 25], [8, 11, 13, 14, 26], [8, 11, 13, 14, 28], [8, 11, 13, 14, 31], [8, 11, 13, 16, 31], [8, 11, 13, 19, 31], [8, 11, 13, 21, 31], [8, 11, 13, 22, 31], [8, 11, 13, 25, 31], [8, 11, 13, 26, 31], [8, 11, 13, 28, 31], [8, 11, 14, 16, 31], [8, 11, 14, 19, 31], [8, 11, 14, 21, 31], [8, 11, 14, 22, 31], [8, 11, 14, 25, 31], [8, 11, 14, 26, 31], [8, 11, 14, 28, 31], [8, 13, 14, 16, 31], [8, 13, 14, 19, 31], [8, 13, 14, 21, 31], [8, 13, 14, 22, 31], [8, 13, 14, 25, 31], [8, 13, 14, 26, 31], [8, 13, 14, 28, 31], [11, 13, 14, 16, 19], [11, 13, 14, 16, 21], [11, 13, 14, 16, 22], [11, 13, 14, 16, 25], [11, 13, 14, 16, 26], [11, 13, 14, 16, 28], [11, 13, 14, 16, 31], [11, 13, 14, 19, 21], [11, 13, 14, 19, 22], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 28], [11, 13, 14, 19, 31], [11, 13, 14, 21, 22], [11, 13, 14, 21, 25], [11, 13, 14, 21, 26], [11, 13, 14, 21, 28], [11, 13, 14, 21, 31], [11, 13, 14, 22, 25], [11, 13, 14, 22, 26], [11, 13, 14, 22, 28], [11, 13, 14, 22, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 28], [11, 13, 14, 25, 31], [11, 13, 14, 26, 28], [11, 13, 14, 26, 31]]
def bits2_3 := refs25 64 10 0x1400000f0e001585028280400020a000105000c82018181818281814000a080a0a0606060a0a06
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p2_3 : Segment leftIds iso32790 (grid leftK2 subR2_3) bits2_3 := by decide +kernel
def subR2_4 : List (List N) := [[11, 13, 14, 28, 31], [11, 13, 16, 19, 31], [11, 13, 16, 21, 31], [11, 13, 16, 22, 31], [11, 13, 16, 25, 31], [11, 13, 16, 26, 31], [11, 13, 16, 28, 31], [11, 13, 19, 21, 31], [11, 13, 19, 22, 31], [11, 13, 19, 25, 31], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 22, 31], [11, 13, 21, 25, 31], [11, 13, 21, 26, 31], [11, 13, 21, 28, 31], [11, 13, 22, 25, 31], [11, 13, 22, 26, 31], [11, 13, 22, 28, 31], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 31], [11, 14, 16, 21, 31], [11, 14, 16, 22, 31], [11, 14, 16, 25, 31], [11, 14, 16, 26, 31], [11, 14, 16, 28, 31], [11, 14, 19, 21, 31], [11, 14, 19, 22, 31], [11, 14, 19, 25, 31], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 22, 31], [11, 14, 21, 25, 31], [11, 14, 21, 26, 31], [11, 14, 21, 28, 31], [11, 14, 22, 25, 31], [11, 14, 22, 26, 31], [11, 14, 22, 28, 31], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [13, 14, 16, 19, 31], [13, 14, 16, 21, 31], [13, 14, 16, 22, 31], [13, 14, 16, 25, 31], [13, 14, 16, 26, 31], [13, 14, 16, 28, 31], [13, 14, 19, 21, 31], [13, 14, 19, 22, 31], [13, 14, 19, 25, 31], [13, 14, 19, 26, 31], [13, 14, 19, 28, 31], [13, 14, 21, 22, 31], [13, 14, 21, 25, 31], [13, 14, 21, 26, 31], [13, 14, 21, 28, 31], [13, 14, 22, 25, 31], [13, 14, 22, 26, 31], [13, 14, 22, 28, 31], [13, 14, 25, 26, 31], [13, 14, 25, 28, 31], [13, 14, 26, 28, 31]]
def bits2_4 := refs25 64 10 0xc0c02000109000082000f4140002120001040505008006c100002080a06060a0a0a06060606060a060a0d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p2_4 : Segment leftIds iso32790 (grid leftK2 subR2_4) bits2_4 := by decide +kernel
def clues2 := bits2_0 ++ bits2_1 ++ bits2_2 ++ bits2_3 ++ bits2_4
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece2 : Segment leftIds iso32790 (grid leftK2 rightK) clues2 := by
  have eq : rightK = subR2_0 ++ subR2_1 ++ subR2_2 ++ subR2_3 ++ subR2_4 := by decide +kernel
  rw [eq]
  exact (joinRight (joinRight (joinRight (joinRight p2_0 p2_1 rfl) p2_2 rfl) p2_3 rfl) p2_4 rfl)
def subR3_0 : List (List N) := [[7, 8, 11, 13, 14], [7, 8, 11, 13, 16], [7, 8, 11, 13, 19], [7, 8, 11, 13, 21], [7, 8, 11, 13, 22], [7, 8, 11, 13, 25], [7, 8, 11, 13, 26], [7, 8, 11, 13, 28], [7, 8, 11, 13, 31], [7, 8, 11, 14, 16], [7, 8, 11, 14, 19], [7, 8, 11, 14, 21], [7, 8, 11, 14, 22], [7, 8, 11, 14, 25], [7, 8, 11, 14, 26], [7, 8, 11, 14, 28], [7, 8, 11, 14, 31], [7, 8, 11, 16, 31], [7, 8, 11, 19, 31], [7, 8, 11, 21, 31], [7, 8, 11, 22, 31], [7, 8, 11, 25, 31], [7, 8, 11, 26, 31], [7, 8, 11, 28, 31], [7, 8, 13, 14, 16], [7, 8, 13, 14, 19], [7, 8, 13, 14, 21], [7, 8, 13, 14, 22], [7, 8, 13, 14, 25], [7, 8, 13, 14, 26], [7, 8, 13, 14, 28], [7, 8, 13, 14, 31], [7, 8, 13, 16, 31], [7, 8, 13, 19, 31], [7, 8, 13, 21, 31], [7, 8, 13, 22, 31], [7, 8, 13, 25, 31], [7, 8, 13, 26, 31], [7, 8, 13, 28, 31], [7, 8, 14, 16, 31], [7, 8, 14, 19, 31], [7, 8, 14, 21, 31], [7, 8, 14, 22, 31], [7, 8, 14, 25, 31], [7, 8, 14, 26, 31], [7, 8, 14, 28, 31], [7, 11, 13, 14, 16], [7, 11, 13, 14, 19], [7, 11, 13, 14, 21], [7, 11, 13, 14, 22], [7, 11, 13, 14, 25], [7, 11, 13, 14, 26], [7, 11, 13, 14, 28], [7, 11, 13, 16, 19], [7, 11, 13, 16, 21], [7, 11, 13, 16, 22], [7, 11, 13, 16, 25], [7, 11, 13, 16, 26], [7, 11, 13, 16, 28], [7, 11, 13, 16, 31], [7, 11, 13, 19, 21], [7, 11, 13, 19, 22], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26]]
def bits3_0 := refs25 64 11 0x7e0c0001050000820011c10000208000104000101010101028002c1c00020a0000000000020000000209
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p3_0 : Segment leftIds iso32790 (grid leftK3 subR3_0) bits3_0 := by decide +kernel
def subR3_1 : List (List N) := [[7, 11, 13, 19, 28], [7, 11, 13, 19, 31], [7, 11, 13, 21, 22], [7, 11, 13, 21, 25], [7, 11, 13, 21, 26], [7, 11, 13, 21, 28], [7, 11, 13, 21, 31], [7, 11, 13, 22, 25], [7, 11, 13, 22, 26], [7, 11, 13, 22, 28], [7, 11, 13, 22, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 28], [7, 11, 13, 25, 31], [7, 11, 13, 26, 28], [7, 11, 13, 26, 31], [7, 11, 13, 28, 31], [7, 11, 14, 16, 19], [7, 11, 14, 16, 21], [7, 11, 14, 16, 22], [7, 11, 14, 16, 25], [7, 11, 14, 16, 26], [7, 11, 14, 16, 28], [7, 11, 14, 16, 31], [7, 11, 14, 19, 21], [7, 11, 14, 19, 22], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 28], [7, 11, 14, 19, 31], [7, 11, 14, 21, 22], [7, 11, 14, 21, 25], [7, 11, 14, 21, 26], [7, 11, 14, 21, 28], [7, 11, 14, 21, 31], [7, 11, 14, 22, 25], [7, 11, 14, 22, 26], [7, 11, 14, 22, 28], [7, 11, 14, 22, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 28], [7, 11, 14, 25, 31], [7, 11, 14, 26, 28], [7, 11, 14, 26, 31], [7, 11, 14, 28, 31], [7, 11, 16, 19, 31], [7, 11, 16, 21, 31], [7, 11, 16, 22, 31], [7, 11, 16, 25, 31], [7, 11, 16, 26, 31], [7, 11, 16, 28, 31], [7, 11, 19, 21, 31], [7, 11, 19, 22, 31], [7, 11, 19, 25, 31], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 22, 31], [7, 11, 21, 25, 31], [7, 11, 21, 26, 31], [7, 11, 21, 28, 31], [7, 11, 22, 25, 31], [7, 11, 22, 26, 31], [7, 11, 22, 28, 31], [7, 11, 25, 26, 31]]
def bits3_1 := refs25 64 8 0x10101010100000300014100400000004080001060000898000424000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p3_1 : Segment leftIds iso32790 (grid leftK3 subR3_1) bits3_1 := by decide +kernel
def subR3_2 : List (List N) := [[7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 14, 16, 19], [7, 13, 14, 16, 21], [7, 13, 14, 16, 22], [7, 13, 14, 16, 25], [7, 13, 14, 16, 26], [7, 13, 14, 16, 28], [7, 13, 14, 16, 31], [7, 13, 14, 19, 21], [7, 13, 14, 19, 22], [7, 13, 14, 19, 25], [7, 13, 14, 19, 26], [7, 13, 14, 19, 28], [7, 13, 14, 19, 31], [7, 13, 14, 21, 22], [7, 13, 14, 21, 25], [7, 13, 14, 21, 26], [7, 13, 14, 21, 28], [7, 13, 14, 21, 31], [7, 13, 14, 22, 25], [7, 13, 14, 22, 26], [7, 13, 14, 22, 28], [7, 13, 14, 22, 31], [7, 13, 14, 25, 26], [7, 13, 14, 25, 28], [7, 13, 14, 25, 31], [7, 13, 14, 26, 28], [7, 13, 14, 26, 31], [7, 13, 14, 28, 31], [7, 13, 16, 19, 31], [7, 13, 16, 21, 31], [7, 13, 16, 22, 31], [7, 13, 16, 25, 31], [7, 13, 16, 26, 31], [7, 13, 16, 28, 31], [7, 13, 19, 21, 31], [7, 13, 19, 22, 31], [7, 13, 19, 25, 31], [7, 13, 19, 26, 31], [7, 13, 19, 28, 31], [7, 13, 21, 22, 31], [7, 13, 21, 25, 31], [7, 13, 21, 26, 31], [7, 13, 21, 28, 31], [7, 13, 22, 25, 31], [7, 13, 22, 26, 31], [7, 13, 22, 28, 31], [7, 13, 25, 26, 31], [7, 13, 25, 28, 31], [7, 13, 26, 28, 31], [7, 14, 16, 19, 31], [7, 14, 16, 21, 31], [7, 14, 16, 22, 31], [7, 14, 16, 25, 31], [7, 14, 16, 26, 31], [7, 14, 16, 28, 31], [7, 14, 19, 21, 31], [7, 14, 19, 22, 31], [7, 14, 19, 25, 31], [7, 14, 19, 26, 31], [7, 14, 19, 28, 31], [7, 14, 21, 22, 31], [7, 14, 21, 25, 31]]
def bits3_2 := refs25 64 6 0x2000108000089800042400020802020000000000020000000200020202020211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p3_2 : Segment leftIds iso32790 (grid leftK3 subR3_2) bits3_2 := by decide +kernel
def subR3_3 : List (List N) := [[7, 14, 21, 26, 31], [7, 14, 21, 28, 31], [7, 14, 22, 25, 31], [7, 14, 22, 26, 31], [7, 14, 22, 28, 31], [7, 14, 25, 26, 31], [7, 14, 25, 28, 31], [7, 14, 26, 28, 31], [8, 11, 13, 14, 16], [8, 11, 13, 14, 19], [8, 11, 13, 14, 21], [8, 11, 13, 14, 22], [8, 11, 13, 14, 25], [8, 11, 13, 14, 26], [8, 11, 13, 14, 28], [8, 11, 13, 14, 31], [8, 11, 13, 16, 31], [8, 11, 13, 19, 31], [8, 11, 13, 21, 31], [8, 11, 13, 22, 31], [8, 11, 13, 25, 31], [8, 11, 13, 26, 31], [8, 11, 13, 28, 31], [8, 11, 14, 16, 31], [8, 11, 14, 19, 31], [8, 11, 14, 21, 31], [8, 11, 14, 22, 31], [8, 11, 14, 25, 31], [8, 11, 14, 26, 31], [8, 11, 14, 28, 31], [8, 13, 14, 16, 31], [8, 13, 14, 19, 31], [8, 13, 14, 21, 31], [8, 13, 14, 22, 31], [8, 13, 14, 25, 31], [8, 13, 14, 26, 31], [8, 13, 14, 28, 31], [11, 13, 14, 16, 19], [11, 13, 14, 16, 21], [11, 13, 14, 16, 22], [11, 13, 14, 16, 25], [11, 13, 14, 16, 26], [11, 13, 14, 16, 28], [11, 13, 14, 16, 31], [11, 13, 14, 19, 21], [11, 13, 14, 19, 22], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 28], [11, 13, 14, 19, 31], [11, 13, 14, 21, 22], [11, 13, 14, 21, 25], [11, 13, 14, 21, 26], [11, 13, 14, 21, 28], [11, 13, 14, 21, 31], [11, 13, 14, 22, 25], [11, 13, 14, 22, 26], [11, 13, 14, 22, 28], [11, 13, 14, 22, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 28], [11, 13, 14, 25, 31], [11, 13, 14, 26, 28], [11, 13, 14, 26, 31]]
def bits3_3 := refs25 64 8 0x10101800dc1000020e000b0e000c82800080400320a00000002000002000002020202020000000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p3_3 : Segment leftIds iso32790 (grid leftK3 subR3_3) bits3_3 := by decide +kernel
def subR3_4 : List (List N) := [[11, 13, 14, 28, 31], [11, 13, 16, 19, 31], [11, 13, 16, 21, 31], [11, 13, 16, 22, 31], [11, 13, 16, 25, 31], [11, 13, 16, 26, 31], [11, 13, 16, 28, 31], [11, 13, 19, 21, 31], [11, 13, 19, 22, 31], [11, 13, 19, 25, 31], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 22, 31], [11, 13, 21, 25, 31], [11, 13, 21, 26, 31], [11, 13, 21, 28, 31], [11, 13, 22, 25, 31], [11, 13, 22, 26, 31], [11, 13, 22, 28, 31], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 31], [11, 14, 16, 21, 31], [11, 14, 16, 22, 31], [11, 14, 16, 25, 31], [11, 14, 16, 26, 31], [11, 14, 16, 28, 31], [11, 14, 19, 21, 31], [11, 14, 19, 22, 31], [11, 14, 19, 25, 31], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 22, 31], [11, 14, 21, 25, 31], [11, 14, 21, 26, 31], [11, 14, 21, 28, 31], [11, 14, 22, 25, 31], [11, 14, 22, 26, 31], [11, 14, 22, 28, 31], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [13, 14, 16, 19, 31], [13, 14, 16, 21, 31], [13, 14, 16, 22, 31], [13, 14, 16, 25, 31], [13, 14, 16, 26, 31], [13, 14, 16, 28, 31], [13, 14, 19, 21, 31], [13, 14, 19, 22, 31], [13, 14, 19, 25, 31], [13, 14, 19, 26, 31], [13, 14, 19, 28, 31], [13, 14, 21, 22, 31], [13, 14, 21, 25, 31], [13, 14, 21, 26, 31], [13, 14, 21, 28, 31], [13, 14, 22, 25, 31], [13, 14, 22, 26, 31], [13, 14, 22, 28, 31], [13, 14, 25, 26, 31], [13, 14, 25, 28, 31], [13, 14, 26, 28, 31]]
def bits3_4 := refs25 64 10 0x320a020000168400000080008000018000212000104010000000000028000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p3_4 : Segment leftIds iso32790 (grid leftK3 subR3_4) bits3_4 := by decide +kernel
def clues3 := bits3_0 ++ bits3_1 ++ bits3_2 ++ bits3_3 ++ bits3_4
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece3 : Segment leftIds iso32790 (grid leftK3 rightK) clues3 := by
  have eq : rightK = subR3_0 ++ subR3_1 ++ subR3_2 ++ subR3_3 ++ subR3_4 := by decide +kernel
  rw [eq]
  exact (joinRight (joinRight (joinRight (joinRight p3_0 p3_1 rfl) p3_2 rfl) p3_3 rfl) p3_4 rfl)
def subR4_0 : List (List N) := [[7, 8, 11, 13, 14], [7, 8, 11, 13, 16], [7, 8, 11, 13, 19], [7, 8, 11, 13, 21], [7, 8, 11, 13, 22], [7, 8, 11, 13, 25], [7, 8, 11, 13, 26], [7, 8, 11, 13, 28], [7, 8, 11, 13, 31], [7, 8, 11, 14, 16], [7, 8, 11, 14, 19], [7, 8, 11, 14, 21], [7, 8, 11, 14, 22], [7, 8, 11, 14, 25], [7, 8, 11, 14, 26], [7, 8, 11, 14, 28], [7, 8, 11, 14, 31], [7, 8, 11, 16, 31], [7, 8, 11, 19, 31], [7, 8, 11, 21, 31], [7, 8, 11, 22, 31], [7, 8, 11, 25, 31], [7, 8, 11, 26, 31], [7, 8, 11, 28, 31], [7, 8, 13, 14, 16], [7, 8, 13, 14, 19], [7, 8, 13, 14, 21], [7, 8, 13, 14, 22], [7, 8, 13, 14, 25], [7, 8, 13, 14, 26], [7, 8, 13, 14, 28], [7, 8, 13, 14, 31], [7, 8, 13, 16, 31], [7, 8, 13, 19, 31], [7, 8, 13, 21, 31], [7, 8, 13, 22, 31], [7, 8, 13, 25, 31], [7, 8, 13, 26, 31], [7, 8, 13, 28, 31], [7, 8, 14, 16, 31], [7, 8, 14, 19, 31], [7, 8, 14, 21, 31], [7, 8, 14, 22, 31], [7, 8, 14, 25, 31], [7, 8, 14, 26, 31], [7, 8, 14, 28, 31], [7, 11, 13, 14, 16], [7, 11, 13, 14, 19], [7, 11, 13, 14, 21], [7, 11, 13, 14, 22], [7, 11, 13, 14, 25], [7, 11, 13, 14, 26], [7, 11, 13, 14, 28], [7, 11, 13, 16, 19], [7, 11, 13, 16, 21], [7, 11, 13, 16, 22], [7, 11, 13, 16, 25], [7, 11, 13, 16, 26], [7, 11, 13, 16, 28], [7, 11, 13, 16, 31], [7, 11, 13, 19, 21], [7, 11, 13, 19, 22], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26]]
def bits4_0 := refs25 64 7 0x16420005a1c0800000086810201010201010102020202020202038000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p4_0 : Segment leftIds iso32790 (grid leftK4 subR4_0) bits4_0 := by decide +kernel
def subR4_1 : List (List N) := [[7, 11, 13, 19, 28], [7, 11, 13, 19, 31], [7, 11, 13, 21, 22], [7, 11, 13, 21, 25], [7, 11, 13, 21, 26], [7, 11, 13, 21, 28], [7, 11, 13, 21, 31], [7, 11, 13, 22, 25], [7, 11, 13, 22, 26], [7, 11, 13, 22, 28], [7, 11, 13, 22, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 28], [7, 11, 13, 25, 31], [7, 11, 13, 26, 28], [7, 11, 13, 26, 31], [7, 11, 13, 28, 31], [7, 11, 14, 16, 19], [7, 11, 14, 16, 21], [7, 11, 14, 16, 22], [7, 11, 14, 16, 25], [7, 11, 14, 16, 26], [7, 11, 14, 16, 28], [7, 11, 14, 16, 31], [7, 11, 14, 19, 21], [7, 11, 14, 19, 22], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 28], [7, 11, 14, 19, 31], [7, 11, 14, 21, 22], [7, 11, 14, 21, 25], [7, 11, 14, 21, 26], [7, 11, 14, 21, 28], [7, 11, 14, 21, 31], [7, 11, 14, 22, 25], [7, 11, 14, 22, 26], [7, 11, 14, 22, 28], [7, 11, 14, 22, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 28], [7, 11, 14, 25, 31], [7, 11, 14, 26, 28], [7, 11, 14, 26, 31], [7, 11, 14, 28, 31], [7, 11, 16, 19, 31], [7, 11, 16, 21, 31], [7, 11, 16, 22, 31], [7, 11, 16, 25, 31], [7, 11, 16, 26, 31], [7, 11, 16, 28, 31], [7, 11, 19, 21, 31], [7, 11, 19, 22, 31], [7, 11, 19, 25, 31], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 22, 31], [7, 11, 21, 25, 31], [7, 11, 21, 26, 31], [7, 11, 21, 28, 31], [7, 11, 22, 25, 31], [7, 11, 22, 26, 31], [7, 11, 22, 28, 31], [7, 11, 25, 26, 31]]
def bits4_1 := refs25 64 9 0x430b0002840006c201000000904040204020202040404040000420000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p4_1 : Segment leftIds iso32790 (grid leftK4 subR4_1) bits4_1 := by decide +kernel
def subR4_2 : List (List N) := [[7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 14, 16, 19], [7, 13, 14, 16, 21], [7, 13, 14, 16, 22], [7, 13, 14, 16, 25], [7, 13, 14, 16, 26], [7, 13, 14, 16, 28], [7, 13, 14, 16, 31], [7, 13, 14, 19, 21], [7, 13, 14, 19, 22], [7, 13, 14, 19, 25], [7, 13, 14, 19, 26], [7, 13, 14, 19, 28], [7, 13, 14, 19, 31], [7, 13, 14, 21, 22], [7, 13, 14, 21, 25], [7, 13, 14, 21, 26], [7, 13, 14, 21, 28], [7, 13, 14, 21, 31], [7, 13, 14, 22, 25], [7, 13, 14, 22, 26], [7, 13, 14, 22, 28], [7, 13, 14, 22, 31], [7, 13, 14, 25, 26], [7, 13, 14, 25, 28], [7, 13, 14, 25, 31], [7, 13, 14, 26, 28], [7, 13, 14, 26, 31], [7, 13, 14, 28, 31], [7, 13, 16, 19, 31], [7, 13, 16, 21, 31], [7, 13, 16, 22, 31], [7, 13, 16, 25, 31], [7, 13, 16, 26, 31], [7, 13, 16, 28, 31], [7, 13, 19, 21, 31], [7, 13, 19, 22, 31], [7, 13, 19, 25, 31], [7, 13, 19, 26, 31], [7, 13, 19, 28, 31], [7, 13, 21, 22, 31], [7, 13, 21, 25, 31], [7, 13, 21, 26, 31], [7, 13, 21, 28, 31], [7, 13, 22, 25, 31], [7, 13, 22, 26, 31], [7, 13, 22, 28, 31], [7, 13, 25, 26, 31], [7, 13, 25, 28, 31], [7, 13, 26, 28, 31], [7, 14, 16, 19, 31], [7, 14, 16, 21, 31], [7, 14, 16, 22, 31], [7, 14, 16, 25, 31], [7, 14, 16, 26, 31], [7, 14, 16, 28, 31], [7, 14, 19, 21, 31], [7, 14, 19, 22, 31], [7, 14, 19, 25, 31], [7, 14, 19, 26, 31], [7, 14, 19, 28, 31], [7, 14, 21, 22, 31], [7, 14, 21, 25, 31]]
def bits4_2 := refs25 64 9 0x490b0018868005c180006080804040403000082820202020101014000208080808080804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p4_2 : Segment leftIds iso32790 (grid leftK4 subR4_2) bits4_2 := by decide +kernel
def subR4_3 : List (List N) := [[7, 14, 21, 26, 31], [7, 14, 21, 28, 31], [7, 14, 22, 25, 31], [7, 14, 22, 26, 31], [7, 14, 22, 28, 31], [7, 14, 25, 26, 31], [7, 14, 25, 28, 31], [7, 14, 26, 28, 31], [8, 11, 13, 14, 16], [8, 11, 13, 14, 19], [8, 11, 13, 14, 21], [8, 11, 13, 14, 22], [8, 11, 13, 14, 25], [8, 11, 13, 14, 26], [8, 11, 13, 14, 28], [8, 11, 13, 14, 31], [8, 11, 13, 16, 31], [8, 11, 13, 19, 31], [8, 11, 13, 21, 31], [8, 11, 13, 22, 31], [8, 11, 13, 25, 31], [8, 11, 13, 26, 31], [8, 11, 13, 28, 31], [8, 11, 14, 16, 31], [8, 11, 14, 19, 31], [8, 11, 14, 21, 31], [8, 11, 14, 22, 31], [8, 11, 14, 25, 31], [8, 11, 14, 26, 31], [8, 11, 14, 28, 31], [8, 13, 14, 16, 31], [8, 13, 14, 19, 31], [8, 13, 14, 21, 31], [8, 13, 14, 22, 31], [8, 13, 14, 25, 31], [8, 13, 14, 26, 31], [8, 13, 14, 28, 31], [11, 13, 14, 16, 19], [11, 13, 14, 16, 21], [11, 13, 14, 16, 22], [11, 13, 14, 16, 25], [11, 13, 14, 16, 26], [11, 13, 14, 16, 28], [11, 13, 14, 16, 31], [11, 13, 14, 19, 21], [11, 13, 14, 19, 22], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 28], [11, 13, 14, 19, 31], [11, 13, 14, 21, 22], [11, 13, 14, 21, 25], [11, 13, 14, 21, 26], [11, 13, 14, 21, 28], [11, 13, 14, 21, 31], [11, 13, 14, 22, 25], [11, 13, 14, 22, 26], [11, 13, 14, 22, 28], [11, 13, 14, 22, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 28], [11, 13, 14, 25, 31], [11, 13, 14, 26, 28], [11, 13, 14, 26, 31]]
def bits4_3 := refs25 64 10 0x5210002509000f84000ac1000420a08000003820101004001e080408040404080808080408040b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p4_3 : Segment leftIds iso32790 (grid leftK4 subR4_3) bits4_3 := by decide +kernel
def subR4_4 : List (List N) := [[11, 13, 14, 28, 31], [11, 13, 16, 19, 31], [11, 13, 16, 21, 31], [11, 13, 16, 22, 31], [11, 13, 16, 25, 31], [11, 13, 16, 26, 31], [11, 13, 16, 28, 31], [11, 13, 19, 21, 31], [11, 13, 19, 22, 31], [11, 13, 19, 25, 31], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 22, 31], [11, 13, 21, 25, 31], [11, 13, 21, 26, 31], [11, 13, 21, 28, 31], [11, 13, 22, 25, 31], [11, 13, 22, 26, 31], [11, 13, 22, 28, 31], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 31], [11, 14, 16, 21, 31], [11, 14, 16, 22, 31], [11, 14, 16, 25, 31], [11, 14, 16, 26, 31], [11, 14, 16, 28, 31], [11, 14, 19, 21, 31], [11, 14, 19, 22, 31], [11, 14, 19, 25, 31], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 22, 31], [11, 14, 21, 25, 31], [11, 14, 21, 26, 31], [11, 14, 21, 28, 31], [11, 14, 22, 25, 31], [11, 14, 22, 26, 31], [11, 14, 22, 28, 31], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [13, 14, 16, 19, 31], [13, 14, 16, 21, 31], [13, 14, 16, 22, 31], [13, 14, 16, 25, 31], [13, 14, 16, 26, 31], [13, 14, 16, 28, 31], [13, 14, 19, 21, 31], [13, 14, 19, 22, 31], [13, 14, 19, 25, 31], [13, 14, 19, 26, 31], [13, 14, 19, 28, 31], [13, 14, 21, 22, 31], [13, 14, 21, 25, 31], [13, 14, 21, 26, 31], [13, 14, 21, 28, 31], [13, 14, 22, 25, 31], [13, 14, 22, 26, 31], [13, 14, 22, 28, 31], [13, 14, 25, 26, 31], [13, 14, 25, 28, 31], [13, 14, 26, 28, 31]]
def bits4_4 := refs25 64 11 0x101010200c0002120001040003828000c10100808080600010504040202018000424000208080808080804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p4_4 : Segment leftIds iso32790 (grid leftK4 subR4_4) bits4_4 := by decide +kernel
def clues4 := bits4_0 ++ bits4_1 ++ bits4_2 ++ bits4_3 ++ bits4_4
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece4 : Segment leftIds iso32790 (grid leftK4 rightK) clues4 := by
  have eq : rightK = subR4_0 ++ subR4_1 ++ subR4_2 ++ subR4_3 ++ subR4_4 := by decide +kernel
  rw [eq]
  exact (joinRight (joinRight (joinRight (joinRight p4_0 p4_1 rfl) p4_2 rfl) p4_3 rfl) p4_4 rfl)
def subR5_0 : List (List N) := [[7, 8, 11, 13, 14], [7, 8, 11, 13, 16], [7, 8, 11, 13, 19], [7, 8, 11, 13, 21], [7, 8, 11, 13, 22], [7, 8, 11, 13, 25], [7, 8, 11, 13, 26], [7, 8, 11, 13, 28], [7, 8, 11, 13, 31], [7, 8, 11, 14, 16], [7, 8, 11, 14, 19], [7, 8, 11, 14, 21], [7, 8, 11, 14, 22], [7, 8, 11, 14, 25], [7, 8, 11, 14, 26], [7, 8, 11, 14, 28], [7, 8, 11, 14, 31], [7, 8, 11, 16, 31], [7, 8, 11, 19, 31], [7, 8, 11, 21, 31], [7, 8, 11, 22, 31], [7, 8, 11, 25, 31], [7, 8, 11, 26, 31], [7, 8, 11, 28, 31], [7, 8, 13, 14, 16], [7, 8, 13, 14, 19], [7, 8, 13, 14, 21], [7, 8, 13, 14, 22], [7, 8, 13, 14, 25], [7, 8, 13, 14, 26], [7, 8, 13, 14, 28], [7, 8, 13, 14, 31], [7, 8, 13, 16, 31], [7, 8, 13, 19, 31], [7, 8, 13, 21, 31], [7, 8, 13, 22, 31], [7, 8, 13, 25, 31], [7, 8, 13, 26, 31], [7, 8, 13, 28, 31], [7, 8, 14, 16, 31], [7, 8, 14, 19, 31], [7, 8, 14, 21, 31], [7, 8, 14, 22, 31], [7, 8, 14, 25, 31], [7, 8, 14, 26, 31], [7, 8, 14, 28, 31], [7, 11, 13, 14, 16], [7, 11, 13, 14, 19], [7, 11, 13, 14, 21], [7, 11, 13, 14, 22], [7, 11, 13, 14, 25], [7, 11, 13, 14, 26], [7, 11, 13, 14, 28], [7, 11, 13, 16, 19], [7, 11, 13, 16, 21], [7, 11, 13, 16, 22], [7, 11, 13, 16, 25], [7, 11, 13, 16, 26], [7, 11, 13, 16, 28], [7, 11, 13, 16, 31], [7, 11, 13, 19, 21], [7, 11, 13, 19, 22], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26]]
def bits5_0 := refs25 64 6 0x5212001f0d000787018182818281818182828282828282838000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p5_0 : Segment leftIds iso32790 (grid leftK5 subR5_0) bits5_0 := by decide +kernel
def subR5_1 : List (List N) := [[7, 11, 13, 19, 28], [7, 11, 13, 19, 31], [7, 11, 13, 21, 22], [7, 11, 13, 21, 25], [7, 11, 13, 21, 26], [7, 11, 13, 21, 28], [7, 11, 13, 21, 31], [7, 11, 13, 22, 25], [7, 11, 13, 22, 26], [7, 11, 13, 22, 28], [7, 11, 13, 22, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 28], [7, 11, 13, 25, 31], [7, 11, 13, 26, 28], [7, 11, 13, 26, 31], [7, 11, 13, 28, 31], [7, 11, 14, 16, 19], [7, 11, 14, 16, 21], [7, 11, 14, 16, 22], [7, 11, 14, 16, 25], [7, 11, 14, 16, 26], [7, 11, 14, 16, 28], [7, 11, 14, 16, 31], [7, 11, 14, 19, 21], [7, 11, 14, 19, 22], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 28], [7, 11, 14, 19, 31], [7, 11, 14, 21, 22], [7, 11, 14, 21, 25], [7, 11, 14, 21, 26], [7, 11, 14, 21, 28], [7, 11, 14, 21, 31], [7, 11, 14, 22, 25], [7, 11, 14, 22, 26], [7, 11, 14, 22, 28], [7, 11, 14, 22, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 28], [7, 11, 14, 25, 31], [7, 11, 14, 26, 28], [7, 11, 14, 26, 31], [7, 11, 14, 28, 31], [7, 11, 16, 19, 31], [7, 11, 16, 21, 31], [7, 11, 16, 22, 31], [7, 11, 16, 25, 31], [7, 11, 16, 26, 31], [7, 11, 16, 28, 31], [7, 11, 19, 21, 31], [7, 11, 19, 22, 31], [7, 11, 19, 25, 31], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 22, 31], [7, 11, 21, 25, 31], [7, 11, 21, 26, 31], [7, 11, 21, 28, 31], [7, 11, 22, 25, 31], [7, 11, 22, 26, 31], [7, 11, 22, 28, 31], [7, 11, 25, 26, 31]]
def bits5_1 := refs25 64 9 0x106000082001341000020e00010900008201818282828282818000208060a0a0a06060606060a060a0b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p5_1 : Segment leftIds iso32790 (grid leftK5 subR5_1) bits5_1 := by decide +kernel
def subR5_2 : List (List N) := [[7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 14, 16, 19], [7, 13, 14, 16, 21], [7, 13, 14, 16, 22], [7, 13, 14, 16, 25], [7, 13, 14, 16, 26], [7, 13, 14, 16, 28], [7, 13, 14, 16, 31], [7, 13, 14, 19, 21], [7, 13, 14, 19, 22], [7, 13, 14, 19, 25], [7, 13, 14, 19, 26], [7, 13, 14, 19, 28], [7, 13, 14, 19, 31], [7, 13, 14, 21, 22], [7, 13, 14, 21, 25], [7, 13, 14, 21, 26], [7, 13, 14, 21, 28], [7, 13, 14, 21, 31], [7, 13, 14, 22, 25], [7, 13, 14, 22, 26], [7, 13, 14, 22, 28], [7, 13, 14, 22, 31], [7, 13, 14, 25, 26], [7, 13, 14, 25, 28], [7, 13, 14, 25, 31], [7, 13, 14, 26, 28], [7, 13, 14, 26, 31], [7, 13, 14, 28, 31], [7, 13, 16, 19, 31], [7, 13, 16, 21, 31], [7, 13, 16, 22, 31], [7, 13, 16, 25, 31], [7, 13, 16, 26, 31], [7, 13, 16, 28, 31], [7, 13, 19, 21, 31], [7, 13, 19, 22, 31], [7, 13, 19, 25, 31], [7, 13, 19, 26, 31], [7, 13, 19, 28, 31], [7, 13, 21, 22, 31], [7, 13, 21, 25, 31], [7, 13, 21, 26, 31], [7, 13, 21, 28, 31], [7, 13, 22, 25, 31], [7, 13, 22, 26, 31], [7, 13, 22, 28, 31], [7, 13, 25, 26, 31], [7, 13, 25, 28, 31], [7, 13, 26, 28, 31], [7, 14, 16, 19, 31], [7, 14, 16, 21, 31], [7, 14, 16, 22, 31], [7, 14, 16, 25, 31], [7, 14, 16, 26, 31], [7, 14, 16, 28, 31], [7, 14, 19, 21, 31], [7, 14, 19, 22, 31], [7, 14, 19, 25, 31], [7, 14, 19, 26, 31], [7, 14, 19, 28, 31], [7, 14, 21, 22, 31], [7, 14, 21, 25, 31]]
def bits5_2 := refs25 64 11 0x182818182818140032080a06010014850009c100c0c02000109000082028282818181818181c0002080a0a0a0a0a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p5_2 : Segment leftIds iso32790 (grid leftK5 subR5_2) bits5_2 := by decide +kernel
def subR5_3 : List (List N) := [[7, 14, 21, 26, 31], [7, 14, 21, 28, 31], [7, 14, 22, 25, 31], [7, 14, 22, 26, 31], [7, 14, 22, 28, 31], [7, 14, 25, 26, 31], [7, 14, 25, 28, 31], [7, 14, 26, 28, 31], [8, 11, 13, 14, 16], [8, 11, 13, 14, 19], [8, 11, 13, 14, 21], [8, 11, 13, 14, 22], [8, 11, 13, 14, 25], [8, 11, 13, 14, 26], [8, 11, 13, 14, 28], [8, 11, 13, 14, 31], [8, 11, 13, 16, 31], [8, 11, 13, 19, 31], [8, 11, 13, 21, 31], [8, 11, 13, 22, 31], [8, 11, 13, 25, 31], [8, 11, 13, 26, 31], [8, 11, 13, 28, 31], [8, 11, 14, 16, 31], [8, 11, 14, 19, 31], [8, 11, 14, 21, 31], [8, 11, 14, 22, 31], [8, 11, 14, 25, 31], [8, 11, 14, 26, 31], [8, 11, 14, 28, 31], [8, 13, 14, 16, 31], [8, 13, 14, 19, 31], [8, 13, 14, 21, 31], [8, 13, 14, 22, 31], [8, 13, 14, 25, 31], [8, 13, 14, 26, 31], [8, 13, 14, 28, 31], [11, 13, 14, 16, 19], [11, 13, 14, 16, 21], [11, 13, 14, 16, 22], [11, 13, 14, 16, 25], [11, 13, 14, 16, 26], [11, 13, 14, 16, 28], [11, 13, 14, 16, 31], [11, 13, 14, 19, 21], [11, 13, 14, 19, 22], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 28], [11, 13, 14, 19, 31], [11, 13, 14, 21, 22], [11, 13, 14, 21, 25], [11, 13, 14, 21, 26], [11, 13, 14, 21, 28], [11, 13, 14, 21, 31], [11, 13, 14, 22, 25], [11, 13, 14, 22, 26], [11, 13, 14, 22, 28], [11, 13, 14, 22, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 28], [11, 13, 14, 25, 31], [11, 13, 14, 26, 28], [11, 13, 14, 26, 31]]
def bits5_3 := refs25 64 10 0x1400000f0e001585028280400020a000105000c82018181818281814000a080a0a0606060a0a06
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p5_3 : Segment leftIds iso32790 (grid leftK5 subR5_3) bits5_3 := by decide +kernel
def subR5_4 : List (List N) := [[11, 13, 14, 28, 31], [11, 13, 16, 19, 31], [11, 13, 16, 21, 31], [11, 13, 16, 22, 31], [11, 13, 16, 25, 31], [11, 13, 16, 26, 31], [11, 13, 16, 28, 31], [11, 13, 19, 21, 31], [11, 13, 19, 22, 31], [11, 13, 19, 25, 31], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 22, 31], [11, 13, 21, 25, 31], [11, 13, 21, 26, 31], [11, 13, 21, 28, 31], [11, 13, 22, 25, 31], [11, 13, 22, 26, 31], [11, 13, 22, 28, 31], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 31], [11, 14, 16, 21, 31], [11, 14, 16, 22, 31], [11, 14, 16, 25, 31], [11, 14, 16, 26, 31], [11, 14, 16, 28, 31], [11, 14, 19, 21, 31], [11, 14, 19, 22, 31], [11, 14, 19, 25, 31], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 22, 31], [11, 14, 21, 25, 31], [11, 14, 21, 26, 31], [11, 14, 21, 28, 31], [11, 14, 22, 25, 31], [11, 14, 22, 26, 31], [11, 14, 22, 28, 31], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [13, 14, 16, 19, 31], [13, 14, 16, 21, 31], [13, 14, 16, 22, 31], [13, 14, 16, 25, 31], [13, 14, 16, 26, 31], [13, 14, 16, 28, 31], [13, 14, 19, 21, 31], [13, 14, 19, 22, 31], [13, 14, 19, 25, 31], [13, 14, 19, 26, 31], [13, 14, 19, 28, 31], [13, 14, 21, 22, 31], [13, 14, 21, 25, 31], [13, 14, 21, 26, 31], [13, 14, 21, 28, 31], [13, 14, 22, 25, 31], [13, 14, 22, 26, 31], [13, 14, 22, 28, 31], [13, 14, 25, 26, 31], [13, 14, 25, 28, 31], [13, 14, 26, 28, 31]]
def bits5_4 := refs25 64 10 0xc0c02000109000082000f4140002120001040505008006c100002080a06060a0a0a06060606060a060a0d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p5_4 : Segment leftIds iso32790 (grid leftK5 subR5_4) bits5_4 := by decide +kernel
def clues5 := bits5_0 ++ bits5_1 ++ bits5_2 ++ bits5_3 ++ bits5_4
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece5 : Segment leftIds iso32790 (grid leftK5 rightK) clues5 := by
  have eq : rightK = subR5_0 ++ subR5_1 ++ subR5_2 ++ subR5_3 ++ subR5_4 := by decide +kernel
  rw [eq]
  exact (joinRight (joinRight (joinRight (joinRight p5_0 p5_1 rfl) p5_2 rfl) p5_3 rfl) p5_4 rfl)
def subR6_0 : List (List N) := [[7, 8, 11, 13, 14], [7, 8, 11, 13, 16], [7, 8, 11, 13, 19], [7, 8, 11, 13, 21], [7, 8, 11, 13, 22], [7, 8, 11, 13, 25], [7, 8, 11, 13, 26], [7, 8, 11, 13, 28], [7, 8, 11, 13, 31], [7, 8, 11, 14, 16], [7, 8, 11, 14, 19], [7, 8, 11, 14, 21], [7, 8, 11, 14, 22], [7, 8, 11, 14, 25], [7, 8, 11, 14, 26], [7, 8, 11, 14, 28], [7, 8, 11, 14, 31], [7, 8, 11, 16, 31], [7, 8, 11, 19, 31], [7, 8, 11, 21, 31], [7, 8, 11, 22, 31], [7, 8, 11, 25, 31], [7, 8, 11, 26, 31], [7, 8, 11, 28, 31], [7, 8, 13, 14, 16], [7, 8, 13, 14, 19], [7, 8, 13, 14, 21], [7, 8, 13, 14, 22], [7, 8, 13, 14, 25], [7, 8, 13, 14, 26], [7, 8, 13, 14, 28], [7, 8, 13, 14, 31], [7, 8, 13, 16, 31], [7, 8, 13, 19, 31], [7, 8, 13, 21, 31], [7, 8, 13, 22, 31], [7, 8, 13, 25, 31], [7, 8, 13, 26, 31], [7, 8, 13, 28, 31], [7, 8, 14, 16, 31], [7, 8, 14, 19, 31], [7, 8, 14, 21, 31], [7, 8, 14, 22, 31], [7, 8, 14, 25, 31], [7, 8, 14, 26, 31], [7, 8, 14, 28, 31], [7, 11, 13, 14, 16], [7, 11, 13, 14, 19], [7, 11, 13, 14, 21], [7, 11, 13, 14, 22], [7, 11, 13, 14, 25], [7, 11, 13, 14, 26], [7, 11, 13, 14, 28], [7, 11, 13, 16, 19], [7, 11, 13, 16, 21], [7, 11, 13, 16, 22], [7, 11, 13, 16, 25], [7, 11, 13, 16, 26], [7, 11, 13, 16, 28], [7, 11, 13, 16, 31], [7, 11, 13, 19, 21], [7, 11, 13, 19, 22], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26]]
def bits6_0 := refs25 64 3 0x400b20c0000000000020000000200060400080200000a0808080a08080602020602020206060a060a06060600040004000000040804040804040436
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p6_0 : Segment leftIds iso32790 (grid leftK6 subR6_0) bits6_0 := by decide +kernel
def subR6_1 : List (List N) := [[7, 11, 13, 19, 28], [7, 11, 13, 19, 31], [7, 11, 13, 21, 22], [7, 11, 13, 21, 25], [7, 11, 13, 21, 26], [7, 11, 13, 21, 28], [7, 11, 13, 21, 31], [7, 11, 13, 22, 25], [7, 11, 13, 22, 26], [7, 11, 13, 22, 28], [7, 11, 13, 22, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 28], [7, 11, 13, 25, 31], [7, 11, 13, 26, 28], [7, 11, 13, 26, 31], [7, 11, 13, 28, 31], [7, 11, 14, 16, 19], [7, 11, 14, 16, 21], [7, 11, 14, 16, 22], [7, 11, 14, 16, 25], [7, 11, 14, 16, 26], [7, 11, 14, 16, 28], [7, 11, 14, 16, 31], [7, 11, 14, 19, 21], [7, 11, 14, 19, 22], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 28], [7, 11, 14, 19, 31], [7, 11, 14, 21, 22], [7, 11, 14, 21, 25], [7, 11, 14, 21, 26], [7, 11, 14, 21, 28], [7, 11, 14, 21, 31], [7, 11, 14, 22, 25], [7, 11, 14, 22, 26], [7, 11, 14, 22, 28], [7, 11, 14, 22, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 28], [7, 11, 14, 25, 31], [7, 11, 14, 26, 28], [7, 11, 14, 26, 31], [7, 11, 14, 28, 31], [7, 11, 16, 19, 31], [7, 11, 16, 21, 31], [7, 11, 16, 22, 31], [7, 11, 16, 25, 31], [7, 11, 16, 26, 31], [7, 11, 16, 28, 31], [7, 11, 19, 21, 31], [7, 11, 19, 22, 31], [7, 11, 19, 25, 31], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 22, 31], [7, 11, 21, 25, 31], [7, 11, 21, 26, 31], [7, 11, 21, 28, 31], [7, 11, 22, 25, 31], [7, 11, 22, 26, 31], [7, 11, 22, 28, 31], [7, 11, 25, 26, 31]]
def bits6_1 := refs25 64 7 0x20101008000000080000080000080808080800004c000e080804040404040500048200000201020101010202020280002080004040400000000000400040b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p6_1 : Segment leftIds iso32790 (grid leftK6 subR6_1) bits6_1 := by decide +kernel
def subR6_2 : List (List N) := [[7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 14, 16, 19], [7, 13, 14, 16, 21], [7, 13, 14, 16, 22], [7, 13, 14, 16, 25], [7, 13, 14, 16, 26], [7, 13, 14, 16, 28], [7, 13, 14, 16, 31], [7, 13, 14, 19, 21], [7, 13, 14, 19, 22], [7, 13, 14, 19, 25], [7, 13, 14, 19, 26], [7, 13, 14, 19, 28], [7, 13, 14, 19, 31], [7, 13, 14, 21, 22], [7, 13, 14, 21, 25], [7, 13, 14, 21, 26], [7, 13, 14, 21, 28], [7, 13, 14, 21, 31], [7, 13, 14, 22, 25], [7, 13, 14, 22, 26], [7, 13, 14, 22, 28], [7, 13, 14, 22, 31], [7, 13, 14, 25, 26], [7, 13, 14, 25, 28], [7, 13, 14, 25, 31], [7, 13, 14, 26, 28], [7, 13, 14, 26, 31], [7, 13, 14, 28, 31], [7, 13, 16, 19, 31], [7, 13, 16, 21, 31], [7, 13, 16, 22, 31], [7, 13, 16, 25, 31], [7, 13, 16, 26, 31], [7, 13, 16, 28, 31], [7, 13, 19, 21, 31], [7, 13, 19, 22, 31], [7, 13, 19, 25, 31], [7, 13, 19, 26, 31], [7, 13, 19, 28, 31], [7, 13, 21, 22, 31], [7, 13, 21, 25, 31], [7, 13, 21, 26, 31], [7, 13, 21, 28, 31], [7, 13, 22, 25, 31], [7, 13, 22, 26, 31], [7, 13, 22, 28, 31], [7, 13, 25, 26, 31], [7, 13, 25, 28, 31], [7, 13, 26, 28, 31], [7, 14, 16, 19, 31], [7, 14, 16, 21, 31], [7, 14, 16, 22, 31], [7, 14, 16, 25, 31], [7, 14, 16, 26, 31], [7, 14, 16, 28, 31], [7, 14, 19, 21, 31], [7, 14, 19, 22, 31], [7, 14, 19, 25, 31], [7, 14, 19, 26, 31], [7, 14, 19, 28, 31], [7, 14, 21, 22, 31], [7, 14, 21, 25, 31]]
def bits6_2 := refs25 64 7 0x18281818100014003208060606060a060500028201808081828281818182828280006080a0a08080808080a0808080a080602020606060602020602020219
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p6_2 : Segment leftIds iso32790 (grid leftK6 subR6_2) bits6_2 := by decide +kernel
def subR6_3 : List (List N) := [[7, 14, 21, 26, 31], [7, 14, 21, 28, 31], [7, 14, 22, 25, 31], [7, 14, 22, 26, 31], [7, 14, 22, 28, 31], [7, 14, 25, 26, 31], [7, 14, 25, 28, 31], [7, 14, 26, 28, 31], [8, 11, 13, 14, 16], [8, 11, 13, 14, 19], [8, 11, 13, 14, 21], [8, 11, 13, 14, 22], [8, 11, 13, 14, 25], [8, 11, 13, 14, 26], [8, 11, 13, 14, 28], [8, 11, 13, 14, 31], [8, 11, 13, 16, 31], [8, 11, 13, 19, 31], [8, 11, 13, 21, 31], [8, 11, 13, 22, 31], [8, 11, 13, 25, 31], [8, 11, 13, 26, 31], [8, 11, 13, 28, 31], [8, 11, 14, 16, 31], [8, 11, 14, 19, 31], [8, 11, 14, 21, 31], [8, 11, 14, 22, 31], [8, 11, 14, 25, 31], [8, 11, 14, 26, 31], [8, 11, 14, 28, 31], [8, 13, 14, 16, 31], [8, 13, 14, 19, 31], [8, 13, 14, 21, 31], [8, 13, 14, 22, 31], [8, 13, 14, 25, 31], [8, 13, 14, 26, 31], [8, 13, 14, 28, 31], [11, 13, 14, 16, 19], [11, 13, 14, 16, 21], [11, 13, 14, 16, 22], [11, 13, 14, 16, 25], [11, 13, 14, 16, 26], [11, 13, 14, 16, 28], [11, 13, 14, 16, 31], [11, 13, 14, 19, 21], [11, 13, 14, 19, 22], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 28], [11, 13, 14, 19, 31], [11, 13, 14, 21, 22], [11, 13, 14, 21, 25], [11, 13, 14, 21, 26], [11, 13, 14, 21, 28], [11, 13, 14, 21, 31], [11, 13, 14, 22, 25], [11, 13, 14, 22, 26], [11, 13, 14, 22, 28], [11, 13, 14, 22, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 28], [11, 13, 14, 25, 31], [11, 13, 14, 26, 28], [11, 13, 14, 26, 31]]
def bits6_3 := refs25 64 3 0x20282028202028282000520e0408000200080a0808020602020600000400040000060400080200060a060a060606080404080404040200000002002e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p6_3 : Segment leftIds iso32790 (grid leftK6 subR6_3) bits6_3 := by decide +kernel
def subR6_4 : List (List N) := [[11, 13, 14, 28, 31], [11, 13, 16, 19, 31], [11, 13, 16, 21, 31], [11, 13, 16, 22, 31], [11, 13, 16, 25, 31], [11, 13, 16, 26, 31], [11, 13, 16, 28, 31], [11, 13, 19, 21, 31], [11, 13, 19, 22, 31], [11, 13, 19, 25, 31], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 22, 31], [11, 13, 21, 25, 31], [11, 13, 21, 26, 31], [11, 13, 21, 28, 31], [11, 13, 22, 25, 31], [11, 13, 22, 26, 31], [11, 13, 22, 28, 31], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 31], [11, 14, 16, 21, 31], [11, 14, 16, 22, 31], [11, 14, 16, 25, 31], [11, 14, 16, 26, 31], [11, 14, 16, 28, 31], [11, 14, 19, 21, 31], [11, 14, 19, 22, 31], [11, 14, 19, 25, 31], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 22, 31], [11, 14, 21, 25, 31], [11, 14, 21, 26, 31], [11, 14, 21, 28, 31], [11, 14, 22, 25, 31], [11, 14, 22, 26, 31], [11, 14, 22, 28, 31], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [13, 14, 16, 19, 31], [13, 14, 16, 21, 31], [13, 14, 16, 22, 31], [13, 14, 16, 25, 31], [13, 14, 16, 26, 31], [13, 14, 16, 28, 31], [13, 14, 19, 21, 31], [13, 14, 19, 22, 31], [13, 14, 19, 25, 31], [13, 14, 19, 26, 31], [13, 14, 19, 28, 31], [13, 14, 21, 22, 31], [13, 14, 21, 25, 31], [13, 14, 21, 26, 31], [13, 14, 21, 28, 31], [13, 14, 22, 25, 31], [13, 14, 22, 26, 31], [13, 14, 22, 28, 31], [13, 14, 25, 26, 31], [13, 14, 25, 28, 31], [13, 14, 26, 28, 31]]
def bits6_4 := refs25 64 5 0x8040400020002000002020202000000000002000000020006180001820181820101020202020101020101010380002080a06060a0a0a06060606060a060a0d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p6_4 : Segment leftIds iso32790 (grid leftK6 subR6_4) bits6_4 := by decide +kernel
def clues6 := bits6_0 ++ bits6_1 ++ bits6_2 ++ bits6_3 ++ bits6_4
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece6 : Segment leftIds iso32790 (grid leftK6 rightK) clues6 := by
  have eq : rightK = subR6_0 ++ subR6_1 ++ subR6_2 ++ subR6_3 ++ subR6_4 := by decide +kernel
  rw [eq]
  exact (joinRight (joinRight (joinRight (joinRight p6_0 p6_1 rfl) p6_2 rfl) p6_3 rfl) p6_4 rfl)
def subR7_0 : List (List N) := [[7, 8, 11, 13, 14], [7, 8, 11, 13, 16], [7, 8, 11, 13, 19], [7, 8, 11, 13, 21], [7, 8, 11, 13, 22], [7, 8, 11, 13, 25], [7, 8, 11, 13, 26], [7, 8, 11, 13, 28], [7, 8, 11, 13, 31], [7, 8, 11, 14, 16], [7, 8, 11, 14, 19], [7, 8, 11, 14, 21], [7, 8, 11, 14, 22], [7, 8, 11, 14, 25], [7, 8, 11, 14, 26], [7, 8, 11, 14, 28], [7, 8, 11, 14, 31], [7, 8, 11, 16, 31], [7, 8, 11, 19, 31], [7, 8, 11, 21, 31], [7, 8, 11, 22, 31], [7, 8, 11, 25, 31], [7, 8, 11, 26, 31], [7, 8, 11, 28, 31], [7, 8, 13, 14, 16], [7, 8, 13, 14, 19], [7, 8, 13, 14, 21], [7, 8, 13, 14, 22], [7, 8, 13, 14, 25], [7, 8, 13, 14, 26], [7, 8, 13, 14, 28], [7, 8, 13, 14, 31], [7, 8, 13, 16, 31], [7, 8, 13, 19, 31], [7, 8, 13, 21, 31], [7, 8, 13, 22, 31], [7, 8, 13, 25, 31], [7, 8, 13, 26, 31], [7, 8, 13, 28, 31], [7, 8, 14, 16, 31], [7, 8, 14, 19, 31], [7, 8, 14, 21, 31], [7, 8, 14, 22, 31], [7, 8, 14, 25, 31], [7, 8, 14, 26, 31], [7, 8, 14, 28, 31], [7, 11, 13, 14, 16], [7, 11, 13, 14, 19], [7, 11, 13, 14, 21], [7, 11, 13, 14, 22], [7, 11, 13, 14, 25], [7, 11, 13, 14, 26], [7, 11, 13, 14, 28], [7, 11, 13, 16, 19], [7, 11, 13, 16, 21], [7, 11, 13, 16, 22], [7, 11, 13, 16, 25], [7, 11, 13, 16, 26], [7, 11, 13, 16, 28], [7, 11, 13, 16, 31], [7, 11, 13, 19, 21], [7, 11, 13, 19, 22], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26]]
def bits7_0 := refs25 64 3 0x400b20c0000000000020000000200060400080200000a0808080a08080602020602020206060a060a06060600040004000000040804040804040436
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p7_0 : Segment leftIds iso32790 (grid leftK7 subR7_0) bits7_0 := by decide +kernel
def subR7_1 : List (List N) := [[7, 11, 13, 19, 28], [7, 11, 13, 19, 31], [7, 11, 13, 21, 22], [7, 11, 13, 21, 25], [7, 11, 13, 21, 26], [7, 11, 13, 21, 28], [7, 11, 13, 21, 31], [7, 11, 13, 22, 25], [7, 11, 13, 22, 26], [7, 11, 13, 22, 28], [7, 11, 13, 22, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 28], [7, 11, 13, 25, 31], [7, 11, 13, 26, 28], [7, 11, 13, 26, 31], [7, 11, 13, 28, 31], [7, 11, 14, 16, 19], [7, 11, 14, 16, 21], [7, 11, 14, 16, 22], [7, 11, 14, 16, 25], [7, 11, 14, 16, 26], [7, 11, 14, 16, 28], [7, 11, 14, 16, 31], [7, 11, 14, 19, 21], [7, 11, 14, 19, 22], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 28], [7, 11, 14, 19, 31], [7, 11, 14, 21, 22], [7, 11, 14, 21, 25], [7, 11, 14, 21, 26], [7, 11, 14, 21, 28], [7, 11, 14, 21, 31], [7, 11, 14, 22, 25], [7, 11, 14, 22, 26], [7, 11, 14, 22, 28], [7, 11, 14, 22, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 28], [7, 11, 14, 25, 31], [7, 11, 14, 26, 28], [7, 11, 14, 26, 31], [7, 11, 14, 28, 31], [7, 11, 16, 19, 31], [7, 11, 16, 21, 31], [7, 11, 16, 22, 31], [7, 11, 16, 25, 31], [7, 11, 16, 26, 31], [7, 11, 16, 28, 31], [7, 11, 19, 21, 31], [7, 11, 19, 22, 31], [7, 11, 19, 25, 31], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 22, 31], [7, 11, 21, 25, 31], [7, 11, 21, 26, 31], [7, 11, 21, 28, 31], [7, 11, 22, 25, 31], [7, 11, 22, 26, 31], [7, 11, 22, 28, 31], [7, 11, 25, 26, 31]]
def bits7_1 := refs25 64 7 0x20101008000000080000080000080808080800004c000e080804040404040500048200000201020101010202020280002080004040400000000000400040b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p7_1 : Segment leftIds iso32790 (grid leftK7 subR7_1) bits7_1 := by decide +kernel
def subR7_2 : List (List N) := [[7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 14, 16, 19], [7, 13, 14, 16, 21], [7, 13, 14, 16, 22], [7, 13, 14, 16, 25], [7, 13, 14, 16, 26], [7, 13, 14, 16, 28], [7, 13, 14, 16, 31], [7, 13, 14, 19, 21], [7, 13, 14, 19, 22], [7, 13, 14, 19, 25], [7, 13, 14, 19, 26], [7, 13, 14, 19, 28], [7, 13, 14, 19, 31], [7, 13, 14, 21, 22], [7, 13, 14, 21, 25], [7, 13, 14, 21, 26], [7, 13, 14, 21, 28], [7, 13, 14, 21, 31], [7, 13, 14, 22, 25], [7, 13, 14, 22, 26], [7, 13, 14, 22, 28], [7, 13, 14, 22, 31], [7, 13, 14, 25, 26], [7, 13, 14, 25, 28], [7, 13, 14, 25, 31], [7, 13, 14, 26, 28], [7, 13, 14, 26, 31], [7, 13, 14, 28, 31], [7, 13, 16, 19, 31], [7, 13, 16, 21, 31], [7, 13, 16, 22, 31], [7, 13, 16, 25, 31], [7, 13, 16, 26, 31], [7, 13, 16, 28, 31], [7, 13, 19, 21, 31], [7, 13, 19, 22, 31], [7, 13, 19, 25, 31], [7, 13, 19, 26, 31], [7, 13, 19, 28, 31], [7, 13, 21, 22, 31], [7, 13, 21, 25, 31], [7, 13, 21, 26, 31], [7, 13, 21, 28, 31], [7, 13, 22, 25, 31], [7, 13, 22, 26, 31], [7, 13, 22, 28, 31], [7, 13, 25, 26, 31], [7, 13, 25, 28, 31], [7, 13, 26, 28, 31], [7, 14, 16, 19, 31], [7, 14, 16, 21, 31], [7, 14, 16, 22, 31], [7, 14, 16, 25, 31], [7, 14, 16, 26, 31], [7, 14, 16, 28, 31], [7, 14, 19, 21, 31], [7, 14, 19, 22, 31], [7, 14, 19, 25, 31], [7, 14, 19, 26, 31], [7, 14, 19, 28, 31], [7, 14, 21, 22, 31], [7, 14, 21, 25, 31]]
def bits7_2 := refs25 64 7 0x18281818100014003208060606060a060500028201808081828281818182828280006080a0a08080808080a0808080a080602020606060602020602020219
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p7_2 : Segment leftIds iso32790 (grid leftK7 subR7_2) bits7_2 := by decide +kernel
def subR7_3 : List (List N) := [[7, 14, 21, 26, 31], [7, 14, 21, 28, 31], [7, 14, 22, 25, 31], [7, 14, 22, 26, 31], [7, 14, 22, 28, 31], [7, 14, 25, 26, 31], [7, 14, 25, 28, 31], [7, 14, 26, 28, 31], [8, 11, 13, 14, 16], [8, 11, 13, 14, 19], [8, 11, 13, 14, 21], [8, 11, 13, 14, 22], [8, 11, 13, 14, 25], [8, 11, 13, 14, 26], [8, 11, 13, 14, 28], [8, 11, 13, 14, 31], [8, 11, 13, 16, 31], [8, 11, 13, 19, 31], [8, 11, 13, 21, 31], [8, 11, 13, 22, 31], [8, 11, 13, 25, 31], [8, 11, 13, 26, 31], [8, 11, 13, 28, 31], [8, 11, 14, 16, 31], [8, 11, 14, 19, 31], [8, 11, 14, 21, 31], [8, 11, 14, 22, 31], [8, 11, 14, 25, 31], [8, 11, 14, 26, 31], [8, 11, 14, 28, 31], [8, 13, 14, 16, 31], [8, 13, 14, 19, 31], [8, 13, 14, 21, 31], [8, 13, 14, 22, 31], [8, 13, 14, 25, 31], [8, 13, 14, 26, 31], [8, 13, 14, 28, 31], [11, 13, 14, 16, 19], [11, 13, 14, 16, 21], [11, 13, 14, 16, 22], [11, 13, 14, 16, 25], [11, 13, 14, 16, 26], [11, 13, 14, 16, 28], [11, 13, 14, 16, 31], [11, 13, 14, 19, 21], [11, 13, 14, 19, 22], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 28], [11, 13, 14, 19, 31], [11, 13, 14, 21, 22], [11, 13, 14, 21, 25], [11, 13, 14, 21, 26], [11, 13, 14, 21, 28], [11, 13, 14, 21, 31], [11, 13, 14, 22, 25], [11, 13, 14, 22, 26], [11, 13, 14, 22, 28], [11, 13, 14, 22, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 28], [11, 13, 14, 25, 31], [11, 13, 14, 26, 28], [11, 13, 14, 26, 31]]
def bits7_3 := refs25 64 3 0x20282028202028282000520e0408000200080a0808020602020600000400040000060400080200060a060a060606080404080404040200000002002e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p7_3 : Segment leftIds iso32790 (grid leftK7 subR7_3) bits7_3 := by decide +kernel
def subR7_4 : List (List N) := [[11, 13, 14, 28, 31], [11, 13, 16, 19, 31], [11, 13, 16, 21, 31], [11, 13, 16, 22, 31], [11, 13, 16, 25, 31], [11, 13, 16, 26, 31], [11, 13, 16, 28, 31], [11, 13, 19, 21, 31], [11, 13, 19, 22, 31], [11, 13, 19, 25, 31], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 22, 31], [11, 13, 21, 25, 31], [11, 13, 21, 26, 31], [11, 13, 21, 28, 31], [11, 13, 22, 25, 31], [11, 13, 22, 26, 31], [11, 13, 22, 28, 31], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 31], [11, 14, 16, 21, 31], [11, 14, 16, 22, 31], [11, 14, 16, 25, 31], [11, 14, 16, 26, 31], [11, 14, 16, 28, 31], [11, 14, 19, 21, 31], [11, 14, 19, 22, 31], [11, 14, 19, 25, 31], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 22, 31], [11, 14, 21, 25, 31], [11, 14, 21, 26, 31], [11, 14, 21, 28, 31], [11, 14, 22, 25, 31], [11, 14, 22, 26, 31], [11, 14, 22, 28, 31], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [13, 14, 16, 19, 31], [13, 14, 16, 21, 31], [13, 14, 16, 22, 31], [13, 14, 16, 25, 31], [13, 14, 16, 26, 31], [13, 14, 16, 28, 31], [13, 14, 19, 21, 31], [13, 14, 19, 22, 31], [13, 14, 19, 25, 31], [13, 14, 19, 26, 31], [13, 14, 19, 28, 31], [13, 14, 21, 22, 31], [13, 14, 21, 25, 31], [13, 14, 21, 26, 31], [13, 14, 21, 28, 31], [13, 14, 22, 25, 31], [13, 14, 22, 26, 31], [13, 14, 22, 28, 31], [13, 14, 25, 26, 31], [13, 14, 25, 28, 31], [13, 14, 26, 28, 31]]
def bits7_4 := refs25 64 5 0x8040400020002000002020202000000000002000000020006180001820181820101020202020101020101010380002080a06060a0a0a06060606060a060a0d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p7_4 : Segment leftIds iso32790 (grid leftK7 subR7_4) bits7_4 := by decide +kernel
def clues7 := bits7_0 ++ bits7_1 ++ bits7_2 ++ bits7_3 ++ bits7_4
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece7 : Segment leftIds iso32790 (grid leftK7 rightK) clues7 := by
  have eq : rightK = subR7_0 ++ subR7_1 ++ subR7_2 ++ subR7_3 ++ subR7_4 := by decide +kernel
  rw [eq]
  exact (joinRight (joinRight (joinRight (joinRight p7_0 p7_1 rfl) p7_2 rfl) p7_3 rfl) p7_4 rfl)
def subR8_0 : List (List N) := [[7, 8, 11, 13, 14], [7, 8, 11, 13, 16], [7, 8, 11, 13, 19], [7, 8, 11, 13, 21], [7, 8, 11, 13, 22], [7, 8, 11, 13, 25], [7, 8, 11, 13, 26], [7, 8, 11, 13, 28], [7, 8, 11, 13, 31], [7, 8, 11, 14, 16], [7, 8, 11, 14, 19], [7, 8, 11, 14, 21], [7, 8, 11, 14, 22], [7, 8, 11, 14, 25], [7, 8, 11, 14, 26], [7, 8, 11, 14, 28], [7, 8, 11, 14, 31], [7, 8, 11, 16, 31], [7, 8, 11, 19, 31], [7, 8, 11, 21, 31], [7, 8, 11, 22, 31], [7, 8, 11, 25, 31], [7, 8, 11, 26, 31], [7, 8, 11, 28, 31], [7, 8, 13, 14, 16], [7, 8, 13, 14, 19], [7, 8, 13, 14, 21], [7, 8, 13, 14, 22], [7, 8, 13, 14, 25], [7, 8, 13, 14, 26], [7, 8, 13, 14, 28], [7, 8, 13, 14, 31], [7, 8, 13, 16, 31], [7, 8, 13, 19, 31], [7, 8, 13, 21, 31], [7, 8, 13, 22, 31], [7, 8, 13, 25, 31], [7, 8, 13, 26, 31], [7, 8, 13, 28, 31], [7, 8, 14, 16, 31], [7, 8, 14, 19, 31], [7, 8, 14, 21, 31], [7, 8, 14, 22, 31], [7, 8, 14, 25, 31], [7, 8, 14, 26, 31], [7, 8, 14, 28, 31], [7, 11, 13, 14, 16], [7, 11, 13, 14, 19], [7, 11, 13, 14, 21], [7, 11, 13, 14, 22], [7, 11, 13, 14, 25], [7, 11, 13, 14, 26], [7, 11, 13, 14, 28], [7, 11, 13, 16, 19], [7, 11, 13, 16, 21], [7, 11, 13, 16, 22], [7, 11, 13, 16, 25], [7, 11, 13, 16, 26], [7, 11, 13, 16, 28], [7, 11, 13, 16, 31], [7, 11, 13, 19, 21], [7, 11, 13, 19, 22], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26]]
def bits8_0 := refs25 64 6 0x5212001f0d000787000001000100000001010101010101038000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p8_0 : Segment leftIds iso32790 (grid leftK8 subR8_0) bits8_0 := by decide +kernel
def subR8_1 : List (List N) := [[7, 11, 13, 19, 28], [7, 11, 13, 19, 31], [7, 11, 13, 21, 22], [7, 11, 13, 21, 25], [7, 11, 13, 21, 26], [7, 11, 13, 21, 28], [7, 11, 13, 21, 31], [7, 11, 13, 22, 25], [7, 11, 13, 22, 26], [7, 11, 13, 22, 28], [7, 11, 13, 22, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 28], [7, 11, 13, 25, 31], [7, 11, 13, 26, 28], [7, 11, 13, 26, 31], [7, 11, 13, 28, 31], [7, 11, 14, 16, 19], [7, 11, 14, 16, 21], [7, 11, 14, 16, 22], [7, 11, 14, 16, 25], [7, 11, 14, 16, 26], [7, 11, 14, 16, 28], [7, 11, 14, 16, 31], [7, 11, 14, 19, 21], [7, 11, 14, 19, 22], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 28], [7, 11, 14, 19, 31], [7, 11, 14, 21, 22], [7, 11, 14, 21, 25], [7, 11, 14, 21, 26], [7, 11, 14, 21, 28], [7, 11, 14, 21, 31], [7, 11, 14, 22, 25], [7, 11, 14, 22, 26], [7, 11, 14, 22, 28], [7, 11, 14, 22, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 28], [7, 11, 14, 25, 31], [7, 11, 14, 26, 28], [7, 11, 14, 26, 31], [7, 11, 14, 28, 31], [7, 11, 16, 19, 31], [7, 11, 16, 21, 31], [7, 11, 16, 22, 31], [7, 11, 16, 25, 31], [7, 11, 16, 26, 31], [7, 11, 16, 28, 31], [7, 11, 19, 21, 31], [7, 11, 19, 22, 31], [7, 11, 19, 25, 31], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 22, 31], [7, 11, 21, 25, 31], [7, 11, 21, 26, 31], [7, 11, 21, 28, 31], [7, 11, 22, 25, 31], [7, 11, 22, 26, 31], [7, 11, 22, 28, 31], [7, 11, 25, 26, 31]]
def bits8_1 := refs25 64 9 0x106000082001341000020e000109000082000001010101010180002080004040400000000000400040b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p8_1 : Segment leftIds iso32790 (grid leftK8 subR8_1) bits8_1 := by decide +kernel
def subR8_2 : List (List N) := [[7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 14, 16, 19], [7, 13, 14, 16, 21], [7, 13, 14, 16, 22], [7, 13, 14, 16, 25], [7, 13, 14, 16, 26], [7, 13, 14, 16, 28], [7, 13, 14, 16, 31], [7, 13, 14, 19, 21], [7, 13, 14, 19, 22], [7, 13, 14, 19, 25], [7, 13, 14, 19, 26], [7, 13, 14, 19, 28], [7, 13, 14, 19, 31], [7, 13, 14, 21, 22], [7, 13, 14, 21, 25], [7, 13, 14, 21, 26], [7, 13, 14, 21, 28], [7, 13, 14, 21, 31], [7, 13, 14, 22, 25], [7, 13, 14, 22, 26], [7, 13, 14, 22, 28], [7, 13, 14, 22, 31], [7, 13, 14, 25, 26], [7, 13, 14, 25, 28], [7, 13, 14, 25, 31], [7, 13, 14, 26, 28], [7, 13, 14, 26, 31], [7, 13, 14, 28, 31], [7, 13, 16, 19, 31], [7, 13, 16, 21, 31], [7, 13, 16, 22, 31], [7, 13, 16, 25, 31], [7, 13, 16, 26, 31], [7, 13, 16, 28, 31], [7, 13, 19, 21, 31], [7, 13, 19, 22, 31], [7, 13, 19, 25, 31], [7, 13, 19, 26, 31], [7, 13, 19, 28, 31], [7, 13, 21, 22, 31], [7, 13, 21, 25, 31], [7, 13, 21, 26, 31], [7, 13, 21, 28, 31], [7, 13, 22, 25, 31], [7, 13, 22, 26, 31], [7, 13, 22, 28, 31], [7, 13, 25, 26, 31], [7, 13, 25, 28, 31], [7, 13, 26, 28, 31], [7, 14, 16, 19, 31], [7, 14, 16, 21, 31], [7, 14, 16, 22, 31], [7, 14, 16, 25, 31], [7, 14, 16, 26, 31], [7, 14, 16, 28, 31], [7, 14, 19, 21, 31], [7, 14, 19, 22, 31], [7, 14, 19, 25, 31], [7, 14, 19, 26, 31], [7, 14, 19, 28, 31], [7, 14, 21, 22, 31], [7, 14, 21, 25, 31]]
def bits8_2 := refs25 64 11 0x1000001000140032080400010014850009c10000002000109000082010101000000000001c000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p8_2 : Segment leftIds iso32790 (grid leftK8 subR8_2) bits8_2 := by decide +kernel
def subR8_3 : List (List N) := [[7, 14, 21, 26, 31], [7, 14, 21, 28, 31], [7, 14, 22, 25, 31], [7, 14, 22, 26, 31], [7, 14, 22, 28, 31], [7, 14, 25, 26, 31], [7, 14, 25, 28, 31], [7, 14, 26, 28, 31], [8, 11, 13, 14, 16], [8, 11, 13, 14, 19], [8, 11, 13, 14, 21], [8, 11, 13, 14, 22], [8, 11, 13, 14, 25], [8, 11, 13, 14, 26], [8, 11, 13, 14, 28], [8, 11, 13, 14, 31], [8, 11, 13, 16, 31], [8, 11, 13, 19, 31], [8, 11, 13, 21, 31], [8, 11, 13, 22, 31], [8, 11, 13, 25, 31], [8, 11, 13, 26, 31], [8, 11, 13, 28, 31], [8, 11, 14, 16, 31], [8, 11, 14, 19, 31], [8, 11, 14, 21, 31], [8, 11, 14, 22, 31], [8, 11, 14, 25, 31], [8, 11, 14, 26, 31], [8, 11, 14, 28, 31], [8, 13, 14, 16, 31], [8, 13, 14, 19, 31], [8, 13, 14, 21, 31], [8, 13, 14, 22, 31], [8, 13, 14, 25, 31], [8, 13, 14, 26, 31], [8, 13, 14, 28, 31], [11, 13, 14, 16, 19], [11, 13, 14, 16, 21], [11, 13, 14, 16, 22], [11, 13, 14, 16, 25], [11, 13, 14, 16, 26], [11, 13, 14, 16, 28], [11, 13, 14, 16, 31], [11, 13, 14, 19, 21], [11, 13, 14, 19, 22], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 28], [11, 13, 14, 19, 31], [11, 13, 14, 21, 22], [11, 13, 14, 21, 25], [11, 13, 14, 21, 26], [11, 13, 14, 21, 28], [11, 13, 14, 21, 31], [11, 13, 14, 22, 25], [11, 13, 14, 22, 26], [11, 13, 14, 22, 28], [11, 13, 14, 22, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 28], [11, 13, 14, 25, 31], [11, 13, 14, 26, 28], [11, 13, 14, 26, 31]]
def bits8_3 := refs25 64 10 0x800000f0e001585010100400020a000105000c82000000000100014000a080404000000040406
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p8_3 : Segment leftIds iso32790 (grid leftK8 subR8_3) bits8_3 := by decide +kernel
def subR8_4 : List (List N) := [[11, 13, 14, 28, 31], [11, 13, 16, 19, 31], [11, 13, 16, 21, 31], [11, 13, 16, 22, 31], [11, 13, 16, 25, 31], [11, 13, 16, 26, 31], [11, 13, 16, 28, 31], [11, 13, 19, 21, 31], [11, 13, 19, 22, 31], [11, 13, 19, 25, 31], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 22, 31], [11, 13, 21, 25, 31], [11, 13, 21, 26, 31], [11, 13, 21, 28, 31], [11, 13, 22, 25, 31], [11, 13, 22, 26, 31], [11, 13, 22, 28, 31], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 31], [11, 14, 16, 21, 31], [11, 14, 16, 22, 31], [11, 14, 16, 25, 31], [11, 14, 16, 26, 31], [11, 14, 16, 28, 31], [11, 14, 19, 21, 31], [11, 14, 19, 22, 31], [11, 14, 19, 25, 31], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 22, 31], [11, 14, 21, 25, 31], [11, 14, 21, 26, 31], [11, 14, 21, 28, 31], [11, 14, 22, 25, 31], [11, 14, 22, 26, 31], [11, 14, 22, 28, 31], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [13, 14, 16, 19, 31], [13, 14, 16, 21, 31], [13, 14, 16, 22, 31], [13, 14, 16, 25, 31], [13, 14, 16, 26, 31], [13, 14, 16, 28, 31], [13, 14, 19, 21, 31], [13, 14, 19, 22, 31], [13, 14, 19, 25, 31], [13, 14, 19, 26, 31], [13, 14, 19, 28, 31], [13, 14, 21, 22, 31], [13, 14, 21, 25, 31], [13, 14, 21, 26, 31], [13, 14, 21, 28, 31], [13, 14, 22, 25, 31], [13, 14, 22, 26, 31], [13, 14, 22, 28, 31], [13, 14, 25, 26, 31], [13, 14, 25, 28, 31], [13, 14, 26, 28, 31]]
def bits8_4 := refs25 64 10 0x2000109000082000f4140002120001040202008006c1000020804000004040400000000000400040d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p8_4 : Segment leftIds iso32790 (grid leftK8 subR8_4) bits8_4 := by decide +kernel
def clues8 := bits8_0 ++ bits8_1 ++ bits8_2 ++ bits8_3 ++ bits8_4
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece8 : Segment leftIds iso32790 (grid leftK8 rightK) clues8 := by
  have eq : rightK = subR8_0 ++ subR8_1 ++ subR8_2 ++ subR8_3 ++ subR8_4 := by decide +kernel
  rw [eq]
  exact (joinRight (joinRight (joinRight (joinRight p8_0 p8_1 rfl) p8_2 rfl) p8_3 rfl) p8_4 rfl)
def subR9_0 : List (List N) := [[7, 8, 11, 13, 14], [7, 8, 11, 13, 16], [7, 8, 11, 13, 19], [7, 8, 11, 13, 21], [7, 8, 11, 13, 22], [7, 8, 11, 13, 25], [7, 8, 11, 13, 26], [7, 8, 11, 13, 28], [7, 8, 11, 13, 31], [7, 8, 11, 14, 16], [7, 8, 11, 14, 19], [7, 8, 11, 14, 21], [7, 8, 11, 14, 22], [7, 8, 11, 14, 25], [7, 8, 11, 14, 26], [7, 8, 11, 14, 28], [7, 8, 11, 14, 31], [7, 8, 11, 16, 31], [7, 8, 11, 19, 31], [7, 8, 11, 21, 31], [7, 8, 11, 22, 31], [7, 8, 11, 25, 31], [7, 8, 11, 26, 31], [7, 8, 11, 28, 31], [7, 8, 13, 14, 16], [7, 8, 13, 14, 19], [7, 8, 13, 14, 21], [7, 8, 13, 14, 22], [7, 8, 13, 14, 25], [7, 8, 13, 14, 26], [7, 8, 13, 14, 28], [7, 8, 13, 14, 31], [7, 8, 13, 16, 31], [7, 8, 13, 19, 31], [7, 8, 13, 21, 31], [7, 8, 13, 22, 31], [7, 8, 13, 25, 31], [7, 8, 13, 26, 31], [7, 8, 13, 28, 31], [7, 8, 14, 16, 31], [7, 8, 14, 19, 31], [7, 8, 14, 21, 31], [7, 8, 14, 22, 31], [7, 8, 14, 25, 31], [7, 8, 14, 26, 31], [7, 8, 14, 28, 31], [7, 11, 13, 14, 16], [7, 11, 13, 14, 19], [7, 11, 13, 14, 21], [7, 11, 13, 14, 22], [7, 11, 13, 14, 25], [7, 11, 13, 14, 26], [7, 11, 13, 14, 28], [7, 11, 13, 16, 19], [7, 11, 13, 16, 21], [7, 11, 13, 16, 22], [7, 11, 13, 16, 25], [7, 11, 13, 16, 26], [7, 11, 13, 16, 28], [7, 11, 13, 16, 31], [7, 11, 13, 19, 21], [7, 11, 13, 19, 22], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26]]
def bits9_0 := refs25 64 7 0x16420005a1c0600000086808180808180808081818181818181838000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p9_0 : Segment leftIds iso32790 (grid leftK9 subR9_0) bits9_0 := by decide +kernel
def subR9_1 : List (List N) := [[7, 11, 13, 19, 28], [7, 11, 13, 19, 31], [7, 11, 13, 21, 22], [7, 11, 13, 21, 25], [7, 11, 13, 21, 26], [7, 11, 13, 21, 28], [7, 11, 13, 21, 31], [7, 11, 13, 22, 25], [7, 11, 13, 22, 26], [7, 11, 13, 22, 28], [7, 11, 13, 22, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 28], [7, 11, 13, 25, 31], [7, 11, 13, 26, 28], [7, 11, 13, 26, 31], [7, 11, 13, 28, 31], [7, 11, 14, 16, 19], [7, 11, 14, 16, 21], [7, 11, 14, 16, 22], [7, 11, 14, 16, 25], [7, 11, 14, 16, 26], [7, 11, 14, 16, 28], [7, 11, 14, 16, 31], [7, 11, 14, 19, 21], [7, 11, 14, 19, 22], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 28], [7, 11, 14, 19, 31], [7, 11, 14, 21, 22], [7, 11, 14, 21, 25], [7, 11, 14, 21, 26], [7, 11, 14, 21, 28], [7, 11, 14, 21, 31], [7, 11, 14, 22, 25], [7, 11, 14, 22, 26], [7, 11, 14, 22, 28], [7, 11, 14, 22, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 28], [7, 11, 14, 25, 31], [7, 11, 14, 26, 28], [7, 11, 14, 26, 31], [7, 11, 14, 28, 31], [7, 11, 16, 19, 31], [7, 11, 16, 21, 31], [7, 11, 16, 22, 31], [7, 11, 16, 25, 31], [7, 11, 16, 26, 31], [7, 11, 16, 28, 31], [7, 11, 19, 21, 31], [7, 11, 19, 22, 31], [7, 11, 19, 25, 31], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 22, 31], [7, 11, 21, 25, 31], [7, 11, 21, 26, 31], [7, 11, 21, 28, 31], [7, 11, 22, 25, 31], [7, 11, 22, 26, 31], [7, 11, 22, 28, 31], [7, 11, 25, 26, 31]]
def bits9_1 := refs25 64 9 0x430b0002840006c200c00000904030103010101030303040000420000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p9_1 : Segment leftIds iso32790 (grid leftK9 subR9_1) bits9_1 := by decide +kernel
def subR9_2 : List (List N) := [[7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 14, 16, 19], [7, 13, 14, 16, 21], [7, 13, 14, 16, 22], [7, 13, 14, 16, 25], [7, 13, 14, 16, 26], [7, 13, 14, 16, 28], [7, 13, 14, 16, 31], [7, 13, 14, 19, 21], [7, 13, 14, 19, 22], [7, 13, 14, 19, 25], [7, 13, 14, 19, 26], [7, 13, 14, 19, 28], [7, 13, 14, 19, 31], [7, 13, 14, 21, 22], [7, 13, 14, 21, 25], [7, 13, 14, 21, 26], [7, 13, 14, 21, 28], [7, 13, 14, 21, 31], [7, 13, 14, 22, 25], [7, 13, 14, 22, 26], [7, 13, 14, 22, 28], [7, 13, 14, 22, 31], [7, 13, 14, 25, 26], [7, 13, 14, 25, 28], [7, 13, 14, 25, 31], [7, 13, 14, 26, 28], [7, 13, 14, 26, 31], [7, 13, 14, 28, 31], [7, 13, 16, 19, 31], [7, 13, 16, 21, 31], [7, 13, 16, 22, 31], [7, 13, 16, 25, 31], [7, 13, 16, 26, 31], [7, 13, 16, 28, 31], [7, 13, 19, 21, 31], [7, 13, 19, 22, 31], [7, 13, 19, 25, 31], [7, 13, 19, 26, 31], [7, 13, 19, 28, 31], [7, 13, 21, 22, 31], [7, 13, 21, 25, 31], [7, 13, 21, 26, 31], [7, 13, 21, 28, 31], [7, 13, 22, 25, 31], [7, 13, 22, 26, 31], [7, 13, 22, 28, 31], [7, 13, 25, 26, 31], [7, 13, 25, 28, 31], [7, 13, 26, 28, 31], [7, 14, 16, 19, 31], [7, 14, 16, 21, 31], [7, 14, 16, 22, 31], [7, 14, 16, 25, 31], [7, 14, 16, 26, 31], [7, 14, 16, 28, 31], [7, 14, 19, 21, 31], [7, 14, 19, 22, 31], [7, 14, 19, 25, 31], [7, 14, 19, 26, 31], [7, 14, 19, 28, 31], [7, 14, 21, 22, 31], [7, 14, 21, 25, 31]]
def bits9_2 := refs25 64 9 0x490b0018868005c180006080602020203000082818181818080814000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p9_2 : Segment leftIds iso32790 (grid leftK9 subR9_2) bits9_2 := by decide +kernel
def subR9_3 : List (List N) := [[7, 14, 21, 26, 31], [7, 14, 21, 28, 31], [7, 14, 22, 25, 31], [7, 14, 22, 26, 31], [7, 14, 22, 28, 31], [7, 14, 25, 26, 31], [7, 14, 25, 28, 31], [7, 14, 26, 28, 31], [8, 11, 13, 14, 16], [8, 11, 13, 14, 19], [8, 11, 13, 14, 21], [8, 11, 13, 14, 22], [8, 11, 13, 14, 25], [8, 11, 13, 14, 26], [8, 11, 13, 14, 28], [8, 11, 13, 14, 31], [8, 11, 13, 16, 31], [8, 11, 13, 19, 31], [8, 11, 13, 21, 31], [8, 11, 13, 22, 31], [8, 11, 13, 25, 31], [8, 11, 13, 26, 31], [8, 11, 13, 28, 31], [8, 11, 14, 16, 31], [8, 11, 14, 19, 31], [8, 11, 14, 21, 31], [8, 11, 14, 22, 31], [8, 11, 14, 25, 31], [8, 11, 14, 26, 31], [8, 11, 14, 28, 31], [8, 13, 14, 16, 31], [8, 13, 14, 19, 31], [8, 13, 14, 21, 31], [8, 13, 14, 22, 31], [8, 13, 14, 25, 31], [8, 13, 14, 26, 31], [8, 13, 14, 28, 31], [11, 13, 14, 16, 19], [11, 13, 14, 16, 21], [11, 13, 14, 16, 22], [11, 13, 14, 16, 25], [11, 13, 14, 16, 26], [11, 13, 14, 16, 28], [11, 13, 14, 16, 31], [11, 13, 14, 19, 21], [11, 13, 14, 19, 22], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 28], [11, 13, 14, 19, 31], [11, 13, 14, 21, 22], [11, 13, 14, 21, 25], [11, 13, 14, 21, 26], [11, 13, 14, 21, 28], [11, 13, 14, 21, 31], [11, 13, 14, 22, 25], [11, 13, 14, 22, 26], [11, 13, 14, 22, 28], [11, 13, 14, 22, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 28], [11, 13, 14, 25, 31], [11, 13, 14, 26, 28], [11, 13, 14, 26, 31]]
def bits9_3 := refs25 64 10 0x5210002509000f84000ac1000420a06000003820080804001e080206020202060606060206020b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p9_3 : Segment leftIds iso32790 (grid leftK9 subR9_3) bits9_3 := by decide +kernel
def subR9_4 : List (List N) := [[11, 13, 14, 28, 31], [11, 13, 16, 19, 31], [11, 13, 16, 21, 31], [11, 13, 16, 22, 31], [11, 13, 16, 25, 31], [11, 13, 16, 26, 31], [11, 13, 16, 28, 31], [11, 13, 19, 21, 31], [11, 13, 19, 22, 31], [11, 13, 19, 25, 31], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 22, 31], [11, 13, 21, 25, 31], [11, 13, 21, 26, 31], [11, 13, 21, 28, 31], [11, 13, 22, 25, 31], [11, 13, 22, 26, 31], [11, 13, 22, 28, 31], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 31], [11, 14, 16, 21, 31], [11, 14, 16, 22, 31], [11, 14, 16, 25, 31], [11, 14, 16, 26, 31], [11, 14, 16, 28, 31], [11, 14, 19, 21, 31], [11, 14, 19, 22, 31], [11, 14, 19, 25, 31], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 22, 31], [11, 14, 21, 25, 31], [11, 14, 21, 26, 31], [11, 14, 21, 28, 31], [11, 14, 22, 25, 31], [11, 14, 22, 26, 31], [11, 14, 22, 28, 31], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [13, 14, 16, 19, 31], [13, 14, 16, 21, 31], [13, 14, 16, 22, 31], [13, 14, 16, 25, 31], [13, 14, 16, 26, 31], [13, 14, 16, 28, 31], [13, 14, 19, 21, 31], [13, 14, 19, 22, 31], [13, 14, 19, 25, 31], [13, 14, 19, 26, 31], [13, 14, 19, 28, 31], [13, 14, 21, 22, 31], [13, 14, 21, 25, 31], [13, 14, 21, 26, 31], [13, 14, 21, 28, 31], [13, 14, 22, 25, 31], [13, 14, 22, 26, 31], [13, 14, 22, 28, 31], [13, 14, 25, 26, 31], [13, 14, 25, 28, 31], [13, 14, 26, 28, 31]]
def bits9_4 := refs25 64 11 0x80808180c0002120001040003828000c100c0404040600010503030101018000424000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p9_4 : Segment leftIds iso32790 (grid leftK9 subR9_4) bits9_4 := by decide +kernel
def clues9 := bits9_0 ++ bits9_1 ++ bits9_2 ++ bits9_3 ++ bits9_4
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece9 : Segment leftIds iso32790 (grid leftK9 rightK) clues9 := by
  have eq : rightK = subR9_0 ++ subR9_1 ++ subR9_2 ++ subR9_3 ++ subR9_4 := by decide +kernel
  rw [eq]
  exact (joinRight (joinRight (joinRight (joinRight p9_0 p9_1 rfl) p9_2 rfl) p9_3 rfl) p9_4 rfl)
def clues10 := refs25 320 28 0xbf838028464005e1000270800938e000044c026a2a00a10b00008a803cc5000e22a000107002383002043000560c0063070013828008c10002a0e0a00001684020202820282020180002120001040504040404040280004240002080a0a0a0a0a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece10 : Segment leftIds iso32790 (grid leftK10 rightK) clues10 := by decide +kernel
def subR11_0 : List (List N) := [[7, 8, 11, 13, 14], [7, 8, 11, 13, 16], [7, 8, 11, 13, 19], [7, 8, 11, 13, 21], [7, 8, 11, 13, 22], [7, 8, 11, 13, 25], [7, 8, 11, 13, 26], [7, 8, 11, 13, 28], [7, 8, 11, 13, 31], [7, 8, 11, 14, 16], [7, 8, 11, 14, 19], [7, 8, 11, 14, 21], [7, 8, 11, 14, 22], [7, 8, 11, 14, 25], [7, 8, 11, 14, 26], [7, 8, 11, 14, 28], [7, 8, 11, 14, 31], [7, 8, 11, 16, 31], [7, 8, 11, 19, 31], [7, 8, 11, 21, 31], [7, 8, 11, 22, 31], [7, 8, 11, 25, 31], [7, 8, 11, 26, 31], [7, 8, 11, 28, 31], [7, 8, 13, 14, 16], [7, 8, 13, 14, 19], [7, 8, 13, 14, 21], [7, 8, 13, 14, 22], [7, 8, 13, 14, 25], [7, 8, 13, 14, 26], [7, 8, 13, 14, 28], [7, 8, 13, 14, 31], [7, 8, 13, 16, 31], [7, 8, 13, 19, 31], [7, 8, 13, 21, 31], [7, 8, 13, 22, 31], [7, 8, 13, 25, 31], [7, 8, 13, 26, 31], [7, 8, 13, 28, 31], [7, 8, 14, 16, 31], [7, 8, 14, 19, 31], [7, 8, 14, 21, 31], [7, 8, 14, 22, 31], [7, 8, 14, 25, 31], [7, 8, 14, 26, 31], [7, 8, 14, 28, 31], [7, 11, 13, 14, 16], [7, 11, 13, 14, 19], [7, 11, 13, 14, 21], [7, 11, 13, 14, 22], [7, 11, 13, 14, 25], [7, 11, 13, 14, 26], [7, 11, 13, 14, 28], [7, 11, 13, 16, 19], [7, 11, 13, 16, 21], [7, 11, 13, 16, 22], [7, 11, 13, 16, 25], [7, 11, 13, 16, 26], [7, 11, 13, 16, 28], [7, 11, 13, 16, 31], [7, 11, 13, 19, 21], [7, 11, 13, 19, 22], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26]]
def bits11_0 := refs25 64 11 0x7e0c0001050000820011c10000208000104000101010101028002c1c00020a0000000000020000000209
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p11_0 : Segment leftIds iso32790 (grid leftK11 subR11_0) bits11_0 := by decide +kernel
def subR11_1 : List (List N) := [[7, 11, 13, 19, 28], [7, 11, 13, 19, 31], [7, 11, 13, 21, 22], [7, 11, 13, 21, 25], [7, 11, 13, 21, 26], [7, 11, 13, 21, 28], [7, 11, 13, 21, 31], [7, 11, 13, 22, 25], [7, 11, 13, 22, 26], [7, 11, 13, 22, 28], [7, 11, 13, 22, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 28], [7, 11, 13, 25, 31], [7, 11, 13, 26, 28], [7, 11, 13, 26, 31], [7, 11, 13, 28, 31], [7, 11, 14, 16, 19], [7, 11, 14, 16, 21], [7, 11, 14, 16, 22], [7, 11, 14, 16, 25], [7, 11, 14, 16, 26], [7, 11, 14, 16, 28], [7, 11, 14, 16, 31], [7, 11, 14, 19, 21], [7, 11, 14, 19, 22], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 28], [7, 11, 14, 19, 31], [7, 11, 14, 21, 22], [7, 11, 14, 21, 25], [7, 11, 14, 21, 26], [7, 11, 14, 21, 28], [7, 11, 14, 21, 31], [7, 11, 14, 22, 25], [7, 11, 14, 22, 26], [7, 11, 14, 22, 28], [7, 11, 14, 22, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 28], [7, 11, 14, 25, 31], [7, 11, 14, 26, 28], [7, 11, 14, 26, 31], [7, 11, 14, 28, 31], [7, 11, 16, 19, 31], [7, 11, 16, 21, 31], [7, 11, 16, 22, 31], [7, 11, 16, 25, 31], [7, 11, 16, 26, 31], [7, 11, 16, 28, 31], [7, 11, 19, 21, 31], [7, 11, 19, 22, 31], [7, 11, 19, 25, 31], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 22, 31], [7, 11, 21, 25, 31], [7, 11, 21, 26, 31], [7, 11, 21, 28, 31], [7, 11, 22, 25, 31], [7, 11, 22, 26, 31], [7, 11, 22, 28, 31], [7, 11, 25, 26, 31]]
def bits11_1 := refs25 64 8 0x10101010100000300014100400000004080001060000898000424000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p11_1 : Segment leftIds iso32790 (grid leftK11 subR11_1) bits11_1 := by decide +kernel
def subR11_2 : List (List N) := [[7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 14, 16, 19], [7, 13, 14, 16, 21], [7, 13, 14, 16, 22], [7, 13, 14, 16, 25], [7, 13, 14, 16, 26], [7, 13, 14, 16, 28], [7, 13, 14, 16, 31], [7, 13, 14, 19, 21], [7, 13, 14, 19, 22], [7, 13, 14, 19, 25], [7, 13, 14, 19, 26], [7, 13, 14, 19, 28], [7, 13, 14, 19, 31], [7, 13, 14, 21, 22], [7, 13, 14, 21, 25], [7, 13, 14, 21, 26], [7, 13, 14, 21, 28], [7, 13, 14, 21, 31], [7, 13, 14, 22, 25], [7, 13, 14, 22, 26], [7, 13, 14, 22, 28], [7, 13, 14, 22, 31], [7, 13, 14, 25, 26], [7, 13, 14, 25, 28], [7, 13, 14, 25, 31], [7, 13, 14, 26, 28], [7, 13, 14, 26, 31], [7, 13, 14, 28, 31], [7, 13, 16, 19, 31], [7, 13, 16, 21, 31], [7, 13, 16, 22, 31], [7, 13, 16, 25, 31], [7, 13, 16, 26, 31], [7, 13, 16, 28, 31], [7, 13, 19, 21, 31], [7, 13, 19, 22, 31], [7, 13, 19, 25, 31], [7, 13, 19, 26, 31], [7, 13, 19, 28, 31], [7, 13, 21, 22, 31], [7, 13, 21, 25, 31], [7, 13, 21, 26, 31], [7, 13, 21, 28, 31], [7, 13, 22, 25, 31], [7, 13, 22, 26, 31], [7, 13, 22, 28, 31], [7, 13, 25, 26, 31], [7, 13, 25, 28, 31], [7, 13, 26, 28, 31], [7, 14, 16, 19, 31], [7, 14, 16, 21, 31], [7, 14, 16, 22, 31], [7, 14, 16, 25, 31], [7, 14, 16, 26, 31], [7, 14, 16, 28, 31], [7, 14, 19, 21, 31], [7, 14, 19, 22, 31], [7, 14, 19, 25, 31], [7, 14, 19, 26, 31], [7, 14, 19, 28, 31], [7, 14, 21, 22, 31], [7, 14, 21, 25, 31]]
def bits11_2 := refs25 64 6 0x2000108000089800042400020802020000000000020000000200020202020211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p11_2 : Segment leftIds iso32790 (grid leftK11 subR11_2) bits11_2 := by decide +kernel
def subR11_3 : List (List N) := [[7, 14, 21, 26, 31], [7, 14, 21, 28, 31], [7, 14, 22, 25, 31], [7, 14, 22, 26, 31], [7, 14, 22, 28, 31], [7, 14, 25, 26, 31], [7, 14, 25, 28, 31], [7, 14, 26, 28, 31], [8, 11, 13, 14, 16], [8, 11, 13, 14, 19], [8, 11, 13, 14, 21], [8, 11, 13, 14, 22], [8, 11, 13, 14, 25], [8, 11, 13, 14, 26], [8, 11, 13, 14, 28], [8, 11, 13, 14, 31], [8, 11, 13, 16, 31], [8, 11, 13, 19, 31], [8, 11, 13, 21, 31], [8, 11, 13, 22, 31], [8, 11, 13, 25, 31], [8, 11, 13, 26, 31], [8, 11, 13, 28, 31], [8, 11, 14, 16, 31], [8, 11, 14, 19, 31], [8, 11, 14, 21, 31], [8, 11, 14, 22, 31], [8, 11, 14, 25, 31], [8, 11, 14, 26, 31], [8, 11, 14, 28, 31], [8, 13, 14, 16, 31], [8, 13, 14, 19, 31], [8, 13, 14, 21, 31], [8, 13, 14, 22, 31], [8, 13, 14, 25, 31], [8, 13, 14, 26, 31], [8, 13, 14, 28, 31], [11, 13, 14, 16, 19], [11, 13, 14, 16, 21], [11, 13, 14, 16, 22], [11, 13, 14, 16, 25], [11, 13, 14, 16, 26], [11, 13, 14, 16, 28], [11, 13, 14, 16, 31], [11, 13, 14, 19, 21], [11, 13, 14, 19, 22], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 28], [11, 13, 14, 19, 31], [11, 13, 14, 21, 22], [11, 13, 14, 21, 25], [11, 13, 14, 21, 26], [11, 13, 14, 21, 28], [11, 13, 14, 21, 31], [11, 13, 14, 22, 25], [11, 13, 14, 22, 26], [11, 13, 14, 22, 28], [11, 13, 14, 22, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 28], [11, 13, 14, 25, 31], [11, 13, 14, 26, 28], [11, 13, 14, 26, 31]]
def bits11_3 := refs25 64 8 0x10101800dc1000020e000b0e000c82800080400320a00000002000002000002020202020000000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p11_3 : Segment leftIds iso32790 (grid leftK11 subR11_3) bits11_3 := by decide +kernel
def subR11_4 : List (List N) := [[11, 13, 14, 28, 31], [11, 13, 16, 19, 31], [11, 13, 16, 21, 31], [11, 13, 16, 22, 31], [11, 13, 16, 25, 31], [11, 13, 16, 26, 31], [11, 13, 16, 28, 31], [11, 13, 19, 21, 31], [11, 13, 19, 22, 31], [11, 13, 19, 25, 31], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 22, 31], [11, 13, 21, 25, 31], [11, 13, 21, 26, 31], [11, 13, 21, 28, 31], [11, 13, 22, 25, 31], [11, 13, 22, 26, 31], [11, 13, 22, 28, 31], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 31], [11, 14, 16, 21, 31], [11, 14, 16, 22, 31], [11, 14, 16, 25, 31], [11, 14, 16, 26, 31], [11, 14, 16, 28, 31], [11, 14, 19, 21, 31], [11, 14, 19, 22, 31], [11, 14, 19, 25, 31], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 22, 31], [11, 14, 21, 25, 31], [11, 14, 21, 26, 31], [11, 14, 21, 28, 31], [11, 14, 22, 25, 31], [11, 14, 22, 26, 31], [11, 14, 22, 28, 31], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [13, 14, 16, 19, 31], [13, 14, 16, 21, 31], [13, 14, 16, 22, 31], [13, 14, 16, 25, 31], [13, 14, 16, 26, 31], [13, 14, 16, 28, 31], [13, 14, 19, 21, 31], [13, 14, 19, 22, 31], [13, 14, 19, 25, 31], [13, 14, 19, 26, 31], [13, 14, 19, 28, 31], [13, 14, 21, 22, 31], [13, 14, 21, 25, 31], [13, 14, 21, 26, 31], [13, 14, 21, 28, 31], [13, 14, 22, 25, 31], [13, 14, 22, 26, 31], [13, 14, 22, 28, 31], [13, 14, 25, 26, 31], [13, 14, 25, 28, 31], [13, 14, 26, 28, 31]]
def bits11_4 := refs25 64 10 0x320a020000168400000080008000018000212000104010000000000028000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p11_4 : Segment leftIds iso32790 (grid leftK11 subR11_4) bits11_4 := by decide +kernel
def clues11 := bits11_0 ++ bits11_1 ++ bits11_2 ++ bits11_3 ++ bits11_4
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece11 : Segment leftIds iso32790 (grid leftK11 rightK) clues11 := by
  have eq : rightK = subR11_0 ++ subR11_1 ++ subR11_2 ++ subR11_3 ++ subR11_4 := by decide +kernel
  rw [eq]
  exact (joinRight (joinRight (joinRight (joinRight p11_0 p11_1 rfl) p11_2 rfl) p11_3 rfl) p11_4 rfl)
def subR12_0 : List (List N) := [[7, 8, 11, 13, 14], [7, 8, 11, 13, 16], [7, 8, 11, 13, 19], [7, 8, 11, 13, 21], [7, 8, 11, 13, 22], [7, 8, 11, 13, 25], [7, 8, 11, 13, 26], [7, 8, 11, 13, 28], [7, 8, 11, 13, 31], [7, 8, 11, 14, 16], [7, 8, 11, 14, 19], [7, 8, 11, 14, 21], [7, 8, 11, 14, 22], [7, 8, 11, 14, 25], [7, 8, 11, 14, 26], [7, 8, 11, 14, 28], [7, 8, 11, 14, 31], [7, 8, 11, 16, 31], [7, 8, 11, 19, 31], [7, 8, 11, 21, 31], [7, 8, 11, 22, 31], [7, 8, 11, 25, 31], [7, 8, 11, 26, 31], [7, 8, 11, 28, 31], [7, 8, 13, 14, 16], [7, 8, 13, 14, 19], [7, 8, 13, 14, 21], [7, 8, 13, 14, 22], [7, 8, 13, 14, 25], [7, 8, 13, 14, 26], [7, 8, 13, 14, 28], [7, 8, 13, 14, 31], [7, 8, 13, 16, 31], [7, 8, 13, 19, 31], [7, 8, 13, 21, 31], [7, 8, 13, 22, 31], [7, 8, 13, 25, 31], [7, 8, 13, 26, 31], [7, 8, 13, 28, 31], [7, 8, 14, 16, 31], [7, 8, 14, 19, 31], [7, 8, 14, 21, 31], [7, 8, 14, 22, 31], [7, 8, 14, 25, 31], [7, 8, 14, 26, 31], [7, 8, 14, 28, 31], [7, 11, 13, 14, 16], [7, 11, 13, 14, 19], [7, 11, 13, 14, 21], [7, 11, 13, 14, 22], [7, 11, 13, 14, 25], [7, 11, 13, 14, 26], [7, 11, 13, 14, 28], [7, 11, 13, 16, 19], [7, 11, 13, 16, 21], [7, 11, 13, 16, 22], [7, 11, 13, 16, 25], [7, 11, 13, 16, 26], [7, 11, 13, 16, 28], [7, 11, 13, 16, 31], [7, 11, 13, 19, 21], [7, 11, 13, 19, 22], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26]]
def bits12_0 := refs25 64 5 0x1170000898000424000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p12_0 : Segment leftIds iso32790 (grid leftK12 subR12_0) bits12_0 := by decide +kernel
def subR12_1 : List (List N) := [[7, 11, 13, 19, 28], [7, 11, 13, 19, 31], [7, 11, 13, 21, 22], [7, 11, 13, 21, 25], [7, 11, 13, 21, 26], [7, 11, 13, 21, 28], [7, 11, 13, 21, 31], [7, 11, 13, 22, 25], [7, 11, 13, 22, 26], [7, 11, 13, 22, 28], [7, 11, 13, 22, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 28], [7, 11, 13, 25, 31], [7, 11, 13, 26, 28], [7, 11, 13, 26, 31], [7, 11, 13, 28, 31], [7, 11, 14, 16, 19], [7, 11, 14, 16, 21], [7, 11, 14, 16, 22], [7, 11, 14, 16, 25], [7, 11, 14, 16, 26], [7, 11, 14, 16, 28], [7, 11, 14, 16, 31], [7, 11, 14, 19, 21], [7, 11, 14, 19, 22], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 28], [7, 11, 14, 19, 31], [7, 11, 14, 21, 22], [7, 11, 14, 21, 25], [7, 11, 14, 21, 26], [7, 11, 14, 21, 28], [7, 11, 14, 21, 31], [7, 11, 14, 22, 25], [7, 11, 14, 22, 26], [7, 11, 14, 22, 28], [7, 11, 14, 22, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 28], [7, 11, 14, 25, 31], [7, 11, 14, 26, 28], [7, 11, 14, 26, 31], [7, 11, 14, 28, 31], [7, 11, 16, 19, 31], [7, 11, 16, 21, 31], [7, 11, 16, 22, 31], [7, 11, 16, 25, 31], [7, 11, 16, 26, 31], [7, 11, 16, 28, 31], [7, 11, 19, 21, 31], [7, 11, 19, 22, 31], [7, 11, 19, 25, 31], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 22, 31], [7, 11, 21, 25, 31], [7, 11, 21, 26, 31], [7, 11, 21, 28, 31], [7, 11, 22, 25, 31], [7, 11, 22, 26, 31], [7, 11, 22, 28, 31], [7, 11, 25, 26, 31]]
def bits12_1 := refs25 64 5 0x1170000898000424000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p12_1 : Segment leftIds iso32790 (grid leftK12 subR12_1) bits12_1 := by decide +kernel
def subR12_2 : List (List N) := [[7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 14, 16, 19], [7, 13, 14, 16, 21], [7, 13, 14, 16, 22], [7, 13, 14, 16, 25], [7, 13, 14, 16, 26], [7, 13, 14, 16, 28], [7, 13, 14, 16, 31], [7, 13, 14, 19, 21], [7, 13, 14, 19, 22], [7, 13, 14, 19, 25], [7, 13, 14, 19, 26], [7, 13, 14, 19, 28], [7, 13, 14, 19, 31], [7, 13, 14, 21, 22], [7, 13, 14, 21, 25], [7, 13, 14, 21, 26], [7, 13, 14, 21, 28], [7, 13, 14, 21, 31], [7, 13, 14, 22, 25], [7, 13, 14, 22, 26], [7, 13, 14, 22, 28], [7, 13, 14, 22, 31], [7, 13, 14, 25, 26], [7, 13, 14, 25, 28], [7, 13, 14, 25, 31], [7, 13, 14, 26, 28], [7, 13, 14, 26, 31], [7, 13, 14, 28, 31], [7, 13, 16, 19, 31], [7, 13, 16, 21, 31], [7, 13, 16, 22, 31], [7, 13, 16, 25, 31], [7, 13, 16, 26, 31], [7, 13, 16, 28, 31], [7, 13, 19, 21, 31], [7, 13, 19, 22, 31], [7, 13, 19, 25, 31], [7, 13, 19, 26, 31], [7, 13, 19, 28, 31], [7, 13, 21, 22, 31], [7, 13, 21, 25, 31], [7, 13, 21, 26, 31], [7, 13, 21, 28, 31], [7, 13, 22, 25, 31], [7, 13, 22, 26, 31], [7, 13, 22, 28, 31], [7, 13, 25, 26, 31], [7, 13, 25, 28, 31], [7, 13, 26, 28, 31], [7, 14, 16, 19, 31], [7, 14, 16, 21, 31], [7, 14, 16, 22, 31], [7, 14, 16, 25, 31], [7, 14, 16, 26, 31], [7, 14, 16, 28, 31], [7, 14, 19, 21, 31], [7, 14, 19, 22, 31], [7, 14, 19, 25, 31], [7, 14, 19, 26, 31], [7, 14, 19, 28, 31], [7, 14, 21, 22, 31], [7, 14, 21, 25, 31]]
def bits12_2 := refs25 64 5 0x1170000898000424000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p12_2 : Segment leftIds iso32790 (grid leftK12 subR12_2) bits12_2 := by decide +kernel
def subR12_3 : List (List N) := [[7, 14, 21, 26, 31], [7, 14, 21, 28, 31], [7, 14, 22, 25, 31], [7, 14, 22, 26, 31], [7, 14, 22, 28, 31], [7, 14, 25, 26, 31], [7, 14, 25, 28, 31], [7, 14, 26, 28, 31], [8, 11, 13, 14, 16], [8, 11, 13, 14, 19], [8, 11, 13, 14, 21], [8, 11, 13, 14, 22], [8, 11, 13, 14, 25], [8, 11, 13, 14, 26], [8, 11, 13, 14, 28], [8, 11, 13, 14, 31], [8, 11, 13, 16, 31], [8, 11, 13, 19, 31], [8, 11, 13, 21, 31], [8, 11, 13, 22, 31], [8, 11, 13, 25, 31], [8, 11, 13, 26, 31], [8, 11, 13, 28, 31], [8, 11, 14, 16, 31], [8, 11, 14, 19, 31], [8, 11, 14, 21, 31], [8, 11, 14, 22, 31], [8, 11, 14, 25, 31], [8, 11, 14, 26, 31], [8, 11, 14, 28, 31], [8, 13, 14, 16, 31], [8, 13, 14, 19, 31], [8, 13, 14, 21, 31], [8, 13, 14, 22, 31], [8, 13, 14, 25, 31], [8, 13, 14, 26, 31], [8, 13, 14, 28, 31], [11, 13, 14, 16, 19], [11, 13, 14, 16, 21], [11, 13, 14, 16, 22], [11, 13, 14, 16, 25], [11, 13, 14, 16, 26], [11, 13, 14, 16, 28], [11, 13, 14, 16, 31], [11, 13, 14, 19, 21], [11, 13, 14, 19, 22], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 28], [11, 13, 14, 19, 31], [11, 13, 14, 21, 22], [11, 13, 14, 21, 25], [11, 13, 14, 21, 26], [11, 13, 14, 21, 28], [11, 13, 14, 21, 31], [11, 13, 14, 22, 25], [11, 13, 14, 22, 26], [11, 13, 14, 22, 28], [11, 13, 14, 22, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 28], [11, 13, 14, 25, 31], [11, 13, 14, 26, 28], [11, 13, 14, 26, 31]]
def bits12_3 := refs25 64 5 0x1170000898000424000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p12_3 : Segment leftIds iso32790 (grid leftK12 subR12_3) bits12_3 := by decide +kernel
def subR12_4 : List (List N) := [[11, 13, 14, 28, 31], [11, 13, 16, 19, 31], [11, 13, 16, 21, 31], [11, 13, 16, 22, 31], [11, 13, 16, 25, 31], [11, 13, 16, 26, 31], [11, 13, 16, 28, 31], [11, 13, 19, 21, 31], [11, 13, 19, 22, 31], [11, 13, 19, 25, 31], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 22, 31], [11, 13, 21, 25, 31], [11, 13, 21, 26, 31], [11, 13, 21, 28, 31], [11, 13, 22, 25, 31], [11, 13, 22, 26, 31], [11, 13, 22, 28, 31], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 31], [11, 14, 16, 21, 31], [11, 14, 16, 22, 31], [11, 14, 16, 25, 31], [11, 14, 16, 26, 31], [11, 14, 16, 28, 31], [11, 14, 19, 21, 31], [11, 14, 19, 22, 31], [11, 14, 19, 25, 31], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 22, 31], [11, 14, 21, 25, 31], [11, 14, 21, 26, 31], [11, 14, 21, 28, 31], [11, 14, 22, 25, 31], [11, 14, 22, 26, 31], [11, 14, 22, 28, 31], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [13, 14, 16, 19, 31], [13, 14, 16, 21, 31], [13, 14, 16, 22, 31], [13, 14, 16, 25, 31], [13, 14, 16, 26, 31], [13, 14, 16, 28, 31], [13, 14, 19, 21, 31], [13, 14, 19, 22, 31], [13, 14, 19, 25, 31], [13, 14, 19, 26, 31], [13, 14, 19, 28, 31], [13, 14, 21, 22, 31], [13, 14, 21, 25, 31], [13, 14, 21, 26, 31], [13, 14, 21, 28, 31], [13, 14, 22, 25, 31], [13, 14, 22, 26, 31], [13, 14, 22, 28, 31], [13, 14, 25, 26, 31], [13, 14, 25, 28, 31], [13, 14, 26, 28, 31]]
def bits12_4 := refs25 64 5 0x1170000898000424000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p12_4 : Segment leftIds iso32790 (grid leftK12 subR12_4) bits12_4 := by decide +kernel
def clues12 := bits12_0 ++ bits12_1 ++ bits12_2 ++ bits12_3 ++ bits12_4
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece12 : Segment leftIds iso32790 (grid leftK12 rightK) clues12 := by
  have eq : rightK = subR12_0 ++ subR12_1 ++ subR12_2 ++ subR12_3 ++ subR12_4 := by decide +kernel
  rw [eq]
  exact (joinRight (joinRight (joinRight (joinRight p12_0 p12_1 rfl) p12_2 rfl) p12_3 rfl) p12_4 rfl)
def subR13_0 : List (List N) := [[7, 8, 11, 13, 14], [7, 8, 11, 13, 16], [7, 8, 11, 13, 19], [7, 8, 11, 13, 21], [7, 8, 11, 13, 22], [7, 8, 11, 13, 25], [7, 8, 11, 13, 26], [7, 8, 11, 13, 28], [7, 8, 11, 13, 31], [7, 8, 11, 14, 16], [7, 8, 11, 14, 19], [7, 8, 11, 14, 21], [7, 8, 11, 14, 22], [7, 8, 11, 14, 25], [7, 8, 11, 14, 26], [7, 8, 11, 14, 28], [7, 8, 11, 14, 31], [7, 8, 11, 16, 31], [7, 8, 11, 19, 31], [7, 8, 11, 21, 31], [7, 8, 11, 22, 31], [7, 8, 11, 25, 31], [7, 8, 11, 26, 31], [7, 8, 11, 28, 31], [7, 8, 13, 14, 16], [7, 8, 13, 14, 19], [7, 8, 13, 14, 21], [7, 8, 13, 14, 22], [7, 8, 13, 14, 25], [7, 8, 13, 14, 26], [7, 8, 13, 14, 28], [7, 8, 13, 14, 31], [7, 8, 13, 16, 31], [7, 8, 13, 19, 31], [7, 8, 13, 21, 31], [7, 8, 13, 22, 31], [7, 8, 13, 25, 31], [7, 8, 13, 26, 31], [7, 8, 13, 28, 31], [7, 8, 14, 16, 31], [7, 8, 14, 19, 31], [7, 8, 14, 21, 31], [7, 8, 14, 22, 31], [7, 8, 14, 25, 31], [7, 8, 14, 26, 31], [7, 8, 14, 28, 31], [7, 11, 13, 14, 16], [7, 11, 13, 14, 19], [7, 11, 13, 14, 21], [7, 11, 13, 14, 22], [7, 11, 13, 14, 25], [7, 11, 13, 14, 26], [7, 11, 13, 14, 28], [7, 11, 13, 16, 19], [7, 11, 13, 16, 21], [7, 11, 13, 16, 22], [7, 11, 13, 16, 25], [7, 11, 13, 16, 26], [7, 11, 13, 16, 28], [7, 11, 13, 16, 31], [7, 11, 13, 19, 21], [7, 11, 13, 19, 22], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26]]
def bits13_0 := refs25 64 5 0x1170000898000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p13_0 : Segment leftIds iso32790 (grid leftK13 subR13_0) bits13_0 := by decide +kernel
def subR13_1 : List (List N) := [[7, 11, 13, 19, 28], [7, 11, 13, 19, 31], [7, 11, 13, 21, 22], [7, 11, 13, 21, 25], [7, 11, 13, 21, 26], [7, 11, 13, 21, 28], [7, 11, 13, 21, 31], [7, 11, 13, 22, 25], [7, 11, 13, 22, 26], [7, 11, 13, 22, 28], [7, 11, 13, 22, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 28], [7, 11, 13, 25, 31], [7, 11, 13, 26, 28], [7, 11, 13, 26, 31], [7, 11, 13, 28, 31], [7, 11, 14, 16, 19], [7, 11, 14, 16, 21], [7, 11, 14, 16, 22], [7, 11, 14, 16, 25], [7, 11, 14, 16, 26], [7, 11, 14, 16, 28], [7, 11, 14, 16, 31], [7, 11, 14, 19, 21], [7, 11, 14, 19, 22], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 28], [7, 11, 14, 19, 31], [7, 11, 14, 21, 22], [7, 11, 14, 21, 25], [7, 11, 14, 21, 26], [7, 11, 14, 21, 28], [7, 11, 14, 21, 31], [7, 11, 14, 22, 25], [7, 11, 14, 22, 26], [7, 11, 14, 22, 28], [7, 11, 14, 22, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 28], [7, 11, 14, 25, 31], [7, 11, 14, 26, 28], [7, 11, 14, 26, 31], [7, 11, 14, 28, 31], [7, 11, 16, 19, 31], [7, 11, 16, 21, 31], [7, 11, 16, 22, 31], [7, 11, 16, 25, 31], [7, 11, 16, 26, 31], [7, 11, 16, 28, 31], [7, 11, 19, 21, 31], [7, 11, 19, 22, 31], [7, 11, 19, 25, 31], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 22, 31], [7, 11, 21, 25, 31], [7, 11, 21, 26, 31], [7, 11, 21, 28, 31], [7, 11, 22, 25, 31], [7, 11, 22, 26, 31], [7, 11, 22, 28, 31], [7, 11, 25, 26, 31]]
def bits13_1 := refs25 64 5 0x1170000898000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p13_1 : Segment leftIds iso32790 (grid leftK13 subR13_1) bits13_1 := by decide +kernel
def subR13_2 : List (List N) := [[7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 14, 16, 19], [7, 13, 14, 16, 21], [7, 13, 14, 16, 22], [7, 13, 14, 16, 25], [7, 13, 14, 16, 26], [7, 13, 14, 16, 28], [7, 13, 14, 16, 31], [7, 13, 14, 19, 21], [7, 13, 14, 19, 22], [7, 13, 14, 19, 25], [7, 13, 14, 19, 26], [7, 13, 14, 19, 28], [7, 13, 14, 19, 31], [7, 13, 14, 21, 22], [7, 13, 14, 21, 25], [7, 13, 14, 21, 26], [7, 13, 14, 21, 28], [7, 13, 14, 21, 31], [7, 13, 14, 22, 25], [7, 13, 14, 22, 26], [7, 13, 14, 22, 28], [7, 13, 14, 22, 31], [7, 13, 14, 25, 26], [7, 13, 14, 25, 28], [7, 13, 14, 25, 31], [7, 13, 14, 26, 28], [7, 13, 14, 26, 31], [7, 13, 14, 28, 31], [7, 13, 16, 19, 31], [7, 13, 16, 21, 31], [7, 13, 16, 22, 31], [7, 13, 16, 25, 31], [7, 13, 16, 26, 31], [7, 13, 16, 28, 31], [7, 13, 19, 21, 31], [7, 13, 19, 22, 31], [7, 13, 19, 25, 31], [7, 13, 19, 26, 31], [7, 13, 19, 28, 31], [7, 13, 21, 22, 31], [7, 13, 21, 25, 31], [7, 13, 21, 26, 31], [7, 13, 21, 28, 31], [7, 13, 22, 25, 31], [7, 13, 22, 26, 31], [7, 13, 22, 28, 31], [7, 13, 25, 26, 31], [7, 13, 25, 28, 31], [7, 13, 26, 28, 31], [7, 14, 16, 19, 31], [7, 14, 16, 21, 31], [7, 14, 16, 22, 31], [7, 14, 16, 25, 31], [7, 14, 16, 26, 31], [7, 14, 16, 28, 31], [7, 14, 19, 21, 31], [7, 14, 19, 22, 31], [7, 14, 19, 25, 31], [7, 14, 19, 26, 31], [7, 14, 19, 28, 31], [7, 14, 21, 22, 31], [7, 14, 21, 25, 31]]
def bits13_2 := refs25 64 5 0x1170000898000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p13_2 : Segment leftIds iso32790 (grid leftK13 subR13_2) bits13_2 := by decide +kernel
def subR13_3 : List (List N) := [[7, 14, 21, 26, 31], [7, 14, 21, 28, 31], [7, 14, 22, 25, 31], [7, 14, 22, 26, 31], [7, 14, 22, 28, 31], [7, 14, 25, 26, 31], [7, 14, 25, 28, 31], [7, 14, 26, 28, 31], [8, 11, 13, 14, 16], [8, 11, 13, 14, 19], [8, 11, 13, 14, 21], [8, 11, 13, 14, 22], [8, 11, 13, 14, 25], [8, 11, 13, 14, 26], [8, 11, 13, 14, 28], [8, 11, 13, 14, 31], [8, 11, 13, 16, 31], [8, 11, 13, 19, 31], [8, 11, 13, 21, 31], [8, 11, 13, 22, 31], [8, 11, 13, 25, 31], [8, 11, 13, 26, 31], [8, 11, 13, 28, 31], [8, 11, 14, 16, 31], [8, 11, 14, 19, 31], [8, 11, 14, 21, 31], [8, 11, 14, 22, 31], [8, 11, 14, 25, 31], [8, 11, 14, 26, 31], [8, 11, 14, 28, 31], [8, 13, 14, 16, 31], [8, 13, 14, 19, 31], [8, 13, 14, 21, 31], [8, 13, 14, 22, 31], [8, 13, 14, 25, 31], [8, 13, 14, 26, 31], [8, 13, 14, 28, 31], [11, 13, 14, 16, 19], [11, 13, 14, 16, 21], [11, 13, 14, 16, 22], [11, 13, 14, 16, 25], [11, 13, 14, 16, 26], [11, 13, 14, 16, 28], [11, 13, 14, 16, 31], [11, 13, 14, 19, 21], [11, 13, 14, 19, 22], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 28], [11, 13, 14, 19, 31], [11, 13, 14, 21, 22], [11, 13, 14, 21, 25], [11, 13, 14, 21, 26], [11, 13, 14, 21, 28], [11, 13, 14, 21, 31], [11, 13, 14, 22, 25], [11, 13, 14, 22, 26], [11, 13, 14, 22, 28], [11, 13, 14, 22, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 28], [11, 13, 14, 25, 31], [11, 13, 14, 26, 28], [11, 13, 14, 26, 31]]
def bits13_3 := refs25 64 5 0x1170000898000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p13_3 : Segment leftIds iso32790 (grid leftK13 subR13_3) bits13_3 := by decide +kernel
def subR13_4 : List (List N) := [[11, 13, 14, 28, 31], [11, 13, 16, 19, 31], [11, 13, 16, 21, 31], [11, 13, 16, 22, 31], [11, 13, 16, 25, 31], [11, 13, 16, 26, 31], [11, 13, 16, 28, 31], [11, 13, 19, 21, 31], [11, 13, 19, 22, 31], [11, 13, 19, 25, 31], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 22, 31], [11, 13, 21, 25, 31], [11, 13, 21, 26, 31], [11, 13, 21, 28, 31], [11, 13, 22, 25, 31], [11, 13, 22, 26, 31], [11, 13, 22, 28, 31], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 31], [11, 14, 16, 21, 31], [11, 14, 16, 22, 31], [11, 14, 16, 25, 31], [11, 14, 16, 26, 31], [11, 14, 16, 28, 31], [11, 14, 19, 21, 31], [11, 14, 19, 22, 31], [11, 14, 19, 25, 31], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 22, 31], [11, 14, 21, 25, 31], [11, 14, 21, 26, 31], [11, 14, 21, 28, 31], [11, 14, 22, 25, 31], [11, 14, 22, 26, 31], [11, 14, 22, 28, 31], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [13, 14, 16, 19, 31], [13, 14, 16, 21, 31], [13, 14, 16, 22, 31], [13, 14, 16, 25, 31], [13, 14, 16, 26, 31], [13, 14, 16, 28, 31], [13, 14, 19, 21, 31], [13, 14, 19, 22, 31], [13, 14, 19, 25, 31], [13, 14, 19, 26, 31], [13, 14, 19, 28, 31], [13, 14, 21, 22, 31], [13, 14, 21, 25, 31], [13, 14, 21, 26, 31], [13, 14, 21, 28, 31], [13, 14, 22, 25, 31], [13, 14, 22, 26, 31], [13, 14, 22, 28, 31], [13, 14, 25, 26, 31], [13, 14, 25, 28, 31], [13, 14, 26, 28, 31]]
def bits13_4 := refs25 64 5 0x1170000898000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p13_4 : Segment leftIds iso32790 (grid leftK13 subR13_4) bits13_4 := by decide +kernel
def clues13 := bits13_0 ++ bits13_1 ++ bits13_2 ++ bits13_3 ++ bits13_4
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece13 : Segment leftIds iso32790 (grid leftK13 rightK) clues13 := by
  have eq : rightK = subR13_0 ++ subR13_1 ++ subR13_2 ++ subR13_3 ++ subR13_4 := by decide +kernel
  rw [eq]
  exact (joinRight (joinRight (joinRight (joinRight p13_0 p13_1 rfl) p13_2 rfl) p13_3 rfl) p13_4 rfl)
def subR14_0 : List (List N) := [[7, 8, 11, 13, 14], [7, 8, 11, 13, 16], [7, 8, 11, 13, 19], [7, 8, 11, 13, 21], [7, 8, 11, 13, 22], [7, 8, 11, 13, 25], [7, 8, 11, 13, 26], [7, 8, 11, 13, 28], [7, 8, 11, 13, 31], [7, 8, 11, 14, 16], [7, 8, 11, 14, 19], [7, 8, 11, 14, 21], [7, 8, 11, 14, 22], [7, 8, 11, 14, 25], [7, 8, 11, 14, 26], [7, 8, 11, 14, 28], [7, 8, 11, 14, 31], [7, 8, 11, 16, 31], [7, 8, 11, 19, 31], [7, 8, 11, 21, 31], [7, 8, 11, 22, 31], [7, 8, 11, 25, 31], [7, 8, 11, 26, 31], [7, 8, 11, 28, 31], [7, 8, 13, 14, 16], [7, 8, 13, 14, 19], [7, 8, 13, 14, 21], [7, 8, 13, 14, 22], [7, 8, 13, 14, 25], [7, 8, 13, 14, 26], [7, 8, 13, 14, 28], [7, 8, 13, 14, 31], [7, 8, 13, 16, 31], [7, 8, 13, 19, 31], [7, 8, 13, 21, 31], [7, 8, 13, 22, 31], [7, 8, 13, 25, 31], [7, 8, 13, 26, 31], [7, 8, 13, 28, 31], [7, 8, 14, 16, 31], [7, 8, 14, 19, 31], [7, 8, 14, 21, 31], [7, 8, 14, 22, 31], [7, 8, 14, 25, 31], [7, 8, 14, 26, 31], [7, 8, 14, 28, 31], [7, 11, 13, 14, 16], [7, 11, 13, 14, 19], [7, 11, 13, 14, 21], [7, 11, 13, 14, 22], [7, 11, 13, 14, 25], [7, 11, 13, 14, 26], [7, 11, 13, 14, 28], [7, 11, 13, 16, 19], [7, 11, 13, 16, 21], [7, 11, 13, 16, 22], [7, 11, 13, 16, 25], [7, 11, 13, 16, 26], [7, 11, 13, 16, 28], [7, 11, 13, 16, 31], [7, 11, 13, 19, 21], [7, 11, 13, 19, 22], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26]]
def bits14_0 := refs25 64 11 0x7e0c0001050000820011c10000208000104000101010101028002c1c00020a0000000000020000000209
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p14_0 : Segment leftIds iso32790 (grid leftK14 subR14_0) bits14_0 := by decide +kernel
def subR14_1 : List (List N) := [[7, 11, 13, 19, 28], [7, 11, 13, 19, 31], [7, 11, 13, 21, 22], [7, 11, 13, 21, 25], [7, 11, 13, 21, 26], [7, 11, 13, 21, 28], [7, 11, 13, 21, 31], [7, 11, 13, 22, 25], [7, 11, 13, 22, 26], [7, 11, 13, 22, 28], [7, 11, 13, 22, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 28], [7, 11, 13, 25, 31], [7, 11, 13, 26, 28], [7, 11, 13, 26, 31], [7, 11, 13, 28, 31], [7, 11, 14, 16, 19], [7, 11, 14, 16, 21], [7, 11, 14, 16, 22], [7, 11, 14, 16, 25], [7, 11, 14, 16, 26], [7, 11, 14, 16, 28], [7, 11, 14, 16, 31], [7, 11, 14, 19, 21], [7, 11, 14, 19, 22], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 28], [7, 11, 14, 19, 31], [7, 11, 14, 21, 22], [7, 11, 14, 21, 25], [7, 11, 14, 21, 26], [7, 11, 14, 21, 28], [7, 11, 14, 21, 31], [7, 11, 14, 22, 25], [7, 11, 14, 22, 26], [7, 11, 14, 22, 28], [7, 11, 14, 22, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 28], [7, 11, 14, 25, 31], [7, 11, 14, 26, 28], [7, 11, 14, 26, 31], [7, 11, 14, 28, 31], [7, 11, 16, 19, 31], [7, 11, 16, 21, 31], [7, 11, 16, 22, 31], [7, 11, 16, 25, 31], [7, 11, 16, 26, 31], [7, 11, 16, 28, 31], [7, 11, 19, 21, 31], [7, 11, 19, 22, 31], [7, 11, 19, 25, 31], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 22, 31], [7, 11, 21, 25, 31], [7, 11, 21, 26, 31], [7, 11, 21, 28, 31], [7, 11, 22, 25, 31], [7, 11, 22, 26, 31], [7, 11, 22, 28, 31], [7, 11, 25, 26, 31]]
def bits14_1 := refs25 64 8 0x10101010100000300014100400000004080001060000898000424000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p14_1 : Segment leftIds iso32790 (grid leftK14 subR14_1) bits14_1 := by decide +kernel
def subR14_2 : List (List N) := [[7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 14, 16, 19], [7, 13, 14, 16, 21], [7, 13, 14, 16, 22], [7, 13, 14, 16, 25], [7, 13, 14, 16, 26], [7, 13, 14, 16, 28], [7, 13, 14, 16, 31], [7, 13, 14, 19, 21], [7, 13, 14, 19, 22], [7, 13, 14, 19, 25], [7, 13, 14, 19, 26], [7, 13, 14, 19, 28], [7, 13, 14, 19, 31], [7, 13, 14, 21, 22], [7, 13, 14, 21, 25], [7, 13, 14, 21, 26], [7, 13, 14, 21, 28], [7, 13, 14, 21, 31], [7, 13, 14, 22, 25], [7, 13, 14, 22, 26], [7, 13, 14, 22, 28], [7, 13, 14, 22, 31], [7, 13, 14, 25, 26], [7, 13, 14, 25, 28], [7, 13, 14, 25, 31], [7, 13, 14, 26, 28], [7, 13, 14, 26, 31], [7, 13, 14, 28, 31], [7, 13, 16, 19, 31], [7, 13, 16, 21, 31], [7, 13, 16, 22, 31], [7, 13, 16, 25, 31], [7, 13, 16, 26, 31], [7, 13, 16, 28, 31], [7, 13, 19, 21, 31], [7, 13, 19, 22, 31], [7, 13, 19, 25, 31], [7, 13, 19, 26, 31], [7, 13, 19, 28, 31], [7, 13, 21, 22, 31], [7, 13, 21, 25, 31], [7, 13, 21, 26, 31], [7, 13, 21, 28, 31], [7, 13, 22, 25, 31], [7, 13, 22, 26, 31], [7, 13, 22, 28, 31], [7, 13, 25, 26, 31], [7, 13, 25, 28, 31], [7, 13, 26, 28, 31], [7, 14, 16, 19, 31], [7, 14, 16, 21, 31], [7, 14, 16, 22, 31], [7, 14, 16, 25, 31], [7, 14, 16, 26, 31], [7, 14, 16, 28, 31], [7, 14, 19, 21, 31], [7, 14, 19, 22, 31], [7, 14, 19, 25, 31], [7, 14, 19, 26, 31], [7, 14, 19, 28, 31], [7, 14, 21, 22, 31], [7, 14, 21, 25, 31]]
def bits14_2 := refs25 64 6 0x2000108000089800042400020802020000000000020000000200020202020211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p14_2 : Segment leftIds iso32790 (grid leftK14 subR14_2) bits14_2 := by decide +kernel
def subR14_3 : List (List N) := [[7, 14, 21, 26, 31], [7, 14, 21, 28, 31], [7, 14, 22, 25, 31], [7, 14, 22, 26, 31], [7, 14, 22, 28, 31], [7, 14, 25, 26, 31], [7, 14, 25, 28, 31], [7, 14, 26, 28, 31], [8, 11, 13, 14, 16], [8, 11, 13, 14, 19], [8, 11, 13, 14, 21], [8, 11, 13, 14, 22], [8, 11, 13, 14, 25], [8, 11, 13, 14, 26], [8, 11, 13, 14, 28], [8, 11, 13, 14, 31], [8, 11, 13, 16, 31], [8, 11, 13, 19, 31], [8, 11, 13, 21, 31], [8, 11, 13, 22, 31], [8, 11, 13, 25, 31], [8, 11, 13, 26, 31], [8, 11, 13, 28, 31], [8, 11, 14, 16, 31], [8, 11, 14, 19, 31], [8, 11, 14, 21, 31], [8, 11, 14, 22, 31], [8, 11, 14, 25, 31], [8, 11, 14, 26, 31], [8, 11, 14, 28, 31], [8, 13, 14, 16, 31], [8, 13, 14, 19, 31], [8, 13, 14, 21, 31], [8, 13, 14, 22, 31], [8, 13, 14, 25, 31], [8, 13, 14, 26, 31], [8, 13, 14, 28, 31], [11, 13, 14, 16, 19], [11, 13, 14, 16, 21], [11, 13, 14, 16, 22], [11, 13, 14, 16, 25], [11, 13, 14, 16, 26], [11, 13, 14, 16, 28], [11, 13, 14, 16, 31], [11, 13, 14, 19, 21], [11, 13, 14, 19, 22], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 28], [11, 13, 14, 19, 31], [11, 13, 14, 21, 22], [11, 13, 14, 21, 25], [11, 13, 14, 21, 26], [11, 13, 14, 21, 28], [11, 13, 14, 21, 31], [11, 13, 14, 22, 25], [11, 13, 14, 22, 26], [11, 13, 14, 22, 28], [11, 13, 14, 22, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 28], [11, 13, 14, 25, 31], [11, 13, 14, 26, 28], [11, 13, 14, 26, 31]]
def bits14_3 := refs25 64 8 0x10101800dc1000020e000b0e000c82800080400320a00000002000002000002020202020000000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p14_3 : Segment leftIds iso32790 (grid leftK14 subR14_3) bits14_3 := by decide +kernel
def subR14_4 : List (List N) := [[11, 13, 14, 28, 31], [11, 13, 16, 19, 31], [11, 13, 16, 21, 31], [11, 13, 16, 22, 31], [11, 13, 16, 25, 31], [11, 13, 16, 26, 31], [11, 13, 16, 28, 31], [11, 13, 19, 21, 31], [11, 13, 19, 22, 31], [11, 13, 19, 25, 31], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 22, 31], [11, 13, 21, 25, 31], [11, 13, 21, 26, 31], [11, 13, 21, 28, 31], [11, 13, 22, 25, 31], [11, 13, 22, 26, 31], [11, 13, 22, 28, 31], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 31], [11, 14, 16, 21, 31], [11, 14, 16, 22, 31], [11, 14, 16, 25, 31], [11, 14, 16, 26, 31], [11, 14, 16, 28, 31], [11, 14, 19, 21, 31], [11, 14, 19, 22, 31], [11, 14, 19, 25, 31], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 22, 31], [11, 14, 21, 25, 31], [11, 14, 21, 26, 31], [11, 14, 21, 28, 31], [11, 14, 22, 25, 31], [11, 14, 22, 26, 31], [11, 14, 22, 28, 31], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [13, 14, 16, 19, 31], [13, 14, 16, 21, 31], [13, 14, 16, 22, 31], [13, 14, 16, 25, 31], [13, 14, 16, 26, 31], [13, 14, 16, 28, 31], [13, 14, 19, 21, 31], [13, 14, 19, 22, 31], [13, 14, 19, 25, 31], [13, 14, 19, 26, 31], [13, 14, 19, 28, 31], [13, 14, 21, 22, 31], [13, 14, 21, 25, 31], [13, 14, 21, 26, 31], [13, 14, 21, 28, 31], [13, 14, 22, 25, 31], [13, 14, 22, 26, 31], [13, 14, 22, 28, 31], [13, 14, 25, 26, 31], [13, 14, 25, 28, 31], [13, 14, 26, 28, 31]]
def bits14_4 := refs25 64 10 0x320a020000168400000080008000018000212000104010000000000028000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p14_4 : Segment leftIds iso32790 (grid leftK14 subR14_4) bits14_4 := by decide +kernel
def clues14 := bits14_0 ++ bits14_1 ++ bits14_2 ++ bits14_3 ++ bits14_4
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece14 : Segment leftIds iso32790 (grid leftK14 rightK) clues14 := by
  have eq : rightK = subR14_0 ++ subR14_1 ++ subR14_2 ++ subR14_3 ++ subR14_4 := by decide +kernel
  rw [eq]
  exact (joinRight (joinRight (joinRight (joinRight p14_0 p14_1 rfl) p14_2 rfl) p14_3 rfl) p14_4 rfl)
def subR15_0 : List (List N) := [[7, 8, 11, 13, 14], [7, 8, 11, 13, 16], [7, 8, 11, 13, 19], [7, 8, 11, 13, 21], [7, 8, 11, 13, 22], [7, 8, 11, 13, 25], [7, 8, 11, 13, 26], [7, 8, 11, 13, 28], [7, 8, 11, 13, 31], [7, 8, 11, 14, 16], [7, 8, 11, 14, 19], [7, 8, 11, 14, 21], [7, 8, 11, 14, 22], [7, 8, 11, 14, 25], [7, 8, 11, 14, 26], [7, 8, 11, 14, 28], [7, 8, 11, 14, 31], [7, 8, 11, 16, 31], [7, 8, 11, 19, 31], [7, 8, 11, 21, 31], [7, 8, 11, 22, 31], [7, 8, 11, 25, 31], [7, 8, 11, 26, 31], [7, 8, 11, 28, 31], [7, 8, 13, 14, 16], [7, 8, 13, 14, 19], [7, 8, 13, 14, 21], [7, 8, 13, 14, 22], [7, 8, 13, 14, 25], [7, 8, 13, 14, 26], [7, 8, 13, 14, 28], [7, 8, 13, 14, 31], [7, 8, 13, 16, 31], [7, 8, 13, 19, 31], [7, 8, 13, 21, 31], [7, 8, 13, 22, 31], [7, 8, 13, 25, 31], [7, 8, 13, 26, 31], [7, 8, 13, 28, 31], [7, 8, 14, 16, 31], [7, 8, 14, 19, 31], [7, 8, 14, 21, 31], [7, 8, 14, 22, 31], [7, 8, 14, 25, 31], [7, 8, 14, 26, 31], [7, 8, 14, 28, 31], [7, 11, 13, 14, 16], [7, 11, 13, 14, 19], [7, 11, 13, 14, 21], [7, 11, 13, 14, 22], [7, 11, 13, 14, 25], [7, 11, 13, 14, 26], [7, 11, 13, 14, 28], [7, 11, 13, 16, 19], [7, 11, 13, 16, 21], [7, 11, 13, 16, 22], [7, 11, 13, 16, 25], [7, 11, 13, 16, 26], [7, 11, 13, 16, 28], [7, 11, 13, 16, 31], [7, 11, 13, 19, 21], [7, 11, 13, 19, 22], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26]]
def bits15_0 := refs25 64 7 0x16420005a1c0800000086810201010201010102020202020202038000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p15_0 : Segment leftIds iso32790 (grid leftK15 subR15_0) bits15_0 := by decide +kernel
def subR15_1 : List (List N) := [[7, 11, 13, 19, 28], [7, 11, 13, 19, 31], [7, 11, 13, 21, 22], [7, 11, 13, 21, 25], [7, 11, 13, 21, 26], [7, 11, 13, 21, 28], [7, 11, 13, 21, 31], [7, 11, 13, 22, 25], [7, 11, 13, 22, 26], [7, 11, 13, 22, 28], [7, 11, 13, 22, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 28], [7, 11, 13, 25, 31], [7, 11, 13, 26, 28], [7, 11, 13, 26, 31], [7, 11, 13, 28, 31], [7, 11, 14, 16, 19], [7, 11, 14, 16, 21], [7, 11, 14, 16, 22], [7, 11, 14, 16, 25], [7, 11, 14, 16, 26], [7, 11, 14, 16, 28], [7, 11, 14, 16, 31], [7, 11, 14, 19, 21], [7, 11, 14, 19, 22], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 28], [7, 11, 14, 19, 31], [7, 11, 14, 21, 22], [7, 11, 14, 21, 25], [7, 11, 14, 21, 26], [7, 11, 14, 21, 28], [7, 11, 14, 21, 31], [7, 11, 14, 22, 25], [7, 11, 14, 22, 26], [7, 11, 14, 22, 28], [7, 11, 14, 22, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 28], [7, 11, 14, 25, 31], [7, 11, 14, 26, 28], [7, 11, 14, 26, 31], [7, 11, 14, 28, 31], [7, 11, 16, 19, 31], [7, 11, 16, 21, 31], [7, 11, 16, 22, 31], [7, 11, 16, 25, 31], [7, 11, 16, 26, 31], [7, 11, 16, 28, 31], [7, 11, 19, 21, 31], [7, 11, 19, 22, 31], [7, 11, 19, 25, 31], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 22, 31], [7, 11, 21, 25, 31], [7, 11, 21, 26, 31], [7, 11, 21, 28, 31], [7, 11, 22, 25, 31], [7, 11, 22, 26, 31], [7, 11, 22, 28, 31], [7, 11, 25, 26, 31]]
def bits15_1 := refs25 64 9 0x430b0002840006c201000000904040204020202040404040000420000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p15_1 : Segment leftIds iso32790 (grid leftK15 subR15_1) bits15_1 := by decide +kernel
def subR15_2 : List (List N) := [[7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 14, 16, 19], [7, 13, 14, 16, 21], [7, 13, 14, 16, 22], [7, 13, 14, 16, 25], [7, 13, 14, 16, 26], [7, 13, 14, 16, 28], [7, 13, 14, 16, 31], [7, 13, 14, 19, 21], [7, 13, 14, 19, 22], [7, 13, 14, 19, 25], [7, 13, 14, 19, 26], [7, 13, 14, 19, 28], [7, 13, 14, 19, 31], [7, 13, 14, 21, 22], [7, 13, 14, 21, 25], [7, 13, 14, 21, 26], [7, 13, 14, 21, 28], [7, 13, 14, 21, 31], [7, 13, 14, 22, 25], [7, 13, 14, 22, 26], [7, 13, 14, 22, 28], [7, 13, 14, 22, 31], [7, 13, 14, 25, 26], [7, 13, 14, 25, 28], [7, 13, 14, 25, 31], [7, 13, 14, 26, 28], [7, 13, 14, 26, 31], [7, 13, 14, 28, 31], [7, 13, 16, 19, 31], [7, 13, 16, 21, 31], [7, 13, 16, 22, 31], [7, 13, 16, 25, 31], [7, 13, 16, 26, 31], [7, 13, 16, 28, 31], [7, 13, 19, 21, 31], [7, 13, 19, 22, 31], [7, 13, 19, 25, 31], [7, 13, 19, 26, 31], [7, 13, 19, 28, 31], [7, 13, 21, 22, 31], [7, 13, 21, 25, 31], [7, 13, 21, 26, 31], [7, 13, 21, 28, 31], [7, 13, 22, 25, 31], [7, 13, 22, 26, 31], [7, 13, 22, 28, 31], [7, 13, 25, 26, 31], [7, 13, 25, 28, 31], [7, 13, 26, 28, 31], [7, 14, 16, 19, 31], [7, 14, 16, 21, 31], [7, 14, 16, 22, 31], [7, 14, 16, 25, 31], [7, 14, 16, 26, 31], [7, 14, 16, 28, 31], [7, 14, 19, 21, 31], [7, 14, 19, 22, 31], [7, 14, 19, 25, 31], [7, 14, 19, 26, 31], [7, 14, 19, 28, 31], [7, 14, 21, 22, 31], [7, 14, 21, 25, 31]]
def bits15_2 := refs25 64 9 0x490b0018868005c180006080804040403000082820202020101014000208080808080804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p15_2 : Segment leftIds iso32790 (grid leftK15 subR15_2) bits15_2 := by decide +kernel
def subR15_3 : List (List N) := [[7, 14, 21, 26, 31], [7, 14, 21, 28, 31], [7, 14, 22, 25, 31], [7, 14, 22, 26, 31], [7, 14, 22, 28, 31], [7, 14, 25, 26, 31], [7, 14, 25, 28, 31], [7, 14, 26, 28, 31], [8, 11, 13, 14, 16], [8, 11, 13, 14, 19], [8, 11, 13, 14, 21], [8, 11, 13, 14, 22], [8, 11, 13, 14, 25], [8, 11, 13, 14, 26], [8, 11, 13, 14, 28], [8, 11, 13, 14, 31], [8, 11, 13, 16, 31], [8, 11, 13, 19, 31], [8, 11, 13, 21, 31], [8, 11, 13, 22, 31], [8, 11, 13, 25, 31], [8, 11, 13, 26, 31], [8, 11, 13, 28, 31], [8, 11, 14, 16, 31], [8, 11, 14, 19, 31], [8, 11, 14, 21, 31], [8, 11, 14, 22, 31], [8, 11, 14, 25, 31], [8, 11, 14, 26, 31], [8, 11, 14, 28, 31], [8, 13, 14, 16, 31], [8, 13, 14, 19, 31], [8, 13, 14, 21, 31], [8, 13, 14, 22, 31], [8, 13, 14, 25, 31], [8, 13, 14, 26, 31], [8, 13, 14, 28, 31], [11, 13, 14, 16, 19], [11, 13, 14, 16, 21], [11, 13, 14, 16, 22], [11, 13, 14, 16, 25], [11, 13, 14, 16, 26], [11, 13, 14, 16, 28], [11, 13, 14, 16, 31], [11, 13, 14, 19, 21], [11, 13, 14, 19, 22], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 28], [11, 13, 14, 19, 31], [11, 13, 14, 21, 22], [11, 13, 14, 21, 25], [11, 13, 14, 21, 26], [11, 13, 14, 21, 28], [11, 13, 14, 21, 31], [11, 13, 14, 22, 25], [11, 13, 14, 22, 26], [11, 13, 14, 22, 28], [11, 13, 14, 22, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 28], [11, 13, 14, 25, 31], [11, 13, 14, 26, 28], [11, 13, 14, 26, 31]]
def bits15_3 := refs25 64 10 0x5210002509000f84000ac1000420a08000003820101004001e080408040404080808080408040b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p15_3 : Segment leftIds iso32790 (grid leftK15 subR15_3) bits15_3 := by decide +kernel
def subR15_4 : List (List N) := [[11, 13, 14, 28, 31], [11, 13, 16, 19, 31], [11, 13, 16, 21, 31], [11, 13, 16, 22, 31], [11, 13, 16, 25, 31], [11, 13, 16, 26, 31], [11, 13, 16, 28, 31], [11, 13, 19, 21, 31], [11, 13, 19, 22, 31], [11, 13, 19, 25, 31], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 22, 31], [11, 13, 21, 25, 31], [11, 13, 21, 26, 31], [11, 13, 21, 28, 31], [11, 13, 22, 25, 31], [11, 13, 22, 26, 31], [11, 13, 22, 28, 31], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 31], [11, 14, 16, 21, 31], [11, 14, 16, 22, 31], [11, 14, 16, 25, 31], [11, 14, 16, 26, 31], [11, 14, 16, 28, 31], [11, 14, 19, 21, 31], [11, 14, 19, 22, 31], [11, 14, 19, 25, 31], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 22, 31], [11, 14, 21, 25, 31], [11, 14, 21, 26, 31], [11, 14, 21, 28, 31], [11, 14, 22, 25, 31], [11, 14, 22, 26, 31], [11, 14, 22, 28, 31], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [13, 14, 16, 19, 31], [13, 14, 16, 21, 31], [13, 14, 16, 22, 31], [13, 14, 16, 25, 31], [13, 14, 16, 26, 31], [13, 14, 16, 28, 31], [13, 14, 19, 21, 31], [13, 14, 19, 22, 31], [13, 14, 19, 25, 31], [13, 14, 19, 26, 31], [13, 14, 19, 28, 31], [13, 14, 21, 22, 31], [13, 14, 21, 25, 31], [13, 14, 21, 26, 31], [13, 14, 21, 28, 31], [13, 14, 22, 25, 31], [13, 14, 22, 26, 31], [13, 14, 22, 28, 31], [13, 14, 25, 26, 31], [13, 14, 25, 28, 31], [13, 14, 26, 28, 31]]
def bits15_4 := refs25 64 11 0x101010200c0002120001040003828000c10100808080600010504040202018000424000208080808080804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p15_4 : Segment leftIds iso32790 (grid leftK15 subR15_4) bits15_4 := by decide +kernel
def clues15 := bits15_0 ++ bits15_1 ++ bits15_2 ++ bits15_3 ++ bits15_4
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece15 : Segment leftIds iso32790 (grid leftK15 rightK) clues15 := by
  have eq : rightK = subR15_0 ++ subR15_1 ++ subR15_2 ++ subR15_3 ++ subR15_4 := by decide +kernel
  rw [eq]
  exact (joinRight (joinRight (joinRight (joinRight p15_0 p15_1 rfl) p15_2 rfl) p15_3 rfl) p15_4 rfl)
def subR16_0 : List (List N) := [[7, 8, 11, 13, 14], [7, 8, 11, 13, 16], [7, 8, 11, 13, 19], [7, 8, 11, 13, 21], [7, 8, 11, 13, 22], [7, 8, 11, 13, 25], [7, 8, 11, 13, 26], [7, 8, 11, 13, 28], [7, 8, 11, 13, 31], [7, 8, 11, 14, 16], [7, 8, 11, 14, 19], [7, 8, 11, 14, 21], [7, 8, 11, 14, 22], [7, 8, 11, 14, 25], [7, 8, 11, 14, 26], [7, 8, 11, 14, 28], [7, 8, 11, 14, 31], [7, 8, 11, 16, 31], [7, 8, 11, 19, 31], [7, 8, 11, 21, 31], [7, 8, 11, 22, 31], [7, 8, 11, 25, 31], [7, 8, 11, 26, 31], [7, 8, 11, 28, 31], [7, 8, 13, 14, 16], [7, 8, 13, 14, 19], [7, 8, 13, 14, 21], [7, 8, 13, 14, 22], [7, 8, 13, 14, 25], [7, 8, 13, 14, 26], [7, 8, 13, 14, 28], [7, 8, 13, 14, 31], [7, 8, 13, 16, 31], [7, 8, 13, 19, 31], [7, 8, 13, 21, 31], [7, 8, 13, 22, 31], [7, 8, 13, 25, 31], [7, 8, 13, 26, 31], [7, 8, 13, 28, 31], [7, 8, 14, 16, 31], [7, 8, 14, 19, 31], [7, 8, 14, 21, 31], [7, 8, 14, 22, 31], [7, 8, 14, 25, 31], [7, 8, 14, 26, 31], [7, 8, 14, 28, 31], [7, 11, 13, 14, 16], [7, 11, 13, 14, 19], [7, 11, 13, 14, 21], [7, 11, 13, 14, 22], [7, 11, 13, 14, 25], [7, 11, 13, 14, 26], [7, 11, 13, 14, 28], [7, 11, 13, 16, 19], [7, 11, 13, 16, 21], [7, 11, 13, 16, 22], [7, 11, 13, 16, 25], [7, 11, 13, 16, 26], [7, 11, 13, 16, 28], [7, 11, 13, 16, 31], [7, 11, 13, 19, 21], [7, 11, 13, 19, 22], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26]]
def bits16_0 := refs25 64 5 0x1170000898000424000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p16_0 : Segment leftIds iso32790 (grid leftK16 subR16_0) bits16_0 := by decide +kernel
def subR16_1 : List (List N) := [[7, 11, 13, 19, 28], [7, 11, 13, 19, 31], [7, 11, 13, 21, 22], [7, 11, 13, 21, 25], [7, 11, 13, 21, 26], [7, 11, 13, 21, 28], [7, 11, 13, 21, 31], [7, 11, 13, 22, 25], [7, 11, 13, 22, 26], [7, 11, 13, 22, 28], [7, 11, 13, 22, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 28], [7, 11, 13, 25, 31], [7, 11, 13, 26, 28], [7, 11, 13, 26, 31], [7, 11, 13, 28, 31], [7, 11, 14, 16, 19], [7, 11, 14, 16, 21], [7, 11, 14, 16, 22], [7, 11, 14, 16, 25], [7, 11, 14, 16, 26], [7, 11, 14, 16, 28], [7, 11, 14, 16, 31], [7, 11, 14, 19, 21], [7, 11, 14, 19, 22], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 28], [7, 11, 14, 19, 31], [7, 11, 14, 21, 22], [7, 11, 14, 21, 25], [7, 11, 14, 21, 26], [7, 11, 14, 21, 28], [7, 11, 14, 21, 31], [7, 11, 14, 22, 25], [7, 11, 14, 22, 26], [7, 11, 14, 22, 28], [7, 11, 14, 22, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 28], [7, 11, 14, 25, 31], [7, 11, 14, 26, 28], [7, 11, 14, 26, 31], [7, 11, 14, 28, 31], [7, 11, 16, 19, 31], [7, 11, 16, 21, 31], [7, 11, 16, 22, 31], [7, 11, 16, 25, 31], [7, 11, 16, 26, 31], [7, 11, 16, 28, 31], [7, 11, 19, 21, 31], [7, 11, 19, 22, 31], [7, 11, 19, 25, 31], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 22, 31], [7, 11, 21, 25, 31], [7, 11, 21, 26, 31], [7, 11, 21, 28, 31], [7, 11, 22, 25, 31], [7, 11, 22, 26, 31], [7, 11, 22, 28, 31], [7, 11, 25, 26, 31]]
def bits16_1 := refs25 64 5 0x1170000898000424000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p16_1 : Segment leftIds iso32790 (grid leftK16 subR16_1) bits16_1 := by decide +kernel
def subR16_2 : List (List N) := [[7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 14, 16, 19], [7, 13, 14, 16, 21], [7, 13, 14, 16, 22], [7, 13, 14, 16, 25], [7, 13, 14, 16, 26], [7, 13, 14, 16, 28], [7, 13, 14, 16, 31], [7, 13, 14, 19, 21], [7, 13, 14, 19, 22], [7, 13, 14, 19, 25], [7, 13, 14, 19, 26], [7, 13, 14, 19, 28], [7, 13, 14, 19, 31], [7, 13, 14, 21, 22], [7, 13, 14, 21, 25], [7, 13, 14, 21, 26], [7, 13, 14, 21, 28], [7, 13, 14, 21, 31], [7, 13, 14, 22, 25], [7, 13, 14, 22, 26], [7, 13, 14, 22, 28], [7, 13, 14, 22, 31], [7, 13, 14, 25, 26], [7, 13, 14, 25, 28], [7, 13, 14, 25, 31], [7, 13, 14, 26, 28], [7, 13, 14, 26, 31], [7, 13, 14, 28, 31], [7, 13, 16, 19, 31], [7, 13, 16, 21, 31], [7, 13, 16, 22, 31], [7, 13, 16, 25, 31], [7, 13, 16, 26, 31], [7, 13, 16, 28, 31], [7, 13, 19, 21, 31], [7, 13, 19, 22, 31], [7, 13, 19, 25, 31], [7, 13, 19, 26, 31], [7, 13, 19, 28, 31], [7, 13, 21, 22, 31], [7, 13, 21, 25, 31], [7, 13, 21, 26, 31], [7, 13, 21, 28, 31], [7, 13, 22, 25, 31], [7, 13, 22, 26, 31], [7, 13, 22, 28, 31], [7, 13, 25, 26, 31], [7, 13, 25, 28, 31], [7, 13, 26, 28, 31], [7, 14, 16, 19, 31], [7, 14, 16, 21, 31], [7, 14, 16, 22, 31], [7, 14, 16, 25, 31], [7, 14, 16, 26, 31], [7, 14, 16, 28, 31], [7, 14, 19, 21, 31], [7, 14, 19, 22, 31], [7, 14, 19, 25, 31], [7, 14, 19, 26, 31], [7, 14, 19, 28, 31], [7, 14, 21, 22, 31], [7, 14, 21, 25, 31]]
def bits16_2 := refs25 64 5 0x1170000898000424000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p16_2 : Segment leftIds iso32790 (grid leftK16 subR16_2) bits16_2 := by decide +kernel
def subR16_3 : List (List N) := [[7, 14, 21, 26, 31], [7, 14, 21, 28, 31], [7, 14, 22, 25, 31], [7, 14, 22, 26, 31], [7, 14, 22, 28, 31], [7, 14, 25, 26, 31], [7, 14, 25, 28, 31], [7, 14, 26, 28, 31], [8, 11, 13, 14, 16], [8, 11, 13, 14, 19], [8, 11, 13, 14, 21], [8, 11, 13, 14, 22], [8, 11, 13, 14, 25], [8, 11, 13, 14, 26], [8, 11, 13, 14, 28], [8, 11, 13, 14, 31], [8, 11, 13, 16, 31], [8, 11, 13, 19, 31], [8, 11, 13, 21, 31], [8, 11, 13, 22, 31], [8, 11, 13, 25, 31], [8, 11, 13, 26, 31], [8, 11, 13, 28, 31], [8, 11, 14, 16, 31], [8, 11, 14, 19, 31], [8, 11, 14, 21, 31], [8, 11, 14, 22, 31], [8, 11, 14, 25, 31], [8, 11, 14, 26, 31], [8, 11, 14, 28, 31], [8, 13, 14, 16, 31], [8, 13, 14, 19, 31], [8, 13, 14, 21, 31], [8, 13, 14, 22, 31], [8, 13, 14, 25, 31], [8, 13, 14, 26, 31], [8, 13, 14, 28, 31], [11, 13, 14, 16, 19], [11, 13, 14, 16, 21], [11, 13, 14, 16, 22], [11, 13, 14, 16, 25], [11, 13, 14, 16, 26], [11, 13, 14, 16, 28], [11, 13, 14, 16, 31], [11, 13, 14, 19, 21], [11, 13, 14, 19, 22], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 28], [11, 13, 14, 19, 31], [11, 13, 14, 21, 22], [11, 13, 14, 21, 25], [11, 13, 14, 21, 26], [11, 13, 14, 21, 28], [11, 13, 14, 21, 31], [11, 13, 14, 22, 25], [11, 13, 14, 22, 26], [11, 13, 14, 22, 28], [11, 13, 14, 22, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 28], [11, 13, 14, 25, 31], [11, 13, 14, 26, 28], [11, 13, 14, 26, 31]]
def bits16_3 := refs25 64 5 0x1170000898000424000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p16_3 : Segment leftIds iso32790 (grid leftK16 subR16_3) bits16_3 := by decide +kernel
def subR16_4 : List (List N) := [[11, 13, 14, 28, 31], [11, 13, 16, 19, 31], [11, 13, 16, 21, 31], [11, 13, 16, 22, 31], [11, 13, 16, 25, 31], [11, 13, 16, 26, 31], [11, 13, 16, 28, 31], [11, 13, 19, 21, 31], [11, 13, 19, 22, 31], [11, 13, 19, 25, 31], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 22, 31], [11, 13, 21, 25, 31], [11, 13, 21, 26, 31], [11, 13, 21, 28, 31], [11, 13, 22, 25, 31], [11, 13, 22, 26, 31], [11, 13, 22, 28, 31], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 31], [11, 14, 16, 21, 31], [11, 14, 16, 22, 31], [11, 14, 16, 25, 31], [11, 14, 16, 26, 31], [11, 14, 16, 28, 31], [11, 14, 19, 21, 31], [11, 14, 19, 22, 31], [11, 14, 19, 25, 31], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 22, 31], [11, 14, 21, 25, 31], [11, 14, 21, 26, 31], [11, 14, 21, 28, 31], [11, 14, 22, 25, 31], [11, 14, 22, 26, 31], [11, 14, 22, 28, 31], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [13, 14, 16, 19, 31], [13, 14, 16, 21, 31], [13, 14, 16, 22, 31], [13, 14, 16, 25, 31], [13, 14, 16, 26, 31], [13, 14, 16, 28, 31], [13, 14, 19, 21, 31], [13, 14, 19, 22, 31], [13, 14, 19, 25, 31], [13, 14, 19, 26, 31], [13, 14, 19, 28, 31], [13, 14, 21, 22, 31], [13, 14, 21, 25, 31], [13, 14, 21, 26, 31], [13, 14, 21, 28, 31], [13, 14, 22, 25, 31], [13, 14, 22, 26, 31], [13, 14, 22, 28, 31], [13, 14, 25, 26, 31], [13, 14, 25, 28, 31], [13, 14, 26, 28, 31]]
def bits16_4 := refs25 64 5 0x1170000898000424000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p16_4 : Segment leftIds iso32790 (grid leftK16 subR16_4) bits16_4 := by decide +kernel
def clues16 := bits16_0 ++ bits16_1 ++ bits16_2 ++ bits16_3 ++ bits16_4
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece16 : Segment leftIds iso32790 (grid leftK16 rightK) clues16 := by
  have eq : rightK = subR16_0 ++ subR16_1 ++ subR16_2 ++ subR16_3 ++ subR16_4 := by decide +kernel
  rw [eq]
  exact (joinRight (joinRight (joinRight (joinRight p16_0 p16_1 rfl) p16_2 rfl) p16_3 rfl) p16_4 rfl)
def subR17_0 : List (List N) := [[7, 8, 11, 13, 14], [7, 8, 11, 13, 16], [7, 8, 11, 13, 19], [7, 8, 11, 13, 21], [7, 8, 11, 13, 22], [7, 8, 11, 13, 25], [7, 8, 11, 13, 26], [7, 8, 11, 13, 28], [7, 8, 11, 13, 31], [7, 8, 11, 14, 16], [7, 8, 11, 14, 19], [7, 8, 11, 14, 21], [7, 8, 11, 14, 22], [7, 8, 11, 14, 25], [7, 8, 11, 14, 26], [7, 8, 11, 14, 28], [7, 8, 11, 14, 31], [7, 8, 11, 16, 31], [7, 8, 11, 19, 31], [7, 8, 11, 21, 31], [7, 8, 11, 22, 31], [7, 8, 11, 25, 31], [7, 8, 11, 26, 31], [7, 8, 11, 28, 31], [7, 8, 13, 14, 16], [7, 8, 13, 14, 19], [7, 8, 13, 14, 21], [7, 8, 13, 14, 22], [7, 8, 13, 14, 25], [7, 8, 13, 14, 26], [7, 8, 13, 14, 28], [7, 8, 13, 14, 31], [7, 8, 13, 16, 31], [7, 8, 13, 19, 31], [7, 8, 13, 21, 31], [7, 8, 13, 22, 31], [7, 8, 13, 25, 31], [7, 8, 13, 26, 31], [7, 8, 13, 28, 31], [7, 8, 14, 16, 31], [7, 8, 14, 19, 31], [7, 8, 14, 21, 31], [7, 8, 14, 22, 31], [7, 8, 14, 25, 31], [7, 8, 14, 26, 31], [7, 8, 14, 28, 31], [7, 11, 13, 14, 16], [7, 11, 13, 14, 19], [7, 11, 13, 14, 21], [7, 11, 13, 14, 22], [7, 11, 13, 14, 25], [7, 11, 13, 14, 26], [7, 11, 13, 14, 28], [7, 11, 13, 16, 19], [7, 11, 13, 16, 21], [7, 11, 13, 16, 22], [7, 11, 13, 16, 25], [7, 11, 13, 16, 26], [7, 11, 13, 16, 28], [7, 11, 13, 16, 31], [7, 11, 13, 19, 21], [7, 11, 13, 19, 22], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26]]
def bits17_0 := refs25 64 5 0x1170000898000424000208080808080804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p17_0 : Segment leftIds iso32790 (grid leftK17 subR17_0) bits17_0 := by decide +kernel
def subR17_1 : List (List N) := [[7, 11, 13, 19, 28], [7, 11, 13, 19, 31], [7, 11, 13, 21, 22], [7, 11, 13, 21, 25], [7, 11, 13, 21, 26], [7, 11, 13, 21, 28], [7, 11, 13, 21, 31], [7, 11, 13, 22, 25], [7, 11, 13, 22, 26], [7, 11, 13, 22, 28], [7, 11, 13, 22, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 28], [7, 11, 13, 25, 31], [7, 11, 13, 26, 28], [7, 11, 13, 26, 31], [7, 11, 13, 28, 31], [7, 11, 14, 16, 19], [7, 11, 14, 16, 21], [7, 11, 14, 16, 22], [7, 11, 14, 16, 25], [7, 11, 14, 16, 26], [7, 11, 14, 16, 28], [7, 11, 14, 16, 31], [7, 11, 14, 19, 21], [7, 11, 14, 19, 22], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 28], [7, 11, 14, 19, 31], [7, 11, 14, 21, 22], [7, 11, 14, 21, 25], [7, 11, 14, 21, 26], [7, 11, 14, 21, 28], [7, 11, 14, 21, 31], [7, 11, 14, 22, 25], [7, 11, 14, 22, 26], [7, 11, 14, 22, 28], [7, 11, 14, 22, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 28], [7, 11, 14, 25, 31], [7, 11, 14, 26, 28], [7, 11, 14, 26, 31], [7, 11, 14, 28, 31], [7, 11, 16, 19, 31], [7, 11, 16, 21, 31], [7, 11, 16, 22, 31], [7, 11, 16, 25, 31], [7, 11, 16, 26, 31], [7, 11, 16, 28, 31], [7, 11, 19, 21, 31], [7, 11, 19, 22, 31], [7, 11, 19, 25, 31], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 22, 31], [7, 11, 21, 25, 31], [7, 11, 21, 26, 31], [7, 11, 21, 28, 31], [7, 11, 22, 25, 31], [7, 11, 22, 26, 31], [7, 11, 22, 28, 31], [7, 11, 25, 26, 31]]
def bits17_1 := refs25 64 5 0x1170000898000424000208080808080804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p17_1 : Segment leftIds iso32790 (grid leftK17 subR17_1) bits17_1 := by decide +kernel
def subR17_2 : List (List N) := [[7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 14, 16, 19], [7, 13, 14, 16, 21], [7, 13, 14, 16, 22], [7, 13, 14, 16, 25], [7, 13, 14, 16, 26], [7, 13, 14, 16, 28], [7, 13, 14, 16, 31], [7, 13, 14, 19, 21], [7, 13, 14, 19, 22], [7, 13, 14, 19, 25], [7, 13, 14, 19, 26], [7, 13, 14, 19, 28], [7, 13, 14, 19, 31], [7, 13, 14, 21, 22], [7, 13, 14, 21, 25], [7, 13, 14, 21, 26], [7, 13, 14, 21, 28], [7, 13, 14, 21, 31], [7, 13, 14, 22, 25], [7, 13, 14, 22, 26], [7, 13, 14, 22, 28], [7, 13, 14, 22, 31], [7, 13, 14, 25, 26], [7, 13, 14, 25, 28], [7, 13, 14, 25, 31], [7, 13, 14, 26, 28], [7, 13, 14, 26, 31], [7, 13, 14, 28, 31], [7, 13, 16, 19, 31], [7, 13, 16, 21, 31], [7, 13, 16, 22, 31], [7, 13, 16, 25, 31], [7, 13, 16, 26, 31], [7, 13, 16, 28, 31], [7, 13, 19, 21, 31], [7, 13, 19, 22, 31], [7, 13, 19, 25, 31], [7, 13, 19, 26, 31], [7, 13, 19, 28, 31], [7, 13, 21, 22, 31], [7, 13, 21, 25, 31], [7, 13, 21, 26, 31], [7, 13, 21, 28, 31], [7, 13, 22, 25, 31], [7, 13, 22, 26, 31], [7, 13, 22, 28, 31], [7, 13, 25, 26, 31], [7, 13, 25, 28, 31], [7, 13, 26, 28, 31], [7, 14, 16, 19, 31], [7, 14, 16, 21, 31], [7, 14, 16, 22, 31], [7, 14, 16, 25, 31], [7, 14, 16, 26, 31], [7, 14, 16, 28, 31], [7, 14, 19, 21, 31], [7, 14, 19, 22, 31], [7, 14, 19, 25, 31], [7, 14, 19, 26, 31], [7, 14, 19, 28, 31], [7, 14, 21, 22, 31], [7, 14, 21, 25, 31]]
def bits17_2 := refs25 64 5 0x1170000898000424000208080808080804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p17_2 : Segment leftIds iso32790 (grid leftK17 subR17_2) bits17_2 := by decide +kernel
def subR17_3 : List (List N) := [[7, 14, 21, 26, 31], [7, 14, 21, 28, 31], [7, 14, 22, 25, 31], [7, 14, 22, 26, 31], [7, 14, 22, 28, 31], [7, 14, 25, 26, 31], [7, 14, 25, 28, 31], [7, 14, 26, 28, 31], [8, 11, 13, 14, 16], [8, 11, 13, 14, 19], [8, 11, 13, 14, 21], [8, 11, 13, 14, 22], [8, 11, 13, 14, 25], [8, 11, 13, 14, 26], [8, 11, 13, 14, 28], [8, 11, 13, 14, 31], [8, 11, 13, 16, 31], [8, 11, 13, 19, 31], [8, 11, 13, 21, 31], [8, 11, 13, 22, 31], [8, 11, 13, 25, 31], [8, 11, 13, 26, 31], [8, 11, 13, 28, 31], [8, 11, 14, 16, 31], [8, 11, 14, 19, 31], [8, 11, 14, 21, 31], [8, 11, 14, 22, 31], [8, 11, 14, 25, 31], [8, 11, 14, 26, 31], [8, 11, 14, 28, 31], [8, 13, 14, 16, 31], [8, 13, 14, 19, 31], [8, 13, 14, 21, 31], [8, 13, 14, 22, 31], [8, 13, 14, 25, 31], [8, 13, 14, 26, 31], [8, 13, 14, 28, 31], [11, 13, 14, 16, 19], [11, 13, 14, 16, 21], [11, 13, 14, 16, 22], [11, 13, 14, 16, 25], [11, 13, 14, 16, 26], [11, 13, 14, 16, 28], [11, 13, 14, 16, 31], [11, 13, 14, 19, 21], [11, 13, 14, 19, 22], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 28], [11, 13, 14, 19, 31], [11, 13, 14, 21, 22], [11, 13, 14, 21, 25], [11, 13, 14, 21, 26], [11, 13, 14, 21, 28], [11, 13, 14, 21, 31], [11, 13, 14, 22, 25], [11, 13, 14, 22, 26], [11, 13, 14, 22, 28], [11, 13, 14, 22, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 28], [11, 13, 14, 25, 31], [11, 13, 14, 26, 28], [11, 13, 14, 26, 31]]
def bits17_3 := refs25 64 5 0x1170000898000424000208080808080804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p17_3 : Segment leftIds iso32790 (grid leftK17 subR17_3) bits17_3 := by decide +kernel
def subR17_4 : List (List N) := [[11, 13, 14, 28, 31], [11, 13, 16, 19, 31], [11, 13, 16, 21, 31], [11, 13, 16, 22, 31], [11, 13, 16, 25, 31], [11, 13, 16, 26, 31], [11, 13, 16, 28, 31], [11, 13, 19, 21, 31], [11, 13, 19, 22, 31], [11, 13, 19, 25, 31], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 22, 31], [11, 13, 21, 25, 31], [11, 13, 21, 26, 31], [11, 13, 21, 28, 31], [11, 13, 22, 25, 31], [11, 13, 22, 26, 31], [11, 13, 22, 28, 31], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 31], [11, 14, 16, 21, 31], [11, 14, 16, 22, 31], [11, 14, 16, 25, 31], [11, 14, 16, 26, 31], [11, 14, 16, 28, 31], [11, 14, 19, 21, 31], [11, 14, 19, 22, 31], [11, 14, 19, 25, 31], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 22, 31], [11, 14, 21, 25, 31], [11, 14, 21, 26, 31], [11, 14, 21, 28, 31], [11, 14, 22, 25, 31], [11, 14, 22, 26, 31], [11, 14, 22, 28, 31], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [13, 14, 16, 19, 31], [13, 14, 16, 21, 31], [13, 14, 16, 22, 31], [13, 14, 16, 25, 31], [13, 14, 16, 26, 31], [13, 14, 16, 28, 31], [13, 14, 19, 21, 31], [13, 14, 19, 22, 31], [13, 14, 19, 25, 31], [13, 14, 19, 26, 31], [13, 14, 19, 28, 31], [13, 14, 21, 22, 31], [13, 14, 21, 25, 31], [13, 14, 21, 26, 31], [13, 14, 21, 28, 31], [13, 14, 22, 25, 31], [13, 14, 22, 26, 31], [13, 14, 22, 28, 31], [13, 14, 25, 26, 31], [13, 14, 25, 28, 31], [13, 14, 26, 28, 31]]
def bits17_4 := refs25 64 5 0x1170000898000424000208080808080804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p17_4 : Segment leftIds iso32790 (grid leftK17 subR17_4) bits17_4 := by decide +kernel
def clues17 := bits17_0 ++ bits17_1 ++ bits17_2 ++ bits17_3 ++ bits17_4
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece17 : Segment leftIds iso32790 (grid leftK17 rightK) clues17 := by
  have eq : rightK = subR17_0 ++ subR17_1 ++ subR17_2 ++ subR17_3 ++ subR17_4 := by decide +kernel
  rw [eq]
  exact (joinRight (joinRight (joinRight (joinRight p17_0 p17_1 rfl) p17_2 rfl) p17_3 rfl) p17_4 rfl)
def subR18_0 : List (List N) := [[7, 8, 11, 13, 14], [7, 8, 11, 13, 16], [7, 8, 11, 13, 19], [7, 8, 11, 13, 21], [7, 8, 11, 13, 22], [7, 8, 11, 13, 25], [7, 8, 11, 13, 26], [7, 8, 11, 13, 28], [7, 8, 11, 13, 31], [7, 8, 11, 14, 16], [7, 8, 11, 14, 19], [7, 8, 11, 14, 21], [7, 8, 11, 14, 22], [7, 8, 11, 14, 25], [7, 8, 11, 14, 26], [7, 8, 11, 14, 28], [7, 8, 11, 14, 31], [7, 8, 11, 16, 31], [7, 8, 11, 19, 31], [7, 8, 11, 21, 31], [7, 8, 11, 22, 31], [7, 8, 11, 25, 31], [7, 8, 11, 26, 31], [7, 8, 11, 28, 31], [7, 8, 13, 14, 16], [7, 8, 13, 14, 19], [7, 8, 13, 14, 21], [7, 8, 13, 14, 22], [7, 8, 13, 14, 25], [7, 8, 13, 14, 26], [7, 8, 13, 14, 28], [7, 8, 13, 14, 31], [7, 8, 13, 16, 31], [7, 8, 13, 19, 31], [7, 8, 13, 21, 31], [7, 8, 13, 22, 31], [7, 8, 13, 25, 31], [7, 8, 13, 26, 31], [7, 8, 13, 28, 31], [7, 8, 14, 16, 31], [7, 8, 14, 19, 31], [7, 8, 14, 21, 31], [7, 8, 14, 22, 31], [7, 8, 14, 25, 31], [7, 8, 14, 26, 31], [7, 8, 14, 28, 31], [7, 11, 13, 14, 16], [7, 11, 13, 14, 19], [7, 11, 13, 14, 21], [7, 11, 13, 14, 22], [7, 11, 13, 14, 25], [7, 11, 13, 14, 26], [7, 11, 13, 14, 28], [7, 11, 13, 16, 19], [7, 11, 13, 16, 21], [7, 11, 13, 16, 22], [7, 11, 13, 16, 25], [7, 11, 13, 16, 26], [7, 11, 13, 16, 28], [7, 11, 13, 16, 31], [7, 11, 13, 19, 21], [7, 11, 13, 19, 22], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26]]
def bits18_0 := refs25 64 7 0x16420005a1c0800000086810201010201010102020202020202038000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p18_0 : Segment leftIds iso32790 (grid leftK18 subR18_0) bits18_0 := by decide +kernel
def subR18_1 : List (List N) := [[7, 11, 13, 19, 28], [7, 11, 13, 19, 31], [7, 11, 13, 21, 22], [7, 11, 13, 21, 25], [7, 11, 13, 21, 26], [7, 11, 13, 21, 28], [7, 11, 13, 21, 31], [7, 11, 13, 22, 25], [7, 11, 13, 22, 26], [7, 11, 13, 22, 28], [7, 11, 13, 22, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 28], [7, 11, 13, 25, 31], [7, 11, 13, 26, 28], [7, 11, 13, 26, 31], [7, 11, 13, 28, 31], [7, 11, 14, 16, 19], [7, 11, 14, 16, 21], [7, 11, 14, 16, 22], [7, 11, 14, 16, 25], [7, 11, 14, 16, 26], [7, 11, 14, 16, 28], [7, 11, 14, 16, 31], [7, 11, 14, 19, 21], [7, 11, 14, 19, 22], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 28], [7, 11, 14, 19, 31], [7, 11, 14, 21, 22], [7, 11, 14, 21, 25], [7, 11, 14, 21, 26], [7, 11, 14, 21, 28], [7, 11, 14, 21, 31], [7, 11, 14, 22, 25], [7, 11, 14, 22, 26], [7, 11, 14, 22, 28], [7, 11, 14, 22, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 28], [7, 11, 14, 25, 31], [7, 11, 14, 26, 28], [7, 11, 14, 26, 31], [7, 11, 14, 28, 31], [7, 11, 16, 19, 31], [7, 11, 16, 21, 31], [7, 11, 16, 22, 31], [7, 11, 16, 25, 31], [7, 11, 16, 26, 31], [7, 11, 16, 28, 31], [7, 11, 19, 21, 31], [7, 11, 19, 22, 31], [7, 11, 19, 25, 31], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 22, 31], [7, 11, 21, 25, 31], [7, 11, 21, 26, 31], [7, 11, 21, 28, 31], [7, 11, 22, 25, 31], [7, 11, 22, 26, 31], [7, 11, 22, 28, 31], [7, 11, 25, 26, 31]]
def bits18_1 := refs25 64 9 0x430b0002840006c201000000904040204020202040404040000420000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p18_1 : Segment leftIds iso32790 (grid leftK18 subR18_1) bits18_1 := by decide +kernel
def subR18_2 : List (List N) := [[7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 14, 16, 19], [7, 13, 14, 16, 21], [7, 13, 14, 16, 22], [7, 13, 14, 16, 25], [7, 13, 14, 16, 26], [7, 13, 14, 16, 28], [7, 13, 14, 16, 31], [7, 13, 14, 19, 21], [7, 13, 14, 19, 22], [7, 13, 14, 19, 25], [7, 13, 14, 19, 26], [7, 13, 14, 19, 28], [7, 13, 14, 19, 31], [7, 13, 14, 21, 22], [7, 13, 14, 21, 25], [7, 13, 14, 21, 26], [7, 13, 14, 21, 28], [7, 13, 14, 21, 31], [7, 13, 14, 22, 25], [7, 13, 14, 22, 26], [7, 13, 14, 22, 28], [7, 13, 14, 22, 31], [7, 13, 14, 25, 26], [7, 13, 14, 25, 28], [7, 13, 14, 25, 31], [7, 13, 14, 26, 28], [7, 13, 14, 26, 31], [7, 13, 14, 28, 31], [7, 13, 16, 19, 31], [7, 13, 16, 21, 31], [7, 13, 16, 22, 31], [7, 13, 16, 25, 31], [7, 13, 16, 26, 31], [7, 13, 16, 28, 31], [7, 13, 19, 21, 31], [7, 13, 19, 22, 31], [7, 13, 19, 25, 31], [7, 13, 19, 26, 31], [7, 13, 19, 28, 31], [7, 13, 21, 22, 31], [7, 13, 21, 25, 31], [7, 13, 21, 26, 31], [7, 13, 21, 28, 31], [7, 13, 22, 25, 31], [7, 13, 22, 26, 31], [7, 13, 22, 28, 31], [7, 13, 25, 26, 31], [7, 13, 25, 28, 31], [7, 13, 26, 28, 31], [7, 14, 16, 19, 31], [7, 14, 16, 21, 31], [7, 14, 16, 22, 31], [7, 14, 16, 25, 31], [7, 14, 16, 26, 31], [7, 14, 16, 28, 31], [7, 14, 19, 21, 31], [7, 14, 19, 22, 31], [7, 14, 19, 25, 31], [7, 14, 19, 26, 31], [7, 14, 19, 28, 31], [7, 14, 21, 22, 31], [7, 14, 21, 25, 31]]
def bits18_2 := refs25 64 9 0x490b0018868005c180006080804040403000082820202020101014000208080808080804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p18_2 : Segment leftIds iso32790 (grid leftK18 subR18_2) bits18_2 := by decide +kernel
def subR18_3 : List (List N) := [[7, 14, 21, 26, 31], [7, 14, 21, 28, 31], [7, 14, 22, 25, 31], [7, 14, 22, 26, 31], [7, 14, 22, 28, 31], [7, 14, 25, 26, 31], [7, 14, 25, 28, 31], [7, 14, 26, 28, 31], [8, 11, 13, 14, 16], [8, 11, 13, 14, 19], [8, 11, 13, 14, 21], [8, 11, 13, 14, 22], [8, 11, 13, 14, 25], [8, 11, 13, 14, 26], [8, 11, 13, 14, 28], [8, 11, 13, 14, 31], [8, 11, 13, 16, 31], [8, 11, 13, 19, 31], [8, 11, 13, 21, 31], [8, 11, 13, 22, 31], [8, 11, 13, 25, 31], [8, 11, 13, 26, 31], [8, 11, 13, 28, 31], [8, 11, 14, 16, 31], [8, 11, 14, 19, 31], [8, 11, 14, 21, 31], [8, 11, 14, 22, 31], [8, 11, 14, 25, 31], [8, 11, 14, 26, 31], [8, 11, 14, 28, 31], [8, 13, 14, 16, 31], [8, 13, 14, 19, 31], [8, 13, 14, 21, 31], [8, 13, 14, 22, 31], [8, 13, 14, 25, 31], [8, 13, 14, 26, 31], [8, 13, 14, 28, 31], [11, 13, 14, 16, 19], [11, 13, 14, 16, 21], [11, 13, 14, 16, 22], [11, 13, 14, 16, 25], [11, 13, 14, 16, 26], [11, 13, 14, 16, 28], [11, 13, 14, 16, 31], [11, 13, 14, 19, 21], [11, 13, 14, 19, 22], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 28], [11, 13, 14, 19, 31], [11, 13, 14, 21, 22], [11, 13, 14, 21, 25], [11, 13, 14, 21, 26], [11, 13, 14, 21, 28], [11, 13, 14, 21, 31], [11, 13, 14, 22, 25], [11, 13, 14, 22, 26], [11, 13, 14, 22, 28], [11, 13, 14, 22, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 28], [11, 13, 14, 25, 31], [11, 13, 14, 26, 28], [11, 13, 14, 26, 31]]
def bits18_3 := refs25 64 10 0x5210002509000f84000ac1000420a08000003820101004001e080408040404080808080408040b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p18_3 : Segment leftIds iso32790 (grid leftK18 subR18_3) bits18_3 := by decide +kernel
def subR18_4 : List (List N) := [[11, 13, 14, 28, 31], [11, 13, 16, 19, 31], [11, 13, 16, 21, 31], [11, 13, 16, 22, 31], [11, 13, 16, 25, 31], [11, 13, 16, 26, 31], [11, 13, 16, 28, 31], [11, 13, 19, 21, 31], [11, 13, 19, 22, 31], [11, 13, 19, 25, 31], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 22, 31], [11, 13, 21, 25, 31], [11, 13, 21, 26, 31], [11, 13, 21, 28, 31], [11, 13, 22, 25, 31], [11, 13, 22, 26, 31], [11, 13, 22, 28, 31], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 31], [11, 14, 16, 21, 31], [11, 14, 16, 22, 31], [11, 14, 16, 25, 31], [11, 14, 16, 26, 31], [11, 14, 16, 28, 31], [11, 14, 19, 21, 31], [11, 14, 19, 22, 31], [11, 14, 19, 25, 31], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 22, 31], [11, 14, 21, 25, 31], [11, 14, 21, 26, 31], [11, 14, 21, 28, 31], [11, 14, 22, 25, 31], [11, 14, 22, 26, 31], [11, 14, 22, 28, 31], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [13, 14, 16, 19, 31], [13, 14, 16, 21, 31], [13, 14, 16, 22, 31], [13, 14, 16, 25, 31], [13, 14, 16, 26, 31], [13, 14, 16, 28, 31], [13, 14, 19, 21, 31], [13, 14, 19, 22, 31], [13, 14, 19, 25, 31], [13, 14, 19, 26, 31], [13, 14, 19, 28, 31], [13, 14, 21, 22, 31], [13, 14, 21, 25, 31], [13, 14, 21, 26, 31], [13, 14, 21, 28, 31], [13, 14, 22, 25, 31], [13, 14, 22, 26, 31], [13, 14, 22, 28, 31], [13, 14, 25, 26, 31], [13, 14, 25, 28, 31], [13, 14, 26, 28, 31]]
def bits18_4 := refs25 64 11 0x101010200c0002120001040003828000c10100808080600010504040202018000424000208080808080804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p18_4 : Segment leftIds iso32790 (grid leftK18 subR18_4) bits18_4 := by decide +kernel
def clues18 := bits18_0 ++ bits18_1 ++ bits18_2 ++ bits18_3 ++ bits18_4
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece18 : Segment leftIds iso32790 (grid leftK18 rightK) clues18 := by
  have eq : rightK = subR18_0 ++ subR18_1 ++ subR18_2 ++ subR18_3 ++ subR18_4 := by decide +kernel
  rw [eq]
  exact (joinRight (joinRight (joinRight (joinRight p18_0 p18_1 rfl) p18_2 rfl) p18_3 rfl) p18_4 rfl)
def subR19_0 : List (List N) := [[7, 8, 11, 13, 14], [7, 8, 11, 13, 16], [7, 8, 11, 13, 19], [7, 8, 11, 13, 21], [7, 8, 11, 13, 22], [7, 8, 11, 13, 25], [7, 8, 11, 13, 26], [7, 8, 11, 13, 28], [7, 8, 11, 13, 31], [7, 8, 11, 14, 16], [7, 8, 11, 14, 19], [7, 8, 11, 14, 21], [7, 8, 11, 14, 22], [7, 8, 11, 14, 25], [7, 8, 11, 14, 26], [7, 8, 11, 14, 28], [7, 8, 11, 14, 31], [7, 8, 11, 16, 31], [7, 8, 11, 19, 31], [7, 8, 11, 21, 31], [7, 8, 11, 22, 31], [7, 8, 11, 25, 31], [7, 8, 11, 26, 31], [7, 8, 11, 28, 31], [7, 8, 13, 14, 16], [7, 8, 13, 14, 19], [7, 8, 13, 14, 21], [7, 8, 13, 14, 22], [7, 8, 13, 14, 25], [7, 8, 13, 14, 26], [7, 8, 13, 14, 28], [7, 8, 13, 14, 31], [7, 8, 13, 16, 31], [7, 8, 13, 19, 31], [7, 8, 13, 21, 31], [7, 8, 13, 22, 31], [7, 8, 13, 25, 31], [7, 8, 13, 26, 31], [7, 8, 13, 28, 31], [7, 8, 14, 16, 31], [7, 8, 14, 19, 31], [7, 8, 14, 21, 31], [7, 8, 14, 22, 31], [7, 8, 14, 25, 31], [7, 8, 14, 26, 31], [7, 8, 14, 28, 31], [7, 11, 13, 14, 16], [7, 11, 13, 14, 19], [7, 11, 13, 14, 21], [7, 11, 13, 14, 22], [7, 11, 13, 14, 25], [7, 11, 13, 14, 26], [7, 11, 13, 14, 28], [7, 11, 13, 16, 19], [7, 11, 13, 16, 21], [7, 11, 13, 16, 22], [7, 11, 13, 16, 25], [7, 11, 13, 16, 26], [7, 11, 13, 16, 28], [7, 11, 13, 16, 31], [7, 11, 13, 19, 21], [7, 11, 13, 19, 22], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26]]
def bits19_0 := refs25 64 6 0x5212001f0d000787018182818281818182828282828282838000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p19_0 : Segment leftIds iso32790 (grid leftK19 subR19_0) bits19_0 := by decide +kernel
def subR19_1 : List (List N) := [[7, 11, 13, 19, 28], [7, 11, 13, 19, 31], [7, 11, 13, 21, 22], [7, 11, 13, 21, 25], [7, 11, 13, 21, 26], [7, 11, 13, 21, 28], [7, 11, 13, 21, 31], [7, 11, 13, 22, 25], [7, 11, 13, 22, 26], [7, 11, 13, 22, 28], [7, 11, 13, 22, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 28], [7, 11, 13, 25, 31], [7, 11, 13, 26, 28], [7, 11, 13, 26, 31], [7, 11, 13, 28, 31], [7, 11, 14, 16, 19], [7, 11, 14, 16, 21], [7, 11, 14, 16, 22], [7, 11, 14, 16, 25], [7, 11, 14, 16, 26], [7, 11, 14, 16, 28], [7, 11, 14, 16, 31], [7, 11, 14, 19, 21], [7, 11, 14, 19, 22], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 28], [7, 11, 14, 19, 31], [7, 11, 14, 21, 22], [7, 11, 14, 21, 25], [7, 11, 14, 21, 26], [7, 11, 14, 21, 28], [7, 11, 14, 21, 31], [7, 11, 14, 22, 25], [7, 11, 14, 22, 26], [7, 11, 14, 22, 28], [7, 11, 14, 22, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 28], [7, 11, 14, 25, 31], [7, 11, 14, 26, 28], [7, 11, 14, 26, 31], [7, 11, 14, 28, 31], [7, 11, 16, 19, 31], [7, 11, 16, 21, 31], [7, 11, 16, 22, 31], [7, 11, 16, 25, 31], [7, 11, 16, 26, 31], [7, 11, 16, 28, 31], [7, 11, 19, 21, 31], [7, 11, 19, 22, 31], [7, 11, 19, 25, 31], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 22, 31], [7, 11, 21, 25, 31], [7, 11, 21, 26, 31], [7, 11, 21, 28, 31], [7, 11, 22, 25, 31], [7, 11, 22, 26, 31], [7, 11, 22, 28, 31], [7, 11, 25, 26, 31]]
def bits19_1 := refs25 64 9 0x106000082001341000020e00010900008201818282828282818000208060a0a0a06060606060a060a0b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p19_1 : Segment leftIds iso32790 (grid leftK19 subR19_1) bits19_1 := by decide +kernel
def subR19_2 : List (List N) := [[7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 14, 16, 19], [7, 13, 14, 16, 21], [7, 13, 14, 16, 22], [7, 13, 14, 16, 25], [7, 13, 14, 16, 26], [7, 13, 14, 16, 28], [7, 13, 14, 16, 31], [7, 13, 14, 19, 21], [7, 13, 14, 19, 22], [7, 13, 14, 19, 25], [7, 13, 14, 19, 26], [7, 13, 14, 19, 28], [7, 13, 14, 19, 31], [7, 13, 14, 21, 22], [7, 13, 14, 21, 25], [7, 13, 14, 21, 26], [7, 13, 14, 21, 28], [7, 13, 14, 21, 31], [7, 13, 14, 22, 25], [7, 13, 14, 22, 26], [7, 13, 14, 22, 28], [7, 13, 14, 22, 31], [7, 13, 14, 25, 26], [7, 13, 14, 25, 28], [7, 13, 14, 25, 31], [7, 13, 14, 26, 28], [7, 13, 14, 26, 31], [7, 13, 14, 28, 31], [7, 13, 16, 19, 31], [7, 13, 16, 21, 31], [7, 13, 16, 22, 31], [7, 13, 16, 25, 31], [7, 13, 16, 26, 31], [7, 13, 16, 28, 31], [7, 13, 19, 21, 31], [7, 13, 19, 22, 31], [7, 13, 19, 25, 31], [7, 13, 19, 26, 31], [7, 13, 19, 28, 31], [7, 13, 21, 22, 31], [7, 13, 21, 25, 31], [7, 13, 21, 26, 31], [7, 13, 21, 28, 31], [7, 13, 22, 25, 31], [7, 13, 22, 26, 31], [7, 13, 22, 28, 31], [7, 13, 25, 26, 31], [7, 13, 25, 28, 31], [7, 13, 26, 28, 31], [7, 14, 16, 19, 31], [7, 14, 16, 21, 31], [7, 14, 16, 22, 31], [7, 14, 16, 25, 31], [7, 14, 16, 26, 31], [7, 14, 16, 28, 31], [7, 14, 19, 21, 31], [7, 14, 19, 22, 31], [7, 14, 19, 25, 31], [7, 14, 19, 26, 31], [7, 14, 19, 28, 31], [7, 14, 21, 22, 31], [7, 14, 21, 25, 31]]
def bits19_2 := refs25 64 11 0x182818182818140032080a06010014850009c100c0c02000109000082028282818181818181c0002080a0a0a0a0a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p19_2 : Segment leftIds iso32790 (grid leftK19 subR19_2) bits19_2 := by decide +kernel
def subR19_3 : List (List N) := [[7, 14, 21, 26, 31], [7, 14, 21, 28, 31], [7, 14, 22, 25, 31], [7, 14, 22, 26, 31], [7, 14, 22, 28, 31], [7, 14, 25, 26, 31], [7, 14, 25, 28, 31], [7, 14, 26, 28, 31], [8, 11, 13, 14, 16], [8, 11, 13, 14, 19], [8, 11, 13, 14, 21], [8, 11, 13, 14, 22], [8, 11, 13, 14, 25], [8, 11, 13, 14, 26], [8, 11, 13, 14, 28], [8, 11, 13, 14, 31], [8, 11, 13, 16, 31], [8, 11, 13, 19, 31], [8, 11, 13, 21, 31], [8, 11, 13, 22, 31], [8, 11, 13, 25, 31], [8, 11, 13, 26, 31], [8, 11, 13, 28, 31], [8, 11, 14, 16, 31], [8, 11, 14, 19, 31], [8, 11, 14, 21, 31], [8, 11, 14, 22, 31], [8, 11, 14, 25, 31], [8, 11, 14, 26, 31], [8, 11, 14, 28, 31], [8, 13, 14, 16, 31], [8, 13, 14, 19, 31], [8, 13, 14, 21, 31], [8, 13, 14, 22, 31], [8, 13, 14, 25, 31], [8, 13, 14, 26, 31], [8, 13, 14, 28, 31], [11, 13, 14, 16, 19], [11, 13, 14, 16, 21], [11, 13, 14, 16, 22], [11, 13, 14, 16, 25], [11, 13, 14, 16, 26], [11, 13, 14, 16, 28], [11, 13, 14, 16, 31], [11, 13, 14, 19, 21], [11, 13, 14, 19, 22], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 28], [11, 13, 14, 19, 31], [11, 13, 14, 21, 22], [11, 13, 14, 21, 25], [11, 13, 14, 21, 26], [11, 13, 14, 21, 28], [11, 13, 14, 21, 31], [11, 13, 14, 22, 25], [11, 13, 14, 22, 26], [11, 13, 14, 22, 28], [11, 13, 14, 22, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 28], [11, 13, 14, 25, 31], [11, 13, 14, 26, 28], [11, 13, 14, 26, 31]]
def bits19_3 := refs25 64 10 0x1400000f0e001585028280400020a000105000c82018181818281814000a080a0a0606060a0a06
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p19_3 : Segment leftIds iso32790 (grid leftK19 subR19_3) bits19_3 := by decide +kernel
def subR19_4 : List (List N) := [[11, 13, 14, 28, 31], [11, 13, 16, 19, 31], [11, 13, 16, 21, 31], [11, 13, 16, 22, 31], [11, 13, 16, 25, 31], [11, 13, 16, 26, 31], [11, 13, 16, 28, 31], [11, 13, 19, 21, 31], [11, 13, 19, 22, 31], [11, 13, 19, 25, 31], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 22, 31], [11, 13, 21, 25, 31], [11, 13, 21, 26, 31], [11, 13, 21, 28, 31], [11, 13, 22, 25, 31], [11, 13, 22, 26, 31], [11, 13, 22, 28, 31], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 31], [11, 14, 16, 21, 31], [11, 14, 16, 22, 31], [11, 14, 16, 25, 31], [11, 14, 16, 26, 31], [11, 14, 16, 28, 31], [11, 14, 19, 21, 31], [11, 14, 19, 22, 31], [11, 14, 19, 25, 31], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 22, 31], [11, 14, 21, 25, 31], [11, 14, 21, 26, 31], [11, 14, 21, 28, 31], [11, 14, 22, 25, 31], [11, 14, 22, 26, 31], [11, 14, 22, 28, 31], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [13, 14, 16, 19, 31], [13, 14, 16, 21, 31], [13, 14, 16, 22, 31], [13, 14, 16, 25, 31], [13, 14, 16, 26, 31], [13, 14, 16, 28, 31], [13, 14, 19, 21, 31], [13, 14, 19, 22, 31], [13, 14, 19, 25, 31], [13, 14, 19, 26, 31], [13, 14, 19, 28, 31], [13, 14, 21, 22, 31], [13, 14, 21, 25, 31], [13, 14, 21, 26, 31], [13, 14, 21, 28, 31], [13, 14, 22, 25, 31], [13, 14, 22, 26, 31], [13, 14, 22, 28, 31], [13, 14, 25, 26, 31], [13, 14, 25, 28, 31], [13, 14, 26, 28, 31]]
def bits19_4 := refs25 64 10 0xc0c02000109000082000f4140002120001040505008006c100002080a06060a0a0a06060606060a060a0d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p19_4 : Segment leftIds iso32790 (grid leftK19 subR19_4) bits19_4 := by decide +kernel
def clues19 := bits19_0 ++ bits19_1 ++ bits19_2 ++ bits19_3 ++ bits19_4
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece19 : Segment leftIds iso32790 (grid leftK19 rightK) clues19 := by
  have eq : rightK = subR19_0 ++ subR19_1 ++ subR19_2 ++ subR19_3 ++ subR19_4 := by decide +kernel
  rw [eq]
  exact (joinRight (joinRight (joinRight (joinRight p19_0 p19_1 rfl) p19_2 rfl) p19_3 rfl) p19_4 rfl)
def subR20_0 : List (List N) := [[7, 8, 11, 13, 14], [7, 8, 11, 13, 16], [7, 8, 11, 13, 19], [7, 8, 11, 13, 21], [7, 8, 11, 13, 22], [7, 8, 11, 13, 25], [7, 8, 11, 13, 26], [7, 8, 11, 13, 28], [7, 8, 11, 13, 31], [7, 8, 11, 14, 16], [7, 8, 11, 14, 19], [7, 8, 11, 14, 21], [7, 8, 11, 14, 22], [7, 8, 11, 14, 25], [7, 8, 11, 14, 26], [7, 8, 11, 14, 28], [7, 8, 11, 14, 31], [7, 8, 11, 16, 31], [7, 8, 11, 19, 31], [7, 8, 11, 21, 31], [7, 8, 11, 22, 31], [7, 8, 11, 25, 31], [7, 8, 11, 26, 31], [7, 8, 11, 28, 31], [7, 8, 13, 14, 16], [7, 8, 13, 14, 19], [7, 8, 13, 14, 21], [7, 8, 13, 14, 22], [7, 8, 13, 14, 25], [7, 8, 13, 14, 26], [7, 8, 13, 14, 28], [7, 8, 13, 14, 31], [7, 8, 13, 16, 31], [7, 8, 13, 19, 31], [7, 8, 13, 21, 31], [7, 8, 13, 22, 31], [7, 8, 13, 25, 31], [7, 8, 13, 26, 31], [7, 8, 13, 28, 31], [7, 8, 14, 16, 31], [7, 8, 14, 19, 31], [7, 8, 14, 21, 31], [7, 8, 14, 22, 31], [7, 8, 14, 25, 31], [7, 8, 14, 26, 31], [7, 8, 14, 28, 31], [7, 11, 13, 14, 16], [7, 11, 13, 14, 19], [7, 11, 13, 14, 21], [7, 11, 13, 14, 22], [7, 11, 13, 14, 25], [7, 11, 13, 14, 26], [7, 11, 13, 14, 28], [7, 11, 13, 16, 19], [7, 11, 13, 16, 21], [7, 11, 13, 16, 22], [7, 11, 13, 16, 25], [7, 11, 13, 16, 26], [7, 11, 13, 16, 28], [7, 11, 13, 16, 31], [7, 11, 13, 19, 21], [7, 11, 13, 19, 22], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26]]
def bits20_0 := refs25 64 5 0x1170000898000424000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p20_0 : Segment leftIds iso32790 (grid leftK20 subR20_0) bits20_0 := by decide +kernel
def subR20_1 : List (List N) := [[7, 11, 13, 19, 28], [7, 11, 13, 19, 31], [7, 11, 13, 21, 22], [7, 11, 13, 21, 25], [7, 11, 13, 21, 26], [7, 11, 13, 21, 28], [7, 11, 13, 21, 31], [7, 11, 13, 22, 25], [7, 11, 13, 22, 26], [7, 11, 13, 22, 28], [7, 11, 13, 22, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 28], [7, 11, 13, 25, 31], [7, 11, 13, 26, 28], [7, 11, 13, 26, 31], [7, 11, 13, 28, 31], [7, 11, 14, 16, 19], [7, 11, 14, 16, 21], [7, 11, 14, 16, 22], [7, 11, 14, 16, 25], [7, 11, 14, 16, 26], [7, 11, 14, 16, 28], [7, 11, 14, 16, 31], [7, 11, 14, 19, 21], [7, 11, 14, 19, 22], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 28], [7, 11, 14, 19, 31], [7, 11, 14, 21, 22], [7, 11, 14, 21, 25], [7, 11, 14, 21, 26], [7, 11, 14, 21, 28], [7, 11, 14, 21, 31], [7, 11, 14, 22, 25], [7, 11, 14, 22, 26], [7, 11, 14, 22, 28], [7, 11, 14, 22, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 28], [7, 11, 14, 25, 31], [7, 11, 14, 26, 28], [7, 11, 14, 26, 31], [7, 11, 14, 28, 31], [7, 11, 16, 19, 31], [7, 11, 16, 21, 31], [7, 11, 16, 22, 31], [7, 11, 16, 25, 31], [7, 11, 16, 26, 31], [7, 11, 16, 28, 31], [7, 11, 19, 21, 31], [7, 11, 19, 22, 31], [7, 11, 19, 25, 31], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 22, 31], [7, 11, 21, 25, 31], [7, 11, 21, 26, 31], [7, 11, 21, 28, 31], [7, 11, 22, 25, 31], [7, 11, 22, 26, 31], [7, 11, 22, 28, 31], [7, 11, 25, 26, 31]]
def bits20_1 := refs25 64 5 0x1170000898000424000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p20_1 : Segment leftIds iso32790 (grid leftK20 subR20_1) bits20_1 := by decide +kernel
def subR20_2 : List (List N) := [[7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 14, 16, 19], [7, 13, 14, 16, 21], [7, 13, 14, 16, 22], [7, 13, 14, 16, 25], [7, 13, 14, 16, 26], [7, 13, 14, 16, 28], [7, 13, 14, 16, 31], [7, 13, 14, 19, 21], [7, 13, 14, 19, 22], [7, 13, 14, 19, 25], [7, 13, 14, 19, 26], [7, 13, 14, 19, 28], [7, 13, 14, 19, 31], [7, 13, 14, 21, 22], [7, 13, 14, 21, 25], [7, 13, 14, 21, 26], [7, 13, 14, 21, 28], [7, 13, 14, 21, 31], [7, 13, 14, 22, 25], [7, 13, 14, 22, 26], [7, 13, 14, 22, 28], [7, 13, 14, 22, 31], [7, 13, 14, 25, 26], [7, 13, 14, 25, 28], [7, 13, 14, 25, 31], [7, 13, 14, 26, 28], [7, 13, 14, 26, 31], [7, 13, 14, 28, 31], [7, 13, 16, 19, 31], [7, 13, 16, 21, 31], [7, 13, 16, 22, 31], [7, 13, 16, 25, 31], [7, 13, 16, 26, 31], [7, 13, 16, 28, 31], [7, 13, 19, 21, 31], [7, 13, 19, 22, 31], [7, 13, 19, 25, 31], [7, 13, 19, 26, 31], [7, 13, 19, 28, 31], [7, 13, 21, 22, 31], [7, 13, 21, 25, 31], [7, 13, 21, 26, 31], [7, 13, 21, 28, 31], [7, 13, 22, 25, 31], [7, 13, 22, 26, 31], [7, 13, 22, 28, 31], [7, 13, 25, 26, 31], [7, 13, 25, 28, 31], [7, 13, 26, 28, 31], [7, 14, 16, 19, 31], [7, 14, 16, 21, 31], [7, 14, 16, 22, 31], [7, 14, 16, 25, 31], [7, 14, 16, 26, 31], [7, 14, 16, 28, 31], [7, 14, 19, 21, 31], [7, 14, 19, 22, 31], [7, 14, 19, 25, 31], [7, 14, 19, 26, 31], [7, 14, 19, 28, 31], [7, 14, 21, 22, 31], [7, 14, 21, 25, 31]]
def bits20_2 := refs25 64 5 0x1170000898000424000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p20_2 : Segment leftIds iso32790 (grid leftK20 subR20_2) bits20_2 := by decide +kernel
def subR20_3 : List (List N) := [[7, 14, 21, 26, 31], [7, 14, 21, 28, 31], [7, 14, 22, 25, 31], [7, 14, 22, 26, 31], [7, 14, 22, 28, 31], [7, 14, 25, 26, 31], [7, 14, 25, 28, 31], [7, 14, 26, 28, 31], [8, 11, 13, 14, 16], [8, 11, 13, 14, 19], [8, 11, 13, 14, 21], [8, 11, 13, 14, 22], [8, 11, 13, 14, 25], [8, 11, 13, 14, 26], [8, 11, 13, 14, 28], [8, 11, 13, 14, 31], [8, 11, 13, 16, 31], [8, 11, 13, 19, 31], [8, 11, 13, 21, 31], [8, 11, 13, 22, 31], [8, 11, 13, 25, 31], [8, 11, 13, 26, 31], [8, 11, 13, 28, 31], [8, 11, 14, 16, 31], [8, 11, 14, 19, 31], [8, 11, 14, 21, 31], [8, 11, 14, 22, 31], [8, 11, 14, 25, 31], [8, 11, 14, 26, 31], [8, 11, 14, 28, 31], [8, 13, 14, 16, 31], [8, 13, 14, 19, 31], [8, 13, 14, 21, 31], [8, 13, 14, 22, 31], [8, 13, 14, 25, 31], [8, 13, 14, 26, 31], [8, 13, 14, 28, 31], [11, 13, 14, 16, 19], [11, 13, 14, 16, 21], [11, 13, 14, 16, 22], [11, 13, 14, 16, 25], [11, 13, 14, 16, 26], [11, 13, 14, 16, 28], [11, 13, 14, 16, 31], [11, 13, 14, 19, 21], [11, 13, 14, 19, 22], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 28], [11, 13, 14, 19, 31], [11, 13, 14, 21, 22], [11, 13, 14, 21, 25], [11, 13, 14, 21, 26], [11, 13, 14, 21, 28], [11, 13, 14, 21, 31], [11, 13, 14, 22, 25], [11, 13, 14, 22, 26], [11, 13, 14, 22, 28], [11, 13, 14, 22, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 28], [11, 13, 14, 25, 31], [11, 13, 14, 26, 28], [11, 13, 14, 26, 31]]
def bits20_3 := refs25 64 5 0x1170000898000424000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p20_3 : Segment leftIds iso32790 (grid leftK20 subR20_3) bits20_3 := by decide +kernel
def subR20_4 : List (List N) := [[11, 13, 14, 28, 31], [11, 13, 16, 19, 31], [11, 13, 16, 21, 31], [11, 13, 16, 22, 31], [11, 13, 16, 25, 31], [11, 13, 16, 26, 31], [11, 13, 16, 28, 31], [11, 13, 19, 21, 31], [11, 13, 19, 22, 31], [11, 13, 19, 25, 31], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 22, 31], [11, 13, 21, 25, 31], [11, 13, 21, 26, 31], [11, 13, 21, 28, 31], [11, 13, 22, 25, 31], [11, 13, 22, 26, 31], [11, 13, 22, 28, 31], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 31], [11, 14, 16, 21, 31], [11, 14, 16, 22, 31], [11, 14, 16, 25, 31], [11, 14, 16, 26, 31], [11, 14, 16, 28, 31], [11, 14, 19, 21, 31], [11, 14, 19, 22, 31], [11, 14, 19, 25, 31], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 22, 31], [11, 14, 21, 25, 31], [11, 14, 21, 26, 31], [11, 14, 21, 28, 31], [11, 14, 22, 25, 31], [11, 14, 22, 26, 31], [11, 14, 22, 28, 31], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [13, 14, 16, 19, 31], [13, 14, 16, 21, 31], [13, 14, 16, 22, 31], [13, 14, 16, 25, 31], [13, 14, 16, 26, 31], [13, 14, 16, 28, 31], [13, 14, 19, 21, 31], [13, 14, 19, 22, 31], [13, 14, 19, 25, 31], [13, 14, 19, 26, 31], [13, 14, 19, 28, 31], [13, 14, 21, 22, 31], [13, 14, 21, 25, 31], [13, 14, 21, 26, 31], [13, 14, 21, 28, 31], [13, 14, 22, 25, 31], [13, 14, 22, 26, 31], [13, 14, 22, 28, 31], [13, 14, 25, 26, 31], [13, 14, 25, 28, 31], [13, 14, 26, 28, 31]]
def bits20_4 := refs25 64 5 0x1170000898000424000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p20_4 : Segment leftIds iso32790 (grid leftK20 subR20_4) bits20_4 := by decide +kernel
def clues20 := bits20_0 ++ bits20_1 ++ bits20_2 ++ bits20_3 ++ bits20_4
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece20 : Segment leftIds iso32790 (grid leftK20 rightK) clues20 := by
  have eq : rightK = subR20_0 ++ subR20_1 ++ subR20_2 ++ subR20_3 ++ subR20_4 := by decide +kernel
  rw [eq]
  exact (joinRight (joinRight (joinRight (joinRight p20_0 p20_1 rfl) p20_2 rfl) p20_3 rfl) p20_4 rfl)
def subR21_0 : List (List N) := [[7, 8, 11, 13, 14], [7, 8, 11, 13, 16], [7, 8, 11, 13, 19], [7, 8, 11, 13, 21], [7, 8, 11, 13, 22], [7, 8, 11, 13, 25], [7, 8, 11, 13, 26], [7, 8, 11, 13, 28], [7, 8, 11, 13, 31], [7, 8, 11, 14, 16], [7, 8, 11, 14, 19], [7, 8, 11, 14, 21], [7, 8, 11, 14, 22], [7, 8, 11, 14, 25], [7, 8, 11, 14, 26], [7, 8, 11, 14, 28], [7, 8, 11, 14, 31], [7, 8, 11, 16, 31], [7, 8, 11, 19, 31], [7, 8, 11, 21, 31], [7, 8, 11, 22, 31], [7, 8, 11, 25, 31], [7, 8, 11, 26, 31], [7, 8, 11, 28, 31], [7, 8, 13, 14, 16], [7, 8, 13, 14, 19], [7, 8, 13, 14, 21], [7, 8, 13, 14, 22], [7, 8, 13, 14, 25], [7, 8, 13, 14, 26], [7, 8, 13, 14, 28], [7, 8, 13, 14, 31], [7, 8, 13, 16, 31], [7, 8, 13, 19, 31], [7, 8, 13, 21, 31], [7, 8, 13, 22, 31], [7, 8, 13, 25, 31], [7, 8, 13, 26, 31], [7, 8, 13, 28, 31], [7, 8, 14, 16, 31], [7, 8, 14, 19, 31], [7, 8, 14, 21, 31], [7, 8, 14, 22, 31], [7, 8, 14, 25, 31], [7, 8, 14, 26, 31], [7, 8, 14, 28, 31], [7, 11, 13, 14, 16], [7, 11, 13, 14, 19], [7, 11, 13, 14, 21], [7, 11, 13, 14, 22], [7, 11, 13, 14, 25], [7, 11, 13, 14, 26], [7, 11, 13, 14, 28], [7, 11, 13, 16, 19], [7, 11, 13, 16, 21], [7, 11, 13, 16, 22], [7, 11, 13, 16, 25], [7, 11, 13, 16, 26], [7, 11, 13, 16, 28], [7, 11, 13, 16, 31], [7, 11, 13, 19, 21], [7, 11, 13, 19, 22], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26]]
def bits21_0 := refs25 64 5 0x11700008980004240002080a0a0a0a0a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p21_0 : Segment leftIds iso32790 (grid leftK21 subR21_0) bits21_0 := by decide +kernel
def subR21_1 : List (List N) := [[7, 11, 13, 19, 28], [7, 11, 13, 19, 31], [7, 11, 13, 21, 22], [7, 11, 13, 21, 25], [7, 11, 13, 21, 26], [7, 11, 13, 21, 28], [7, 11, 13, 21, 31], [7, 11, 13, 22, 25], [7, 11, 13, 22, 26], [7, 11, 13, 22, 28], [7, 11, 13, 22, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 28], [7, 11, 13, 25, 31], [7, 11, 13, 26, 28], [7, 11, 13, 26, 31], [7, 11, 13, 28, 31], [7, 11, 14, 16, 19], [7, 11, 14, 16, 21], [7, 11, 14, 16, 22], [7, 11, 14, 16, 25], [7, 11, 14, 16, 26], [7, 11, 14, 16, 28], [7, 11, 14, 16, 31], [7, 11, 14, 19, 21], [7, 11, 14, 19, 22], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 28], [7, 11, 14, 19, 31], [7, 11, 14, 21, 22], [7, 11, 14, 21, 25], [7, 11, 14, 21, 26], [7, 11, 14, 21, 28], [7, 11, 14, 21, 31], [7, 11, 14, 22, 25], [7, 11, 14, 22, 26], [7, 11, 14, 22, 28], [7, 11, 14, 22, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 28], [7, 11, 14, 25, 31], [7, 11, 14, 26, 28], [7, 11, 14, 26, 31], [7, 11, 14, 28, 31], [7, 11, 16, 19, 31], [7, 11, 16, 21, 31], [7, 11, 16, 22, 31], [7, 11, 16, 25, 31], [7, 11, 16, 26, 31], [7, 11, 16, 28, 31], [7, 11, 19, 21, 31], [7, 11, 19, 22, 31], [7, 11, 19, 25, 31], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 22, 31], [7, 11, 21, 25, 31], [7, 11, 21, 26, 31], [7, 11, 21, 28, 31], [7, 11, 22, 25, 31], [7, 11, 22, 26, 31], [7, 11, 22, 28, 31], [7, 11, 25, 26, 31]]
def bits21_1 := refs25 64 5 0x11700008980004240002080a0a0a0a0a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p21_1 : Segment leftIds iso32790 (grid leftK21 subR21_1) bits21_1 := by decide +kernel
def subR21_2 : List (List N) := [[7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 14, 16, 19], [7, 13, 14, 16, 21], [7, 13, 14, 16, 22], [7, 13, 14, 16, 25], [7, 13, 14, 16, 26], [7, 13, 14, 16, 28], [7, 13, 14, 16, 31], [7, 13, 14, 19, 21], [7, 13, 14, 19, 22], [7, 13, 14, 19, 25], [7, 13, 14, 19, 26], [7, 13, 14, 19, 28], [7, 13, 14, 19, 31], [7, 13, 14, 21, 22], [7, 13, 14, 21, 25], [7, 13, 14, 21, 26], [7, 13, 14, 21, 28], [7, 13, 14, 21, 31], [7, 13, 14, 22, 25], [7, 13, 14, 22, 26], [7, 13, 14, 22, 28], [7, 13, 14, 22, 31], [7, 13, 14, 25, 26], [7, 13, 14, 25, 28], [7, 13, 14, 25, 31], [7, 13, 14, 26, 28], [7, 13, 14, 26, 31], [7, 13, 14, 28, 31], [7, 13, 16, 19, 31], [7, 13, 16, 21, 31], [7, 13, 16, 22, 31], [7, 13, 16, 25, 31], [7, 13, 16, 26, 31], [7, 13, 16, 28, 31], [7, 13, 19, 21, 31], [7, 13, 19, 22, 31], [7, 13, 19, 25, 31], [7, 13, 19, 26, 31], [7, 13, 19, 28, 31], [7, 13, 21, 22, 31], [7, 13, 21, 25, 31], [7, 13, 21, 26, 31], [7, 13, 21, 28, 31], [7, 13, 22, 25, 31], [7, 13, 22, 26, 31], [7, 13, 22, 28, 31], [7, 13, 25, 26, 31], [7, 13, 25, 28, 31], [7, 13, 26, 28, 31], [7, 14, 16, 19, 31], [7, 14, 16, 21, 31], [7, 14, 16, 22, 31], [7, 14, 16, 25, 31], [7, 14, 16, 26, 31], [7, 14, 16, 28, 31], [7, 14, 19, 21, 31], [7, 14, 19, 22, 31], [7, 14, 19, 25, 31], [7, 14, 19, 26, 31], [7, 14, 19, 28, 31], [7, 14, 21, 22, 31], [7, 14, 21, 25, 31]]
def bits21_2 := refs25 64 5 0x11700008980004240002080a0a0a0a0a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p21_2 : Segment leftIds iso32790 (grid leftK21 subR21_2) bits21_2 := by decide +kernel
def subR21_3 : List (List N) := [[7, 14, 21, 26, 31], [7, 14, 21, 28, 31], [7, 14, 22, 25, 31], [7, 14, 22, 26, 31], [7, 14, 22, 28, 31], [7, 14, 25, 26, 31], [7, 14, 25, 28, 31], [7, 14, 26, 28, 31], [8, 11, 13, 14, 16], [8, 11, 13, 14, 19], [8, 11, 13, 14, 21], [8, 11, 13, 14, 22], [8, 11, 13, 14, 25], [8, 11, 13, 14, 26], [8, 11, 13, 14, 28], [8, 11, 13, 14, 31], [8, 11, 13, 16, 31], [8, 11, 13, 19, 31], [8, 11, 13, 21, 31], [8, 11, 13, 22, 31], [8, 11, 13, 25, 31], [8, 11, 13, 26, 31], [8, 11, 13, 28, 31], [8, 11, 14, 16, 31], [8, 11, 14, 19, 31], [8, 11, 14, 21, 31], [8, 11, 14, 22, 31], [8, 11, 14, 25, 31], [8, 11, 14, 26, 31], [8, 11, 14, 28, 31], [8, 13, 14, 16, 31], [8, 13, 14, 19, 31], [8, 13, 14, 21, 31], [8, 13, 14, 22, 31], [8, 13, 14, 25, 31], [8, 13, 14, 26, 31], [8, 13, 14, 28, 31], [11, 13, 14, 16, 19], [11, 13, 14, 16, 21], [11, 13, 14, 16, 22], [11, 13, 14, 16, 25], [11, 13, 14, 16, 26], [11, 13, 14, 16, 28], [11, 13, 14, 16, 31], [11, 13, 14, 19, 21], [11, 13, 14, 19, 22], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 28], [11, 13, 14, 19, 31], [11, 13, 14, 21, 22], [11, 13, 14, 21, 25], [11, 13, 14, 21, 26], [11, 13, 14, 21, 28], [11, 13, 14, 21, 31], [11, 13, 14, 22, 25], [11, 13, 14, 22, 26], [11, 13, 14, 22, 28], [11, 13, 14, 22, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 28], [11, 13, 14, 25, 31], [11, 13, 14, 26, 28], [11, 13, 14, 26, 31]]
def bits21_3 := refs25 64 5 0x11700008980004240002080a0a0a0a0a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p21_3 : Segment leftIds iso32790 (grid leftK21 subR21_3) bits21_3 := by decide +kernel
def subR21_4 : List (List N) := [[11, 13, 14, 28, 31], [11, 13, 16, 19, 31], [11, 13, 16, 21, 31], [11, 13, 16, 22, 31], [11, 13, 16, 25, 31], [11, 13, 16, 26, 31], [11, 13, 16, 28, 31], [11, 13, 19, 21, 31], [11, 13, 19, 22, 31], [11, 13, 19, 25, 31], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 22, 31], [11, 13, 21, 25, 31], [11, 13, 21, 26, 31], [11, 13, 21, 28, 31], [11, 13, 22, 25, 31], [11, 13, 22, 26, 31], [11, 13, 22, 28, 31], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 31], [11, 14, 16, 21, 31], [11, 14, 16, 22, 31], [11, 14, 16, 25, 31], [11, 14, 16, 26, 31], [11, 14, 16, 28, 31], [11, 14, 19, 21, 31], [11, 14, 19, 22, 31], [11, 14, 19, 25, 31], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 22, 31], [11, 14, 21, 25, 31], [11, 14, 21, 26, 31], [11, 14, 21, 28, 31], [11, 14, 22, 25, 31], [11, 14, 22, 26, 31], [11, 14, 22, 28, 31], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [13, 14, 16, 19, 31], [13, 14, 16, 21, 31], [13, 14, 16, 22, 31], [13, 14, 16, 25, 31], [13, 14, 16, 26, 31], [13, 14, 16, 28, 31], [13, 14, 19, 21, 31], [13, 14, 19, 22, 31], [13, 14, 19, 25, 31], [13, 14, 19, 26, 31], [13, 14, 19, 28, 31], [13, 14, 21, 22, 31], [13, 14, 21, 25, 31], [13, 14, 21, 26, 31], [13, 14, 21, 28, 31], [13, 14, 22, 25, 31], [13, 14, 22, 26, 31], [13, 14, 22, 28, 31], [13, 14, 25, 26, 31], [13, 14, 25, 28, 31], [13, 14, 26, 28, 31]]
def bits21_4 := refs25 64 5 0x11700008980004240002080a0a0a0a0a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p21_4 : Segment leftIds iso32790 (grid leftK21 subR21_4) bits21_4 := by decide +kernel
def clues21 := bits21_0 ++ bits21_1 ++ bits21_2 ++ bits21_3 ++ bits21_4
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece21 : Segment leftIds iso32790 (grid leftK21 rightK) clues21 := by
  have eq : rightK = subR21_0 ++ subR21_1 ++ subR21_2 ++ subR21_3 ++ subR21_4 := by decide +kernel
  rw [eq]
  exact (joinRight (joinRight (joinRight (joinRight p21_0 p21_1 rfl) p21_2 rfl) p21_3 rfl) p21_4 rfl)
def subR22_0 : List (List N) := [[7, 8, 11, 13, 14], [7, 8, 11, 13, 16], [7, 8, 11, 13, 19], [7, 8, 11, 13, 21], [7, 8, 11, 13, 22], [7, 8, 11, 13, 25], [7, 8, 11, 13, 26], [7, 8, 11, 13, 28], [7, 8, 11, 13, 31], [7, 8, 11, 14, 16], [7, 8, 11, 14, 19], [7, 8, 11, 14, 21], [7, 8, 11, 14, 22], [7, 8, 11, 14, 25], [7, 8, 11, 14, 26], [7, 8, 11, 14, 28], [7, 8, 11, 14, 31], [7, 8, 11, 16, 31], [7, 8, 11, 19, 31], [7, 8, 11, 21, 31], [7, 8, 11, 22, 31], [7, 8, 11, 25, 31], [7, 8, 11, 26, 31], [7, 8, 11, 28, 31], [7, 8, 13, 14, 16], [7, 8, 13, 14, 19], [7, 8, 13, 14, 21], [7, 8, 13, 14, 22], [7, 8, 13, 14, 25], [7, 8, 13, 14, 26], [7, 8, 13, 14, 28], [7, 8, 13, 14, 31], [7, 8, 13, 16, 31], [7, 8, 13, 19, 31], [7, 8, 13, 21, 31], [7, 8, 13, 22, 31], [7, 8, 13, 25, 31], [7, 8, 13, 26, 31], [7, 8, 13, 28, 31], [7, 8, 14, 16, 31], [7, 8, 14, 19, 31], [7, 8, 14, 21, 31], [7, 8, 14, 22, 31], [7, 8, 14, 25, 31], [7, 8, 14, 26, 31], [7, 8, 14, 28, 31], [7, 11, 13, 14, 16], [7, 11, 13, 14, 19], [7, 11, 13, 14, 21], [7, 11, 13, 14, 22], [7, 11, 13, 14, 25], [7, 11, 13, 14, 26], [7, 11, 13, 14, 28], [7, 11, 13, 16, 19], [7, 11, 13, 16, 21], [7, 11, 13, 16, 22], [7, 11, 13, 16, 25], [7, 11, 13, 16, 26], [7, 11, 13, 16, 28], [7, 11, 13, 16, 31], [7, 11, 13, 19, 21], [7, 11, 13, 19, 22], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26]]
def bits22_0 := refs25 64 6 0x5212001f0d000787018182818281818182828282828282838000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p22_0 : Segment leftIds iso32790 (grid leftK22 subR22_0) bits22_0 := by decide +kernel
def subR22_1 : List (List N) := [[7, 11, 13, 19, 28], [7, 11, 13, 19, 31], [7, 11, 13, 21, 22], [7, 11, 13, 21, 25], [7, 11, 13, 21, 26], [7, 11, 13, 21, 28], [7, 11, 13, 21, 31], [7, 11, 13, 22, 25], [7, 11, 13, 22, 26], [7, 11, 13, 22, 28], [7, 11, 13, 22, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 28], [7, 11, 13, 25, 31], [7, 11, 13, 26, 28], [7, 11, 13, 26, 31], [7, 11, 13, 28, 31], [7, 11, 14, 16, 19], [7, 11, 14, 16, 21], [7, 11, 14, 16, 22], [7, 11, 14, 16, 25], [7, 11, 14, 16, 26], [7, 11, 14, 16, 28], [7, 11, 14, 16, 31], [7, 11, 14, 19, 21], [7, 11, 14, 19, 22], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 28], [7, 11, 14, 19, 31], [7, 11, 14, 21, 22], [7, 11, 14, 21, 25], [7, 11, 14, 21, 26], [7, 11, 14, 21, 28], [7, 11, 14, 21, 31], [7, 11, 14, 22, 25], [7, 11, 14, 22, 26], [7, 11, 14, 22, 28], [7, 11, 14, 22, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 28], [7, 11, 14, 25, 31], [7, 11, 14, 26, 28], [7, 11, 14, 26, 31], [7, 11, 14, 28, 31], [7, 11, 16, 19, 31], [7, 11, 16, 21, 31], [7, 11, 16, 22, 31], [7, 11, 16, 25, 31], [7, 11, 16, 26, 31], [7, 11, 16, 28, 31], [7, 11, 19, 21, 31], [7, 11, 19, 22, 31], [7, 11, 19, 25, 31], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 22, 31], [7, 11, 21, 25, 31], [7, 11, 21, 26, 31], [7, 11, 21, 28, 31], [7, 11, 22, 25, 31], [7, 11, 22, 26, 31], [7, 11, 22, 28, 31], [7, 11, 25, 26, 31]]
def bits22_1 := refs25 64 9 0x106000082001341000020e00010900008201818282828282818000208060a0a0a06060606060a060a0b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p22_1 : Segment leftIds iso32790 (grid leftK22 subR22_1) bits22_1 := by decide +kernel
def subR22_2 : List (List N) := [[7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 14, 16, 19], [7, 13, 14, 16, 21], [7, 13, 14, 16, 22], [7, 13, 14, 16, 25], [7, 13, 14, 16, 26], [7, 13, 14, 16, 28], [7, 13, 14, 16, 31], [7, 13, 14, 19, 21], [7, 13, 14, 19, 22], [7, 13, 14, 19, 25], [7, 13, 14, 19, 26], [7, 13, 14, 19, 28], [7, 13, 14, 19, 31], [7, 13, 14, 21, 22], [7, 13, 14, 21, 25], [7, 13, 14, 21, 26], [7, 13, 14, 21, 28], [7, 13, 14, 21, 31], [7, 13, 14, 22, 25], [7, 13, 14, 22, 26], [7, 13, 14, 22, 28], [7, 13, 14, 22, 31], [7, 13, 14, 25, 26], [7, 13, 14, 25, 28], [7, 13, 14, 25, 31], [7, 13, 14, 26, 28], [7, 13, 14, 26, 31], [7, 13, 14, 28, 31], [7, 13, 16, 19, 31], [7, 13, 16, 21, 31], [7, 13, 16, 22, 31], [7, 13, 16, 25, 31], [7, 13, 16, 26, 31], [7, 13, 16, 28, 31], [7, 13, 19, 21, 31], [7, 13, 19, 22, 31], [7, 13, 19, 25, 31], [7, 13, 19, 26, 31], [7, 13, 19, 28, 31], [7, 13, 21, 22, 31], [7, 13, 21, 25, 31], [7, 13, 21, 26, 31], [7, 13, 21, 28, 31], [7, 13, 22, 25, 31], [7, 13, 22, 26, 31], [7, 13, 22, 28, 31], [7, 13, 25, 26, 31], [7, 13, 25, 28, 31], [7, 13, 26, 28, 31], [7, 14, 16, 19, 31], [7, 14, 16, 21, 31], [7, 14, 16, 22, 31], [7, 14, 16, 25, 31], [7, 14, 16, 26, 31], [7, 14, 16, 28, 31], [7, 14, 19, 21, 31], [7, 14, 19, 22, 31], [7, 14, 19, 25, 31], [7, 14, 19, 26, 31], [7, 14, 19, 28, 31], [7, 14, 21, 22, 31], [7, 14, 21, 25, 31]]
def bits22_2 := refs25 64 11 0x182818182818140032080a06010014850009c100c0c02000109000082028282818181818181c0002080a0a0a0a0a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p22_2 : Segment leftIds iso32790 (grid leftK22 subR22_2) bits22_2 := by decide +kernel
def subR22_3 : List (List N) := [[7, 14, 21, 26, 31], [7, 14, 21, 28, 31], [7, 14, 22, 25, 31], [7, 14, 22, 26, 31], [7, 14, 22, 28, 31], [7, 14, 25, 26, 31], [7, 14, 25, 28, 31], [7, 14, 26, 28, 31], [8, 11, 13, 14, 16], [8, 11, 13, 14, 19], [8, 11, 13, 14, 21], [8, 11, 13, 14, 22], [8, 11, 13, 14, 25], [8, 11, 13, 14, 26], [8, 11, 13, 14, 28], [8, 11, 13, 14, 31], [8, 11, 13, 16, 31], [8, 11, 13, 19, 31], [8, 11, 13, 21, 31], [8, 11, 13, 22, 31], [8, 11, 13, 25, 31], [8, 11, 13, 26, 31], [8, 11, 13, 28, 31], [8, 11, 14, 16, 31], [8, 11, 14, 19, 31], [8, 11, 14, 21, 31], [8, 11, 14, 22, 31], [8, 11, 14, 25, 31], [8, 11, 14, 26, 31], [8, 11, 14, 28, 31], [8, 13, 14, 16, 31], [8, 13, 14, 19, 31], [8, 13, 14, 21, 31], [8, 13, 14, 22, 31], [8, 13, 14, 25, 31], [8, 13, 14, 26, 31], [8, 13, 14, 28, 31], [11, 13, 14, 16, 19], [11, 13, 14, 16, 21], [11, 13, 14, 16, 22], [11, 13, 14, 16, 25], [11, 13, 14, 16, 26], [11, 13, 14, 16, 28], [11, 13, 14, 16, 31], [11, 13, 14, 19, 21], [11, 13, 14, 19, 22], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 28], [11, 13, 14, 19, 31], [11, 13, 14, 21, 22], [11, 13, 14, 21, 25], [11, 13, 14, 21, 26], [11, 13, 14, 21, 28], [11, 13, 14, 21, 31], [11, 13, 14, 22, 25], [11, 13, 14, 22, 26], [11, 13, 14, 22, 28], [11, 13, 14, 22, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 28], [11, 13, 14, 25, 31], [11, 13, 14, 26, 28], [11, 13, 14, 26, 31]]
def bits22_3 := refs25 64 10 0x1400000f0e001585028280400020a000105000c82018181818281814000a080a0a0606060a0a06
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p22_3 : Segment leftIds iso32790 (grid leftK22 subR22_3) bits22_3 := by decide +kernel
def subR22_4 : List (List N) := [[11, 13, 14, 28, 31], [11, 13, 16, 19, 31], [11, 13, 16, 21, 31], [11, 13, 16, 22, 31], [11, 13, 16, 25, 31], [11, 13, 16, 26, 31], [11, 13, 16, 28, 31], [11, 13, 19, 21, 31], [11, 13, 19, 22, 31], [11, 13, 19, 25, 31], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 22, 31], [11, 13, 21, 25, 31], [11, 13, 21, 26, 31], [11, 13, 21, 28, 31], [11, 13, 22, 25, 31], [11, 13, 22, 26, 31], [11, 13, 22, 28, 31], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 31], [11, 14, 16, 21, 31], [11, 14, 16, 22, 31], [11, 14, 16, 25, 31], [11, 14, 16, 26, 31], [11, 14, 16, 28, 31], [11, 14, 19, 21, 31], [11, 14, 19, 22, 31], [11, 14, 19, 25, 31], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 22, 31], [11, 14, 21, 25, 31], [11, 14, 21, 26, 31], [11, 14, 21, 28, 31], [11, 14, 22, 25, 31], [11, 14, 22, 26, 31], [11, 14, 22, 28, 31], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [13, 14, 16, 19, 31], [13, 14, 16, 21, 31], [13, 14, 16, 22, 31], [13, 14, 16, 25, 31], [13, 14, 16, 26, 31], [13, 14, 16, 28, 31], [13, 14, 19, 21, 31], [13, 14, 19, 22, 31], [13, 14, 19, 25, 31], [13, 14, 19, 26, 31], [13, 14, 19, 28, 31], [13, 14, 21, 22, 31], [13, 14, 21, 25, 31], [13, 14, 21, 26, 31], [13, 14, 21, 28, 31], [13, 14, 22, 25, 31], [13, 14, 22, 26, 31], [13, 14, 22, 28, 31], [13, 14, 25, 26, 31], [13, 14, 25, 28, 31], [13, 14, 26, 28, 31]]
def bits22_4 := refs25 64 10 0xc0c02000109000082000f4140002120001040505008006c100002080a06060a0a0a06060606060a060a0d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem p22_4 : Segment leftIds iso32790 (grid leftK22 subR22_4) bits22_4 := by decide +kernel
def clues22 := bits22_0 ++ bits22_1 ++ bits22_2 ++ bits22_3 ++ bits22_4
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece22 : Segment leftIds iso32790 (grid leftK22 rightK) clues22 := by
  have eq : rightK = subR22_0 ++ subR22_1 ++ subR22_2 ++ subR22_3 ++ subR22_4 := by decide +kernel
  rw [eq]
  exact (joinRight (joinRight (joinRight (joinRight p22_0 p22_1 rfl) p22_2 rfl) p22_3 rfl) p22_4 rfl)
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem gridOK : certified 32790 4 leftIds iso32790 (clues0 ++ clues1 ++ clues2 ++ clues3 ++ clues4 ++ clues5 ++ clues6 ++ clues7 ++ clues8 ++ clues9 ++ clues10 ++ clues11 ++ clues12 ++ clues13 ++ clues14 ++ clues15 ++ clues16 ++ clues17 ++ clues18 ++ clues19 ++ clues20 ++ clues21 ++ clues22) := by
  refine ⟨groupOK,?_⟩
  have eq : menu 32790 4 = grid (leftK0 ++ leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9 ++ leftK10 ++ leftK11 ++ leftK12 ++ leftK13 ++ leftK14 ++ leftK15 ++ leftK16 ++ leftK17 ++ leftK18 ++ leftK19 ++ leftK20 ++ leftK21 ++ leftK22) rightK := by
    rw [menu,if_neg (by decide),if_neg (by decide),if_neg (by decide),options,leftOK,rightOK]
    rfl
  rw [eq]
  exact (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together piece0 piece1) piece2) piece3) piece4) piece5) piece6) piece7) piece8) piece9) piece10) piece11) piece12) piece13) piece14) piece15) piece16) piece17) piece18) piece19) piece20) piece21) piece22)

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem route32790 : RoutedChart 32790 4 :=
  completeChart _ _ _ _ _ (by decide) pass32790 gridOK
end Q6TwoAxis.Mid25.D32790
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj fr
  obtain ⟨r,inc,p,E,ct,hE,db⟩ := fr
  have h : HasChart z := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inc
    rcases inc with rfl|rfl
    · exact reached (by decide) (by decide) D105.route105 z ⟨inj,adj⟩ p E ct hE db
    · exact reached (by decide) (by decide) D32790.route32790 z ⟨inj,adj⟩ p E ct hE db
  obtain ⟨f,hf,t,ht,occ,pin⟩ := h
  have m : t.1 ∈ hosts25.map Prod.fst := List.mem_map.mpr ⟨t,ht,rfl⟩
  exact ⟨f,hf.bd,hf.inj,hf.link,t.1,m,occ⟩
