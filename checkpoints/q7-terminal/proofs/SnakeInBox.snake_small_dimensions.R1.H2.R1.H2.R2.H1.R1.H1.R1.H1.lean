import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1
import Mathlib

/- Any violation contains a prefix with exactly 27 edges. Translate
   the prefix to the origin, move a least-used axis to zero, and count
   the changes on all six axes. The least count is at most four.
   Each subproblem retains the endpoint forced by all six parities. -/
namespace AxisPack

def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ¬ ∃ x : Fin 28 → Fin 6 → Bool, ord 27 x ∧ (∀ a, x 0 a = false) ∧
    (let c := fun a : Fin 6 => (List.ofFn fun i : Fin 27 => (x i.castSucc, x i.succ)).countP
      (fun t => t.1 a != t.2 a)
     (∀ a, c 0 ≤ c a) ∧
     (∀ a, c a % 2 = if x (Fin.last 27) a = false then 0 else 1) ∧
     c 0 ≤ 1)

def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ¬ ∃ x : Fin 28 → Fin 6 → Bool, ord 27 x ∧ (∀ a, x 0 a = false) ∧
    (let c := fun a : Fin 6 => (List.ofFn fun i : Fin 27 => (x i.castSucc, x i.succ)).countP
      (fun t => t.1 a != t.2 a)
     (∀ a, c 0 ≤ c a) ∧
     (∀ a, c a % 2 = if x (Fin.last 27) a = false then 0 else 1) ∧
     c 0 = 2)

def H3 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ¬ ∃ x : Fin 28 → Fin 6 → Bool, ord 27 x ∧ (∀ a, x 0 a = false) ∧
    (let c := fun a : Fin 6 => (List.ofFn fun i : Fin 27 => (x i.castSucc, x i.succ)).countP
      (fun t => t.1 a != t.2 a)
     (∀ a, c 0 ≤ c a) ∧
     (∀ a, c a % 2 = if x (Fin.last 27) a = false then 0 else 1) ∧
     c 0 = 3)

def H4 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ¬ ∃ x : Fin 28 → Fin 6 → Bool, ord 27 x ∧ (∀ a, x 0 a = false) ∧
    (let c := fun a : Fin 6 => (List.ofFn fun i : Fin 27 => (x i.castSucc, x i.succ)).countP
      (fun t => t.1 a != t.2 a)
     (∀ a, c 0 ≤ c a) ∧
     (∀ a, c a % 2 = if x (Fin.last 27) a = false then 0 else 1) ∧
     c 0 = 4)

private theorem smallest (c : Fin 6 → Nat) : ∃ a, ∀ b, c a ≤ c b := by
  have aux (n : Nat) : ∃ a, ∀ b, b.val ≤ n → c a ≤ c b := by
    induction n with
    | zero =>
      refine ⟨0, fun b h => ?_⟩
      have e : b = 0 := Fin.ext (by omega)
      subst b; exact Nat.le_refl _
    | succ n ih =>
      obtain ⟨a,ha⟩ := ih
      by_cases hn : n+1 < 6
      · let i : Fin 6 := ⟨n+1,hn⟩
        have hi : i.val = n+1 := rfl
        rcases Nat.le_total (c a) (c i) with h|h
        · refine ⟨a,fun b hb => ?_⟩
          by_cases e : b = i
          · exact e.symm ▸ h
          exact ha b (by omega)
        · refine ⟨i,fun b hb => ?_⟩
          by_cases e : b = i
          · subst b; exact Nat.le_refl _
          exact Nat.le_trans h (ha b (by omega))
      exact ⟨a,fun b _ => ha b (by omega)⟩
  obtain ⟨a,h⟩ := aux 5
  exact ⟨a,fun b => h b (by omega)⟩

theorem incidence (l : List ((Fin 6 → Bool) × (Fin 6 → Bool)))
    (h : ∀ t ∈ l, ∃ a, t.1 a ≠ t.2 a ∧ ∀ b, b ≠ a → t.1 b = t.2 b) :
    l.countP (fun t => t.1 0 != t.2 0) +
    l.countP (fun t => t.1 1 != t.2 1) +
    l.countP (fun t => t.1 2 != t.2 2) +
    l.countP (fun t => t.1 3 != t.2 3) +
    l.countP (fun t => t.1 4 != t.2 4) +
    l.countP (fun t => t.1 5 != t.2 5) = l.length := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨a, ne, eq⟩ := h t (by simp)
    specialize ih (fun u hu => h u (by simp [hu]))
    simp only [List.countP_cons, List.length_cons]
    have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · simp [ne, eq 1 (by decide), eq 2 (by decide), eq 3 (by decide), eq 4 (by decide), eq 5 (by decide)]
      omega
    · simp [ne, eq 0 (by decide), eq 2 (by decide), eq 3 (by decide), eq 4 (by decide), eq 5 (by decide)]
      omega
    · simp [ne, eq 0 (by decide), eq 1 (by decide), eq 3 (by decide), eq 4 (by decide), eq 5 (by decide)]
      omega
    · simp [ne, eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 4 (by decide), eq 5 (by decide)]
      omega
    · simp [ne, eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide), eq 5 (by decide)]
      omega
    · simp [ne, eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide), eq 4 (by decide)]
      omega

theorem flipParity {n : Nat} (p : Fin (n+1) → Fin 6 → Bool) (a : Fin 6) :
    ((List.ofFn fun i : Fin n => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a)) % 2 =
      if p 0 a = p (Fin.last n) a then 0 else 1 := by
  induction n with
  | zero =>
    simp [show Fin.last 0 = 0 from rfl]
  | succ n ih =>
    have step (x y z : Bool) (m : Nat) (h : m % 2 = if y = z then 0 else 1) :
        (m + if (x != y) then 1 else 0) % 2 = if x = z then 0 else 1 := by
      cases x <;> cases y <;> cases z <;> simp at h ⊢ <;> omega
    rw [List.ofFn_succ, List.countP_cons]
    exact step (p 0 a) (p (Fin.succ 0) a) (p (Fin.last (n+1)) a) _ (ih (fun i => p i.succ))

theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro low two three four n x hx
  by_cases small : n ≤ 26
  · exact small
  let f : Fin 28 → Fin (n+1) := fun i => ⟨i.val,by omega⟩
  let p := fun i => x (f i)
  have inj : Function.Injective p := by
    intro i j h
    have e := congrArg Fin.val (show f i = f j from hx.1 h)
    exact Fin.ext e
  have adj (i j) : (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val := hx.2 (f i) (f j)
  let c (x : Fin 6) := (List.ofFn fun i : Fin 27 => (p i.castSucc, p i.succ)).countP
    (fun t => t.1 x != t.2 x)
  obtain ⟨a,ha⟩ := smallest c
  let s := fun b : Fin 6 => if b = 0 then a else if b = a then 0 else b
  have inv (b) : s (s b) = b := by
    by_cases e : b = 0
    · subst b; by_cases h : a = 0 <;> simp [s,h]
    by_cases h : b = a
    · subst b; simp [s,e]
    simp [s,e,h]
  let q := fun (i : Fin 28) (b : Fin 6) => p i (s b) != p 0 (s b)
  have eq (i j b) : q i b = q j b ↔ p i (s b) = p j (s b) := by
    dsimp [q]
    cases p i (s b) <;> cases p j (s b) <;> cases p 0 (s b) <;> decide
  have good : Function.Injective q ∧
      ∀ i j, (∃ a, q i a ≠ q j a ∧ ∀ b, b ≠ a → q i b = q j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    constructor
    · intro i j h
      apply inj
      funext b
      simpa only [inv] using (eq i j (s b)).mp (congrFun h _)
    intro i j
    rw [← adj]
    constructor
    · rintro ⟨x,h,g⟩
      refine ⟨s x,mt (eq i j x).mpr h,fun y hy => ?_⟩
      have z : s y ≠ x := fun e => hy (by rw [← e,inv])
      simpa only [inv] using (eq i j (s y)).mp (g _ z)
    · rintro ⟨x,h,g⟩
      refine ⟨s x,fun e => h ?_,fun y hy => (eq i j y).mpr (g _ ?_)⟩
      · simpa only [inv] using (eq i j (s x)).mp e
      exact fun e => hy (by rw [← e,inv])
  have start (b) : q 0 b = false := by simp [q]
  let l := List.ofFn fun i : Fin 27 => (q i.castSucc, q i.succ)
  let d := fun b : Fin 6 => l.countP (fun t => t.1 b != t.2 b)
  have transport (b) : d b = c (s b) := by
    let f := fun t : (Fin 6 → Bool) × (Fin 6 → Bool) =>
      ((fun x => t.1 (s x) != p 0 (s x)), (fun x => t.2 (s x) != p 0 (s x)))
    let r := List.ofFn fun i : Fin 27 => (p i.castSucc, p i.succ)
    have hl : l = r.map f := by rw [show r = _ from rfl, List.map_ofFn]; rfl
    change l.countP _ = r.countP _
    rw [hl,List.countP_map]
    apply congrArg (fun g => r.countP g)
    funext t
    dsimp [Function.comp,f]
    cases t.1 (s b) <;> cases t.2 (s b) <;> cases p 0 (s b) <;> decide
  have least (b) : d 0 ≤ d b := by
    rw [transport,transport,show s 0 = a by simp [s]]
    exact ha _
  have total := incidence l (by
    intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact (good.2 i.castSucc i.succ).mpr (.inl rfl))
  rw [show l.length = 27 from List.length_ofFn] at total
  change d 0 + d 1 + d 2 + d 3 + d 4 + d 5 = 27 at total
  have last (b) : d b % 2 = if q (Fin.last 27) b = false then 0 else 1 := by
    have e := flipParity (n:=27) q b
    rw [start] at e
    simpa only [eq_comm (a:=q (Fin.last 27) b)] using e
  exfalso
  have bound : d 0 ≤ 4 := by
    have := least 1
    have := least 2
    have := least 3
    have := least 4
    have := least 5
    omega
  rcases (show d 0 ≤ 1 ∨ d 0 = 2 ∨ d 0 = 3 ∨ d 0 = 4 by omega) with h | h | h | h
  · exact low ⟨q,good,start,least,last,h⟩
  · exact two ⟨q,good,start,least,last,h⟩
  · exact three ⟨q,good,start,least,last,h⟩
  · exact four ⟨q,good,start,least,last,h⟩

end AxisPack

open private OMA.R_SnakeInBox_snake_small_dimensions_R1.hi5 from OMAReductions.R_SnakeInBox_snake_small_dimensions_R1

namespace ProofAxis1

/- The induced walk realization is from @edjez's public reduction.
   The endpoint bound follows the merged Q6 pairing proof. -/
namespace FiveWordBridge
open SimpleGraph Finset symmDiff SnakeInBox

private theorem cube_adj {d : ℕ} (x y : Finset (Fin d)) :
    (Hypercube d).Adj x y ↔ (x ∆ y).card = 1 := by
  rw [Hypercube, fromRel_adj, symmDiff_comm y x, or_self]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  simp at h

private theorem realize_walk {V : Type*} {G : SimpleGraph V} (n : ℕ) (v : ℕ → V)
    (steps : ∀ i < n, G.Adj (v i) (v (i+1))) :
    ∃ p : G.Walk (v 0) (v n), p.length = n ∧ ∀ i ≤ n, p.getVert i = v i := by
  induction n generalizing v with
  | zero => exact ⟨.nil,rfl,by intro i hi; simp_all⟩
  | succ n ih =>
    obtain ⟨p,len,verts⟩ := ih (fun i => v (i+1)) (fun i hi => steps (i+1) (by omega))
    refine ⟨.cons (steps 0 (by omega)) p,by simp [len],?_⟩
    rintro (_|i) hi
    · rfl
    · exact verts i (by omega)

private theorem realize_trace {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n : ℕ} {v : ℕ → V}
    (t : (∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j) ∧
      (∀ i ≤ n, ∀ j ≤ n, G.Adj (v i) (v j) ↔ i+1=j ∨ j+1=i)) : ∃ p : G.Walk (v 0) (v n), p.IsPath ∧ p.toSubgraph.IsInduced ∧
      p.length = n ∧ ∀ x ∈ p.support, ∃ i ≤ n, v i = x := by
  obtain ⟨p,len,verts⟩ := realize_walk n v (fun i hi => (t.2 i (by omega) (i+1) (by omega)).mpr (.inl rfl))
  have cover (x : V) (mem : x ∈ p.support) : ∃ i ≤ n, v i = x := by
    obtain ⟨i,e,bound⟩ := Walk.mem_support_iff_exists_getVert.mp mem
    rw [len] at bound
    exact ⟨i,bound,(verts i bound).symm.trans e⟩
  refine ⟨p,(Walk.IsPath.getVert_injOn_iff p).mp ?_,?_,len,cover⟩
  · intro i hi j hj eqn
    change i ≤ p.length at hi
    change j ≤ p.length at hj
    rw [len] at hi hj
    exact t.1 i hi j hj (by simpa only [verts i hi,verts j hj] using eqn)
  · intro x hx y hy edge
    obtain ⟨i,hi,rfl⟩ := cover x (p.mem_verts_toSubgraph.mp hx)
    obtain ⟨j,hj,rfl⟩ := cover y (p.mem_verts_toSubgraph.mp hy)
    rcases (t.2 i hi j hj).mp edge with rfl|rfl
    · simpa only [verts i hi,verts (i+1) hj] using p.toSubgraph_adj_getVert (show i < p.length by omega)
    · simpa only [verts j hj,verts (j+1) hi] using (p.toSubgraph_adj_getVert (show j < p.length by omega)).symm


private theorem arm_bound {s t : Finset (Fin 5)} (p : (Hypercube 5).Walk s t)
    (hp : p.IsPath) (hi : p.toSubgraph.IsInduced) :
    p.length ≤ LongestSnakeInTheBox 5 := by
  apply le_csSup (s := {k | ∃ S, IsSnakeInGraphOfLength (Hypercube 5) S k})
  · refine ⟨Fintype.card (Finset (Fin 5)),?_⟩
    rintro k ⟨S,_,a,b,q,hq,_,rfl⟩
    exact hq.length_lt.le
  · exact ⟨p.toSubgraph,hi,s,t,p,hp,rfl,rfl⟩

private theorem cube_bits (x y : Finset (Fin 5)) :
    (∃ i, decide (i ∈ x) ≠ decide (i ∈ y) ∧ ∀ j, j ≠ i → decide (j ∈ x) = decide (j ∈ y)) ↔
        (Hypercube 5).Adj x y := by
  rw [cube_adj, Finset.card_eq_one]
  apply exists_congr
  intro i
  rw [Finset.ext_iff]
  simp only [decide_eq_decide, Finset.mem_symmDiff,Finset.mem_singleton]
  constructor
  · rintro ⟨hd,hs⟩ j
    by_cases e : j = i
    · subst j; simp only [ne_eq, decide_eq_decide] at hd; tauto
    · specialize hs j e; tauto
  · intro h
    constructor
    · specialize h i; simp only [ne_eq, decide_eq_decide]; tauto
    · intro j e
      specialize h j; tauto

abbrev W := Fin 5 → Bool

def edge (x y : W) : Prop :=
  ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

def ord (n : Nat) (x : Fin (n+1) → W) : Prop :=
  Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
    i.val + 1 = j.val ∨ j.val + 1 = i.val

theorem from_graph (cap : LongestSnakeInTheBox 5 ≤ 13)
    (n : Nat) (w : Fin (n+1) → W) (h : ord n w) : n ≤ 13 := by
  let pack := fun x : Fin 5 → Bool => Finset.univ.filter (fun i => x i = true)
  have bits (x : Fin 5 → Bool) (i : Fin 5) : decide (i ∈ pack x) = x i := by
    cases hx : x i <;> simp [pack,hx]
  have inj : Function.Injective pack := by
    intro x y e
    funext i
    exact (bits x i).symm.trans ((congrArg (fun v : Finset (Fin 5) => decide (i ∈ v)) e).trans (bits y i))
  have adj (x y : Fin 5 → Bool) : (Hypercube 5).Adj (pack x) (pack y) ↔ edge x y := by
    rw [← cube_bits]
    simp only [bits,edge]
  let v := fun i : Nat => if hi : i < n+1 then pack (w ⟨i,hi⟩) else ∅
  have hit (i : Nat) (hi : i ≤ n) : v i = pack (w ⟨i,by omega⟩) := by
    simp only [v,dif_pos (show i < n+1 by omega)]
  have distinct (i : Nat) (hi : i ≤ n) (j : Nat) (hj : j ≤ n) (e : v i = v j) : i = j := by
    rw [hit i hi,hit j hj] at e
    exact congrArg Fin.val (h.1 (inj e))
  have steps (i : Nat) (hi : i ≤ n) (j : Nat) (hj : j ≤ n) :
      (Hypercube 5).Adj (v i) (v j) ↔ i+1=j ∨ j+1=i := by
    rw [hit i hi,hit j hj,adj]
    exact h.2 ⟨i,by omega⟩ ⟨j,by omega⟩
  obtain ⟨p,hp,hi,len,_⟩ := realize_trace (G := Hypercube 5) (n := n) (v := v) ⟨distinct,steps⟩
  calc
    n = p.length := len.symm
    _ ≤ LongestSnakeInTheBox 5 := arm_bound p hp hi
    _ ≤ 13 := cap

private theorem uniqueFlip {α : Type} {n : Nat} (f : Fin n → α) (p : α → Bool)
    (few : (List.ofFn f).countP p ≤ 1) (i j : Fin n)
    (hi : p (f i) = true) (hj : p (f j) = true) : i = j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.countP_cons] at few
    by_cases head : p (f 0) = true
    · rw [if_pos head] at few
      have empty : (List.ofFn fun k : Fin n => f k.succ).countP p = 0 := by omega
      have only : ∀ k : Fin (n+1), p (f k) = true → k = 0 := by
        intro k
        cases k using Fin.cases with
        | zero => exact fun _ => rfl
        | succ k => exact fun h =>
            False.elim (List.countP_eq_zero.mp empty _ (List.mem_ofFn.mpr ⟨k,rfl⟩) h)
      exact (only _ hi).trans (only _ hj).symm
    · rw [if_neg head, Nat.add_zero] at few
      cases i using Fin.cases with
      | zero => exact False.elim (head hi)
      | succ i =>
        cases j using Fin.cases with
        | zero => exact False.elim (head hj)
        | succ j => exact congrArg Fin.succ (ih _ few i j hi hj)

private def color (x : W) : Bool := x 0 ^^ x 1 ^^ x 2 ^^ x 3 ^^ x 4

private theorem oddStep {x y : W} (h : edge x y) : color y = !(color x) := by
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

private theorem sameColorBound {α : Type} [Fintype α] (f : α → W)
    (inj : Function.Injective f) (c : Bool) (h : ∀ i, color (f i) = c) :
    Fintype.card α ≤ 16 := by
  let proj := fun (i : α) (k : Fin 4) => f i k.succ
  have ok : Function.Injective proj := by
    intro i j e
    apply inj
    have rest : ∀ k : Fin 5, k ≠ 0 → f i k = f j k := by
      intro k
      cases k using Fin.cases with
      | zero => exact fun ne => False.elim (ne rfl)
      | succ k => exact fun _ => congrFun e k
    funext k
    by_cases z : k = 0
    · subst k
      apply Classical.byContradiction
      intro ne
      have clash := oddStep (x := f i) (y := f j) ⟨0,ne,rest⟩
      rw [h,h] at clash
      cases c <;> contradiction
    · exact rest _ z
  have bound := Fintype.card_le_of_injective proj ok
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at bound
  exact bound

/- The first and last fourteen edges must both use axis zero.
   Their only common edge is number 13, so the two long runs meet
   at one projected vertex. -/
set_option maxHeartbeats 3000000 in
theorem low (cap : SnakeInBox.LongestSnakeInTheBox 5 ≤ 13) :
    AxisPack.H1 := by
  rintro ⟨x,⟨inj,h⟩,_,_,_,few⟩
  let p := fun (i : Fin 28) (k : Fin 5) => x i k.succ
  have ext (i j : Fin 28) (z : x i 0 = x j 0) (e : p i = p j) : i = j := by
    apply inj
    funext k
    exact Fin.cases z (fun t => congrFun e t) k
  have step (i j : Fin 28) (z : x i 0 = x j 0) :
      edge (p i) (p j) ↔ i.val+1=j.val ∨ j.val+1=i.val := by
    rw [← h i j]
    constructor
    · rintro ⟨k,ne,rest⟩
      refine ⟨k.succ,ne,?_⟩
      intro t
      cases t using Fin.cases with
      | zero => exact fun _ => z
      | succ t => exact fun d => rest t (fun e => d (congrArg Fin.succ e))
    · rintro ⟨k,ne,rest⟩
      cases k using Fin.cases with
      | zero => exact False.elim (ne z)
      | succ k => exact ⟨k,ne,fun t d => rest t.succ (fun e => d (Fin.succ_inj.mp e))⟩
  let flip := fun i : Fin 27 => x i.castSucc 0 ≠ x i.succ 0
  have unique (i j : Fin 27) (hi : flip i) (hj : flip j) : i = j := by
    apply uniqueFlip (fun k : Fin 27 => (x k.castSucc, x k.succ))
      (fun t => t.1 0 != t.2 0) few
    · exact bne_iff_ne.mpr hi
    · exact bne_iff_ne.mpr hj
  have still (a b : Nat) (ha : a ≤ b) (hb : b < 28)
      (quiet : ∀ i : Fin 27, a ≤ i.val → i.val < b → ¬ flip i) :
      x ⟨a,by omega⟩ 0 = x ⟨b,hb⟩ 0 := by
    induction b with
    | zero => have e : a = 0 := by omega
              subst a; rfl
    | succ b ih =>
      by_cases e : a = b+1
      · subst a; rfl
      have s : x ⟨b,by omega⟩ 0 = x ⟨b+1,hb⟩ 0 :=
        Classical.byContradiction (quiet ⟨b,by omega⟩ (by simp; omega) (by simp))
      exact (ih (by omega) (by omega) (fun i u v => quiet i u (by omega))).trans s
  have must (o : Nat) (ok : o+14 < 28) :
      ∃ i : Fin 27, o ≤ i.val ∧ i.val < o+14 ∧ flip i := by
    apply Classical.byContradiction
    intro no
    let ix := fun i : Fin 15 => (⟨o+i.val,by omega⟩ : Fin 28)
    have one (i : Fin 15) : x ⟨o,by omega⟩ 0 = x (ix i) 0 := by
      apply still o (o+i.val) (by omega) (by omega)
      exact fun j s t hit => no ⟨j,s,by omega,hit⟩
    have ordered : ord 14 (fun i => p (ix i)) := by
      constructor
      · intro i j e
        have t := congrArg Fin.val (ext _ _ ((one i).symm.trans (one j)) e)
        apply Fin.ext
        dsimp [ix] at t
        omega
      · intro i j
        rw [step _ _ ((one i).symm.trans (one j))]
        dsimp [ix]
        omega
    have short := from_graph cap _ _ ordered
    omega
  obtain ⟨i,_,hi,fi⟩ := must 0 (by decide)
  obtain ⟨j,hj,_,fj⟩ := must 13 (by decide)
  have ij := unique i j fi fj
  have index : i = 13 := Fin.ext (by omega)
  rw [index] at fi
  have cut : x 13 0 ≠ x 14 0 := fi
  have root : p 13 = p 14 := by
    obtain ⟨k,_,same⟩ := (h 13 14).mpr (.inl rfl)
    have zero : k = 0 := Classical.byContradiction (fun ne => cut (same 0 (Ne.symm ne)))
    subst k
    funext t
    exact same _ (Fin.succ_ne_zero t)
  have fixed (t u : Fin 28) (within : t.val ≤ 13 ∧ u.val ≤ 13 ∨ 14 ≤ t.val ∧ 14 ≤ u.val) :
      x t 0 = x u 0 := by
    have quiet (a b : Fin 28) (s : a.val ≤ b.val)
        (r : b.val ≤ 13 ∨ 14 ≤ a.val) : x a 0 = x b 0 :=
      still a.val b.val s b.isLt (fun k h₁ h₂ hit => by
        have eq := unique k 13 hit fi
        omega)
    rcases Nat.le_total t.val u.val with z|z
    · exact quiet _ _ z (by omega)
    · exact (quiet _ _ z (by omega)).symm
  /- Both arms start at the crossing word. Take the five neighbors
     of this word and the six positions 3,5,...,13 along each arm.
     All seventeen sites are distinct and have the opposite color. -/
  let turn := fun (k t : Fin 5) => if t = k then !(p 13 k) else p 13 t
  have neighbor (k : Fin 5) : edge (p 13) (turn k) := by
    refine ⟨k,?_,fun t ne => by simp [turn,ne]⟩
    simp [turn]
  have turnInj : Function.Injective turn := by
    intro k t eq
    by_cases z : k = t
    · exact z
    · have hh := congrFun eq k
      simp [turn,z] at hh
  let a := fun i : Fin 14 => (⟨13-i.val,by omega⟩ : Fin 28)
  let b := fun i : Fin 14 => (⟨14+i.val,by omega⟩ : Fin 28)
  let far := fun i : Fin 6 => (⟨3+2*i.val,by omega⟩ : Fin 14)
  have left (t u : Fin 14) :
      edge (p (a t)) (p (a u)) ↔ t.val+1=u.val ∨ u.val+1=t.val := by
    rw [step _ _ (fixed _ _ (.inl (by dsimp [a]; omega)))]
    dsimp [a]; omega
  have right (t u : Fin 14) :
      edge (p (b t)) (p (b u)) ↔ t.val+1=u.val ∨ u.val+1=t.val := by
    rw [step _ _ (fixed _ _ (.inr (by dsimp [b]; omega)))]
    dsimp [b]; omega
  have parity (f : Fin 14 → W) (start : p 13 = f 0)
      (steps : ∀ i j, edge (f i) (f j) ↔ i.val+1=j.val ∨ j.val+1=i.val)
      (t : Fin 6) : color (f (far t)) = !(color (p 13)) := by
    have walk (n : Nat) (hn : n < 14) : color (f ⟨n,hn⟩) =
        if n % 2 = 0 then color (p 13) else !(color (p 13)) := by
      induction n with
      | zero => rw [start]; rfl
      | succ n ih =>
        have e : edge (f ⟨n,by omega⟩) (f ⟨n+1,hn⟩) :=
          (steps _ _).mpr (.inl rfl)
        rw [oddStep e,ih]
        by_cases z : n % 2 = 0
        · rw [if_pos z, if_neg (show (n+1)%2 ≠ 0 by omega)]
        · rw [if_neg z, if_pos (show (n+1)%2 = 0 by omega),Bool.not_not]
    exact (walk (far t).val (far t).isLt).trans (if_neg (by dsimp [far]; omega))
  have farFrom (f : Fin 14 → W) (start : p 13 = f 0)
      (steps : ∀ i j, edge (f i) (f j) ↔ i.val+1=j.val ∨ j.val+1=i.val)
      (k : Fin 5) (t : Fin 6) : turn k ≠ f (far t) := by
    intro he
    have h' := neighbor k
    rw [he,start] at h'
    have bad := (steps _ _).mp h'
    simp only [far,Fin.val_zero] at bad
    omega
  have awayA := farFrom (fun i => p (a i)) rfl left
  have awayB := farFrom (fun i => p (b i)) root right
  have apart (k t : Fin 6) : p (a (far k)) ≠ p (b (far t)) := by
    intro e
    have z : x (a (far k)) 0 ≠ x (b (far t)) 0 := by
      rw [fixed (a (far k)) 13 (.inl (by dsimp [a]; omega)),
          fixed (b (far t)) 14 (.inr (by dsimp [b]; omega))]
      exact cut
    have bad := (h (a (far k)) (b (far t))).mp
      ⟨0,z,fun d => by
        cases d using Fin.cases with
        | zero => exact fun ne => False.elim (ne rfl)
        | succ d => exact fun _ => congrFun e d⟩
    dsimp [a,b,far] at bad
    omega
  let sites : Fin 5 ⊕ (Fin 6 ⊕ Fin 6) → W :=
    Sum.elim turn (Sum.elim (fun i => p (a (far i))) (fun i => p (b (far i))))
  have distinct : Function.Injective sites := by
    rintro (k|k|k) (t|t|t) e
    · exact congrArg Sum.inl (turnInj e)
    · exact False.elim (awayA k t e)
    · exact False.elim (awayB k t e)
    · exact False.elim (awayA t k e.symm)
    · have eq := ext (a (far k)) (a (far t))
        (fixed _ _ (.inl (by dsimp [a]; omega))) e
      have ar := congrArg Fin.val eq
      dsimp [a,far] at ar
      have kt : k = t := Fin.ext (by omega)
      rw [kt]
    · exact False.elim (apart k t e)
    · exact False.elim (awayB t k e.symm)
    · exact False.elim (apart t k e.symm)
    · have eq := ext (b (far k)) (b (far t))
        (fixed _ _ (.inr (by dsimp [b]; omega))) e
      have ar := congrArg Fin.val eq
      dsimp [b,far] at ar
      have kt : k = t := Fin.ext (by omega)
      rw [kt]
  have allOdd : ∀ z, color (sites z) = !(color (p 13)) := by
    rintro (t|t|t)
    · exact oddStep (neighbor t)
    · exact parity (fun i => p (a i)) rfl left t
    · exact parity (fun i => p (b i)) root right t
  have impossible := sameColorBound sites distinct _ allOdd
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at impossible
  omega
end FiveWordBridge

/- Reuse the dimension-five upper bound already checked in the
   public ancestor, without rerunning its finite verification. -/
theorem complete : AxisPack.H1 :=
  FiveWordBridge.low OMA.R_SnakeInBox_snake_small_dimensions_R1.hi5

end ProofAxis1

namespace ProofAxis2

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
open AxisPack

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

open AxisPack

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

theorem complete : AxisPack.H2 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,u,v,hx,two,f,g,_,_,hc,ne,hd,h1,h2,holes,_⟩ := forcedNeighborhoods bad
  obtain ⟨d,a,b,hl,p,z,ports,ha,hb⟩ := chart_cover x hx u v hc ne h1 h2
  have hm := model_mass x hx u v hd holes d a b p z ports ha hb
  obtain ⟨s,r,t,h⟩ := model_transport x hx ⟨f,g⟩ d a b (chart p z) (coded_adj p z) hm
  exact noModel d a b hl s r t h

end ProofAxis2

namespace ProofAxis3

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
open AxisPack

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

open AxisPack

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
open AxisPack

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
theorem complete : AxisPack.H3 := by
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

end ProofAxis3

namespace ProofAxis4

/- The minimum-axis condition forces the endpoints to differ in three
   coordinates. The projection gives two classes of four holes. Incidence
   and isometries yield eight port sets and 156 normalized shapes.
   Integer combinations of degree equations use the endpoint constraints
   and a crossing forced by connectivity to rule out the shapes. -/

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
open AxisPack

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

open AxisPack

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

def Model4 (r : N → ℤ) (s : N → ℤ) (p q : N) : Prop :=
  p ≠ q ∧ r p ≠ 0 ∧ r q ≠ 0 ∧
  (∀ i, if r i = 1 then s i = -1 ∨ s i = 1 else s i = 0) ∧
  (∀ i, r i * stencil s i + s i * stencil r i =
    4 * s i - 2 * ((if i = p then 1 else 0) + (if i = q then 1 else 0)))

end Q6TwoAxis

namespace Q6TwoAxis

def Tripart (p q : N) : Prop :=
  (p.val ^^^ q.val) ∈ ([7,11,13,14,19,21,22,25,26,28] : List Nat)

end Q6TwoAxis

namespace Q6TwoAxis

def labels4 : List (Nat × Nat) :=
  [(105,38550),
   (105,136854),
   (105,169110),
   (105,394902),
   (105,397974),
   (105,430230),
   (105,16782998),
   (105,16811670),
   (105,16909974),
   (105,16913558),
   (105,16941718),
   (105,16942230),
   (105,17203350),
   (105,25199254),
   (105,150996630),
   (105,150999702),
   (105,151031958),
   (105,151126678),
   (105,151127190),
   (105,151130262),
   (105,152047766),
   (105,152076438),
   (105,687866518),
   (105,687867030),
   (105,1761607830),
   (24585,37110),
   (24585,37350),
   (24585,37830),
   (24585,38550),
   (24585,102630),
   (24585,103110),
   (24585,104070),
   (24585,626790),
   (24585,627270),
   (24585,536973510),
   (24585,536974470),
   (24585,537497670),
   (24585,1611239430),
   (32790,10729),
   (32790,26857),
   (32790,26985),
   (32790,76009),
   (32790,92265),
   (32790,534761),
   (32790,549097),
   (32790,551017),
   (32790,33564905),
   (32790,33573097),
   (32790,33581161),
   (32790,2147486185),
   (32790,2147494121),
   (32790,2147494249),
   (32790,2147510377),
   (32790,2147551465),
   (32790,2147559529),
   (32790,2148010217),
   (32790,2148016361),
   (32790,2148018281),
   (32790,2148032617),
   (32790,2181040361),
   (32790,2181048425),
   (32790,2181054697),
   (32790,2181056617),
   (2105353,537002678),
   (2105353,537002918),
   (2105353,537004838),
   (2105353,537006502),
   (2105353,537008182),
   (2105353,537008422),
   (2105353,537070118),
   (2105353,537073702),
   (2105353,537100454),
   (2105353,537102374),
   (2105353,537595942),
   (2105353,537925926),
   (2105353,537954598),
   (2105353,538019878),
   (2105353,538476838),
   (16777238,33620457),
   (16777238,33622377),
   (16777238,33636713),
   (16777238,100663785),
   (16777238,100665705),
   (16777238,100671849),
   (16777238,100729193),
   (16777238,100730985),
   (16777238,100737129),
   (16777238,369098985),
   (16777238,369099113),
   (16777238,369100905),
   (16777238,2181103977),
   (16777238,2248147305),
   (16777238,2516582505),
   (134217750,34081001),
   (134217750,34081129),
   (134217750,34089065),
   (134217750,34097257),
   (134217750,100665577),
   (134217750,100665705),
   (134217750,100673641),
   (134217750,100730985),
   (134217750,101189737),
   (134217750,101195881),
   (134217750,302516329),
   (134217750,369100905),
   (134217750,2148010217),
   (134217750,2148010345),
   (134217750,2148018281),
   (134217750,2181040361),
   (134217750,2181040489),
   (134217750,2181048425),
   (134217750,2181056617),
   (134217750,2181105769),
   (134217750,2181564521),
   (134217750,2181570665),
   (134217750,2181578857),
   (134217750,2248147177),
   (134217750,2248147305),
   (134217750,2248149097),
   (134217750,2248155241),
   (134217750,2416445545),
   (134217750,2449475689),
   (134217750,2516582505),
   (268443657,537923766),
   (268443657,537924006),
   (268443657,537924486),
   (268443657,537925686),
   (268443657,537925926),
   (268443657,537926166),
   (268443657,537956502),
   (268443657,537956742),
   (268443657,537958422),
   (268443657,537958662),
   (268443657,538022022),
   (268443657,538023942),
   (268443657,538447926),
   (268443657,538448166),
   (268443657,538448406),
   (268443657,538448646),
   (268443657,538480662),
   (268443657,538480902),
   (268443657,538513446),
   (268443657,538513926),
   (268443657,538546182),
   (268443657,1611141174),
   (268443657,1611141414),
   (268443657,1611173910),
   (268443657,1611239430),
   (2415919113,1610649750),
   (2415919113,1610649990),
   (2415919113,1610715270),
   (2415919113,1611239430),
   (2415919113,1611694470),
   (2415919113,1611696150),
   (2415919113,1611761670),
   (2415919113,1612218630)]
end Q6TwoAxis

noncomputable section
open scoped Classical
namespace Q6TwoAxis
open AxisPack

theorem total4 (x : X) (hx : ordered x) (fourCount : count x = 4) :
    ∑ v, doubl x v = 4 ∧ ∑ v, occ x v = 24 ∧ ∑ v, hole x v = 8 := by
  have d := sumDoubl x (fun _ => 1)
  have c := sumCounts (fun i : Fin 27 => (x i.castSucc, x i.succ)) (fun t => t.1 0 != t.2 0)
  unfold count at fourCount
  rw [fourCount] at c
  simp only [Int.mul_one,crossing x hx] at d
  simp only [bne_iff_ne] at c
  have dbl : (∑ v, doubl x v) = 4 := d.trans c.symm
  have a := sumPush x (fun _ => 1) (fun _ => 1)
  change (∑ v, mass x v * 1) = _ at a
  simp only [Int.mul_one,massEq x hx, Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  have o : (∑ v, occ x v) = 24 := by omega
  refine ⟨dbl,o,?_⟩
  unfold hole
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,o]
  unfold W
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
  omega

theorem holes4 (x : X) (hx : ordered x) (ht : count x = 4)
    (origin : ∀ a, x 0 a = false) (lastSide : x 27 0 = false) (c : Bool) :
    ∑ v, (if color v = c then hole x v else 0) = 4 := by
  have hf := And.intro (origin 0) lastSide
  have a : ∑ v, hole x v * tone v = 0 := by
    simp only [hole,Int.sub_mul,Int.one_mul,Finset.sum_sub_distrib,tonesSum,balance x hx hf,sub_zero]
  have b (v : W) :
      2 * (if color v = c then hole x v else 0) =
      hole x v + (if c then -1 else 1) * (hole x v * tone v) := by
    unfold tone
    cases color v <;> cases c <;> simp <;> omega
  have d := (total4 x hx ht).2.2
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => b v)
  rw [← sumL, Finset.sum_add_distrib, ← sumL, a, d, Int.mul_zero] at eq
  omega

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

theorem samePorts4 (x : X) (hx : ordered x) (ht : count x = 4)
    (origin : ∀ a, x 0 a = false) (lastSide : x 27 0 = false) (u v : W)
    (hu : doubl x u = 1) (hv : doubl x v = 1) (ne : u ≠ v) (hc : color u = color v) :
    A (hole x) u = 3 ∧ A (hole x) v = 3 := by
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
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,holes4 x hx ht origin lastSide] at t
  unfold A at *
  omega

theorem projected4 (bad : ¬ H4) :
    ∃ x : X, ordered x ∧ count x = 4 ∧ (∀ a, x 0 a = false) ∧ x 27 0 = false ∧
      (∑ v, doubl x v) = 4 ∧ (∑ v, occ x v) = 24 ∧ (∑ v, hole x v) = 8 ∧
      (∀ c : Bool, (∑ v, if color v = c then hole x v else 0) = 4) ∧
      (∀ u, doubl x u = 1 → 3 ≤ A (hole x) u) ∧
      (∀ u v, doubl x u = 1 → doubl x v = 1 → ¬edge u v) := by
  unfold H4 at bad
  obtain ⟨x,hx,origin,_,parity,ht⟩ := Classical.not_not.mp bad
  have p := parity 0
  change count x % 2 = if x 27 0 = false then 0 else 1 at p
  change count x = 4 at ht
  rw [ht] at p
  have e : x 27 0 = false := by cases h : x 27 0 <;> simp [h] at p ⊢
  obtain ⟨d,o,h⟩ := total4 x hx ht
  exact ⟨x,hx,ht,origin,e,d,o,h,holes4 x hx ht origin e,
    fun u hu => (need3 x hx u hu).2,independent x hx⟩

theorem ports4 (x : X) (hx : ordered x) (four : count x = 4) :
    ∃ u v w z : W, u ≠ v ∧ u ≠ w ∧ u ≠ z ∧ v ≠ w ∧ v ≠ z ∧ w ≠ z ∧ color u = color v ∧
      ∀ t, doubl x t = 1 ↔ t = u ∨ t = v ∨ t = w ∨ t = z := by
  have tot := (total4 x hx four).1
  have choose (u v w : W) : ∃ z, doubl x z = 1 ∧ u ≠ z ∧ v ≠ z ∧ w ≠ z := by
    by_contra no
    have lim := monotoneZ (doubl x)
      (fun z => (if u = z then 1 else 0) + (if v = z then 1 else 0) +
        (if w = z then 1 else 0)) (by
      intro z
      have h := columnTypes x hx z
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
      have h := columnTypes x hx i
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

theorem ports4sorted (x : X) (hx : ordered x) (four : count x = 4) :
    ∃ u v w z : W, u ≠ v ∧ u ≠ w ∧ u ≠ z ∧ v ≠ w ∧ v ≠ z ∧ w ≠ z ∧ color u = color v ∧
      (color u = color w ∨ color u ≠ color z) ∧
      ∀ t, doubl x t = 1 ↔ t = u ∨ t = v ∨ t = w ∨ t = z := by
  obtain ⟨u,v,w,z,uv,uw,uz,vw,vz,wz,c,cover⟩ := ports4 x hx four
  by_cases e : color u = color z
  · refine ⟨u,v,z,w,uv,uz,uw,vz,vw,wz.symm,c,.inl e,fun t => ?_⟩
    rw [cover t,@or_comm (t = w) (t = z)]
  · exact ⟨u,v,w,z,uv,uw,uz,vw,vz,wz,c,.inr e,cover⟩

end Q6TwoAxis
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis

theorem endpoints4 (x : X) (hx : ordered x) (origin : ∀ a, x 0 a = false)
    (lastSide : x 27 0 = false) :
    q x 0 ≠ q x 27 ∧ mass x (q x 0) ≠ 0 ∧ mass x (q x 27) ≠ 0 := by
  have occupied (i : Fin 28) : mass x (q x i) ≠ 0 := by
    have oc : occ x (q x i) = 1 := if_pos ⟨i,rfl⟩
    have c := columnTypes x hx (q x i)
    omega
  refine ⟨?_, occupied 0, occupied 27⟩
  intro e
  have ne : (0:Fin 28) ≠ 27 := by decide
  exact ne (hx.1 (funext fun k =>
    Fin.cases (by rw [origin,lastSide]) (fun i => congrFun e i) k))

theorem model4_transport (x : X) (hx : ordered x)
    (origin : ∀ a, x 0 a = false) (lastSide : x 27 0 = false)
    (r : N → ℤ) (E : N ≃ W)
    (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (hm : ∀ i, r i = mass x (E i)) :
    ∃ s p q, Model4 r s p q := by
  have eq : r = fun i => mass x (E i) := funext hm
  rw [eq]
  obtain ⟨ne,f,g⟩ := endpoints4 x hx origin lastSide
  refine ⟨fun j => spin x (E j), E.symm (q x 0), E.symm (q x 27),
    fun z => ne (E.symm.injective z),by simpa only [E.apply_symm_apply] using f,
    by simpa only [E.apply_symm_apply] using g,?_,?_⟩
  · intro i
    have ty := columnTypes x hx (E i)
    dsimp only
    split <;> omega
  · intro i
    rw [stencil_transport E hE (spin x),stencil_transport E hE (mass x),
      ← ends_transport]
    exact equation x hx ⟨origin 0,lastSide⟩ (E i)

end Q6TwoAxis
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis
open AxisPack

def ThreeStep (x : X) : Prop :=
  ∃ u v : W, edge (q x 0) u ∧ edge u v ∧ edge v (q x 27)

def flips4 (x : X) (a : Fin 6) : Nat :=
  (List.ofFn fun i : Fin 27 => (x i.castSucc, x i.succ)).countP
    (fun t => t.1 a != t.2 a)

theorem full4 (x : X) (hx : ordered x) : (∑ i, (flips4 x i : ℤ)) = 27 := by
  have cnt (a : Fin 6) : (flips4 x a : ℤ) =
      ∑ i : Fin 27, if x i.castSucc a ≠ x i.succ a then (1:ℤ) else 0 := by
    simpa only [bne_iff_ne,flips4] using
      sumCounts (fun i : Fin 27 => (x i.castSucc,x i.succ)) (fun t => t.1 a != t.2 a)
  have uniq (i : Fin 27) :
      (∑ a, if x i.castSucc a ≠ x i.succ a then (1:ℤ) else 0) = 1 := by
    obtain ⟨a,n,same⟩ := (hx.2 i.castSucc i.succ).mpr (.inl rfl)
    have e (j : Fin 6) : x i.castSucc j ≠ x i.succ j ↔ a = j :=
      ⟨fun h => Classical.byContradiction (fun ne => h (same j (Ne.symm ne))),
       fun h => h ▸ n⟩
    simp only [e,Fintype.sum_ite_eq]
  simp only [cnt]
  rw [Finset.sum_comm]
  simp only [uniq]
  simp

theorem gap4 (x : X) (hx : ordered x) (origin : ∀ a, x 0 a = false)
    (lo : ∀ a, flips4 x 0 ≤ flips4 x a)
    (parity : ∀ a, flips4 x a % 2 = if x (Fin.last 27) a = false then 0 else 1)
    (ht : flips4 x 0 = 4) :
    (∑ i, if q x 0 i ≠ q x 27 i then (1:ℤ) else 0) ≤ 3 := by
  have small := monotoneZ
    (fun i : Fin 5 => if q x 0 i ≠ q x 27 i then (1:ℤ) else 0)
    (fun i => (flips4 x i.succ : ℤ) - 4) (by
    intro i
    have l := lo i.succ
    have p := parity i.succ
    rw [show Fin.last 27 = 27 from rfl] at p
    unfold q
    rw [origin]
    by_cases e : x 27 i.succ = false <;> simp [e,eq_comm] at p ⊢ <;> omega)
  have cnt := full4 x hx
  rw [finS,ht] at cnt
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at small
  omega

private def oneStep (u : W) (a : Fin 5) : W := fun j => if j = a then !(u j) else u j

private theorem firstEdge (u : W) (a : Fin 5) : edge u (oneStep u a) :=
  ⟨a, by simp [oneStep],fun j h => by simp [oneStep,h]⟩

private theorem walkThree (u v : W) (op : tone v = -tone u) (ne : ¬edge u v)
    (limit : (∑ i, if u i ≠ v i then (1:ℤ) else 0) ≤ 3) :
    ∃ y z, edge u y ∧ edge y z ∧ edge z v := by
  have d : ∃ a, u a ≠ v a := by
    by_contra h
    have e : u = v := funext (fun i => Classical.byContradiction (fun n => h ⟨i,n⟩))
    rw [e] at op
    unfold tone at op; split at op <;> omega
  obtain ⟨a,ha⟩ := d
  have d2 : ∃ b, b ≠ a ∧ u b ≠ v b := by
    by_contra h
    exact ne ⟨a,ha,fun j t => Classical.byContradiction (fun e => h ⟨j,t,e⟩)⟩
  obtain ⟨b,ba,hb⟩ := d2
  let y := oneStep u a
  let z := oneStep y b
  have ea : edge u y := firstEdge _ _
  have eb : edge y z := firstEdge _ _
  have za : z a = v a := by
    simpa [z,y,oneStep,Ne.symm ba] using (Bool.eq_not_iff.mpr ha.symm).symm
  have zb : z b = v b := by
    simpa [z,y,oneStep,ba] using (Bool.eq_not_iff.mpr hb.symm).symm
  have diff : ∃ c, z c ≠ v c := by
    by_contra h
    have e : z = v := funext (fun i => Classical.byContradiction (fun n => h ⟨i,n⟩))
    rw [← e,toneFlip eb,toneFlip ea] at op
    unfold tone at op; split at op <;> omega
  obtain ⟨c,hc⟩ := diff
  have ca : c ≠ a := by rintro rfl; contradiction
  have cb : c ≠ b := by rintro rfl; contradiction
  have uc : u c ≠ v c := by simpa [z,y,oneStep,ca,cb] using hc
  have exact3 := sharpZ
    (fun i => (if a = i then 1 else 0) + (if b = i then 1 else 0) +
      (if c = i then 1 else 0))
    (fun i => if u i ≠ v i then 1 else 0) (by
    intro i
    by_cases e : i = a
    · subst i; simp [ba,ca,ha]
    by_cases f : i = b
    · subst i; simp [ba.symm,cb,hb]
    by_cases g : i = c
    · subst i; simp [ca.symm,cb.symm,uc]
    rw [if_neg (Ne.symm e),if_neg (Ne.symm f),if_neg (Ne.symm g)]
    split <;> omega) (by
    simp only [Finset.sum_add_distrib,Fintype.sum_ite_eq]
    omega)
  refine ⟨y,z,ea,eb,c,hc,fun i h => ?_⟩
  by_cases e : i = a
  · exact e.symm ▸ za
  by_cases f : i = b
  · exact f.symm ▸ zb
  have hx : u i = v i := by
    by_contra d
    have count := exact3 i
    rw [if_neg (Ne.symm e),if_neg (Ne.symm f),if_neg (Ne.symm h),if_pos d] at count
    omega
  simpa [z,y,oneStep,e,f] using hx

theorem tripartOfThree (x : X) (step : ThreeStep x)
    (hx : ordered x) (hf : x 0 0 = false ∧ x 27 0 = false)
    (E : N ≃ W) (hE : ∀ i j, near i j = true ↔ edge (E i) (E j)) :
    Tripart (E.symm (q x 0)) (E.symm (q x 27)) := by
  let p := E.symm (q x 0)
  let q' := E.symm (q x 27)
  have neq : ¬edge (q x 0) (q x 27) :=
    fun e => (by unfold seq; decide : ¬seq 0 27)
      ((adj x hx _ _).mpr (.inl ⟨hf.1.trans hf.2.symm,e⟩))
  have n : near p q' ≠ true := fun he =>
    neq (by simpa only [p,q',E.apply_symm_apply] using (hE p q').mp he)
  have edges (u v : W) (h : edge u v) :
      near (E.symm u) (E.symm v) = true :=
    (hE _ _).mpr (by simpa only [E.apply_symm_apply])
  obtain ⟨u,v,h₁,h₂,h₃⟩ := step
  have i := edges _ _ h₁
  have j := edges _ _ h₂
  have k := edges _ _ h₃
  have sum (a b c d : Nat) : a ^^^ d = a ^^^ b ^^^ (b ^^^ c) ^^^ (c ^^^ d) := by
    simp only [Nat.xor_assoc]
    rw [← Nat.xor_assoc c c,Nat.xor_self,Nat.zero_xor,
        ← Nat.xor_assoc b b,Nat.xor_self,Nat.zero_xor]
  let dirs := [1,2,4,8,16]
  have table : ∀ a ∈ dirs, ∀ b ∈ dirs, ∀ c ∈ dirs,
      (a ^^^ b ^^^ c) ∉ dirs → (a ^^^ b ^^^ c) ∈ ([7,11,13,14,19,21,22,25,26,28] : List Nat) := by
    unfold dirs; decide +kernel
  simp only [near,List.contains_iff_mem] at i j k n
  have e := sum p.val (E.symm u).val (E.symm v).val q'.val
  change Tripart p q'
  unfold Tripart
  rw [e] at n ⊢
  exact table _ i _ j _ k (fun h => n (List.contains_iff_mem.mpr h))

theorem projected4strong (bad : ¬ H4) :
    ∃ x : X, ordered x ∧ count x = 4 ∧ (∀ a, x 0 a = false) ∧ x 27 0 = false ∧ ThreeStep x ∧
      (∑ v, doubl x v) = 4 ∧ (∑ v, occ x v) = 24 ∧ (∑ v, hole x v) = 8 ∧
      (∀ c : Bool, (∑ v, if color v = c then hole x v else 0) = 4) ∧
      (∀ u, doubl x u = 1 → 3 ≤ A (hole x) u) ∧
      (∀ u v, doubl x u = 1 → doubl x v = 1 → ¬edge u v) := by
  unfold H4 at bad
  obtain ⟨x,hx,origin,lo,parity,ht⟩ := Classical.not_not.mp bad
  have p := parity 0
  change count x % 2 = if x 27 0 = false then 0 else 1 at p
  change count x = 4 at ht
  rw [ht] at p
  have e : x 27 0 = false := by cases h : x 27 0 <;> simp [h] at p ⊢
  obtain ⟨d,o,h⟩ := total4 x hx ht
  have ne : ¬edge (q x 0) (q x 27) :=
    fun g => (by unfold seq; decide : ¬seq 0 27)
      ((adj x hx _ _).mpr (.inl ⟨(origin 0).trans e.symm,g⟩))
  have step : ThreeStep x := walkThree _ _ (opposite x hx ⟨origin 0,e⟩) ne
    (gap4 x hx origin lo parity ht)
  exact ⟨x,hx,ht,origin,e,step,d,o,h,holes4 x hx ht origin e,
    fun u hu => (need3 x hx u hu).2,independent x hx⟩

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

theorem crossesOne (x : X) (hx : ordered x) (ht : count x = 4) (E : N ≃ W) :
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
  rw [cap,E.sum_comp (occ x),(total4 x hx ht).2.1] at z
  omega

theorem singleDir (i j : N) (n : near i j = true)
    (diff : i.val.testBit 1 ≠ j.val.testBit 1) : i.val ^^^ j.val = 2 := by
  have d : (i.val ^^^ j.val).testBit 1 = true := by
    rw [Nat.testBit_xor]
    cases a : i.val.testBit 1 <;> cases b : j.val.testBit 1 <;> simp_all
  simp only [near,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at n
  rcases n with e|e|e|e|e <;> rw [e] at d ⊢ <;> first | rfl | (revert d; decide)

theorem linked4 (x : X) (hx : ordered x) (ht : count x = 4)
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

theorem model4_strong (x : X) (hx : ordered x) (ht : count x = 4)
    (origin : ∀ a, x 0 a = false) (lastSide : x 27 0 = false) (step : ThreeStep x)
    (r : N → ℤ) (E : N ≃ W)
    (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (hm : ∀ i, r i = mass x (E i)) :
    ∃ s p q, Model4 r s p q ∧ Tripart p q ∧ s p ≠ -1 ∧ Linked r s := by
  have eq : r = fun i => mass x (E i) := funext hm
  rw [eq]
  obtain ⟨ne,f,g⟩ := endpoints4 x hx origin lastSide
  refine ⟨fun j => spin x (E j), E.symm (q x 0), E.symm (q x 27), ?_,
    tripartOfThree x step hx ⟨origin 0,lastSide⟩ E hE,?_,linked4 x hx ht E hE⟩
  · refine ⟨fun z => ne (E.symm.injective z),by simpa only [E.apply_symm_apply] using f,
      by simpa only [E.apply_symm_apply] using g,?_,?_⟩
    · intro i
      have ty := columnTypes x hx (E i)
      dsimp only
      split <;> omega
    · intro i
      rw [stencil_transport E hE (spin x),stencil_transport E hE (mass x),
        ← ends_transport]
      exact equation x hx ⟨origin 0,lastSide⟩ (E i)
  · simp only [E.apply_symm_apply]
    have s := columnTypes x hx (q x 0)
    have h := (siteMass x hx 0).2
    have wt0 : wt x 0 = 1 := by simp [wt,origin]
    omega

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
namespace Q6TwoAxis

def charts4 : List Nat := [105,32790,16777238,134217750,24585,2105353,268443657,2415919113]

namespace FourPorts

-- Four distinct neighbors of a center cannot all be ports. Every hole
-- other than the center would have to pay for at most two incidences.
theorem noStar (x : X) (hx : ordered x) (E : N ≃ W)
    (hE : ∀ i j, near i j = true ↔ edge (E i) (E j)) (n : N) (hn : n = 8 ∨ n = 16)
    (cap : ∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ 4)
    (a : 3 ≤ A (hole x) (E 1)) (b : 3 ≤ A (hole x) (E 2))
    (c : 3 ≤ A (hole x) (E 4)) (d : 3 ≤ A (hole x) (E n)) : False := by
  let bill := fun (n i : N) (z : ℤ) => if near n i then z else 0
  have tab : ∀ j : N, j = 8 ∨ j = 16 → ∀ i : N, ∀ t : Bool,
      let z : ℤ := if t then 1 else 0
      bill 1 i z + bill 2 i z + bill 4 i z + bill j i z ≤
        2 * (if Area.parity i = false then z else 0) + (if (0:N) = i then 2 else 0) := by
    unfold bill
    decide +kernel
  let price (y : W) := if color y = color (E 0) then hole x y else 0
  let f (u y : W) := if edge u y then hole x y else 0
  have bound := monotoneZ
    (fun y => f (E 1) y + f (E 2) y + f (E 4) y + f (E n) y)
    (fun y => 2 * price y + (if E 0 = y then 2 else 0)) (by
      intro y
      obtain ⟨i,rfl⟩ := E.surjective y
      have val : ∃ t : Bool, hole x (E i) = (if t then 1 else 0) := by
        have eq := columnTypes x hx (E i)
        unfold hole
        by_cases z : occ x (E i) = 1
        · exact ⟨false,by simp [z]⟩
        · exact ⟨true,by simp; omega⟩
      obtain ⟨t,e⟩ := val
      have col : color (E i) = color (E 0) ↔ Area.parity i = false := by
        rw [Area.frameColor E hE i]
        cases color (E 0) <;> cases Area.parity i <;> decide
      simp only [f,price,← hE,col,e,E.apply_eq_iff_eq]
      exact tab n hn i t)
  simp only [Finset.sum_add_distrib,← sumL,Fintype.sum_ite_eq] at bound
  change A (hole x) (E 1) + A (hole x) (E 2) + A (hole x) (E 4) + A (hole x) (E n) ≤
    2 * (∑ y, price y) + 2 at bound
  have h : ∑ y, price y ≤ 4 := cap _
  omega

def fits (D : Nat) (n : N) :=
  (D ≠ 22 → Area.parity n = true) ∧
  (∀ i : N, D.testBit i.val = true →
   i ≠ n ∧ near i n ≠ true ∧ (Area.parity i = Area.parity n → Triple.pair i n))

instance (D : Nat) (n : N) : Decidable (fits D n) := by unfold fits; infer_instance

def extra (D : Nat) : List N :=
  if D = 22 then [7,15,23,24,27,29,30]
  else if D = 8201 then [14,21,25,28,31]
  else [13,14,21,22,25,26,31]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem extraTable (D : Nat) (hd : D ∈ ([22,8201,268435465] : List Nat)) :
    ∀ n : N, fits D n → n ∈ extra D ∨ (D = 22 ∧ (n = 8 ∨ n = 16)) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl <;> decide +kernel

-- The minority word is sent to 27 when its missing coordinate is
-- among the three low bits, and to 15 for either of the high bits.
def perm (D : Nat) (n : N) : Fin 5 ≃ Fin 5 :=
  if D = 22 then
    if n = 23 then Equiv.swap 3 4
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
    if n = 7 then 105 else if n ∈ [15,23] then 32790 else if n = 24 then 16777238 else 134217750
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
theorem portChart4 (x : X) (hx : ordered x) (four : count x = 4)
    (cap : ∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ 4)
    (need : ∀ y, doubl x y = 1 → 3 ≤ A (hole x) y)
    (indep : ∀ y z, doubl x y = 1 → doubl x z = 1 → ¬edge y z) :
    ∃ E : N ≃ W, (∀ i j, near i j = true ↔ edge (E i) (E j)) ∧
      ∃ D ∈ charts4, ∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1 := by
  obtain ⟨u,v,w,z,uv,uw,uz,vw,vz,wz,same,sort,all⟩ := ports4sorted x hx four
  have hu := (all u).mpr (.inl rfl)
  have hv := (all v).mpr (.inr (.inl rfl))
  have hw := (all w).mpr (.inr (.inr (.inl rfl)))
  have hz := (all z).mpr (.inr (.inr (.inr rfl)))
  obtain ⟨E,hE,D,hd,base⟩ := portChart x hx u v w uv uw vw same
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
      obtain ⟨y,yi,yn⟩ := Triple.meet x hx _ _ co cap (need _ di) (need _ dn)
      obtain ⟨j,rfl⟩ := E.surjective y
      exact ⟨j,(hE _ _).mpr yi,(hE _ _).mpr yn⟩
  rcases extraTable D hd n shape with keep|⟨rfl,star⟩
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
  · exact False.elim (noStar x hx E hE n star cap
      (need _ (dec 1 (by decide))) (need _ (dec 2 (by decide)))
      (need _ (dec 4 (by decide))) (need _ dn))

end Q6TwoAxis
end

namespace Q6TwoAxis

def bucket105 : List (List N) :=
  ((picks 4 [9,10,12,15,17,18,20,23,24,27,29,30]).map fun a0 => [1,2,4,7] ++ a0)

def bucket32790 : List (List N) :=
  ((picks 4 [7,11,13,14,31]).map fun a0 => [0,3,5,6] ++ a0) ++
  ((picks 3 [7,11,13,14,31]).flatMap fun a0 =>
    (picks 1 [8,16,19,21,22,25,26,28]).map fun a1 => [0,3,5,6] ++ a0 ++ a1)

def bucket16777238 : List (List N) :=
  ((picks 4 [8,16,25,26,28]).map fun a0 => [0,3,5,6] ++ a0) ++
  ((picks 3 [8,16,25,26,28]).flatMap fun a0 =>
    (picks 1 [7,11,13,14,19,21,22,31]).map fun a1 => [0,3,5,6] ++ a0 ++ a1)

def bucket134217750 : List (List N) :=
  ((picks 4 [11,19,25,26,31]).map fun a0 => [0,3,5,6] ++ a0) ++
  ((picks 3 [11,19,25,26,31]).flatMap fun a0 =>
    (picks 1 [7,8,13,14,16,21,22,28]).map fun a1 => [0,3,5,6] ++ a0 ++ a1)

def bucket24585 : List (List N) :=
  ((picks 1 [4,8,16]).flatMap fun a0 =>
    (picks 1 [7,11,19]).flatMap fun a1 =>
    (picks 1 [5,9,29]).flatMap fun a2 =>
    (picks 1 [6,10,30]).map fun a3 => [1,2,12,15] ++ a0 ++ a1 ++ a2 ++ a3)

def bucket2105353 : List (List N) :=
  ((picks 1 [4,8,16]).flatMap fun a0 =>
    (picks 1 [7,11,19]).flatMap fun a1 =>
    (picks 1 [9,12,15]).flatMap fun a2 =>
    (picks 1 [17,20,23]).map fun a3 => [1,2,5,29] ++ a0 ++ a1 ++ a2 ++ a3)

def bucket268443657 : List (List N) :=
  ((picks 1 [4,8,16]).flatMap fun a0 =>
    (picks 1 [7,11,19]).flatMap fun a1 =>
    (picks 1 [5,9,15]).flatMap fun a2 =>
    (picks 1 [20,24,30]).map fun a3 => [1,2,12,29] ++ a0 ++ a1 ++ a2 ++ a3)

def bucket2415919113 : List (List N) :=
  ((picks 1 [4,8,16]).flatMap fun a0 =>
    (picks 1 [7,11,19]).flatMap fun a1 =>
    (picks 1 [12,20,24]).flatMap fun a2 =>
    (picks 1 [15,23,27]).map fun a3 => [1,2,29,30] ++ a0 ++ a1 ++ a2 ++ a3)

def family4 (D : Nat) : List (List N) :=
  if D = 105 then bucket105 else
  if D = 32790 then bucket32790 else
  if D = 16777238 then bucket16777238 else
  if D = 134217750 then bucket134217750 else
  if D = 24585 then bucket24585 else
  if D = 2105353 then bucket2105353 else
  if D = 268443657 then bucket268443657 else
  if D = 2415919113 then bucket2415919113 else []

end Q6TwoAxis

noncomputable section
open scoped Classical
namespace Q6TwoAxis
namespace Area

structure Shape4 (D : Nat) (f : N → ℤ) : Prop where
  bit : ∀ i, 0 ≤ f i ∧ f i ≤ 1
  total : score f (List.finRange 32) = 8
  cap : ∀ c, score f (side c) ≤ 4
  port : ∀ i : N, D.testBit i.val → f i = 0 ∧ 3 ≤ score f (neighbors i)

theorem fromPath4 (x : X) (hx : ordered x)
    (total : (∑ y, hole x y) = 8)
    (capacity : ∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ 4)
    (need : ∀ u, doubl x u = 1 → 3 ≤ A (hole x) u)
    (E : N ≃ W) (hE : ∀ i j, near i j = true ↔ edge (E i) (E j)) (D : Nat)
    (d : ∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1) :
    Shape4 D (fun i => hole x (E i)) := by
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

set_option maxHeartbeats 14000000 in
theorem case105 (f : N → ℤ) (h : Shape4 105 f) :
    ∃ l ∈ family4 105, ∀ i, i ∈ l ↔ f i = 1 := by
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
  obtain ⟨e5,t5⟩ := h.port 5 (by decide)
  rw [show neighbors 5 = [1,4,7,13,21] from by decide +kernel] at t5
  obtain ⟨e6,t6⟩ := h.port 6 (by decide)
  rw [show neighbors 6 = [2,4,7,14,22] from by decide +kernel] at t6
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t3 t5 t6
  have core : f 1 = 1 ∧ f 2 = 1 ∧ f 4 = 1 ∧ f 7 = 1 ∧ score f [9,10,12,15,17,18,20,23,24,27,29,30] = (4 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 5 = 0 ∧ f 6 = 0 ∧ f 8 = 0 ∧ f 11 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 16 = 0 ∧ f 19 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 28 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,b4,b7,s0,z0,z3,z5,z6,z8,z11,z13,z14,z16,z19,z21,z22,z25,z26,z28,z31⟩ := core
  have p0 := pick f h.bit [9,10,12,15,17,18,20,23,24,27,29,30] 4 s0
  let yes : List N := [1,2,4,7]
  let no : List N := [0,3,5,6,8,11,13,14,16,19,21,22,25,26,28,31]
  let extra : List N := [9,10,12,15,17,18,20,23,24,27,29,30]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2,b4,b7⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z5,z6,z8,z11,z13,z14,z16,z19,z21,z22,z25,z26,z28,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket105
  unfold bucket105
  refine List.mem_map.mpr ⟨_,p0,?_⟩
  rfl

set_option maxHeartbeats 14000000 in
theorem case32790 (f : N → ℤ) (h : Shape4 32790 f) :
    ∃ l ∈ family4 32790, ∀ i, i ∈ l ↔ f i = 1 := by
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
  obtain ⟨e15,t15⟩ := h.port 15 (by decide)
  rw [show neighbors 15 = [7,11,13,14,31] from by decide +kernel] at t15
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t1 t2 t4 t15
  by_cases branch : score f [7,11,13,14,31] = 4
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [7,11,13,14,31] = (4 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 8 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 12 = 0 ∧ f 15 = 0 ∧ f 16 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 19 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at branch
      omega
    obtain ⟨b0,b3,b5,b6,s0,z1,z2,z4,z8,z9,z10,z12,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩ := core
    have p0 := pick f h.bit [7,11,13,14,31] 4 s0
    let yes : List N := [0,3,5,6]
    let no : List N := [1,2,4,8,9,10,12,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]
    let extra : List N := [7,11,13,14,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z8,z9,z10,z12,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket32790
    unfold bucket32790
    apply List.mem_append_left
    refine List.mem_map.mpr ⟨_,p0,?_⟩
    rfl
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [7,11,13,14,31] = (3 : Nat) ∧ score f [8,16,19,21,22,25,26,28] = (1 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 12 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at branch
      omega
    obtain ⟨b0,b3,b5,b6,s0,s1,z1,z2,z4,z9,z10,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩ := core
    have p0 := pick f h.bit [7,11,13,14,31] 3 s0
    have p1 := pick f h.bit [8,16,19,21,22,25,26,28] 1 s1
    let yes : List N := [0,3,5,6]
    let no : List N := [1,2,4,9,10,12,15,17,18,20,23,24,27,29,30]
    let extra : List N := [7,11,13,14,31] ++ [8,16,19,21,22,25,26,28]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z9,z10,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket32790
    unfold bucket32790
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case16777238 (f : N → ℤ) (h : Shape4 16777238 f) :
    ∃ l ∈ family4 16777238, ∀ i, i ∈ l ↔ f i = 1 := by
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
  obtain ⟨e24,t24⟩ := h.port 24 (by decide)
  rw [show neighbors 24 = [8,16,25,26,28] from by decide +kernel] at t24
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t1 t2 t4 t24
  by_cases branch : score f [8,16,25,26,28] = 4
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [8,16,25,26,28] = (4 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 7 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 11 = 0 ∧ f 12 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 19 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 ∧ f 31 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at branch
      omega
    obtain ⟨b0,b3,b5,b6,s0,z1,z2,z4,z7,z9,z10,z11,z12,z13,z14,z15,z17,z18,z19,z20,z21,z22,z23,z24,z27,z29,z30,z31⟩ := core
    have p0 := pick f h.bit [8,16,25,26,28] 4 s0
    let yes : List N := [0,3,5,6]
    let no : List N := [1,2,4,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,27,29,30,31]
    let extra : List N := [8,16,25,26,28]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z7,z9,z10,z11,z12,z13,z14,z15,z17,z18,z19,z20,z21,z22,z23,z24,z27,z29,z30,z31⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket16777238
    unfold bucket16777238
    apply List.mem_append_left
    refine List.mem_map.mpr ⟨_,p0,?_⟩
    rfl
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [8,16,25,26,28] = (3 : Nat) ∧ score f [7,11,13,14,19,21,22,31] = (1 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 12 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at branch
      omega
    obtain ⟨b0,b3,b5,b6,s0,s1,z1,z2,z4,z9,z10,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩ := core
    have p0 := pick f h.bit [8,16,25,26,28] 3 s0
    have p1 := pick f h.bit [7,11,13,14,19,21,22,31] 1 s1
    let yes : List N := [0,3,5,6]
    let no : List N := [1,2,4,9,10,12,15,17,18,20,23,24,27,29,30]
    let extra : List N := [8,16,25,26,28] ++ [7,11,13,14,19,21,22,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z9,z10,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket16777238
    unfold bucket16777238
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case134217750 (f : N → ℤ) (h : Shape4 134217750 f) :
    ∃ l ∈ family4 134217750, ∀ i, i ∈ l ↔ f i = 1 := by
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
  obtain ⟨e27,t27⟩ := h.port 27 (by decide)
  rw [show neighbors 27 = [11,19,25,26,31] from by decide +kernel] at t27
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t1 t2 t4 t27
  by_cases branch : score f [11,19,25,26,31] = 4
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [11,19,25,26,31] = (4 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 7 = 0 ∧ f 8 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 12 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 15 = 0 ∧ f 16 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at branch
      omega
    obtain ⟨b0,b3,b5,b6,s0,z1,z2,z4,z7,z8,z9,z10,z12,z13,z14,z15,z16,z17,z18,z20,z21,z22,z23,z24,z27,z28,z29,z30⟩ := core
    have p0 := pick f h.bit [11,19,25,26,31] 4 s0
    let yes : List N := [0,3,5,6]
    let no : List N := [1,2,4,7,8,9,10,12,13,14,15,16,17,18,20,21,22,23,24,27,28,29,30]
    let extra : List N := [11,19,25,26,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z7,z8,z9,z10,z12,z13,z14,z15,z16,z17,z18,z20,z21,z22,z23,z24,z27,z28,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket134217750
    unfold bucket134217750
    apply List.mem_append_left
    refine List.mem_map.mpr ⟨_,p0,?_⟩
    rfl
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [11,19,25,26,31] = (3 : Nat) ∧ score f [7,8,13,14,16,21,22,28] = (1 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 12 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at branch
      omega
    obtain ⟨b0,b3,b5,b6,s0,s1,z1,z2,z4,z9,z10,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩ := core
    have p0 := pick f h.bit [11,19,25,26,31] 3 s0
    have p1 := pick f h.bit [7,8,13,14,16,21,22,28] 1 s1
    let yes : List N := [0,3,5,6]
    let no : List N := [1,2,4,9,10,12,15,17,18,20,23,24,27,29,30]
    let extra : List N := [11,19,25,26,31] ++ [7,8,13,14,16,21,22,28]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z9,z10,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket134217750
    unfold bucket134217750
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case24585 (f : N → ℤ) (h : Shape4 24585 f) :
    ∃ l ∈ family4 24585, ∀ i, i ∈ l ↔ f i = 1 := by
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
  obtain ⟨e14,t14⟩ := h.port 14 (by decide)
  rw [show neighbors 14 = [6,10,12,15,30] from by decide +kernel] at t14
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t3 t13 t14
  have core : f 1 = 1 ∧ f 2 = 1 ∧ f 12 = 1 ∧ f 15 = 1 ∧ score f [4,8,16] = (1 : Nat) ∧ score f [7,11,19] = (1 : Nat) ∧ score f [5,9,29] = (1 : Nat) ∧ score f [6,10,30] = (1 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,b12,b15,s0,s1,s2,s3,z0,z3,z13,z14,z17,z18,z20,z21,z22,z23,z24,z25,z26,z27,z28,z31⟩ := core
  have p0 := pick f h.bit [4,8,16] 1 s0
  have p1 := pick f h.bit [7,11,19] 1 s1
  have p2 := pick f h.bit [5,9,29] 1 s2
  have p3 := pick f h.bit [6,10,30] 1 s3
  let yes : List N := [1,2,12,15]
  let no : List N := [0,3,13,14,17,18,20,21,22,23,24,25,26,27,28,31]
  let extra : List N := [4,8,16] ++ [7,11,19] ++ [5,9,29] ++ [6,10,30]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2,b12,b15⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z13,z14,z17,z18,z20,z21,z22,z23,z24,z25,z26,z27,z28,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket24585
  unfold bucket24585
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_flatMap.mpr ⟨_,p2,List.mem_map.mpr ⟨_,p3,?_⟩⟩⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case2105353 (f : N → ℤ) (h : Shape4 2105353 f) :
    ∃ l ∈ family4 2105353, ∀ i, i ∈ l ↔ f i = 1 := by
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
  obtain ⟨e21,t21⟩ := h.port 21 (by decide)
  rw [show neighbors 21 = [5,17,20,23,29] from by decide +kernel] at t21
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t3 t13 t21
  have core : f 1 = 1 ∧ f 2 = 1 ∧ f 5 = 1 ∧ f 29 = 1 ∧ score f [4,8,16] = (1 : Nat) ∧ score f [7,11,19] = (1 : Nat) ∧ score f [9,12,15] = (1 : Nat) ∧ score f [17,20,23] = (1 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 6 = 0 ∧ f 10 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 18 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 30 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,b5,b29,s0,s1,s2,s3,z0,z3,z6,z10,z13,z14,z18,z21,z22,z24,z25,z26,z27,z28,z30,z31⟩ := core
  have p0 := pick f h.bit [4,8,16] 1 s0
  have p1 := pick f h.bit [7,11,19] 1 s1
  have p2 := pick f h.bit [9,12,15] 1 s2
  have p3 := pick f h.bit [17,20,23] 1 s3
  let yes : List N := [1,2,5,29]
  let no : List N := [0,3,6,10,13,14,18,21,22,24,25,26,27,28,30,31]
  let extra : List N := [4,8,16] ++ [7,11,19] ++ [9,12,15] ++ [17,20,23]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2,b5,b29⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z6,z10,z13,z14,z18,z21,z22,z24,z25,z26,z27,z28,z30,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket2105353
  unfold bucket2105353
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_flatMap.mpr ⟨_,p2,List.mem_map.mpr ⟨_,p3,?_⟩⟩⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case268443657 (f : N → ℤ) (h : Shape4 268443657 f) :
    ∃ l ∈ family4 268443657, ∀ i, i ∈ l ↔ f i = 1 := by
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
  obtain ⟨e28,t28⟩ := h.port 28 (by decide)
  rw [show neighbors 28 = [12,20,24,29,30] from by decide +kernel] at t28
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t3 t13 t28
  have core : f 1 = 1 ∧ f 2 = 1 ∧ f 12 = 1 ∧ f 29 = 1 ∧ score f [4,8,16] = (1 : Nat) ∧ score f [7,11,19] = (1 : Nat) ∧ score f [5,9,15] = (1 : Nat) ∧ score f [20,24,30] = (1 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 6 = 0 ∧ f 10 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,b12,b29,s0,s1,s2,s3,z0,z3,z6,z10,z13,z14,z17,z18,z21,z22,z23,z25,z26,z27,z28,z31⟩ := core
  have p0 := pick f h.bit [4,8,16] 1 s0
  have p1 := pick f h.bit [7,11,19] 1 s1
  have p2 := pick f h.bit [5,9,15] 1 s2
  have p3 := pick f h.bit [20,24,30] 1 s3
  let yes : List N := [1,2,12,29]
  let no : List N := [0,3,6,10,13,14,17,18,21,22,23,25,26,27,28,31]
  let extra : List N := [4,8,16] ++ [7,11,19] ++ [5,9,15] ++ [20,24,30]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2,b12,b29⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z6,z10,z13,z14,z17,z18,z21,z22,z23,z25,z26,z27,z28,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket268443657
  unfold bucket268443657
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_flatMap.mpr ⟨_,p2,List.mem_map.mpr ⟨_,p3,?_⟩⟩⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case2415919113 (f : N → ℤ) (h : Shape4 2415919113 f) :
    ∃ l ∈ family4 2415919113, ∀ i, i ∈ l ↔ f i = 1 := by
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
  obtain ⟨e31,t31⟩ := h.port 31 (by decide)
  rw [show neighbors 31 = [15,23,27,29,30] from by decide +kernel] at t31
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t3 t28 t31
  have core : f 1 = 1 ∧ f 2 = 1 ∧ f 29 = 1 ∧ f 30 = 1 ∧ score f [4,8,16] = (1 : Nat) ∧ score f [7,11,19] = (1 : Nat) ∧ score f [12,20,24] = (1 : Nat) ∧ score f [15,23,27] = (1 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 5 = 0 ∧ f 6 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 28 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,b29,b30,s0,s1,s2,s3,z0,z3,z5,z6,z9,z10,z13,z14,z17,z18,z21,z22,z25,z26,z28,z31⟩ := core
  have p0 := pick f h.bit [4,8,16] 1 s0
  have p1 := pick f h.bit [7,11,19] 1 s1
  have p2 := pick f h.bit [12,20,24] 1 s2
  have p3 := pick f h.bit [15,23,27] 1 s3
  let yes : List N := [1,2,29,30]
  let no : List N := [0,3,5,6,9,10,13,14,17,18,21,22,25,26,28,31]
  let extra : List N := [4,8,16] ++ [7,11,19] ++ [12,20,24] ++ [15,23,27]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2,b29,b30⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z5,z6,z9,z10,z13,z14,z17,z18,z21,z22,z25,z26,z28,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket2415919113
  unfold bucket2415919113
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_flatMap.mpr ⟨_,p2,List.mem_map.mpr ⟨_,p3,?_⟩⟩⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.append_assoc]

end Q6TwoAxis.Area

noncomputable section
open scoped Classical
namespace Q6TwoAxis
namespace Stabilizer4
open Stabilizer

def Row (D : Nat) (rules : List Nat) (l : List N) (n : Nat) : Bool :=
  match rules[n]? with
  | some t => labels4.contains (D, bitmap t l)
  | none => false

def Cert (D : Nat) (rules refs : List Nat) : Prop :=
  rules.all (fun t => decide (Rule D t)) = true ∧
  (family4 D).length = refs.length ∧
  ((family4 D).zip refs).all (fun a => Row D rules a.1 a.2) = true

instance (D : Nat) (rules refs : List Nat) : Decidable (Cert D rules refs) := by
  unfold Cert
  infer_instance

def rules105 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1529451041471011278576686140956149044131415009773801504,
   1529306494106436965612749965350519896370212380810463296,
   1234482107871761836259080363863493923955523837418328326,
   1385783832008018416201096534951902764123875563907109123,
   1385494737278869790273224183740644468601470305980434947,
   1378245682244470907277294086938159635803865035927241251,
   1387233643014898192800282554312399730683396617917747235,
   1286720610713398786848501623946400250303266814739140869,
   1239072453166691687663198714621033403236091381055801414,
   1241827527815876927897634577736398188593930860113740326,
   1234578472781478044901704480933913355796325590060550662,
   1530900852477531365737186836795318132733217603450245376,
   1387233643014538503361597230791071852725678157583552547,
   1386992730740607671193722261636351151081392236312184899,
   1282515725057333770014879741470538498385906281670559813,
   1529451041470651589138000817434821166173696549439606816,
   1385783832007658726762411211430574886166157103572914435,
   1530804487568174846533248043246226578850134311142214144,
   1526455054547535516735689985164735679171571149110297120,
   1291359138463186742573932033239149445504235234697724453,
   1287009705442547412776373975157658545825672072665811461,
   1238831540892401166056638421944984823634086999450243110,
   1386992730740247981755036938115023273123673775977990211,
   1282371177692759457050943565864909350624703652707225637,
   1529306494106077276174064641829192018412493920476268608,
   1385494737278510100834538860219316590643751845646240259,
   1378293864699329011598606145473369351724265912248353091,
   1530804487567815157094562719724898700892415850808019456,
   1241972075180451240861570753342027336355133489077076294,
   1526406872092677412414377926629525963251170272789184832,
   1291214591098612429609995857633520297743032605734388037,
   1241827527815517238458949254215070310636212399779545638,
   1291359138462827053135246709717821567546516774363529765,
   1282515725056974080576194417949210620428187821336365125,
   1282371177692399767612258242343581472666985192373030949,
   1291214591098252740171310534112192419785314145400193349,
   1234482107871402146820395040342166045997805377084133638,
   1378245682244111217838608763416831757846146575593046563,
   1526455054547175827297004661643407801213852688776102432,
   1239072453166331998224513391099705525278372920721606726,
   1234578472781118355463019157412585477838607129726355974,
   1287009705442187723337688651636330667867953612331616773,
   1378293864698969322159920821952041473766547451914158403,
   1286720610713039097409816300425072372345548354404946181,
   1238831540892041476617953098423656945676368539116048422,
   1526406872092317722975692603108198085293451812454990144,
   1241972075180091551422885429820699458397415028742881606]
def refs105 : List Nat :=
  [0,0,1,2,3,0,4,5,6,7,4,8,9,0,4,10,11,0,12,13,0,7,14,15,16,
   17,1,4,14,15,8,2,17,5,6,12,9,10,11,0,18,19,20,21,8,14,4,8,22,18,
   20,8,3,0,18,23,18,7,14,24,25,21,1,4,26,27,8,2,7,5,24,28,29,22,3,
   0,18,30,31,21,8,7,14,20,0,20,31,3,19,9,1,4,32,15,22,2,33,8,24,0,
   29,10,3,7,14,19,20,9,22,12,13,12,13,23,34,23,28,13,23,35,12,33,36,37,0,
   18,19,20,21,8,12,12,13,23,6,12,13,36,11,4,28,19,33,21,3,28,33,23,3,12,
   5,30,36,11,8,13,23,6,10,9,22,0,4,5,10,0,15,24,3,19,21,8,3,1,2,
   20,0,7,14,38,19,15,19,4,8,27,24,30,4,8,6,39,9,22,3,1,2,19,20,15,
   24,4,18,40,0,7,31,41,34,21,1,21,22,15,3,30,42,8,24,1,9,22,11,4,18,
   27,29,21,3,16,17,16,17,23,34,17,16,17,5,43,16,17,10,34,0,18,39,20,42,8,
   34,39,17,44,43,16,42,45,34,4,18,19,20,21,3,39,42,8,34,16,2,6,10,34,24,
   17,5,43,29,11,3,0,4,6,11,0,44,45,18,20,14,37,35,37,19,21,44,15,8,2,
   9,8,24,2,9,22,3,0,5,6,10,11,8,25,44,25,4,26,38,44,25,13,26,35,25,
   20,44,35,0,18,46,31,21,44,35,46,17,44,38,46,21,44,35,1,25,19,20,15,35,25,
   40,44,35,0,5,6,10,11,8,4,26,38,10,11,3,18,19,8,3,37,40,0,40,32,41,
   45,18,47,45,37,12,47,32,37,7,14,19,20,40,45,37,19,40,45,37,16,40,45,41,4,
   18,27,47,21,37,25,40,45,37,0,5,6,32,41,8,4,5,6,10,11,3,20,21,8,3,
   12,12,17,26,38,12,17,32,41,12,28,39,33,42,44,28,33,44,37,12,28,46,36,42,44,
   13,23,39,33,40,45,12,17,26,32,39,42,44,37,16,25,39,33,34,35,17,28,43,47,42,
   37,12,17,38,41,12,26,38,32,41,44,28,39,44,37,33,42,44,37,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok105 : Cert 105 rules105 refs105 := by decide +kernel

def rules32790 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1529451041471011278576686140956149044131415009773801504,
   1529306494106436965612749965350519896370212380810463296,
   1530804487568174846533248043246226578850134311142214144,
   1526455054547535516735689985164735679171571149110297120,
   1526406872092677412414377926629525963251170272789184832]
def refs32790 : List Nat :=
  [0,0,1,2,0,0,0,0,3,4,0,1,2,1,1,1,3,4,0,1,5,0,0,0,3,
   4,0,1,2,2,2,0,2,5,3,4,2,3,3,0,3,5,3,1,2,4,4,1,2,4,
   0,4,5,0,0,0,3,4,0,1,2,0,0,0,3,4,0,1,2,1,1,1,3,4,0,
   1,5,2,2,0,2,5,3,4,2]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok32790 : Cert 32790 rules32790 refs32790 := by decide +kernel

def rules16777238 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1530804487568174846533248043246226578850134311142214144,
   1526455054547535516735689985164735679171571149110297120,
   1530900852477531365737186836795318132733217603450245376,
   1530804487567815157094562719724898700892415850808019456,
   1529451041471011278576686140956149044131415009773801504,
   1529451041470651589138000817434821166173696549439606816,
   1526455054547175827297004661643407801213852688776102432,
   1529306494106436965612749965350519896370212380810463296,
   1526406872092677412414377926629525963251170272789184832,
   1529306494106077276174064641829192018412493920476268608,
   1526406872092317722975692603108198085293451812454990144]
def refs16777238 : List Nat :=
  [0,1,2,0,3,0,0,1,0,3,4,3,0,5,5,5,2,6,6,7,5,8,8,8,9,
   10,10,11,8,0,0,0,5,3,3,6,0,1,1,1,8,4,4,10,1,2,2,9,2,7,
   11,7,2,3,0,0,5,3,3,6,3,4,1,1,8,4,4,10,4,7,2,9,2,7,11,
   7,7,0,0,1,2,3,4,7,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok16777238 : Cert 16777238 rules16777238 refs16777238 := by decide +kernel

def rules134217750 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1529451041471011278576686140956149044131415009773801504,
   1530900852477531365737186836795318132733217603450245376,
   1529451041470651589138000817434821166173696549439606816]
def refs134217750 : List Nat :=
  [0,0,1,0,2,0,0,0,0,2,2,2,0,1,1,1,1,3,3,3,1,0,0,0,1,
   2,2,3,0,0,0,0,1,0,2,3,0,0,0,0,0,0,2,2,0,1,1,1,1,1,
   3,3,1,2,2,0,1,2,2,3,2,2,2,0,0,2,2,2,2,3,3,1,1,3,3,
   3,3,0,0,0,1,2,2,3,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok134217750 : Cert 134217750 rules134217750 refs134217750 := by decide +kernel

def rules24585 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   838999576229522766409436931922930079044721549433673998,
   891238079071159716998858192005836405392464526754486541,
   838999387649026025882684690428960330926461111950168334,
   891237890490662976472105950511866657274204089270980877,
   1385783832008018416201096534951902764123875563907109123,
   1387233643014898192800282554312399730683396617917747235,
   1530900663897394314649119918822676262572675626300905728,
   886888457470023646674547892430375757595640927239065645,
   843349009250162096206994990004420978723284711465588782,
   1529451041471011278576686140956149044131415009773801504,
   886888646050520387201300133924345505713901364722571309,
   1385783643427521675674344293457933016005615126423574787,
   843348820669665355680242748510451230605024273982083118,
   1387233454434401452273530312818429982565136180434212899,
   1529450852890514538049933899462179296013154572290267168]
def refs24585 : List Nat :=
  [0,1,1,2,0,3,2,4,2,5,5,1,6,7,8,9,4,4,5,5,5,6,5,5,6,
   6,1,0,10,11,0,12,3,2,13,3,7,4,1,3,4,3,2,4,4,12,14,12,12,12,
   3,14,13,3,0,10,10,0,0,10,0,0,2,7,7,15,15,7,8,7,4,4,0,5,5,
   0,7,12,0,7,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok24585 : Cert 24585 rules24585 refs24585 := by decide +kernel

def rules2105353 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   901048960338181046438200941191608611880937839291143053,
   517936401770200080103295325180285198527499316979848085,
   901048960338315929977707937512106566115082261916423277,
   517936401770334963642802321500783152761643739605128309,
   1387233643014898192800282554312399730683396617917747235,
   1387233643014538503361597230791071852725678157583552547,
   1530900852477531365737186836795318132733217603450245376]
def refs2105353 : List Nat :=
  [0,1,2,3,3,1,4,3,4,5,6,4,0,4,4,5,2,4,6,7,6,5,2,4,2,
   2,2,0,3,7,0,3,1,5,3,3,0,7,6,0,0,5,5,0,5,7,7,7,5,1,
   7,5,0,4,7,7,6,1,1,1,0,3,1,0,6,6,0,3,7,0,0,2,7,7,6,
   0,7,7,5,6,6]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok2105353 : Cert 2105353 rules2105353 refs2105353 := by decide +kernel

def rules268443657 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   890562864670778208139157211121682477666933421481565197,
   1530900663897394314649119918822676262572675626300905728,
   890562676090281467612404969627712729548672983998059533]
def refs268443657 : List Nat :=
  [0,1,1,1,2,1,0,2,1,0,2,3,0,2,3,0,2,3,0,2,0,0,2,2,0,
   2,0,0,2,1,0,2,1,0,2,1,0,3,3,3,2,3,0,2,3,0,2,0,0,2,
   2,0,2,2,1,1,1,1,1,1,0,2,1,3,3,3,3,3,3,0,2,3,0,2,1,
   0,2,3,0,2,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok268443657 : Cert 268443657 rules268443657 refs268443657 := by decide +kernel

def rules2415919113 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   146712274599720353176192540201643541807363331060996380,
   1595254130027558920759576597564234219162061350691103,
   1595254129847714201416914836900295240302831183665439,
   1530900852477531365737186836795318132733217603450245376,
   146712274599900197895535201962307480786222561228022044,
   1530900286736041144156930112313408888378436290999556352,
   1385783832008018416201096534951902764123875563907109123,
   1385783643427521675674344293457933016005615126423574787,
   1385783832007658726762411211430574886166157103572914435,
   1385783643426982141516316308175941199069037435922325763,
   1530900663897394314649119918822676262572675626300905728,
   1530900663896854780491091933540684445636097935799656704,
   146711897438367182684002733692376167613123995760105756,
   1530900286735861299437587450552744949399577060832502016,
   1385783266266168505182154486948665641811375791122225411,
   1594876969034077867255093609624737982641186383765791,
   146711708858230131595935815719734297452582018610565404,
   146711897438906716842030718974367984549701686261096732,
   1594688388357492621160190354991050885521518733234463,
   146711708857870442157250492198406419494863558276600092,
   1594876968494543709227108327632921046063495882774815,
   1385783266265988660462811825188001702832516560955171075,
   1594688387997803182474866833663172927803058399269151]
def refs2415919113 : List Nat :=
  [0,1,2,3,4,3,5,1,6,7,7,8,0,9,10,11,12,6,7,4,8,9,9,13,11,
   13,14,0,7,8,0,4,10,11,12,15,11,16,17,18,4,17,19,19,17,8,7,19,0,12,
   20,19,20,15,0,4,8,9,4,21,11,21,22,11,7,17,0,10,23,17,23,6,0,13,20,
   21,13,20,23,23,20]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok2415919113 : Cert 2415919113 rules2415919113 refs2415919113 := by decide +kernel

theorem certified (D : Nat) (hD : D ∈ charts4) : ∃ rules refs, Cert D rules refs := by
  simp only [charts4,List.mem_cons,List.not_mem_nil,or_false] at hD
  rcases hD with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,ok105⟩
  · exact ⟨_,_,ok32790⟩
  · exact ⟨_,_,ok16777238⟩
  · exact ⟨_,_,ok134217750⟩
  · exact ⟨_,_,ok24585⟩
  · exact ⟨_,_,ok2105353⟩
  · exact ⟨_,_,ok268443657⟩
  · exact ⟨_,_,ok2415919113⟩

theorem takeRow (D : Nat) (hD : D ∈ charts4)
    (l : List N) (hl : l ∈ family4 D) :
    ∃ t, Rule D t ∧ (D,bitmap t l) ∈ labels4 := by
  obtain ⟨rules,refs,auth,len,good⟩ := certified D hD
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp hl
  have lt' : i < ((family4 D).zip refs).length := by
    simpa only [List.length_zip,← len,min_self]
  have h := List.all_eq_true.mp good _ (List.getElem_mem lt')
  rw [List.getElem_zip] at h
  change Row D rules (family4 D)[i] refs[i] = true at h
  unfold Row at h
  split at h
  next t ht =>
    exact ⟨t,of_decide_eq_true (List.all_eq_true.mp auth _ (List.mem_of_getElem? ht)),
      List.contains_iff_mem.mp h⟩
  next => contradiction

end Stabilizer4

theorem reduce4 (D : Nat) (hD : D ∈ charts4)
    (l : List N) (hl : l ∈ family4 D) :
    ∃ H, (D,H) ∈ labels4 ∧ ∃ F : N ≃ N,
      (∀ i j, near i j = near (F i) (F j)) ∧
      (∀ i, D.testBit i.val = D.testBit (F i).val) ∧
      (∀ i : N, H.testBit i.val = true ↔ F i ∈ l) := by
  obtain ⟨t,hr,lab⟩ := Stabilizer4.takeRow D hD l hl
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
    (h : Model4 r s p q) :
    c * s j + e * s k = -2 * (wtAt w p + wtAt w q) := by
  let z := wtAt w
  let u := fun i => z i * r i
  let v := fun i => z i * (stencil r i - 4)
  have bound (i : N) :
      u i * stencil s i + v i * s i =
        -2 * ((if i = p then z i else 0) + (if i = q then z i else 0)) := by
    have eq : (z i * (r i * stencil s i) + z i * (s i * stencil r i)) =
        z i * (4 * s i) - z i * (2 * ((if i = p then 1 else 0) + (if i = q then 1 else 0))) := by
      simpa only [Int.mul_add, Int.mul_sub] using congrArg (fun a => z i * a) (h.2.2.2.2 i)
    dsimp only [u,v]
    rw [Int.mul_assoc, Int.mul_assoc, Int.sub_mul, Int.mul_sub,
      Int.mul_comm (stencil r i) (s i)]
    rw [Int.mul_left_comm (z i) 2, Int.mul_add (z i) (if i = p then 1 else 0)] at eq
    simp only [mul_ite,Int.mul_one,Int.mul_zero] at eq
    omega
  have total := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => bound i)
  rw [Finset.sum_add_distrib, stencilShift, ← sumL, Finset.sum_add_distrib,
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
  let xs := ((List.finRange 32).filter fun i => r i != 0).map fun i => (i, wtAt w i)
  r j == 1 && r k == 1 && valid r j k c e w &&
    xs.all (fun a => xs.all (fun b =>
      let z := -2 * (a.2 + b.2)
      a.1 == b.1 || (z != c+e && z != c-e && z != -c+e && z != -c-e) || allow a.1 b.1))

private theorem separated (r : N → ℤ) (j k : N) (c e : ℤ) (w : List ℤ)
    (allow : N → N → Bool) (ok : separate r j k c e w allow) (s : N → ℤ) (p q : N)
    (h : Model4 r s p q) : allow p q := by
  let xs := ((List.finRange 32).filter fun i => r i != 0).map fun i => (i, wtAt w i)
  have mem (i : N) (hi : r i ≠ 0) : (i,wtAt w i) ∈ xs := by
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i, bne_iff_ne.mpr hi⟩, rfl⟩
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
    (s : N → ℤ) (p q : N) (h : Model4 r s p q) : False := by
  have nope := separated r j k c e w _ ok s p q h
  contradiction

private def apart3 (i j : N) : Bool :=
  Bool.not (([7,11,13,14,19,21,22,25,26,28] : List Nat).contains (i.val ^^^ j.val))

private theorem checkGap (p q : N) (h : Tripart p q) : apart3 p q = false := by
  unfold Tripart at h
  have yes := List.contains_iff_mem.mpr h
  unfold apart3
  rw [yes]
  rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked0 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 105 38550) s p q) : False :=
  direct _ 8 8 10 0 [-133280, 0, 0, -50, 0, -142892, -150857, 0, -275646, 0, 0, -142411, 0, -285253, -293218, 0, -9080, 150856, 142891, -142310, 49, 532, 8497, 133284, -9076, 150858, 142893, -142311, 51, 531, 8496, 133281]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked1 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 105 136854) s p q) : False :=
  direct _ 8 8 0 0 [-51736812, 0, 0, 62291734, 0, -25876546, -26598496, 0, -60116854, 0, 0, 159572866, 0, -16763694, -230962982, 51749482, -26603926, 0, 131528670, -114757726, -44807890, 61578834, -34974918, 34978538, 43356770, -132972570, 176336570, -176332950, 10, 3610, 1447510, 88153810]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked2 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 105 169110) s p q) : False :=
  direct _ 8 8 0 0 [-4967, 0, 0, -232, 0, -5220, -9726, 0, 254, 10419, 0, 9724, 0, -252, -19221, 0, -23, 0, 10209, -9493, 233, 483, -462, 9703, -485, -9726, 9978, -9955, 2, 21, 231, 9472]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked3 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 105 394902) s p q) : False :=
  direct _ 12 12 36 0 [5224841, 0, 0, 5224832, 0, 9944584, 9944584, 0, 19888118, 0, 0, -9438418, 9438424, -9472084, -10417084, -19888094, 19888082, 0, 0, -9438418, 9438424, -9472084, -10417084, -19888094, -19888106, -10417090, -9472090, 9438430, 1086, 32586, 977586, 29327586]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked4 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 105 397974) s p q) : False :=
  direct _ 8 8 0 0 [7706, 0, 0, 282154, 0, 419406, 693854, 0, 290018, 0, -686046, 960550, 0, -2470302, 121942, -838914, -258990, 0, 0, -1646790, -686046, 411542, -152562, -564410, 670634, 670838, -1372510, 102, 10, 102, 15310, 1387810]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked5 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 105 430230) s p q) : False :=
  direct _ 8 8 0 0 [312606, 0, 0, 312606, 0, 11670961, 11670961, 0, 23341928, -23347538, -23961518, 46683838, 0, -25217557, -70025767, 0, -1875822, 0, 0, -70650792, -23967128, 1244808, 630828, -625218, 23341916, -44808209, 1, 6, 186, 5616, 619596, 68775156]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked6 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 105 16782998) s p q) : False :=
  direct _ 8 8 0 0 [1571919, 0, 0, 3802821, 0, 4949880, 4937460, 0, 1571919, 0, 0, -3790128, 0, -1496010, -1520850, -9900036, 6059121, -4563945, -4613625, -747864, -25389, -3041982, -3017142, 773262, 0, -2269275, -2294115, 2294394, 3, 276, 25116, 6806988]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked7 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 105 16811670) s p q) : False :=
  direct _ 8 8 0 0 [-66441439, 0, 0, 138704246, 0, 138215205, 136282645, 0, -409321184, 0, 0, 242004763, -276438306, 206593138, 202728018, 0, 340454154, -236199215, -243929455, 103300545, 272557394, -172159651, -168294531, 31522817, 0, -271595048, -275460168, -35403729, 28, 7896, 3873016, 237153637]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked8 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 105 16909974) s p q) : False :=
  direct _ 8 8 0 0 [25870012131, 0, 0, 37635911623, 0, 44143166994, 47084641867, 0, 64754534788, 0, 0, -26029021268, 13014510526, -29414807104, -35339727900, -71886095784, 73134707034, 0, -38683425938, -17648849022, -13056598324, -59675973214, -13458734036, -15553820824, 0, -1692834544, -42027123976, -3385727462, 216, 58374, 42029424, 90783556272]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked9 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 105 16913558) s p q) : False :=
  direct _ 14 14 24 0 [11120846952, 0, 0, 22094226100, 0, 22094226100, 16315331824, 0, 21509816684, -731877220, 0, -10388972636, 0, -10391697716, -22968109336, -33067605248, 32483195832, 0, -21802043637, -11265564515, -439650267, -32630682965, 147467792, -11120846952, 0, -729146332, -21365099109, 2904, 19341, 2727984, 436941624, 43748779688]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked10 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 105 16941718) s p q) : False :=
  direct _ 8 8 24 0 [-2904340878, 0, 0, 1524776443, 0, 1524776443, 2903132226, 0, 23376313100, 0, 8859447650, 294054316, -3050765870, -11616159204, -11760158240, 0, 29479044828, 0, 2904340878, -5807468772, 2904340878, -17717682292, -11761366880, 11762575544, 0, -5953893776, -11910209176, -11909000536, 4344, 1212984, 145212008, 35286517944]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked12 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 105 17203350) s p q) : False :=
  direct _ 8 8 0 0 [217136, 0, 0, 20668, 0, 15507, 15507, 0, -180961, -393969, 171648, 392960, -30990, 392937, -212000, 0, 423926, 0, 0, 20668, -10346, -192315, -231635, 170639, 0, -604936, 1, -211975, 24, 1008, 40328, 403282]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked13 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 105 25199254) s p q) : False :=
  direct _ 8 8 0 0 [17220, 0, 0, 43054, 0, 43054, -410, 0, 136964, 0, 52570, 173938, -87010, 34358, -171404, 0, 68888, 137784, -120556, 35342, -120556, -104238, 35268, 0, 0, 8, -139498, -138678, 82, 902, 206664, 68888]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked14 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 105 150996630) s p q) : False :=
  direct _ 8 8 0 0 [3020506, 0, 0, 3020506, 0, 5923884, 5923884, 0, 9501376, 0, 0, -4574864, 3460364, -4697580, -4804060, -10615876, 11730376, -14082094, -111802, -2345864, -3577492, -2346127, -9384513, 10498748, 0, -7038385, 1, 0, 264, 5324, 111804, 14076504]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked15 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 105 150999702) s p q) : False :=
  direct _ 8 8 4 0 [7061485, 0, 0, 6889740, 0, 7061484, 6889740, 0, 14471258, 0, 348292, -13443276, 0, -4804, -336202, -14127772, 13784282, -26190136, -1376274, 164, -340842, -691780, -13092666, 13786766, 0, -13092666, -691780, 0, 164, 4804, 336202, 13784282]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked16 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 105 151031958) s p q) : False :=
  direct _ 8 8 0 0 [-2657494, 0, 0, -2657494, 0, -1351009, -1351009, 0, 10719023, 2700574, 2614414, 1, 0, -10809516, -10895676, 0, 10540856, -2611526, -2525366, -5403964, -88976, -5227384, -5313544, 15855844, 0, 90492, 176652, 0, 72, 1444, 87604, 15944892]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked17 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 105 151126678) s p q) : False :=
  direct _ 8 8 0 0 [736766, 0, 0, 736766, 0, 2043204, 3382768, 0, 6633020, 0, -1406548, -1273300, -66984, -3954636, -2678396, -66984, 6633020, 0, -1406548, -1273300, -66984, -3954636, -2678396, -66984, 0, 732, -2681324, 0, 12, 2196, 131772, 7906332]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked18 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 105 151127190) s p q) : False :=
  direct _ 8 8 0 0 [102840, 0, 0, 102840, 0, 96721, 97916, 0, 182396, -198366, 0, -92989, -7314, 9704, -192103, -7314, 184786, 0, -201951, -90599, -3729, -186128, 1339, -3729, 0, -99111, -95526, 0, 3, 144, 10899, 275388]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked19 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 105 151130262) s p q) : False :=
  direct _ 9 9 84 0 [-16020729629, 0, 0, -24699734139, 0, 66762826586, 124843979625, 0, 164235171134, 165561785570, -133520326312, 34716029254, 0, -281734767670, -100141554126, -17358020234, 297755486190, 0, 33378738628, -49404795138, -1337279370, -148214452614, -149541044790, 16020729650, 0, 82783567366, -98809646262, 0, 11214, 5349162, 1331941422, 347160292542]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked20 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 105 152047766) s p q) : False :=
  direct _ 11 11 12 0 [224703, 0, 0, 220941, 0, 2418992, 2418992, 0, 4598219, -224703, -224703, 236002, 0, -4392223, -4834343, -228466, 4598223, -224703, -224703, 235994, 0, -4392219, -4834339, -228470, 0, -441998, 122, 0, 228468, 7408, 449528, 8990564]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked21 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 105 152076438) s p q) : False :=
  direct _ 8 8 6 0 [168572, 0, 0, 84331, 0, 8427, 8427, 0, -151715, -84331, -84331, 320380, -16761, 82736, 68886, 0, 404621, -168572, -168572, -67477, 0, -85743, -99593, 235959, 0, -251401, -237551, 0, 93, 1502, 15352, 252813]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked22 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 105 687866518) s p q) : False :=
  direct _ 10 10 2 0 [-1888708, 0, 0, -1888708, 0, -1888708, 964876, 0, 3776049, 0, 1888708, 42369, 1888708, 41087, -3818460, 1888708, 1846296, 5789256, -1929708, -1887384, -1928428, -1888664, 41044, 1805252, 0, 1929752, 44, 0, 1324, 0, 41044, 3735004]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked23 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 105 687867030) s p q) : False :=
  direct _ 8 8 0 0 [-394627, 0, 0, -394627, 0, 20173, 910286, 0, 5205870, -40344, 0, -1779890, 829598, -1659198, -3547008, 829598, 5246212, -3493220, -67236, -1739548, -896502, -1739882, -3506666, 6089258, 0, -1766782, 2, 0, 336, 0, 67240, 6986096]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked24 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 105 1761607830) s p q) : False :=
  direct _ 8 8 0 0 [-3874, 0, 0, -3874, 0, -3874, -3874, 0, 6974, 3, 48, -3151, 723, -3826, -3871, 10848, 6974, 3, 48, -3151, 723, -3826, -3871, 10848, 0, 3, 48, 0, 723, 0, 0, 10848]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked25 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 24585 37110) s p q) : False :=
  direct _ 8 8 18 0 [-27948, 0, 0, -27957, 0, 0, 0, 0, 5588, 56003, -87, -508, 0, -2542, -2542, 0, 27950, 2539, 2539, 27959, 508, 90, -56000, -5588, -5590, -55999, 91, 506, 27960, 2541, 2541, 27951]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked26 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 24585 37350) s p q) : False :=
  direct _ 4 4 2 0 [183359549, 0, 0, -19283266, 289473523, 0, 0, 0, 0, 125507401, 125287081, -48151587, 0, -1296, -111456, 0, -96528759, -86719334, -86829494, 106114056, -77245573, -57739476, -57959796, 163963611, 77132821, 48154179, 48374499, -164076363, 81, 1296, 111456, 9585216]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked27 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 24585 37830) s p q) : False :=
  direct _ 4 4 2 0 [-252684, 0, 0, 256047, 123447, 887623, 0, 0, 0, 0, -512130, 258770, 0, -201, -3161, 0, 252684, -379128, 382490, -256047, -382253, -123045, 255811, -3398, 378891, 126408, -252448, 36, -126644, 201, 3161, 123281]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked28 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 24585 38550) s p q) : False :=
  direct _ 5 5 10 0 [-168397, 0, 0, -62, 0, -360411, -370471, 0, -348264, 0, 0, -179929, 0, -180538, -190603, 0, -11471, 190604, 180539, -179806, 63, 675, 10735, 168398, -11470, 190602, 180542, -179805, 61, 671, 10736, 168396]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked29 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 24585 102630) s p q) : False :=
  direct _ 4 4 0 0 [-2602170, 0, 0, -5209416, 9256492, 0, 0, 0, 6942396, 9837717, 2895211, -15327322, 0, 2744857, 2744857, 0, 0, -1442530, -1442530, 6657022, 14460832, -1157047, -8099553, -13023378, -14470984, -6942505, 1, 13013226, 108, 5076, 5076, 2599578]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked30 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 24585 103110) s p q) : False :=
  direct _ 4 4 28 0 [-29722136496, 0, 0, -39727567380, 67391159700, 43552517074, 0, 0, 11917905724, 0, 75482093766, -59446294970, 0, -606361, 11845479671, 0, 0, 12064376286, -11918311458, 39727567380, 15891755946, -67389946978, -1214976, -4119105822, -16037820774, 39726755884, -51644663862, 3973040994, 2254, 403494, 145661334, 27663594574]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked31 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 24585 104070) s p q) : False :=
  direct _ 4 4 0 0 [-12194435, 0, 0, -51337505, 50484249, -26166889, -26308289, 0, -50910877, 0, 0, -102035068, 0, -12585712, -12656412, 0, 0, 25881661, 25740261, 25597648, 26379799, -25312825, -25171425, -782150, -26522007, 25596838, 25314038, 639942, 1, 404, 141804, 24886602]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked32 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 24585 626790) s p q) : False :=
  direct _ 4 4 0 0 [-7400060, 0, 0, -7400060, -10058928, 0, 0, -19718688, 9792816, 9881529, 88687, 133056, 0, -5007280, -5007280, 0, 0, 174966, -41934, 0, 4741192, 10142773, -83869, -4918568, -4962912, -9792841, 1, 4696848, 24, 2410, 219310, 9659784]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked33 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 24585 627270) s p q) : False :=
  direct _ 5 5 48 0 [221011, 0, 0, 221011, 4648520, -145209, 0, -5227392, 5227404, 0, -289936, -4648508, 0, 144733, -144721, 0, 0, 296819, 152080, 0, -296813, 434663, 303678, -296813, -152086, 158975, 482, -152086, -5386861, 7353, 441546, 4489051]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked34 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 24585 536973510) s p q) : False :=
  direct _ 4 4 0 0 [-5116376, 0, 0, 1633500, 6849206, 16978628, 0, 0, 10230096, 7976148, -14624038, 3380858, 0, -2862428, -2304237, 0, 0, -14626726, 2245980, 2359870, -6745876, -1124350, -5735448, 4393974, 6650546, -15862246, 5621558, 32, 10592, 0, 105922, 4499928]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked35 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 24585 536974470) s p q) : False :=
  direct _ 4 4 16 0 [-17455673, 0, 0, 8092913, 18211410, 17198744, 33644102, 0, 17458272, 1012912, 0, 16445600, 0, -8726664, -376570, 0, 0, -17712608, -16949098, 508930, -34142894, -758082, -17458270, 34656758, 33898434, -17463456, 242, -17198738, 4942, 0, 249402, 17707422]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked36 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 24585 537497670) s p q) : False :=
  direct _ 4 4 0 0 [5238528, 0, 0, 5238528, -9095982, -11870256, 0, -10500182, -3476934, -7679660, 2083736, -4881134, 0, 7334109, 2083736, 0, 0, 9083856, -2797962, 0, 1393200, 16798202, -7702784, 1393200, -1404198, 1369510, 2106860, 2, 564, 0, 11562, 1404764]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked37 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 24585 1611239430) s p q) : False :=
  direct _ 4 4 0 0 [259, 0, 0, 259, -43, -253, -258, -223, -43, -253, -258, -223, 0, 259, 259, 0, 0, 1, 6, 0, 36, 1, 6, 216, 36, 1, 6, 216, 36, 0, 0, 216]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked38 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 32790 10729) s p q) : False :=
  direct _ 9 9 8 0 [0, -1966009, 968224, 0, -2781711, 0, 0, 0, 0, -2936739, 5558254, 0, -1941616, 0, 5563258, -4641650, 6504255, -867322, -968224, 2833495, 2781711, -4666375, -1838044, -1916891, -946165, 995287, -7499706, 3752437, 164, 2502, 103404, 3670924]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked39 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 32790 26857) s p q) : False :=
  direct _ 8 8 12 0 [0, 39937305, 40830345, 0, 12691777, 0, 0, 0, -25384042, 30264, 1816344, 0, -54460792, 0, 0, -137996880, 83536574, -26322228, -27215268, 488, 923300, -56276648, -54490568, 25384044, 52614196, -54490568, -56276648, 28153452, 488, 14884, 907924, 110766728]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked40 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 32790 26985) s p q) : False :=
  direct _ 7 7 10 0 [0, -10407, -947, 0, -125943, 0, 0, -366236, 0, -136289, -126829, 0, -251825, 0, 0, -240348, 240349, -115476, -124936, 125944, 60, 948, 10408, 114470, 240352, -115475, -124935, 125942, 61, 946, 10406, 114466]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked41 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 32790 76009) s p q) : False :=
  direct _ 8 8 0 0 [0, 298391, -926598, 0, -926598, 0, 0, 0, 3470851, 5025836, 361422, 0, 958202, 0, -2575858, 596602, 0, 5386897, 5324047, -1256413, 5324047, -659633, -2811219, -10711124, -6345460, -4067633, 596781, 180, 1, 180, 63030, 4727265]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked42 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 32790 92265) s p q) : False :=
  direct _ 7 7 0 0 [0, -5082, -4862, 0, -9945, 0, 0, -20374, 19889, 4874, 5314, 0, -4852, 0, 0, -5336, 0, -23, -463, 15039, 9703, 4873, 5313, -9702, -5336, -9725, -10165, 10188, 1, 22, 462, 4851]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked43 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 32790 534761) s p q) : False :=
  direct _ 8 8 0 0 [0, -6428435, -4444391, 0, -7626141, 0, 0, 0, 1280630, -7773988, 20591238, 0, 10165746, 0, 3805900, -17322904, 26915106, 5165800, 5086536, 0, 12730660, -30800276, -6323874, -17900120, -22982996, 11576240, -16788986, 14011284, 6, 3660, 82924, 19224030]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked44 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 32790 549097) s p q) : False :=
  direct _ 8 8 0 0 [0, -200347, -200347, 0, -1009475, 0, 0, 0, 2018890, 416415, 3684005, -5302202, 2403864, 0, 0, -192607, 1217742, 1217622, 1217622, 0, 4069040, -5302261, -2034671, -5302322, -6504284, 3267591, 1, 1586996, 60, 15660, 15660, 2034610]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked45 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 32790 551017) s p q) : False :=
  direct _ 7 7 0 0 [0, 6272832, 6316832, 0, 4026850, 0, 0, -4559038, -8053720, -1802868, -1714868, 0, -14487296, 0, 0, -7660216, -879444, -7153390, -7241390, 0, -3610252, -20886, 67114, 10761394, 18005032, -4491944, -4579944, -4559078, 20, 2248, 90248, 4512810]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked46 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 32790 33564905) s p q) : False :=
  direct _ 8 8 0 0 [0, -377149, -122828, 0, -122828, 0, 0, 0, -240468, -994766, 1012601, 0, 5115, 0, 481008, -756928, 1247952, 17690, 2630, 248071, 2630, -759415, -248142, -20392, -22950, 0, -1007485, 72, 1, 72, 15132, 759486]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked47 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 32790 33573097) s p q) : False :=
  direct _ 8 8 22 0 [0, -97745404, -283051532, 0, -1610592565, 0, 0, 0, 1327699389, -740749433, 3787290647, 0, 3025691880, -1132208581, 0, -576446111, -566105506, 1523190197, 1513005517, 195493250, 3036037358, -957087133, -1327699389, -4559385911, -6072233072, 0, -761596325, 1523190197, 2442, 158356, 10343036, 2089293272]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked48 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 32790 33581161) s p q) : False :=
  direct _ 7 7 0 0 [0, -1812140, -84940, 0, -3542244, 0, 0, -13747870, 7084480, 3460200, 166508, 0, -6748100, 0, 0, -6747608, -169888, -3291764, -3372118, 10457574, 3542490, -3371642, 3541030, -252654, 3121392, 0, -6914600, 6916536, 8, 1928, 82282, 3373562]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked49 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 32790 2147486185) s p q) : False :=
  direct _ 9 9 6 0 [0, -1749613, 1755876, 0, 3873914, 0, 0, 0, 0, -7735490, -7735488, 0, -7748374, 3499412, -3511570, 5808014, -12342, 3511569, -3499411, 546, -3867651, -3511936, 3499048, -12342, 3855493, -180, -182, 184, 12704, 368424, 7379404, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked50 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 32790 2147494121) s p q) : False :=
  direct _ 8 8 0 0 [0, -68907723, -46580273, 0, -46580273, 0, 0, 0, 45702224, 70986, 92184172, 0, 92177692, 0, -44725886, -92309800, 46610852, 91075726, 46678562, -91526800, 46678562, -91533280, 44719334, -138340746, -184432850, 92113222, 36, 586458, 6516, 586458, 44983622, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked51 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 32790 2147494249) s p q) : False :=
  direct _ 7 7 0 0 [0, -380748, 182944, 0, 198584, 0, 0, 8474, 0, -575099, -420510, 0, -389230, 0, -397696, 214626, -218733, 583833, -163063, -218197, -194343, -155637, 365360, -420778, -226427, 186397, 31808, 8, 528, 31288, 778184, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked52 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 32790 2147510377) s p q) : False :=
  direct _ 7 7 0 0 [0, -3194358, -2017833, 0, -2004693, 0, 0, 2406498, 4009235, 828313, 3181363, 0, 3207643, 0, 0, 4009960, 802021, 3983233, 1630183, -2405906, 1603903, -2353346, 2352754, -5613422, -7217319, 2379481, 26431, 6, 151, 26286, 2379336, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked53 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 32790 2147551465) s p q) : False :=
  direct _ 9 9 24 0 [0, -10945977, 10945977, 0, 14839932, 0, 0, 0, 29676796, 21895034, -21888874, 0, -14839956, 7052046, -36731886, -7421494, 0, -733057, -88300897, 29680149, -89036500, 29676760, 29676784, 89033693, 14833796, -36731898, 7052010, 261, 3092, 735864, 88303704, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked54 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 32790 2147559529) s p q) : False :=
  direct _ 7 7 0 0 [0, 3068, 1716624, 0, 1716624, 0, 0, -1173359, -1185631, 3068, 1182555, 0, 1176435, 0, -3430180, -2893051, 0, 1065054, -5677950, -1179350, -5792085, -1071335, 3424044, 4612743, -2362058, 1179495, 8, 153, 6128, 114288, 6857292, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked55 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 32790 2148010217) s p q) : False :=
  direct _ 8 8 0 0 [0, -9637358, -7242518, 0, -9645648, 0, 0, 0, -15674174, 13849232, 9059552, 0, -3617106, 23494490, 18704810, -16879876, 34965454, 7804134, -1775226, 0, 13262770, -21100040, -21100040, -21100040, -19291678, -2394832, 2394848, 8, 382, 33136, 9612496, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked56 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 32790 2148016361) s p q) : False :=
  direct _ 8 8 20 0 [0, -3765716444, -5664666756, 0, 1882683439, 0, 0, 0, 3765025152, -26421963926, 11330366530, 22624408958, 349566, 0, -7532465906, -3766407736, 3766407736, 3735602220, 32184180, 0, -18859034250, -7534539772, 37719109348, 15092284788, 15091247850, 7563962704, -30188367752, 3910, 1724310, 31147242, 3734565282, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked57 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 32790 2148018281) s p q) : False :=
  direct _ 7 7 0 0 [0, -107330788, -107410248, 0, -116348504, 0, 0, -375545016, 267983592, 142704576, 36060512, 0, 107253936, 0, -142545656, -71577764, 18030264, 196016272, 54249712, 0, 35753040, 53937056, 89218472, -232389488, -286019024, -53322016, 53322048, 16, 5136, 620176, 142386736, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked58 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 32790 2148032617) s p q) : False :=
  direct _ 7 7 8 0 [0, -603413752, -603413752, 0, -452530240, 0, 0, -1508474236, 904943116, 301882985, 301291639, 592688, 603179020, 0, 0, -301884388, 301884388, 893206716, 313501956, 0, -355028, 12327685, 591441099, -904705452, -1206353644, -591285, 61, 1464, 117364, 11853764, 591558524, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked59 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 32790 2181040361) s p q) : False :=
  direct _ 8 8 0 0 [0, -3690922, 1202009, 0, 3678881, 0, 0, 0, 2476668, 2404426, -2452180, 0, -9858920, 4905176, 4977826, 1250375, 4929256, -96732, -4880688, 7406336, -4929254, -4857016, 2428098, 4977418, 9906674, 0, -7406332, 2, 408, 48568, 4832524, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked60 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 32790 2181048425) s p q) : False :=
  direct _ 7 7 0 0 [0, -656344, -1331176, 0, -1331176, 0, 0, -23961169, 22371153, 21058465, 1072332, 0, 1053852, 0, -20781137, -656344, -22389641, 20503809, 2144300, 740, 536540, 3197780, 20762649, -22648481, -23184649, 0, 4, 372, 18484, 1608132, 19967641, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked61 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 32790 2181054697) s p q) : False :=
  direct _ 8 8 0 0 [0, -5743886, -11895939, 0, -185111, 0, 0, 0, -11339451, -23717143, 23569398, 34983011, 147742, 11561355, 0, 5669727, 34759955, 45357807, 742751, -57736651, -46100561, -10893339, 68704152, 74162, 3, 0, -23421080, -46174720, 576, 668592, 45283648, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked62 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 32790 2181056617) s p q) : False :=
  direct _ 7 7 16 0 [0, -68284853, -57169193, 0, -68284853, 0, 0, -296440188, 159870482, 136583066, 45532096, 0, -13368, -23300776, 0, -57169189, -114351754, 181032176, 1069456, 45532420, 162, 24356864, 226550904, -182101794, -182101794, 0, -45532096, 162, 13368, 1069456, 181032176, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked63 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 2105353 537002678) s p q) (gap : Tripart p q) : False := by
  have z := separated (occupancy 2105353 537002678) 6 6 0 0 [-87680, 0, 0, -29560, 0, 0, -117240, 0, 58093, 0, -117244, 182406, 409871, -117241, -234482, 53078, 239524, 0, 351724, -233509, -240528, 1, 2, 25, -175360, -117240, -6017, -59120, 1000, 0, 6017, 233480]
    apart3 (by decide +kernel) s p q h
  rw [checkGap p q gap] at z
  contradiction

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked64 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 2105353 537002918) s p q) : False :=
  direct _ 4 4 0 0 [-815429, 0, 0, -592836, 445180, 0, -1985786, 0, 0, 0, -1661164, 1215318, 4832298, -1215648, -2846506, 1631512, 1630204, 0, 4862598, -2015768, -1660834, 415210, 415540, -1661164, -3201110, -1600552, -29976, 6, 324, 0, 29646, 2430972]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked65 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 2105353 537004838) s p q) : False :=
  direct _ 4 4 0 0 [-85213492, 0, 0, 4577908, 161866553, 0, 9458376, -17716247, 0, 0, -206767128, 0, 286802467, -80635584, -287402712, 197011067, 126126669, 0, 332000712, -143247531, -287700412, 72075168, 143252406, -197909012, 15, 15, -126131544, 15, 4860, 0, 897930, 269379060]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked66 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 2105353 537006502) s p q) : False :=
  direct _ 4 4 0 0 [-42, 0, 0, 100285, 426644, 0, 211276, 0, 0, -424890, 14970, 221978, 0, -42, -200566, -234610, 228172, 0, -219888, -206928, -211192, -108897, -14802, 226242, 202992, -221894, -6442, 4, 164, 0, 8364, 213282]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked67 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 2105353 537008182) s p q) : False :=
  direct _ 6 6 72 0 [-3206283, 0, 0, 3206283, 0, 0, -12912276, 7086587, 38741262, -22080511, -12912312, 0, 0, -9663552, -41990004, 25239937, -12414787, 0, 19324878, 87144, -3161652, -3250950, 21991213, -25826814, 2664127, -19414158, -9663570, 2226, 87126, 0, 584651, 28990584]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked68 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 2105353 537008422) s p q) : False :=
  direct _ 4 4 16 0 [-580897186, 0, 0, -414954112, 2348538744, 0, 1170111582, -323439328, 0, -2000019802, 157561070, 0, 0, 4158198, -16763216, -1344435872, 1676322022, 0, -497893250, 128822, -8317194, -1000009499, -2008336200, 1327671842, -8317206, -2008336198, 331885356, 810, 128820, 0, 16763220, 1676322020]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked69 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 2105353 537070118) s p q) (gap : Tripart p q) : False := by
  have z := separated (occupancy 2105353 537070118) 4 4 0 0 [-1148156, 0, 0, 1157724, 2295720, 0, -19160, -2238288, 1588496, 0, 3826796, 0, -3041808, 755662, 2238288, -3061536, 0, 0, -3807636, -1511928, 3061560, -755674, -2295720, 3003536, -77172, -38296, 12, 580, -1550212, 0, 57420, 1550212]
    apart3 (by decide +kernel) s p q h
  rw [checkGap p q gap] at z
  contradiction

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked71 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 2105353 537100454) s p q) : False :=
  direct _ 4 4 0 0 [-155753, 0, 0, -147845, 168965, 0, -147741, 0, 163661, 137129, 612606, -454047, -470067, 155805, 295796, 0, 0, 0, -316916, 300996, 760349, -158457, -612502, 311608, -295484, -158353, -5410, 2, 102, 0, 5202, 316812]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked72 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 2105353 537102374) s p q) : False :=
  direct _ 4 4 0 0 [-7307882, 0, 0, -2415, 5949926, 0, -8736055, 8737258, 11753376, -79886, 23284008, 0, -14620585, 2900513, 5733224, 0, 0, 0, -11679532, 2943468, 32022478, -8777807, -20420408, 8740885, -17474525, -17554402, 5797408, 9, 3618, 0, 72632, 8813526]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked73 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 2105353 537595942) s p q) : False :=
  direct _ 4 4 0 0 [-459440632, 0, 0, 1249183, 1020290112, 0, -738606530, 741124162, 560849506, 548299826, 1472216406, -642194388, 0, 323614839, -471970942, -738625848, 0, 0, -368063754, 0, 1657487794, -694176933, -1289443332, 733609850, -1662484474, -1114184622, 553315824, 26, 19292, 0, 5015972, 1203063186]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked74 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 2105353 537925926) s p q) : False :=
  direct _ 4 4 16 0 [16904, 0, 0, 81, 210407, 0, 176615, 35162, 0, -176449, -1682, 0, 0, 16900, -35318, -210255, 176613, 31790, -210253, 1684, 0, 81, -210251, -1684, -31958, -210249, 31954, 176617, 1682, 0, 35322, 176611]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked75 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 2105353 537954598) s p q) : False :=
  direct _ 4 4 0 0 [-497846, 0, 0, -79603, 5003416, 0, -501598, -1656496, 0, -2828358, -1004174, 0, 1497290, -912092, -4677010, 0, -1664976, 4333640, -167688, -2333776, 0, 334643, 1330090, 660804, -1505284, -1004174, 2668662, 2, 488, 0, 8482, 669288]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked76 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 2105353 538019878) s p q) : False :=
  direct _ 4 4 0 0 [19192826, 0, 0, -34905740, 97086106, 0, 29294364, -92370226, 42875058, -162295700, 38272414, 0, -67680016, -18013857, 31425826, 0, 0, 94728164, -69924718, 2245458, 0, 2300943, -36141706, 40517116, 67567534, -6847344, -36028470, 2, 756, 0, 113238, 40630356]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked77 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 2105353 538476838) s p q) : False :=
  direct _ 4 4 0 0 [832318, 0, 0, -1377064, -726108, 0, 923220, 1119892, 0, 922998, 1649326, 181802, -2587856, 189127, 2935490, 0, 2027802, -3495766, -2769438, 0, 0, -733873, -3329274, 1830908, 2572766, -560056, -1467966, 2, 220, 0, 15310, 1846220]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked78 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 16777238 33620457) s p q) : False :=
  direct _ 9 9 0 0 [0, 192902, 132842, 0, 332234, 0, 0, 0, 0, 272174, 259530, -126438, -272182, -259366, -132924, -316, 0, 272174, 259530, -126438, -272182, -259366, -132924, -316, 265532, 0, -265852, -531388, 4, 324, 12968, 518728]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked79 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 16777238 33622377) s p q) : False :=
  direct _ 7 7 32 0 [0, 37563256, 31471835, 0, 25385487, 0, 0, -12182206, 0, 62934172, 62141648, 0, -13411576, -12192340, -25167702, -49542240, 0, 812172, 19648, -37775960, -26009676, -37350552, 12588610, 25177860, 19294076, 0, -37775968, -26009680, 644, 19644, 812168, 49542248]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked80 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 16777238 33636713) s p q) : False :=
  direct _ 7 7 16 0 [0, 3956951, 5984491, 0, 6019366, 0, 0, -8046906, 0, 133150, 16100154, -3852326, 15821154, -4061576, 0, -15960792, 0, 399020, 6496, -3991826, -272504, -3922076, 133004, -133004, 81, 0, -8116656, -272512, -7977156, 6488, 399012, 15960808]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked81 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 16777238 100663785) s p q) : False :=
  direct _ 9 9 8 0 [0, 5416985, 5681063, 0, 277244, 0, 0, 0, 0, -10570132, -11626452, -11098126, -554734, 264164, -264000, 11098458, -22750990, 12180938, 11124618, 11098290, 22196336, -11362208, -10834044, -34403682, -11375451, 0, 0, 11098126, 82, 26408, 1082728, 11097962]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked82 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 16777238 100665705) s p q) : False :=
  direct _ 9 9 16 0 [0, -18418, -18422, 0, 81, 0, 0, -407885, 0, -1526, -35166, 0, 370721, 35326, 1678, -370877, -445057, 35324, 1684, 444889, 407887, 1680, 35328, -444893, 81, 0, 0, 407885, -407887, 1682, 35322, 370881]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked83 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 16777238 100671849) s p q) : False :=
  direct _ 7 7 0 0 [0, 446332, 223136, 0, 453898, 0, 0, -461652, 0, 907668, 953320, 15004, 892792, 0, -461276, -1860996, 952824, -461652, -476048, -922920, -476528, -460916, -128, 937692, 230702, 0, 0, 8, -446520, 488, 14884, 907924]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked84 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 16777238 100729193) s p q) : False :=
  direct _ 7 7 0 0 [0, 1358456, 1358456, 0, 1637543, 0, 0, 1089456, 0, 1109298, 1083058, -2178908, -2199082, -538004, -538004, 1089456, 0, 1109298, 1083058, -2178908, -2199082, -538004, -538004, 1089456, 2185630, 0, 0, -3281812, 4, 328, 26568, 1076004]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked85 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 16777238 100730985) s p q) : False :=
  direct _ 7 7 0 0 [0, 14894046, 14894046, 0, 8529630, 0, 0, 4251694, -25562644, 4329780, 4226100, 0, 8477138, -4225448, -4225448, -12807566, 0, -4199854, -4303534, -29814334, -17111748, 26242, 26242, 21310954, 4264813, 0, 0, -12807566, 4, 648, 104328, 4199202]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked86 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 16777238 100737129) s p q) : False :=
  direct _ 7 7 0 0 [0, 900528, 299447, 0, 601085, 0, 0, -1816174, -3622276, 1227712, 2404652, 1821220, 3622592, 0, -1202490, -6047092, 0, -2404976, -2424496, -603936, -10096, -1197120, 5042, 2414744, -1816340, 0, 0, 2414728, 4, 328, 19848, 1197444]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked87 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 16777238 369098985) s p q) : False :=
  direct _ 9 9 12 0 [0, 776676, 788573, 0, 539305, 0, 0, 0, -1052303, 50103, 2503, -26302, 999575, -524838, -501044, -1052182, -1052309, 50105, 2505, -26306, 999577, -524842, -501036, -1052186, 61, 0, 0, 999576, 0, 2504, 50104, 1052184]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked88 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 16777238 369099113) s p q) : False :=
  direct _ 7 7 2 0 [0, 18928, 18928, 0, 18928, 0, 0, 18906, 0, 22025, 19470, -18928, -41593, -18928, -18928, 18972, -119, 22090, 19535, -60445, -41528, 618, 3173, 18842, 11, 0, 0, -60467, 0, 596, 3151, 18906]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked89 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 16777238 369100905) s p q) : False :=
  direct _ 7 7 16 0 [0, 1026325, 1026325, 0, -1077142, 0, 0, 1026085, -1026567, -2057036, -2149896, 0, 5233017, -1026083, -1026083, -3180843, 6309928, -979659, -1072519, -7387783, -4258232, 4864, 97724, 5233029, 241, 0, 0, -3180851, 0, 4862, 97722, 1026081]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked90 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 16777238 2181103977) s p q) : False :=
  direct _ 7 7 0 0 [0, -4842, 59200, 0, 60840, 0, 0, -12800, 0, 131114, -118322, 3202, -131442, 6482, 3116, -12800, 0, 131114, -118322, 3202, -131442, 6482, 3116, -12800, -6568, 0, -6396, 8, 164, 13128, 262564, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked91 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 16777238 2248147305) s p q) : False :=
  direct _ 7 7 8 0 [0, -4086582, -4086582, 0, 2360, 0, 0, -16351210, 0, 15558150, -15578010, -4882, -16365694, 8178046, 8178046, 19696, -16366018, 31929052, 792892, 5210, 5208, -7395080, 23741080, -32722108, -8180567, 0, 0, 164, 4882, 787848, 31924008, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked92 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 16777238 2516582505) s p q) : False :=
  direct _ 7 7 0 0 [0, 1, 1, 0, 1, 0, 0, -473, -475, 396, 66, 11, 11, 66, 396, -473, -475, 396, 66, 11, 11, 66, 396, -473, 1, 0, 0, 11, 0, 66, 396, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked93 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 34081001) s p q) : False :=
  direct _ 8 8 0 0 [0, 17994456, 7894776, 0, 26021072, 0, 0, 0, -15405208, 5562840, 5051464, 0, 10096464, -20583704, -36246192, -15662520, -15405208, 5562840, 5051464, 0, 10096464, -20583704, -36246192, -15662520, -20710768, 0, 30810384, -25763760, 32, 3216, 514592, 41167376]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked94 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 34081129) s p q) : False :=
  direct _ 7 7 0 0 [0, 13739027, 3470795, 0, 45304238, 0, 0, 21115464, 0, 13810796, 13377770, 0, -28203004, -13667258, -48738238, 14391002, 144744, -13667258, -14100284, 0, -14173874, -27622798, -34782698, 27839926, 41941416, 0, 41796648, -62623215, 24, 1206, 434232, 41290032]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked95 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 34089065) s p q) : False :=
  direct _ 7 7 0 0 [0, 682839, 754201, 0, 3702253, 0, 0, 2873284, -2874488, -1508810, 73580, 0, -3019224, 0, -1510806, 2801720, 71164, -1365682, -1507194, 0, -1581578, -1436842, -2875684, 2944848, 4454454, 0, 2803312, -4385694, 12, 2412, 143924, 1439242]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked96 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 34097257) s p q) : False :=
  direct _ 12 12 4 0 [0, 382458191, 306220629, 0, 1454909265, 0, 0, 2754715158, -1989798776, -1987214090, 1682307522, 0, -2144902266, 1224882394, 0, 4132072554, 612441136, -1069866750, -1072407270, 0, -307534814, -1377357518, -1529832642, 1377357762, 2449808834, 0, 1377357518, -2908504222, 122, 43802, 2584322, 152475002]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked97 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 100665577) s p q) : False :=
  direct _ 8 8 0 0 [0, 45125164, 45207644, 0, -3214096, 0, 0, 0, -26727692, 6931460, 6601540, 0, 80183052, -63522636, -63687596, -87118688, -66988372, 40425628, 40095708, -87118664, 13194716, 23431080, 23596040, -53624520, -93716052, 0, 0, 30110924, 12, 4176, 334096, 40091544]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked98 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 100665705) s p q) : False :=
  direct _ 7 7 40 0 [0, 725997951, 725997951, 0, 986755798, 0, 0, -1470752442, 0, 986471568, 949522968, 0, -1005516338, -465524334, -502472934, 18760550, -4915018470, -465524344, -502472944, 5901774298, 3425505518, -1973227386, -1936278786, -2960265394, -2457508230, 0, 0, -986755808, 2010, 284220, 37232820, 2438749710]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked99 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 100673641) s p q) : False :=
  direct _ 7 7 0 0 [0, 118693275, -27052955, 0, 103225425, 0, 0, -400786290, 346680380, 584066930, 303629450, 0, -260556820, 0, -292574470, -44154640, -973820000, -129196370, -130256740, 1514814360, 886592670, -649184540, -356631710, -757417940, -627139560, 0, 0, -248971655, 60, 21640, 1082010, 649206120]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked100 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 100730985) s p q) : False :=
  direct _ 7 7 0 0 [0, -15359208, -15359208, 0, 30718430, 0, 0, -8390486, 55749734, 2981736, 2705376, 0, -33561986, -25031318, -25031318, 30578262, 0, 41950484, 41674124, 64140234, 5406762, -33421818, -33421818, -47359234, 27874874, 0, 0, -50202804, 14, 1988, 278348, 58453122]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked101 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 101189737) s p q) : False :=
  direct _ 7 7 0 0 [0, 74380, 74380, 0, 160300, 0, 0, 4, 2564, 10004, -4876, 0, -10260, -151324, -151324, 4, 2564, 10004, -4876, 0, -10260, -151324, -151324, 4, 5132, 0, 0, -310340, 4, 252, 15132, 302644]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked102 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 101195881) s p q) : False :=
  direct _ 7 7 0 0 [0, 85300361, 147158249, 0, -40491433, 0, 0, 140764130, 110928144, 443715007, -247430944, -281528866, -153660447, 0, 123715168, 400982099, -153551761, -76720931, -76829615, 0, 196174162, -17048961, -140764737, -119453839, -42623616, 0, 0, -157868648, 1, 608, 109292, 17049568]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked103 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 302516329) s p q) : False :=
  direct _ 7 7 0 0 [0, 144126, -86735, 0, 346856, 0, 0, -116079, -230861, 580063, 577801, 0, -464066, -57391, 58606, -116079, -230861, 580063, 577801, 0, -464066, -57391, 58606, -116079, -693798, 0, -232076, 2, 0, 82, 2344, 114864]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked104 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 369100905) s p q) : False :=
  direct _ 7 7 0 0 [0, -133717, -133717, 0, 3129021, 0, 0, -6685958, 106976, 6894570, 6263370, 0, -6685934, 160458, 160458, -213940, -13050988, -6049466, -6680666, 25888084, 19202138, -6520196, -5888996, -13157976, -6472006, 0, 0, 12, 0, 5304, 636504, 6365042]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked105 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 2148010217) s p q) : False :=
  direct _ 8 8 40 0 [0, -365749350, 365749350, 0, 784175783, 0, 0, 0, 588133106, 1073359567, -877303633, 0, -1764397268, 929981721, 442315921, 686148821, 588133086, 1073359557, -877303643, 0, -1764397288, 929981751, 442315951, 686148851, 1568341374, -1859975694, -884644094, 1005, 12222, 4888880, 1955552080, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked106 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 2148010345) s p q) : False :=
  direct _ 7 7 0 0 [0, -17371100, -3566700, 0, -6978840, 0, 0, -83752496, 0, 69176560, -41258640, 0, -27921808, 62352296, -20474104, -41874304, 1296, 97094496, -13340704, 0, 27916640, -34743496, -7134696, -125630688, -111670432, -27610096, 27607504, 8, 1296, 619552, 111054752, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked107 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 2148018281) s p q) : False :=
  direct _ 7 7 0 0 [0, -2303291139, -2689214588, 0, -3840349679, 0, 0, -5756698443, 4986893483, 7289163653, -1915833175, 0, 4608620124, 0, -1914818341, -3835758392, 1153177023, 3447283551, 2310437904, 0, 4224229147, 386432909, -2307372960, -7677638494, -9981950602, -380311205, 4222187209, 6, 4092, 6125796, 1142971443, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked108 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 2181040361) s p q) : False :=
  direct _ 8 8 0 0 [0, -3782070872, 10163926290, 0, 13583725979, 0, 0, 0, 7564196654, 17302184870, -11282600654, 0, -13615531960, -54910, -7500584654, -3750319782, 1544612400, 21840713852, -6744071672, -15884851418, -22692589924, 63666910, 16609393708, 788209200, 7595947744, 0, -9108863926, 19, 54872, 63666872, 28648452396, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked109 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 2181040489) s p q) : False :=
  direct _ 7 7 0 0 [0, -383964, 374324, 0, 758286, 0, 0, -57176, 0, 1535192, -1496652, 0, -3072344, 2303120, -747996, 1497948, -76448, 1535200, -1496644, 1573740, 37896, -2264564, 748000, -1612300, -76452, 0, -652, 2, 648, 39204, 3071048, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked110 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 2181048425) s p q) : False :=
  direct _ 10 10 4 0 [0, 0, -1515955, 0, -1515998, 0, 0, -31835367, 30969131, 30969131, 656342, 0, 2159010, 0, -30102809, -30969088, -32485045, 29236573, 1955821, 1509168, 2592089, 1739304, 28586895, -32701646, -33784483, 0, 1509250, 42, 6664, 872984, 28153736, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked111 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 2181056617) s p q) : False :=
  direct _ 7 7 0 0 [0, -1145335858, -1410417211, 0, -2555753074, 0, 0, -4053695746, 3173441246, -355114304, 4583858452, 0, 2820831922, -882769530, 0, -2468232638, -2820836932, 3168416236, 1412932236, 1057810372, 2468227598, 885282040, 2110603334, -5639158854, -7049576070, 0, -352606824, 5, 2510, 2515020, 1757999020, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked112 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 2181105769) s p q) : False :=
  direct _ 7 7 0 0 [0, 21726521, 64760302, 0, 41711077, 0, 0, -1814158, 657704, 84571336, -84903836, 0, 1655204, -44110746, -43286792, -89211696, 0, 87216720, -82258452, -90541672, -175785256, 47088630, 45267200, 85583380, -1322704, 0, -1987680, 12, 7272, 2985156, 172460328, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked113 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 2181564521) s p q) : False :=
  direct _ 8 8 16 0 [0, 0, -2981610, 0, -6551090, 0, 0, -96605573, -1192599, 87064344, 5980507, 0, 7138750, 1192599, -1192604, -96605578, -1192601, 87064338, 5980501, 0, 7138746, 1192601, -1192596, -96605568, -100183585, 0, 2367916, 212, 17284, 2402484, 83486321, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked114 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 2181570665) s p q) : False :=
  direct _ 8 8 12 0 [0, 0, -22260888, 0, -37057431, 0, 0, -1052796250, -23740209, 1017151894, -2892759, 23740209, 106732854, 0, -8944035, -1038000076, -35577372, 987559534, 71221365, 0, 62211078, 35577372, -50373546, -1067592424, -1120991977, 0, 59251329, 366, 66252, 17821812, 934159981, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked115 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 2181578857) s p q) : False :=
  direct _ 7 7 0 0 [0, 30493477, -111222296, 0, -163255651, 0, 0, -269083878, -57390897, -86122888, 301411955, -28732022, 272643315, 111258853, 0, -186557047, 50235310, 172172693, 136358293, 0, 179401396, -111222264, 28695433, -351610709, -487932382, 0, 7155556, 1, 31, 36620, 35851020, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked116 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 2248147177) s p q) : False :=
  direct _ 8 8 0 0 [0, -6321522, -155152, 0, 9724851, 0, 0, 0, 6476706, 18813349, -5852131, -19434019, -25918534, 6787008, 19119748, 6472737, 6476706, 12340613, -12324867, -15811, -12973062, -6158464, 6174276, 1, 12957316, 0, 0, 32, 3904, 632448, 25297928, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked117 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 2248147305) s p q) : False :=
  direct _ 7 7 0 0 [0, -5538702, -5538702, 0, 6646932, 0, 0, 488, 0, 4332708, -13195612, 22155296, 8861432, -11077892, -11077892, -13292396, 17724336, 22057536, 4529216, -39880128, -35449164, 11175660, 28703980, 13293372, 8862412, 0, 0, 2, 488, 98256, 17626576, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked118 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 2248149097) s p q) : False :=
  direct _ 8 8 12 0 [0, 0, 0, 0, 68916, 0, 0, -5803078, 8685, 4904787, 932482, 0, -77415, -8685, -8685, -5820448, -5794210, 4939515, 967210, -121383, -146883, 976078, 4948383, -5785708, -5759842, 0, 0, 183, 25683, 993076, 4965381, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked119 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 2248155241) s p q) : False :=
  direct _ 8 8 40 0 [0, 0, 98066695, 0, -97339270, 0, 0, -5754949061, -235504150, 5480072141, 726440, 235504150, 626316100, 0, -196859830, -5716304741, -5872336911, 5402783461, 706514480, -315706570, -2183300, 785260020, 5285395611, -5793593381, -6107114641, 0, 0, 1005, 726420, 392993220, 5089262201, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked120 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 2416445545) s p q) : False :=
  direct _ 8 8 20 0 [0, 24788734, 34508974, 0, -39533023, 0, 0, -98826290, -39528974, -20416746, -98178666, 0, 118595028, -9720244, 9720236, -98826298, -39528978, -20416750, -98178670, 0, 118595016, -9720236, 9720244, -98826282, 404, 20088496, 58969456, 4042, 0, 648016, 78409936, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked121 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 2449475689) s p q) : False :=
  direct _ 8 8 8 0 [0, 0, -851090, 0, -188141, 0, 0, -27858113, -687776, 25419487, 2733354, 0, 720008, 687776, -343726, -27514063, -28185393, 24731379, 2045246, 1392654, 2096216, 2061360, 24404099, -28202163, -28872841, 0, 328, 16442, 0, 1374568, 24060701, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked122 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 134217750 2516582505) s p q) : False :=
  direct _ 11 11 4 0 [0, 0, 0, 0, -185, 0, 0, -154, 31, 8408, 1533, -10157, -9972, 1718, 8593, -152, 31, 8404, 1529, -10149, -9964, 1714, 8589, -156, 31, 0, 0, 186, 0, 1716, 8591, 0]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked123 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 268443657 537923766) s p q) : False :=
  direct _ 6 6 0 0 [-48277950, 0, 0, -11154137, 0, 0, -40016677, 0, 95161583, 86796487, -27676274, -52148624, 0, -48277950, -20705497, 67485307, 75850403, -29070593, 107501986, 5784916, 0, -48381773, -59327857, -67692953, -57725896, -33253546, -22307462, 2, 407, 0, 207644, 101924714]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked124 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 268443657 537924006) s p q) : False :=
  direct _ 4 4 0 0 [812291, 0, 0, 201721, 2234996, 0, 610414, 0, 0, -610418, 1614742, 413614, 0, 708890, 2, -2235000, 610414, 590722, -2845408, -186956, 0, 1407936, -1624584, 2225150, 19690, -1831394, 1201126, 6, 82, 0, 9844, 403604]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked125 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 268443657 537924486) s p q) : False :=
  direct _ 4 4 0 0 [-9615880294, 0, 0, 4228454155, 23442280360, 20771030966, -1539270378, 0, 0, 0, -13092674214, -9978224150, 0, -10562208883, -5785699516, 14613989996, 17285239390, -8456948910, 16153260432, -760637620, 0, -2317862594, -19195851222, -14631944650, -5749790324, -14206739176, 2671249452, 58, 20329, 0, 17954596, 22274351436]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked126 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 268443657 537925686) s p q) : False :=
  direct _ 6 6 0 0 [-11049409308, 0, 0, 3904847160, 0, 0, -10243995492, 2452205592, 21030901812, 12940748028, 1873382532, 0, 0, -8895619368, -12415741764, 8352708684, 16442862468, 805465584, 18596704320, -9420625632, 0, -3782573760, -280459320, -8370613104, -13746213756, -3239663076, -6741777516, 144, 51912, 0, 17904276, 19402066224]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked127 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 268443657 537925926) s p q) : False :=
  direct _ 4 4 24 0 [792297, 0, 0, -14733, 12838714, 0, 11254144, 1129321, 0, -10725944, -556928, 0, 0, 792291, -1114582, -12310532, 11254138, -1040935, -12823993, 1598589, 0, -542201, -12853453, -43467, 1026196, -12310526, 726, 10740683, 14733, 0, 1613316, 10711211]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked128 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 268443657 537926166) s p q) : False :=
  direct _ 5 5 0 0 [-225574561, 0, 0, 553105015, 0, -4211947391, -432652435, 1770769340, 825145454, 0, 2567954251, 0, 0, -534616976, 491308630, -2138450654, 2898642191, 1375110233, -1705798173, -1455411953, 0, -701535388, -2694730405, 2135301770, -2116805129, -741694850, 1251500167, 46, 8648, 0, 3148838, 945606636]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked129 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 268443657 537956502) s p q) : False :=
  direct _ 5 5 0 0 [503984, 0, 0, 1857261, 0, -4, -4406698, 0, 4740527, 3387234, -3046892, -4054876, 0, -2367515, -7448109, 0, 11500, 2701591, 2367778, -5408671, 0, 4735026, -1365287, 2033439, -6088837, 662145, 6762458, 12, 522, 0, 5481, 2038932]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked130 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 268443657 537956742) s p q) : False :=
  direct _ 4 4 0 0 [-694871, 0, 0, -4676447, 1389712, -5257268, 6647010, 0, 0, -5332328, 9276374, 5408818, 0, 4018351, 15998394, 0, 9426434, -10816116, -13368990, 13445500, 0, -9426414, -10741096, 6646970, 16148414, -13445520, -12130838, 30, 755, 0, 75010, 6722010]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked131 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 268443657 537958422) s p q) : False :=
  direct _ 5 5 112 0 [-159794151023, 0, 0, 212266020292, 0, -523104228118, -432489329084, 163772811023, 216244680236, 378431785347, 203515926072, 0, 0, -54064780617, -222616262796, 0, 639176635536, 100172272846, 58843483273, -475418266857, 0, -55643249677, -373645877311, 367288705595, -478604089609, -108115119002, 209887508632, 31416, 7236908, 0, 6357140216, 373645877227]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked132 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 268443657 537958662) s p q) : False :=
  direct _ 4 4 0 0 [-785413, 0, 0, -25510313, -15505134, -36984500, 38555326, 31009236, 0, -15401252, 35413674, 0, 0, 24724639, 74071328, 0, 43267804, -9424944, -57098218, 49551606, 0, -27968880, -89575430, 18440564, 24826184, -64850530, -3243980, 12, 261, 0, 102328, 18542904]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked133 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 268443657 538022022) s p q) : False :=
  direct _ 4 4 0 0 [-631464, 0, 0, 1243597, -3674742, -3674742, 4937670, 0, -3687624, -11125374, 2424704, 6213472, 0, 4325211, 7387498, 0, 0, -2525852, -6187708, 2500724, 0, -4975680, 1224914, 1224914, 13651222, -50896, -9913346, 4, 322, 0, 25124, 1250042]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked134 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 268443657 538023942) s p q) : False :=
  direct _ 4 4 0 0 [-635920, 0, 0, -1304202, 618842, -3195230, 4467070, -1174384, -1271832, -7693584, 3099214, 0, 0, 1939760, 7630292, 0, 0, 555534, -7042026, 3291970, 0, -128748, -7074750, 2510948, 7138042, -2607688, -3259246, 8, 362, 0, 64008, 2574964]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked135 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 268443657 538447926) s p q) : False :=
  direct _ 6 6 0 0 [-448685219, 0, 0, -619207436, 0, 0, -340444135, 1579457038, 2228305483, 3868845352, -2816671368, -1485138306, 0, -2089223975, -2445387908, 3156517486, 1269254169, -1485736337, 3496961635, 0, 0, -2321425927, 525486735, -3157115517, -2383109029, -433564579, 1702220731, 14, 1127, 0, 598017, 216482154]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked136 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 268443657 538448166) s p q) : False :=
  direct _ 4 4 0 0 [804719, 0, 0, -26401, 4722730, 0, 3113292, -2958266, 0, -9290454, 6180562, 6279366, 0, 779173, 6127760, -9396058, 1609458, -3162674, -12509330, 0, 0, 3065580, -7892224, 9293834, 12453108, -7837712, -6226564, 20, 855, 0, 102204, 7784910]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked137 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 268443657 538448406) s p q) : False :=
  direct _ 5 5 0 0 [-122804988826, 0, 0, 93943636631, 0, -802207902000, -196724210328, 405817572109, 295086050128, 0, 573090125416, -384021179090, 0, -45058135160, 154903402506, -376956219914, 643181449227, 110140685449, -180232009260, 0, 0, -315701301789, -757445184943, 376365914762, -327480147764, -217339461989, -65968273544, 326, 265853, 0, 590304826, 667328914623]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked138 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 268443657 538448646) s p q) : False :=
  direct _ 4 4 24 0 [-4377180, 0, 0, -116807, 8542428, 8812662, -58278, -4096011, 0, 0, -8860226, 503600, 0, -4329616, -9035314, 8589998, 4388133, -4493763, 8648518, 0, 0, -4599847, 4588897, -8918746, 211472, -4282049, -328512, 242, 5478, 0, 328506, 4106961]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked139 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 268443657 538480662) s p q) : False :=
  direct _ 5 5 0 0 [-90554098, 0, 0, 351938686, 0, -724109264, -342148316, 281942052, 744341148, 241642084, 160714548, -1106234012, 0, -181109218, -181272004, 0, 161201892, 723947492, 261548396, 0, 0, 80276384, -442818364, 80438156, -965589584, 482469216, 543164868, 8, 1022, 0, 161764, 80599928]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked140 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 268443657 538480902) s p q) : False :=
  direct _ 4 4 0 0 [19775, 0, 0, -39643, -39676, -38351, -1199, 81934, 0, 42136, 35705, -64, 0, 19837, 35767, 0, 41059, -42132, -36964, 0, 0, -43581, -78025, 36902, -1513, -39610, 2, 1509, 31, 0, 1261, 39672]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked141 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 268443657 538513446) s p q) : False :=
  direct _ 7 7 4 0 [0, 0, 0, 7817588, -3355530, 0, -3355530, -12087598, -5597444, -25893932, 19012538, 3547572, 0, 7824865, 21239896, -15848989, 0, 13415031, -12493396, 0, 0, 14535988, -5796768, 15656945, 12478838, 12294074, -19190024, 63, 7278, 0, 191981, 3348378]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked142 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 268443657 538513926) s p q) : False :=
  direct _ 5 5 44 0 [0, 0, 0, -2179615, 53024934, 1349607, -1349607, 5139507, 57854894, 0, -2414538, 8928523, 0, 260247, -61668781, -2155197, 0, -57619518, -805148, 0, 0, -60034498, 3504340, -3764587, 2414538, -55204538, -5114636, 442, 24871, 0, 5919342, 51390651]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked143 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 268443657 538546182) s p q) : False :=
  direct _ 5 5 8 0 [0, 0, 0, 14768256, -28083900, -28669990, 28669990, -58503668, -28678232, -146288298, 56448408, 60303296, 0, 43595153, 85704402, 0, 0, 27770094, -58223150, 0, 0, 28067260, 883166, 28967156, 118518122, 27472928, -117329466, 82, 8324, 0, 586004, 29553242]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked144 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 268443657 1611141174) s p q) : False :=
  direct _ 6 6 0 0 [-3344900, 0, 0, 3304215, 0, 0, -5670119, -10972453, 9669129, 7057549, -2978789, -9668589, 0, -3345440, -558, 8648350, 4732330, -1098, 10035240, 0, -5750913, -4366219, 5302892, 1385792, -7058089, -367209, 18, 1638, 40955, 0, 0, 10035780]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked145 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 268443657 1611141414) s p q) : False :=
  direct _ 4 4 0 0 [41646, 0, 0, -123701, 289001, 0, -38851, 203055, 0, 38898, -36189, 205662, 0, 41693, -241855, -166815, 83476, -241808, -166721, 0, -44441, -36236, -250201, 250013, 202726, -289048, 4, 184, 1421, 0, 0, 83382]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked146 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 268443657 1611173910) s p q) : False :=
  direct _ 7 7 16 0 [-30467858, 0, 0, -441072176, 0, 881644467, -516999735, 273741348, -456048298, 577935467, -820708735, 1124902212, 0, 0, -668854235, 0, 182822572, -1337708157, 60936045, 0, 212305402, -273741348, -121886848, 243758288, 759757282, -1246789381, 321, 15408, 250111, 0, 0, 121886848]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked147 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 268443657 1611239430) s p q) : False :=
  direct _ 7 7 12 0 [0, 0, 0, -3273, 16382, 3832, 3373, -20309, 16378, 3824, 3365, -20293, 0, 0, 3369, 0, 0, 93, 552, 0, -23587, 95, 558, 19662, -23567, 91, 546, 19650, 3276, 0, 0, 19656]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked148 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 2415919113 1610649750) s p q) : False :=
  direct _ 5 5 0 0 [-2570606, 0, 0, 387419, 0, -436489, -436734, 0, 4269250, 2183439, 2183194, -5142732, 0, 873475, 873230, 0, 2621189, 1309971, 1310216, -874743, 773318, -1746453, -1746698, -1646800, -3494671, 7, 252, 1261, 49322, 0, 0, 3007347]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked149 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 2415919113 1610649990) s p q) : False :=
  direct _ 4 4 0 0 [-8564093, 0, 0, 5903229, 3935238, 1274363, 19902605, 0, 0, -11919281, 6708961, -6596834, 0, -5322459, 13305783, 0, 6596810, 18628243, 1, -9258406, -7984020, 2661584, 2661584, -11918586, -6709658, 12, 12, 696, 56412, 0, 0, 7926912]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked150 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 2415919113 1610715270) s p q) : False :=
  direct _ 4 4 72 0 [-209994396960, 0, 0, -2218511160, 35363669738, 141485562227, 141484951577, 0, 243169198028, 212213525277, 212212914627, -420018748278, 0, 176849543752, 176848933102, 0, 0, 35363988041, 35364598691, 106091632806, 101654610450, -70727651263, -70727651263, -278504160718, -247606844012, 6498, 617148, 29330694, 2218511169, 0, 0, 156933915219]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked151 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 2415919113 1611239430) s p q) (gap : Tripart p q) : False := by
  have z := separated (occupancy 2415919113 1611239430) 4 4 0 0 [-3105, 0, 0, -621, 2485, 3751, 3731, -6241, 2609, 3751, 3731, -6365, 0, 3751, 3731, 0, 0, 5, 25, 0, -3757, 5, 25, 1, -3881, 5, 25, 125, 621, 0, 0, 3105]
    apart3 (by decide +kernel) s p q h
  rw [checkGap p q gap] at z
  contradiction

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked152 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 2415919113 1611694470) s p q) : False :=
  direct _ 4 4 0 0 [-358806, 0, 0, 261988, 182072, 364594, 364594, 0, 0, -176722, -176722, -170958, -193648, -5776, -5776, 0, 170934, 370382, 370382, -359244, 0, 188298, 188298, -546678, -194086, 12, 12, 426, 11564, 0, 0, 264663]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked153 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 2415919113 1611696150) s p q) : False :=
  direct _ 5 5 88 0 [-16269267872, 0, 0, 17666862526, 0, -14693102430, -14693102518, -8742696256, 19425967219, 11897939478, 11897939478, 0, -4732877923, -7528040875, -7528040963, 0, 30963813337, 13475561067, 13475561067, -32541461260, 0, 1577634789, 1577634701, 2795176152, -25376399727, 13134, 13222, 2899182, 181496271, 0, 0, 16269267861]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked154 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 2415919113 1611761670) s p q) : False :=
  direct _ 4 4 0 0 [-115828, 0, 0, 115834, 306454, 82254, 82254, -470974, 157046, 1, 321571, 0, -239306, -157051, 164519, 0, 0, 164519, -157051, -157058, 0, 321571, 1, 74798, -164702, 6, 6, 182, 3822, 0, 0, 78432]
    (by decide +kernel) s p q h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked155 (s : N → ℤ) (p q : N)
    (h : Model4 (occupancy 2415919113 1612218630) s p q) : False :=
  direct _ 4 4 8 0 [-2844507, 0, 0, 1309787, 5540347, 148676, 148676, -2768253, 0, -2772175, -2772965, 2920770, -148677, -2772176, -2772966, 0, 2920766, 79, 869, 0, 0, 82, 872, -148673, 2767300, -2920769, -2920769, 4796, 76736, 0, 0, 1457986]
    (by decide +kernel) s p q h

private abbrev rare11 := occupancy 105 16942230

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem ends11 (s : N → ℤ) (p q : N)
    (h : Model4 rare11 s p q) (gap : Tripart p q) :
    (p = 25 ∧ q = 20) ∨ (p = 20 ∧ q = 25) := by
  have e := separated rare11 8 8 0 0 [79386, 0, 0, 156762, 0, -1883, 156762, 0, -483606, 158530, 0, 634592, -317302, 162296, 321298, 0, 1091062, 0, -472054, 162550, 313282, -777792, -313282, 468034, 0, -313282, -940330, -472054, 12, 242, 3778, 928524]
    (fun l t => apart3 l t || (l == 25 && t == 20) || (l == 20 && t == 25))
    (by decide +kernel) s p q h
  simpa only [checkGap p q gap, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] using e

private abbrev rare70 := occupancy 2105353 537073702

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem ends70 (s : N → ℤ) (p q : N)
    (h : Model4 rare70 s p q) (gap : Tripart p q) :
    (p = 15 ∧ q = 26) ∨ (p = 26 ∧ q = 15) := by
  have e := separated rare70 4 4 0 0 [156946, 0, 0, 30034, 3880150, 0, -122390, 496350, 4194070, -3889222, -378482, 0, 0, -32302, -4505694, 66858, 0, 0, 251570, 189234, -191502, -1910048, 129194, -500886, -240258, -4129466, -66858, 14, 2254, 0, 434014, 4007090]
    (fun l t => apart3 l t || (l == 15 && t == 26) || (l == 26 && t == 15))
    (by decide +kernel) s p q h
  simpa only [checkGap p q gap, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] using e

private theorem checked70 (s : N → ℤ) (p q : N)
    (h : Model4 rare70 s p q) (gap : Tripart p q) (hp : s p ≠ -1) : False := by
  rcases ends70 s p q h gap with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have eq := combine rare70 15 15 56 0 [-1, 0, 0, -3, -30, 0, -30, 36, 10, 16, 8, 0, 0, 3, -8, 22, 0, 0, 18, 10, 32, -2, 2, -22, -32, -16, 6, 0, 0, 0, 0, 0]
      (by decide +kernel) s 15 26 h
    change 56 * s 15 + 0 * s 15 = -2 * ((22 : ℤ) + (6 : ℤ)) at eq
    omega
  · have eq := combine rare70 26 26 56 0 [17, 0, 0, -5, 6, 0, 6, 4, -2, -48, -24, 0, 0, 5, -32, 18, 0, 0, 30, -2, -40, 6, 22, -18, 40, -8, 10, 0, 0, 0, 0, 0]
      (by decide +kernel) s 26 15 h
    change 56 * s 26 + 0 * s 26 = -2 * ((10 : ℤ) + (18 : ℤ)) at eq
    omega

private def cuts (i j : N) (c : ℤ) (w : List ℤ) : Bool :=
  rare11 i == 1 && rare11 j == 1 && c != 0 && wtAt w 25 + wtAt w 20 == 0 &&
  valid rare11 i j c c w

private def apart (s : N → ℤ) (i j : N) : Prop :=
  rare11 i ≠ 2 ∧ rare11 j ≠ 2 ∧ s i ≠ s j

private theorem cutSound (i j : N) (c : ℤ) (w : List ℤ) (ok : cuts i j c w)
    (s : N → ℤ) (p q : N) (h : Model4 rare11 s p q) (gap : Tripart p q) :
    apart s i j := by
  have forced := ends11 s p q h gap
  simp only [cuts,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨hi,hj⟩,nz⟩,same⟩,eq⟩ := ok
  have sum := combine _ _ _ _ _ _ eq s p q h
  have weight : wtAt w p + wtAt w q = 0 := by
    rcases forced with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact same
    · rw [Int.add_comm]; exact same
  rw [weight,Int.mul_zero] at sum
  have spin := h.2.2.2.1 i
  rw [if_pos hi] at spin
  refine ⟨by omega,by omega,?_⟩
  intro e
  rw [←e] at sum
  rcases spin with t|t <;> rw [t] at sum <;> simp only [Int.mul_neg, Int.mul_one] at sum <;> omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked11 (s : N → ℤ) (p q : N)
    (h : Model4 rare11 s p q) (gap : Tripart p q) (link : Linked rare11 s) : False := by
  let pairs : List (N × N) := [(9, 11), (12, 14), (16, 18), (20, 22), (21, 23), (25, 27), (28, 30), (29, 31)]
  have cover : ∀ i j : N, i.val ^^^ j.val = 2 → rare11 i ≠ 0 → rare11 j ≠ 0 →
      (i,j) ∈ pairs ∨ (j,i) ∈ pairs := by decide +kernel
  have off : ∀ i j : N, (i,j) ∈ pairs → apart s i j := by
    intro i j t
    simp only [pairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at t
    rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact cutSound _ _ 6 [-1, 0, 0, 1, 0, 3, -2, 0, 24, -2, 0, -14, 4, -8, -16, 0, -8, 0, 6, -8, -4, 4, 4, -6, 0, 4, 12, 6, 0, 0, 0, 0] (by decide +kernel) s p q h gap
    · exact cutSound _ _ 6 [2, 0, 0, 1, 0, 0, 4, 0, -6, -2, 0, 4, -2, 4, 8, 0, 4, 0, -6, 4, 2, -2, -2, 0, 0, -2, -6, 0, 0, 0, 0, 0] (by decide +kernel) s p q h gap
    · exact cutSound _ _ 6 [1, 0, 0, -1, 0, 3, -1, 0, 18, -4, 0, -16, 2, -4, -14, 0, -4, 0, 6, -4, -2, 2, 2, -6, 0, 2, 12, 6, 0, 0, 0, 0] (by decide +kernel) s p q h gap
    · exact cutSound _ _ 2 [1, 0, 0, 1, 0, -1, 1, 0, -10, 0, 0, 8, -2, 4, 6, 0, 4, 0, -4, 2, 2, -2, 0, 2, 0, -2, -6, -2, 0, 0, 0, 0] (by decide +kernel) s p q h gap
    · exact cutSound _ _ 12 [-1, 0, 0, -2, 0, 6, -2, 0, 30, -2, 0, -20, 4, -14, -16, 0, -14, 0, 6, -2, -4, 10, 4, -6, 0, 4, 12, 6, 0, 0, 0, 0] (by decide +kernel) s p q h gap
    · exact cutSound _ _ 12 [-1, 0, 0, -2, 0, -6, 4, 0, -30, 10, 0, 28, -8, 10, 20, 0, 10, 0, -6, 10, 8, -2, -8, 6, 0, -8, -12, -6, 0, 0, 0, 0] (by decide +kernel) s p q h gap
    · exact cutSound _ _ 12 [-7, 0, 0, -2, 0, 0, -8, 0, 30, -2, 0, -20, 16, -14, -16, 0, -14, 0, 18, -14, -4, 10, 4, -6, 0, 4, 24, 6, 0, 0, 0, 0] (by decide +kernel) s p q h gap
    · exact cutSound _ _ 6 [1, 0, 0, -1, 0, 0, -1, 0, 6, -4, 0, -10, 2, 2, -8, 0, -4, 0, 0, -4, -2, 2, 2, 0, 0, 2, 6, 6, 0, 0, 0, 0] (by decide +kernel) s p q h gap
  obtain ⟨i,j,t,h1,h2,d⟩ := link
  rcases cover i j t h1 h2 with l|l
  · obtain ⟨a,b,g⟩ := off i j l
    exact d.elim a (fun f => f.elim b g)
  · obtain ⟨b,a,g⟩ := off j i l
    exact d.elim a (fun f => f.elim b (Ne.symm g))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem noModel4 (D H : Nat) (h : (D,H) ∈ labels4) (s : N → ℤ) (p q : N)
    (hM : Model4 (occupancy D H) s p q)
    (hL : Linked (occupancy D H) s)
    (hT : Tripart p q) (hp : s p ≠ -1) : False := by
  simp only [labels4,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
  · exact checked11 s p q hM hT hL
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
  · exact checked63 s p q hM hT
  · exact checked64 s p q hM
  · exact checked65 s p q hM
  · exact checked66 s p q hM
  · exact checked67 s p q hM
  · exact checked68 s p q hM
  · exact checked69 s p q hM hT
  · exact checked70 s p q hM hT hp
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
  · exact checked86 s p q hM
  · exact checked87 s p q hM
  · exact checked88 s p q hM
  · exact checked89 s p q hM
  · exact checked90 s p q hM
  · exact checked91 s p q hM
  · exact checked92 s p q hM
  · exact checked93 s p q hM
  · exact checked94 s p q hM
  · exact checked95 s p q hM
  · exact checked96 s p q hM
  · exact checked97 s p q hM
  · exact checked98 s p q hM
  · exact checked99 s p q hM
  · exact checked100 s p q hM
  · exact checked101 s p q hM
  · exact checked102 s p q hM
  · exact checked103 s p q hM
  · exact checked104 s p q hM
  · exact checked105 s p q hM
  · exact checked106 s p q hM
  · exact checked107 s p q hM
  · exact checked108 s p q hM
  · exact checked109 s p q hM
  · exact checked110 s p q hM
  · exact checked111 s p q hM
  · exact checked112 s p q hM
  · exact checked113 s p q hM
  · exact checked114 s p q hM
  · exact checked115 s p q hM
  · exact checked116 s p q hM
  · exact checked117 s p q hM
  · exact checked118 s p q hM
  · exact checked119 s p q hM
  · exact checked120 s p q hM
  · exact checked121 s p q hM
  · exact checked122 s p q hM
  · exact checked123 s p q hM
  · exact checked124 s p q hM
  · exact checked125 s p q hM
  · exact checked126 s p q hM
  · exact checked127 s p q hM
  · exact checked128 s p q hM
  · exact checked129 s p q hM
  · exact checked130 s p q hM
  · exact checked131 s p q hM
  · exact checked132 s p q hM
  · exact checked133 s p q hM
  · exact checked134 s p q hM
  · exact checked135 s p q hM
  · exact checked136 s p q hM
  · exact checked137 s p q hM
  · exact checked138 s p q hM
  · exact checked139 s p q hM
  · exact checked140 s p q hM
  · exact checked141 s p q hM
  · exact checked142 s p q hM
  · exact checked143 s p q hM
  · exact checked144 s p q hM
  · exact checked145 s p q hM
  · exact checked146 s p q hM
  · exact checked147 s p q hM
  · exact checked148 s p q hM
  · exact checked149 s p q hM
  · exact checked150 s p q hM
  · exact checked151 s p q hM hT
  · exact checked152 s p q hM
  · exact checked153 s p q hM
  · exact checked154 s p q hM
  · exact checked155 s p q hM

end Q6TwoAxis
end

namespace Q6TwoAxis

theorem exact4 (x : X) (hx : ordered x) (D : Nat)
    (hd : D ∈ charts4) (E : N ≃ W)
    (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (db : ∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1)
    (shape : Area.Shape4 D (fun i => hole x (E i))) :
    ∃ H, (D,H) ∈ labels4 ∧ ∃ G : N ≃ W,
      (∀ i j, near i j = true ↔ edge (G i) (G j)) ∧
      ∀ i, occupancy D H i = mass x (G i) := by
  have rows : ∃ l ∈ family4 D, ∀ i, i ∈ l ↔ hole x (E i) = 1 := by
    simp only [charts4,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Area.case105 _ shape
    · exact Area.case32790 _ shape
    · exact Area.case16777238 _ shape
    · exact Area.case134217750 _ shape
    · exact Area.case24585 _ shape
    · exact Area.case2105353 _ shape
    · exact Area.case268443657 _ shape
    · exact Area.case2415919113 _ shape
  obtain ⟨l,h,inl⟩ := rows
  obtain ⟨H,hl,F,adj,fix,hit⟩ := reduce4 D hd l h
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
theorem complete : AxisPack.H4 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,hx,ht,orig,en,step,_,_,total,colors,need,free⟩ := projected4strong bad
  have cap (c : Bool) : (∑ y, if color y = c then hole x y else 0) ≤ 4 := (colors c).le
  obtain ⟨E,hE,D,hd,db⟩ := portChart4 x hx ht cap need free
  have shape := Area.fromPath4 x hx total cap need E hE D db
  obtain ⟨H,hl,G,hG,hm⟩ := exact4 x hx D hd E hE db shape
  obtain ⟨s,p,r,model,three,hp,linked⟩ := model4_strong x hx ht orig en step _ G hG hm
  exact noModel4 D H hl s p r model linked three hp

end ProofAxis4

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1.H1 :=
  AxisPack.main ProofAxis1.complete ProofAxis2.complete ProofAxis3.complete ProofAxis4.complete
