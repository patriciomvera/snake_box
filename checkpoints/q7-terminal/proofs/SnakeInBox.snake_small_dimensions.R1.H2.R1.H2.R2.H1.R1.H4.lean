import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1
import Mathlib

/- A pair of separated induced paths with 27 edges occupies 29 vertices.
   Project along a least-used coordinate. Neighbor incidence and color
   capacities leave six port charts. Certified isometries normalize the
   hole sets to 46 shapes. Signed degree equations and endpoint constraints
   exclude each shape. This argument does not require a prescribed prefix. -/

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

end FiveWordBridge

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
namespace Q6TwoAxis.Pair27

abbrev Word := Fin 6 → Bool
abbrev X := Fin 29 → Word

def edge6 (x y : Word) := ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

def seq (u : Nat) (i j : Fin 29) :=
  (i.val + 1 = j.val ∧ i.val ≠ u) ∨ (j.val + 1 = i.val ∧ j.val ≠ u)

def ordered (u : Nat) (x : X) :=
  Function.Injective x ∧ ∀ i j, edge6 (x i) (x j) ↔ seq u i j

def q (x : X) (i : Fin 29) : W := fun a => x i a.succ
def wt (x : X) (i : Fin 29) : ℤ := if x i 0 then -1 else 1

def last (u : Nat) (i : Fin 29) : ℤ :=
  (if i = 0 then 1 else 0) + (if i.val = u then 1 else 0) +
  (if i.val = u+1 then 1 else 0) + (if i = 28 then 1 else 0)

def push (x : X) (f : Fin 29 → ℤ) (v : W) : ℤ :=
  ∑ i, if q x i = v then f i else 0

def mass (x : X) := push x (fun _ => 1)
def spin (x : X) := push x (wt x)
def occ (x : X) (v : W) : ℤ := if ∃ i, q x i = v then 1 else 0
def hole (x : X) (v : W) : ℤ := 1 - occ x v
def doubl (x : X) (v : W) : ℤ := mass x v - occ x v

def flips (u : Nat) (x : X) (a : Fin 6) : ℤ :=
  ∑ i : Fin 28, if i.val ≠ u ∧ x i.castSucc a ≠ x i.succ a then 1 else 0
def count (u : Nat) (x : X) : ℤ := flips u x 0

end Q6TwoAxis.Pair27
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair27

theorem adjPush (x : X) (f : Fin 29 → ℤ) (u : W) :
    A (push x f) u = ∑ i, if edge u (q x i) then f i else 0 := by
  unfold A push
  calc
    _ = ∑ v, ∑ i, if q x i = v then (if edge u v then f i else 0) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro v _
      by_cases h : edge u v <;> simp [h]
    _ = _ := by rw [Finset.sum_comm]; simp

theorem adj (u : Nat) (x : X) (hx : ordered u x) (i j : Fin 29) :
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

theorem degree (u : Nat) (hu : 14 ≤ u ∧ u ≤ 27) (i : Fin 29) :
    (∑ j, if seq u i j then (1 : ℤ) else 0) = 2 - last u i := by
  have prev : (∑ j : Fin 29, if j.val+1=i.val ∧ j.val ≠ u then (1:ℤ) else 0) =
      if i = 0 ∨ i.val = u+1 then 0 else 1 := by
    by_cases z : i = 0 ∨ i.val = u+1
    · have no (j : Fin 29) : ¬(j.val+1=i.val ∧ j.val ≠ u) := by omega
      rw [if_pos z]; simp [no]
    · let p : Fin 29 := ⟨i.val-1,by omega⟩
      have e (j : Fin 29) : j.val+1=i.val ∧ j.val ≠ u ↔ j=p := by
        rw [Fin.ext_iff]; dsimp [p]; omega
      rw [if_neg z]; simp only [e,Fintype.sum_ite_eq']
  have next : (∑ j : Fin 29, if i.val+1=j.val ∧ i.val ≠ u then (1:ℤ) else 0) =
      if i = 28 ∨ i.val = u then 0 else 1 := by
    by_cases z : i = 28 ∨ i.val = u
    · have no (j : Fin 29) : ¬(i.val+1=j.val ∧ i.val ≠ u) := by omega
      rw [if_pos z]; simp [no]
    · let p : Fin 29 := ⟨i.val+1,by omega⟩
      have e (j : Fin 29) : i.val+1=j.val ∧ i.val ≠ u ↔ j=p := by
        rw [Fin.ext_iff]; dsimp [p]; omega
      rw [if_neg z]; simp only [e,Fintype.sum_ite_eq']
  have split (j : Fin 29) : (if seq u i j then (1:ℤ) else 0) =
      (if i.val+1=j.val ∧ i.val ≠ u then 1 else 0) +
      (if j.val+1=i.val ∧ j.val ≠ u then 1 else 0) := by
    unfold seq
    split <;> split <;> split <;> omega
  simp only [split,Finset.sum_add_distrib,prev,next]
  unfold last
  split <;> split <;> split <;> split <;> try omega

theorem atMostTwo (u : Nat) (x : X) (hx : ordered u x) (i j : Fin 29) (e : q x i = q x j) :
    i = j ∨ seq u i j := by
  by_cases z : x i 0 = x j 0
  · exact .inl (hx.1 (funext fun k => Fin.cases z (fun t => congrFun e t) k))
  · exact .inr ((adj u x hx i j).mpr (.inr ⟨z,e⟩))

theorem crossing (u : Nat) (x : X) (hx : ordered u x) (i : Fin 28) :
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
  by_cases two : ∃ i : Fin 28, q x i.castSucc = v ∧ q x i.succ = v
  · right; right
    obtain ⟨i,hi,hj⟩ := two
    have sites (j : Fin 29) : q x j = v ↔ j = i.castSucc ∨ j = i.succ := by
      constructor
      · intro h
        have l := atMostTwo u x hx j i.castSucc (h.trans hi.symm)
        have r := atMostTwo u x hx j i.succ (h.trans hj.symm)
        unfold seq at l r
        have c : i.castSucc.val + 1 = i.succ.val := rfl
        omega
      · rintro (rfl|rfl) <;> assumption
    have pushTwo (f : Fin 29 → ℤ) : push x f v = f i.castSucc + f i.succ := by
      unfold push
      have eq (j : Fin 29) : (if q x j = v then f j else 0) =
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
  have notBoth (i : Fin 28) : ¬ (q x i.castSucc = v ∧ q x i.succ = v) := fun t => two ⟨_,t⟩
  by_cases yes : ∃ i, q x i = v
  · right; left
    obtain ⟨i,hi⟩ := yes
    have unique (j) : q x j = v ↔ j=i := by
      refine ⟨?_, fun h => h.symm ▸ hi⟩
      intro h
      rcases atMostTwo u x hx j i (h.trans hi.symm) with eq | e | e
      · exact eq
      · let k : Fin 28 := ⟨j.val,by omega⟩
        have a : k.castSucc = j := Fin.ext rfl
        have b : k.succ = i := Fin.ext e.1
        exact False.elim (notBoth k (by rw [a,b]; exact ⟨h,hi⟩))
      · let k : Fin 28 := ⟨i.val,by omega⟩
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

end Q6TwoAxis.Pair27
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair27

theorem dblSteps (u : Nat) (x : X) (hx : ordered u x) (v : W) :
    doubl x v = ∑ i : Fin 28, if q x i.castSucc = v ∧ q x i.succ = v then 1 else 0 := by
  by_cases two : ∃ i : Fin 28, q x i.castSucc = v ∧ q x i.succ = v
  · obtain ⟨i,hi,hj⟩ := two
    have sites (j : Fin 29) : q x j = v ↔ j = i.castSucc ∨ j = i.succ := by
      constructor
      · intro h
        have l := atMostTwo u x hx j i.castSucc (h.trans hi.symm)
        have r := atMostTwo u x hx j i.succ (h.trans hj.symm)
        unfold seq at l r
        have c : i.castSucc.val + 1 = i.succ.val := rfl
        omega
      · rintro (rfl|rfl) <;> assumption
    have pushTwo (f : Fin 29 → ℤ) : push x f v = f i.castSucc + f i.succ := by
      unfold push
      have eq (j : Fin 29) : (if q x j = v then f j else 0) =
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

    have row (j : Fin 28) : q x j.castSucc = v ∧ q x j.succ = v ↔ j=i := by
      have a : i.castSucc.val = i.val := rfl
      have b : j.castSucc.val = j.val := rfl
      have c : i.succ.val = i.val + 1 := rfl
      have d : j.succ.val = j.val + 1 := rfl
      rw [sites,sites]; omega

    have me : mass x v = 2 := by unfold mass; rw [pushTwo]; rfl
    have oe : occ x v = 1 := if_pos ⟨_,hi⟩
    simp only [doubl,me,oe,row,Fintype.sum_ite_eq']
    decide
  have no (i : Fin 28) : ¬(q x i.castSucc = v ∧ q x i.succ = v) :=
    fun h => two ⟨i,h⟩
  have z : doubl x v = 0 := by
    have notBoth (i : Fin 28) : ¬ (q x i.castSucc = v ∧ q x i.succ = v) := fun t => two ⟨_,t⟩
    by_cases yes : ∃ i, q x i = v
    · obtain ⟨i,hi⟩ := yes
      have unique (j) : q x j = v ↔ j=i := by
        refine ⟨?_, fun h => h.symm ▸ hi⟩
        intro h
        rcases atMostTwo u x hx j i (h.trans hi.symm) with eq | e | e
        · exact eq
        · let k : Fin 28 := ⟨j.val,by omega⟩
          have a : k.castSucc = j := Fin.ext rfl
          have b : k.succ = i := Fin.ext e.1
          exact False.elim (notBoth k (by rw [a,b]; exact ⟨h,hi⟩))
        · let k : Fin 28 := ⟨i.val,by omega⟩
          have a : k.castSucc = i := Fin.ext rfl
          have b : k.succ = j := Fin.ext e.1
          exact False.elim (notBoth k (by rw [a,b]; exact ⟨hi,h⟩))

      have me : mass x v = 1 := by simp only [mass,push,unique,Fintype.sum_ite_eq']
      have oe : occ x v = 1 := if_pos ⟨_,hi⟩
      unfold doubl; rw [me,oe]; decide
    · have never (i) : q x i ≠ v := fun e => yes ⟨i,e⟩
      simp [doubl,mass,push,never,occ]
  simp [no,z]

def crossed (x : X) (i : Fin 28) : Prop := q x i.castSucc = q x i.succ

theorem sumDoubl (u : Nat) (x : X) (hx : ordered u x) (f : W → ℤ) :
    ∑ v, doubl x v * f v =
      ∑ i : Fin 28, if crossed x i then f (q x i.castSucc) else 0 := by
  have dist (v : W) : doubl x v * f v =
      ∑ i : Fin 28, if q x i.castSucc = v then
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

theorem sumPush (x : X) (g : Fin 29 → ℤ) (f : W → ℤ) :
    ∑ v, push x g v * f v = ∑ i, g i * f (q x i) := by
  simp only [push,Int.mul_comm (∑ _ : Fin 29, _),sumL,mul_ite,Int.mul_zero]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq,Int.mul_comm]

theorem massEq (x : X) (v : W) : mass x v = occ x v + doubl x v := by
  unfold doubl; omega

theorem total (u : Nat) (x : X) (hx : ordered u x) :
    (∑ v, doubl x v) = count u x ∧ (∑ v, hole x v) = 3 + count u x := by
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

theorem charge (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 27) (hx : ordered u x) :
    tone (q x 0) + tone (q x ⟨u,by omega⟩) + tone (q x ⟨u+1,by omega⟩) + tone (q x 28)
      = -2 * ∑ v, hole x v * tone v := by
  let j : Fin 28 := ⟨u,by omega⟩
  have alt (i : Fin 28) : tone (q x i.castSucc) + tone (q x i.succ) =
      2 * (if crossed x i then tone (q x i.castSucc) else 0) +
      if i = j then tone (q x i.castSucc) + tone (q x i.succ) else 0 := by
    by_cases h : i = j
    · subst i
      have no : ¬crossed x j := fun e => ((crossing u x hx j).mp e).1 rfl
      simp [no]
    · have ne : i.val ≠ u := fun e => h (Fin.ext e)
      rw [if_neg h]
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
  have b := finS (fun i : Fin 29 => tone (q x i))
  have c := finE (fun i : Fin 29 => tone (q x i))
  rw [show Fin.last 28 = 28 from rfl] at c
  have d := Finset.sum_congr (s₁ := Finset.univ) rfl (fun (i : Fin 28) _ => alt i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← sumL,Fintype.sum_ite_eq'] at d
  have e : 2 * (∑ i : Fin 29, tone (q x i)) =
      2 * (∑ i : Fin 28, if crossed x i then tone (q x i.castSucc) else 0) +
      (tone (q x j.castSucc) + tone (q x j.succ)) + tone (q x 0) + tone (q x 28) := by
    rw [← d, show ∀ n : ℤ, 2*n=n+n from fun n => by omega]
    refine (congrArg₂ (· + ·) b c).trans ?_
    exact (show ∀ a b c d : ℤ, (a+b)+(d+c)=c+b+a+d by intros; omega) _ _ _ _
  change tone (q x 0) + tone (q x j.castSucc) + tone (q x j.succ) + tone (q x 28) = _
  simp only [hole,Int.sub_mul,Int.one_mul,Finset.sum_sub_distrib,tonesSum]
  omega

end Q6TwoAxis.Pair27
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair27

theorem massNear (n : Nat) (x : X) (hn : 14 ≤ n ∧ n ≤ 27) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
    A (mass x) u ≤ 2 := by
  obtain ⟨a,h₁,h₂⟩ : ∃ a : Fin 28, q x a.castSucc = u ∧ q x a.succ = u := by
    by_contra h
    have z (a : Fin 28) : ¬(q x a.castSucc = u ∧ q x a.succ = u) := fun w => h ⟨a,w⟩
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
    (fun k : Fin 29 => (if edge u (q x k) then 1 else 0) +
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
  have pos (i : Fin 29) : 0 ≤ last n i := by unfold last; split <;> split <;> split <;> split <;> omega
  have gi := pos i
  have gj := pos j
  omega

theorem need3 (n : Nat) (x : X) (hn : 14 ≤ n ∧ n ≤ 27) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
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

theorem stepOfDouble (n : Nat) (x : X) (_hn : 14 ≤ n ∧ n ≤ 27) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
    ∃ a : Fin 28, q x a.castSucc = u ∧ q x a.succ = u := by
  by_contra h
  have no (a : Fin 28) : ¬(q x a.castSucc = u ∧ q x a.succ = u) :=
    fun w => h ⟨a,w⟩
  rw [dblSteps n x hx u] at hu; simp [no] at hu

theorem independent (n : Nat) (x : X) (hn : 14 ≤ n ∧ n ≤ 27) (hx : ordered n x) (u v : W)
    (hu : doubl x u = 1) (hv : doubl x v = 1) : ¬edge u v := by
  obtain ⟨a,ha,ha'⟩ := stepOfDouble n x hn hx u hu
  obtain ⟨b,hb,hb'⟩ := stepOfDouble n x hn hx v hv
  intro e
  have ne : u ≠ v := by
    rintro rfl
    obtain ⟨i,n,_⟩ := e
    exact n rfl
  have dis (i j : Fin 29) (h : q x i = u) (g : q x j = v) : i ≠ j :=
    fun eq => ne (h.symm.trans ((congrArg (q x) eq).trans g))
  have dis0 := dis _ _ ha hb
  have dis1 := dis _ _ ha hb'
  have dis2 := dis _ _ ha' hb
  have av : a.castSucc.val = a.val := rfl
  have au : a.succ.val = a.val + 1 := rfl
  have bv : b.castSucc.val = b.val := rfl
  have bu : b.succ.val = b.val + 1 := rfl
  have sides := ((crossing n x hx b).mp (hb.trans hb'.symm)).2
  have around (i : Fin 29) (h : q x i = u) : seq n i b.castSucc ∨ seq n i b.succ := by
    by_cases he : x i 0 = x b.castSucc 0
    · exact .inl ((adj n x hx _ _).mpr (.inl ⟨he,by rwa [h,hb]⟩))
    · have hh := (Bool.eq_not_iff.mpr he).trans (Bool.eq_not_iff.mpr sides.symm).symm
      exact .inr ((adj n x hx _ _).mpr (.inl ⟨hh,by rwa [h,hb']⟩))
  have s := around _ ha
  have t := around _ ha'
  unfold seq at s t
  omega

end Q6TwoAxis.Pair27
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair27

theorem colorEq (u : Nat) (x : X) (hx : ordered u x) (c : Bool) :
    2 * (∑ y, if color y = c then hole x y else 0) =
      3 + count u x + (if c then -1 else 1) * (∑ y, hole x y * tone y) := by
  have b (v : W) :
      2 * (if color v = c then hole x v else 0) =
      hole x v + (if c then -1 else 1) * (hole x v * tone v) := by
    unfold tone
    cases color v <;> cases c <;> simp <;> omega
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => b v)
  rw [← sumL, Finset.sum_add_distrib, ← sumL, (total u x hx).2] at eq
  exact eq

theorem toneBound (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 27) (hx : ordered u x) :
    -2 ≤ (∑ v, hole x v * tone v) ∧ (∑ v, hole x v * tone v) ≤ 2 := by
  have l (y : W) : -1 ≤ tone y ∧ tone y ≤ 1 := by unfold tone; split <;> omega
  have q0 := l (q x 0)
  have q1 := l (q x ⟨u,by omega⟩)
  have q2 := l (q x ⟨u+1,by omega⟩)
  have q3 := l (q x 28)
  have h := charge u x hu hx
  omega

theorem capBound (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 27) (hx : ordered u x)
    (hi : count u x ≤ 4) (c : Bool) :
    (∑ y, if color y = c then hole x y else 0) ≤ (if count u x ≤ 2 then 3 else 4) := by
  have b := toneBound u x hu hx
  have h := colorEq u x hx c
  cases c <;> simp only [Bool.false_eq_true,if_true,if_false,Int.neg_mul,Int.one_mul] at h <;>
    split <;> omega

theorem bounds (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 27) (hx : ordered u x)
    (hi : count u x ≤ 4) :
    (∀ y, 0 ≤ doubl x y ∧ doubl x y ≤ 1) ∧
    (∀ y, 0 ≤ hole x y ∧ hole x y ≤ 1) ∧
    (∑ y, doubl x y) = count u x ∧ (∑ y, hole x y) = 3 + count u x ∧
    (∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ (if count u x ≤ 2 then 3 else 4)) ∧
    (∀ y, doubl x y = 1 → 3 ≤ A (hole x) y) ∧
    (∀ y z, doubl x y = 1 → doubl x z = 1 → ¬edge y z) := by
  obtain ⟨d,h⟩ := total u x hx
  exact ⟨fun y => by have := columnTypes u x hx y; omega,
    fun y => by have := columnTypes u x hx y; unfold hole; omega,
    d,h,capBound u x hu hx hi,fun y e => (need3 u x hu hx y e).2,independent u x hu hx⟩

end Q6TwoAxis.Pair27
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair27

theorem allFlips (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 27) (hx : ordered u x) :
    (∑ i, flips u x i) = 27 := by
  have uniq (i : Fin 28) :
      (∑ a, if i.val ≠ u ∧ x i.castSucc a ≠ x i.succ a then (1:ℤ) else 0) =
      1 - (if (⟨u,by omega⟩ : Fin 28) = i then 1 else 0) := by
    by_cases h : i.val = u
    · simp [h,show (⟨u,by omega⟩ : Fin 28) = i from Fin.ext h.symm]
    obtain ⟨a,n,same⟩ := (hx.2 i.castSucc i.succ).mpr (.inl ⟨rfl,h⟩)
    have e (j : Fin 6) : (i.val ≠ u ∧ x i.castSucc j ≠ x i.succ j) ↔ a = j :=
      ⟨fun t => Classical.byContradiction (fun ne => t.2 (same j (Ne.symm ne))),
       fun d => ⟨h,d ▸ n⟩⟩
    have d : (⟨u,by omega⟩ : Fin 28) ≠ i := fun a => h (congrArg Fin.val a.symm)
    simp only [e,Fintype.sum_ite_eq,if_neg d,Int.sub_zero]
  unfold flips
  rw [Finset.sum_comm]
  simp only [uniq,Finset.sum_sub_distrib,Fintype.sum_ite_eq]
  simp

theorem positive (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 27) (hx : ordered u x)
    (cap : ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False) :
    1 ≤ count u x := by
  by_contra h
  let f (j : Fin 28) : ℤ := if j.val ≠ u ∧ x j.castSucc 0 ≠ x j.succ 0 then 1 else 0
  have top : ∑ j, f j ≤ ∑ _ : Fin 28, (0:ℤ) := by
    rw [Finset.sum_const_zero]
    change count u x ≤ 0
    omega
  have zero := sharpZ (fun _ : Fin 28 => 0) f (by intro i; unfold f; split <;> omega) top
  have fixed (n : Nat) (hn : n ≤ 14) : x ⟨n,by omega⟩ 0 = x 0 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let i : Fin 28 := ⟨n,by omega⟩
      have e : x i.castSucc 0 = x i.succ 0 := by
        by_contra d
        have z := zero i
        unfold f at z
        rw [if_pos ⟨show i.val ≠ u from by dsimp [i]; omega,d⟩] at z
        omega
      exact e.symm.trans (ih (by omega))
  let pos (i : Fin 15) : Fin 29 := ⟨i.val, by omega⟩
  let z := fun i => q x (pos i)
  have same (i j) : x (pos i) 0 = x (pos j) 0 :=
    (fixed i.val (by omega)).trans (fixed j.val (by omega)).symm
  apply cap z
  · intro i j e
    have t := hx.1 (show x (pos i) = x (pos j) from
      funext fun k => Fin.cases (same i j) (fun a => congrFun e a) k)
    exact Fin.ext (show (pos i).val = (pos j).val from congrArg Fin.val t)
  · intro i j
    have e := adj u x hx (pos i) (pos j)
    have f : seq u (pos i) (pos j) ↔ i.val+1=j.val ∨ j.val+1=i.val := by
      dsimp only [seq,pos]; omega
    rw [← f,e]
    simp [same i j,z]

theorem minimum (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 27) (hx : ordered u x)
    (cap : ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False) :
    ∃ y, ordered u y ∧ 1 ≤ count u y ∧ count u y ≤ 4 := by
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
  refine ⟨y,hy,positive u y hu hy cap,?_⟩
  have eq : count u y = flips u x a := by simp only [count,flips,y,p,Equiv.swap_apply_left]
  omega

end Q6TwoAxis.Pair27
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair27

theorem endSign (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 27)
    (h : count u x = 1 ∨ count u x = 3 ∨ count u x = 4) :
    wt x 0 * wt x ⟨u,by omega⟩ * wt x ⟨u+1,by omega⟩ * wt x 28 =
        if count u x = 4 then 1 else -1 := by
  let t : Fin 28 := ⟨u,by omega⟩
  let r (i : Fin 28) := if i.val ≠ u ∧ x i.castSucc 0 = true ∧ x i.succ 0 = false
    then (1:ℤ) else 0
  have step (i : Fin 28) :
      wt x i.castSucc - wt x i.succ =
        2 * (if i.val ≠ u ∧ x i.castSucc 0 ≠ x i.succ 0 then 1 else 0) -
        4 * r i + (if i = t then wt x i.castSucc - wt x i.succ else 0) := by
    by_cases e : i = t
    · subst i
      have l : t.val = u := rfl
      simp [r,l]
    have n : i.val ≠ u := fun q => e (Fin.ext q)
    cases a : x i.castSucc 0 <;> cases b : x i.succ 0 <;>
      simp [r,wt,e,n,a,b]
  have s := Finset.sum_congr (s₁ := Finset.univ) rfl (fun (i : Fin 28) _ => step i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← sumL,← sumL,Fintype.sum_ite_eq'] at s
  change _ = 2 * count u x - 4 * ∑ i, r i + _ at s
  have e := (finE (wt x)).symm.trans (finS (wt x))
  rw [show Fin.last 28 = 28 from rfl] at e
  have a : wt x 0 - wt x t.castSucc + wt x t.succ - wt x 28 =
      2 * count u x - 4 * ∑ i, r i := by omega
  have b (i : Fin 29) : wt x i = 1 ∨ wt x i = -1 := by unfold wt; split <;> simp
  change wt x 0 * wt x t.castSucc * wt x t.succ * wt x 28 = _
  rcases b 0 with w|w <;> rcases b t.castSucc with l|l <;>
    rcases b t.succ with j|j <;> rcases b 28 with d|d <;>
      rw [w,l,j,d] <;> split <;> omega

end Q6TwoAxis.Pair27
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair27

private theorem windowChange (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 27) (hx : ordered u x)
    (cap : ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False)
    (r : Nat) (hr : r + 14 ≤ u) :
    ∃ i : Fin 28, r ≤ i.val ∧ i.val < r+14 ∧ x i.castSucc 0 ≠ x i.succ 0 := by
  by_contra no
  have fixed (n : Nat) (hn : n ≤ 14) :
      x ⟨r+n,by omega⟩ 0 = x ⟨r,by omega⟩ 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let i : Fin 28 := ⟨r+n,by omega⟩
      have eq : x i.castSucc 0 = x i.succ 0 :=
        Classical.byContradiction (fun h => no ⟨i,by dsimp [i]; omega,by dsimp [i]; omega,h⟩)
      exact eq.symm.trans (ih (by omega))
  let pos (i : Fin 15) : Fin 29 := ⟨r + i.val, by omega⟩
  let z := fun i => q x (pos i)
  have same (i j) : x (pos i) 0 = x (pos j) 0 :=
    (fixed i.val (by omega)).trans (fixed j.val (by omega)).symm
  apply cap z
  · intro i j e
    have t := hx.1 (show x (pos i) = x (pos j) from
      funext fun k => Fin.cases (same i j) (fun a => congrFun e a) k)
    exact Fin.ext (Nat.add_left_cancel (show r + i.val = r + j.val from congrArg Fin.val t))
  · intro i j
    have e := adj u x hx (pos i) (pos j)
    have f : seq u (pos i) (pos j) ↔ i.val+1=j.val ∨ j.val+1=i.val := by
      dsimp only [seq,pos]; omega
    rw [← f,e]
    simp [same i j,z]

private theorem oneChange (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 27) (hx : ordered u x)
    (hk : count u x = 1)
    (cap : ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False) :
    ∃ a : Fin 28, a.val < 14 ∧ u ≤ a.val+14 ∧
      (∀ i : Fin 29, i.val ≤ a.val → x i 0 = x 0 0) ∧
      (∀ i : Fin 29, a.val < i.val → i.val ≤ u → x i 0 ≠ x 0 0) ∧
      (∀ i : Fin 29, u < i.val → x i 0 = x 28 0) := by
  obtain ⟨a,_,ha,diff⟩ := windowChange u x hu hx cap 0 (by omega)
  let f (i : Fin 28) := if i.val ≠ u ∧ x i.castSucc 0 ≠ x i.succ 0 then (1:ℤ) else 0
  have eq := sharpZ (fun i => if a = i then 1 else 0) f (by
    intro i
    by_cases e : a = i
    · subst i; unfold f; rw [if_pos rfl,if_pos ⟨by omega,diff⟩]
    · rw [if_neg e]; unfold f; split <;> omega) (by
      rw [Fintype.sum_ite_eq]; exact hk.le)
  have constant (i : Fin 28) (h : i.val ≠ u) (ne : a ≠ i) :
      x i.castSucc 0 = x i.succ 0 := by
    by_contra c
    have t := eq i
    unfold f at t
    rw [if_neg ne, if_pos ⟨h,c⟩] at t
    omega
  have interval (i j : Fin 29) (le : i.val ≤ j.val)
      (g : ∀ z : Fin 28, i.val ≤ z.val → z.val < j.val → z.val ≠ u ∧ a ≠ z) :
      x i 0 = x j 0 := by
    suffices gen : ∀ (n : Nat) (h : i.val+n ≤ j.val), x i 0 = x ⟨i.val+n,by omega⟩ 0 by
      have z := gen (j.val-i.val) (by omega)
      rwa [show (⟨i.val+(j.val-i.val),by omega⟩ : Fin 29) = j by apply Fin.ext; simp; omega] at z
    intro n
    induction n with
    | zero => intro h; rfl
    | succ n ih =>
      intro h
      let l : Fin 28 := ⟨i.val+n,by omega⟩
      obtain ⟨left,right⟩ := g l (by dsimp [l]; omega) (by dsimp [l]; omega)
      exact (ih (by omega)).trans (constant l left right)
  have f0 (i : Fin 29) (h : i.val ≤ a.val) : x i 0 = x 0 0 :=
    (interval 0 i (by omega) (by intros; constructor <;> omega)).symm
  have av : a.castSucc.val = a.val := rfl
  have bv : a.succ.val = a.val+1 := rfl
  refine ⟨a,ha,?_,f0,?_,?_⟩
  · obtain ⟨j,hj,lt,d⟩ := windowChange u x hu hx cap (u-14) (by omega)
    by_contra h
    exact d (constant j (by omega) (by omega))
  · intro i l r e
    have t := interval a.succ i (by omega) (by intros; constructor <;> omega)
    exact diff ((f0 a.castSucc av.le).trans (e.symm.trans t.symm))
  · intro i l
    exact interval i 28 (by omega) (by intros; constructor <;> omega)

private theorem margin (x : X) (r : Nat) (hr : r ≤ 15)
    (small : ∀ i : Fin 29, x i 0 ≠ x 28 0 → r ≤ i.val ∧ i.val < r+14) :
    1 ≤ wt x 28 * (∑ i, wt x i) := by
  let atPos (j : Fin 14) : Fin 29 := ⟨r+j.val, by omega⟩
  let mask (i : Fin 29) := ∑ j : Fin 14, if atPos j = i then (1:ℤ) else 0
  have mass14 : ∑ i, mask i = 14 := by
    unfold mask
    rw [Finset.sum_comm]
    simp
  have point (i : Fin 29) : 1 - 2 * mask i ≤ wt x 28 * wt x i := by
    by_cases h : x i 0 = x 28 0
    · have nz := monotoneZ (fun _ : Fin 14 => 0)
        (fun j => if atPos j = i then 1 else 0) (by intro j; split <;> omega)
      rw [Finset.sum_const_zero] at nz
      change 0 ≤ mask i at nz
      unfold wt; rw [h]; split <;> omega
    · obtain ⟨a,b⟩ := small i h
      let k : Fin 14 := ⟨i.val-r,by omega⟩
      have left : 1 ≤ mask i := by
        have bd := monotoneZ (fun j => if k = j then 1 else 0)
          (fun j => if atPos j = i then 1 else 0) (by
          intro j
          by_cases g : k = j
          · subst j
            have eq : atPos k = i := by apply Fin.ext; dsimp only [atPos,k]; omega
            rw [if_pos rfl,if_pos eq]
          · rw [if_neg g]; split <;> omega)
        rw [Fintype.sum_ite_eq] at bd
        exact bd
      unfold wt; split <;> split <;> omega
  have sum := monotoneZ _ _ point
  rw [Finset.sum_sub_distrib,← sumL,← sumL,mass14,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  omega

theorem mass_one (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 27) (hx : ordered u x)
    (hk : count u x = 1)
    (cap : ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False)
    (E : N ≃ W) :
    (wt x 0 + wt x ⟨u,by omega⟩ + wt x ⟨u+1,by omega⟩ + wt x 28) *
      (∑ z, spin x (E z)) > 0 := by
  obtain ⟨a,ha,b,front,back,trailing⟩ := oneChange u x hu hx hk cap
  have m : 1 ≤ wt x 28 * (∑ i, wt x i) := by
    by_cases e : x 0 0 = x 28 0
    · apply margin x (a.val+1) (by omega)
      intro i d
      have left : a.val < i.val := by
        by_contra l
        exact d ((front i (by omega)).trans e)
      have right : i.val ≤ u := by
        by_contra r
        exact d (trailing i (by omega))
      omega
    · apply margin x 0 (by omega)
      intro i d
      have right : i.val ≤ u := by
        by_contra r
        exact d (trailing i (by omega))
      have l : i.val ≤ a.val := by
        by_contra g
        have n := back i (by omega) right
        exact e ((Bool.eq_not_iff.mpr (Ne.symm n)).trans
          (Bool.eq_not_iff.mpr (Ne.symm d)).symm)
      omega
  have z := sumPush x (wt x) (fun _ => 1)
  simp only [Int.mul_one] at z
  have opp := back ⟨u,by omega⟩ (by simp; omega) (by simp)
  have same := trailing ⟨u+1,by omega⟩ (by simp)
  have s : wt x 0 + wt x ⟨u,by omega⟩ = 0 := by
    unfold wt
    rw [Bool.eq_not_iff.mpr opp]
    cases x 0 0 <;> decide
  have t : wt x ⟨u+1,by omega⟩ = wt x 28 := by unfold wt; rw [same]
  rw [s,t,zero_add,E.sum_comp,spin,z,Int.add_mul]
  omega

end Q6TwoAxis.Pair27
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair27
namespace Pigeon

def group (f : W → ℤ) (c : Bool) := ∑ y, if color y = c then f y else 0
theorem splitGroup (f : W → ℤ) (c : Bool) : group f c + group f (!c) = ∑ y, f y := by
  unfold group
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (by intro y _; cases c <;> cases color y <;> simp)

theorem point (f : W → ℤ) (fb : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (c : Bool) (pos : 1 ≤ group f c) : ∃ y, f y = 1 ∧ color y = c := by
  by_contra no
  have bad := monotoneZ (fun y => if color y = c then f y else 0) (fun _ => 0) (by
    intro y
    split
    next h =>
      have := fb y
      have : f y ≠ 1 := fun q => no ⟨y,q,h⟩
      omega
    next => omega)
  rw [Finset.sum_const_zero] at bad
  unfold group at pos
  omega

theorem other (f : W → ℤ) (fb : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (c : Bool) (u : W) (two : 2 ≤ group f c) :
    ∃ y, f y = 1 ∧ color y = c ∧ u ≠ y := by
  by_contra no
  have bad := monotoneZ (fun y => if color y = c then f y else 0)
    (fun y => if u = y then 1 else 0) (by
      intro y
      have := fb y
      by_cases same : u=y
      · rw [if_pos same]; split <;> omega
      rw [if_neg same]
      split
      next h =>
        have : f y ≠ 1 := fun q => no ⟨y,q,h,same⟩
        omega
      next => omega)
  rw [Fintype.sum_ite_eq] at bad
  unfold group at two
  omega

theorem bound (h : W → ℤ) (hb : ∀ y, 0 ≤ h y ∧ h y ≤ 1) (u : W) :
    A h u ≤ group h (!(color u)) := by
  refine monotoneZ _ _ ?_
  intro y
  by_cases e : edge u y
  · rw [if_pos e,if_pos (oddStep e)]
  rw [if_neg e]
  have := hb y
  split <;> omega

theorem together (h : W → ℤ) (hb : ∀ y, 0 ≤ h y ∧ h y ≤ 1) (u v : W)
    (diff : u ≠ v) (same : color u = color v) :
    A h u + A h v ≤ group h (!(color u)) + 2 := by
  have pay := monotoneZ
    (fun y => (if edge u y then h y else 0) + (if edge v y then h y else 0))
    (fun y => (if color y = !(color u) then h y else 0) +
      (if edge u y ∧ edge v y then h y else 0)) (by
      intro y
      by_cases eu : edge u y
      · rw [if_pos eu, if_pos (oddStep eu)]
        simp [eu]
      rw [if_neg eu, if_neg (show ¬(edge u y ∧ edge v y) from fun z => eu z.1)]
      by_cases ev : edge v y
      · rw [if_pos ev, if_pos ((oddStep ev).trans (congrArg Bool.not same.symm))]
        omega
      rw [if_neg ev]
      have := hb y
      split <;> omega)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at pay
  exact pay.trans (Int.add_le_add_left (common u v diff h hb) _)

end Pigeon
open Pigeon

set_option maxHeartbeats 5000000 in
theorem pigeonholes (f h : W → ℤ) (k : ℤ) (lo : 1 ≤ k) (hi : k ≤ 4)
    (fb : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (hb : ∀ y, 0 ≤ h y ∧ h y ≤ 1)
    (tot : (∑ y, f y) = k) (ct : (∑ y, h y) = 3+k)
    (cap : ∀ c : Bool, (∑ y : W, if color y = c then h y else 0) ≤
      (if k ≤ 2 then 3 else 4))
    (need : ∀ y : W, f y = 1 → 3 ≤ A h y) :
    (k = 1 ∨ k = 3 ∨ k = 4) ∧
    (k ≠ 1 → ∃ c : Bool, 3 ≤ (∑ y, if color y = c then f y else 0)) ∧
    (∀ y, f y = 1 → A h y = 3) := by
  have pay (c : Bool) (e : 1 ≤ group f c) : 3 ≤ group h (!c) := by
    obtain ⟨u,hu,rfl⟩ := point f fb c e
    exact (need _ hu).trans (bound h hb u)
  have force (u : W) (hu : f u = 1) (e : 2 ≤ group f (color u)) :
      A h u + 1 ≤ group h (!(color u)) := by
    obtain ⟨v,hv,co,ne⟩ := other f fb _ u e
    have := together h hb u v ne co.symm
    have := need v hv
    omega
  have twice (c : Bool) (e : 2 ≤ group f c) : 4 ≤ group h (!c) := by
    obtain ⟨u,hu,rfl⟩ := point f fb c (by omega)
    have := force u hu e
    have := need u hu
    omega
  have bd (c : Bool) : group h c ≤ (if k ≤ 2 then 3 else 4) := cap c
  have fs := (splitGroup f false).trans tot
  have hs := (splitGroup h false).trans ct
  have pt := pay true
  have pf := pay false
  have bt := bd true
  have bf := bd false
  have tt := twice true
  have tf := twice false
  simp only [Bool.not_false,Bool.not_true] at fs hs pt pf tt tf
  refine ⟨?_,?_,?_⟩
  · split at bt <;> split at bf <;> omega
  · intro nk
    by_cases m : 3 ≤ group f true
    · exact ⟨true,m⟩
    exact ⟨false,show 3 ≤ group f false from by split at bt <;> split at bf <;> omega⟩
  · intro y hy
    have f' := (splitGroup f (color y)).trans tot
    have h' := (splitGroup h (color y)).trans ct
    have pair := twice (!(color y))
    rw [Bool.not_not] at pair
    have b := bd (!(color y))
    have a := bound h hb y
    have n := need y hy
    have c := force y hy
    split at b <;> omega

end Q6TwoAxis.Pair27
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis
namespace Pair27
namespace Triple

-- Two demands of three in the same color class cannot be paid from
-- disjoint sets of at most four holes.
theorem meet (x : W → ℤ) (hx : ∀ y, 0 ≤ x y ∧ x y ≤ 1) (u v : W) (same : color u = color v)
    (cap : ∀ c : Bool, (∑ y, if color y = c then x y else 0) ≤ 4)
    (hu : 3 ≤ A x u) (hv : 3 ≤ A x v) : ∃ z, edge u z ∧ edge v z := by
  by_contra no
  have bd := monotoneZ
    (fun y => (if edge u y then x y else 0) + (if edge v y then x y else 0))
    (fun y => if color y = !(color u) then x y else 0) (by
    intro y
    by_cases e : edge u y
    · have n : ¬edge v y := fun t => no ⟨y,e,t⟩
      rw [if_pos e,if_neg n,if_pos (oddStep e),Int.add_zero]
    rw [if_neg e,Int.zero_add]
    by_cases f : edge v y
    · rw [if_pos f,if_pos ((oddStep f).trans (congrArg Bool.not same.symm))]
    rw [if_neg f]
    have z := hx y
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

-- Keep 0 and 3 distinguished. Each other word is classified by how
-- many of its set bits lie in the first two positions.
def mono : List N := [5,6,9,10,17,18]
def pair (i n : N) := ∃ j : N, near i j = true ∧ near n j = true
instance (i n : N) : Decidable (pair i n) := by unfold pair; infer_instance

set_option maxHeartbeats 4000000 in
theorem sameRows : ∀ n : N, n ≠ 0 → n ≠ 3 → pair 0 n → pair 3 n → n ∈ mono := by
  decide +kernel

def perm (n : N) : Fin 5 ≃ Fin 5 :=
  let low := Equiv.swap (0:Fin 5) (if n ∈ [6,10,18] then 1 else 0)
  let high := if n ∈ [9,10] then Equiv.swap (2:Fin 5) 3
    else if n ∈ [17,18] then Equiv.swap (2:Fin 5) 4
    else Equiv.refl _
  low.trans high

def into (n : N) : N ≃ N := (atlas (perm n) (bits 1)).trans cube.symm

theorem intoIso (n i j : N) :
    near (into n i) (into n j) = true ↔ near i j = true := by
  rw [near_edge]
  change edge (bits (pack (atlas (perm n) (bits 1) i)))
      (bits (pack (atlas (perm n) (bits 1) j))) ↔ _
  rw [bits_pack,bits_pack,atlasIso (perm n) (bits 1)]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in

theorem maskTable : ∀ n : N, n ∈ mono →
    ∀ i : N, (22:Nat).testBit i.val = true ↔
      i = into n 0 ∨ i = into n 3 ∨ i = into n n := by decide +kernel

theorem tripleChart (x : W → ℤ) (hx : ∀ y, 0 ≤ x y ∧ x y ≤ 1) (u v w : W)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (same : color u = color v)
    (se : color u = color w)
    (cap : ∀ c : Bool, (∑ y, if color y = c then x y else 0) ≤ 4)
    (hu : 3 ≤ A x u) (hv : 3 ≤ A x v) (hw : 3 ≤ A x w) :
    ∃ E : N ≃ W, (∀ i j, near i j = true ↔ edge (E i) (E j)) ∧ ∀ i : N,
      (22:Nat).testBit i.val = true ↔ E i = u ∨ E i = v ∨ E i = w := by
  obtain ⟨p,a,b⟩ := start u v uv (meet x hx u v same cap hu hv)
  obtain ⟨n,c⟩ := (atlas p u).surjective w
  have row : n ∈ mono := by
    have share (i : N) (r : W) (d : atlas p u i = r)
        (sr : color r = color w) (h : 3 ≤ A x r) : pair i n := by
      obtain ⟨z,ez,fz⟩ := meet x hx r w sr cap h hw
      obtain ⟨j,rfl⟩ := (atlas p u).surjective z
      exact ⟨j,(atlasIso p u i j).mpr (d.symm ▸ ez),(atlasIso p u n j).mpr (c.symm ▸ fz)⟩
    exact (sameRows n (fun e => uw (a.symm.trans (e ▸ c))) (fun e => vw (b.symm.trans (e ▸ c)))
      (share 0 u a se hu) (share 3 v b (same.symm.trans se) hv))
  have test := maskTable n row
  let E := (into n).symm.trans (atlas p u)
  have get (j : N) : E (into n j) = atlas p u j := by simp [E]
  refine ⟨E,?_,?_⟩
  · intro i j
    obtain ⟨a',rfl⟩ := (into n).surjective i
    obtain ⟨b',rfl⟩ := (into n).surjective j
    rw [get,get,intoIso,atlasIso p u]
  · intro i
    have eq (j : N) : i = into n j ↔ E i = atlas p u j := by
      rw [← get,E.injective.eq_iff]
    rw [test,eq,eq,eq,a,b,c]

end Triple

namespace Four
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

-- Four distinct neighbors of a center cannot all be ports. Every hole
-- other than the center would have to pay for at most two incidences.
theorem noStar (x : W → ℤ) (hx : ∀ y, 0 ≤ x y ∧ x y ≤ 1) (E : N ≃ W)
    (hE : ∀ i j, near i j = true ↔ edge (E i) (E j)) (n : N) (hn : n = 8 ∨ n = 16)
    (cap : ∀ c : Bool, (∑ y, if color y = c then x y else 0) ≤ 4)
    (a : 3 ≤ A x (E 1)) (b : 3 ≤ A x (E 2))
    (c : 3 ≤ A x (E 4)) (d : 3 ≤ A x (E n)) : False := by
  let bill := fun (n i : N) (z : ℤ) => if near n i then z else 0
  have tab : ∀ j : N, j = 8 ∨ j = 16 → ∀ i : N, ∀ t : Bool,
      let z : ℤ := if t then 1 else 0
      bill 1 i z + bill 2 i z + bill 4 i z + bill j i z ≤
        2 * (if parity i = false then z else 0) + (if (0:N) = i then 2 else 0) := by
    unfold bill
    decide +kernel
  let price (y : W) := if color y = color (E 0) then x y else 0
  let f (u y : W) := if edge u y then x y else 0
  have bound := monotoneZ
    (fun y => f (E 1) y + f (E 2) y + f (E 4) y + f (E n) y)
    (fun y => 2 * price y + (if E 0 = y then 2 else 0)) (by
      intro y
      obtain ⟨i,rfl⟩ := E.surjective y
      have val : ∃ t : Bool, x (E i) = (if t then 1 else 0) := by
        have eq := hx (E i)
        by_cases z : x (E i) = 0
        · exact ⟨false,by simp [z]⟩
        · exact ⟨true,by simp; omega⟩
      obtain ⟨t,e⟩ := val
      have col : color (E i) = color (E 0) ↔ parity i = false := by
        rw [frameColor E hE i]
        cases color (E 0) <;> cases parity i <;> decide
      simp only [f,price,← hE,col,e,E.apply_eq_iff_eq]
      exact tab n hn i t)
  simp only [Finset.sum_add_distrib,← sumL,Fintype.sum_ite_eq] at bound
  change A x (E 1) + A x (E 2) + A x (E 4) + A x (E n) ≤
    2 * (∑ y, price y) + 2 at bound
  have h : ∑ y, price y ≤ 4 := cap _
  omega

def fits (n : N) :=
  ∀ i : N, (22 : Nat).testBit i.val = true →
   i ≠ n ∧ near i n ≠ true ∧ (parity i = parity n → Triple.pair i n)

instance (n : N) : Decidable (fits n) := by unfold fits; infer_instance
def extra : List N := [7,15,23,24,27,29,30]

theorem extraTable : ∀ n : N, fits n → n ∈ extra ∨ n = 8 ∨ n = 16 := by decide +kernel

def perm (n : N) : Fin 5 ≃ Fin 5 :=
  if n = 23 then Equiv.swap 3 4
  else if n = 29 then Equiv.swap 1 2
  else if n = 30 then Equiv.swap 0 2
  else Equiv.refl _

def origin (n : N) : N := if n = 7 then 1 else 0
def target (n : N) : Nat :=
  if n = 7 then 105 else if n ∈ [15,23] then 32790 else if n = 24 then 16777238 else 134217750

def send (n : N) : N ≃ N :=
  (Triple.atlas (perm n) (bits (origin n))).trans cube.symm

theorem sendIso (n i j : N) : near (send n i) (send n j) = true ↔ near i j = true := by
  rw [near_edge]
  change edge (bits (pack (Triple.atlas (perm n) (bits (origin n)) i)))
      (bits (pack (Triple.atlas (perm n) (bits (origin n)) j))) ↔ _
  rw [bits_pack,bits_pack,Triple.atlasIso (perm n) (bits (origin n))]
end Four

def charts (k : ℤ) : List Nat :=
  if k = 1 then [1] else if k = 3 then [22] else [105,32790,16777238,134217750]

namespace Four

set_option maxHeartbeats 12000000 in
theorem sendTable : ∀ n : N, n ∈ extra →
      target n ∈ charts 4 ∧ ∀ i : N, (target n).testBit (send n i).val = true ↔
        (22 : Nat).testBit i.val = true ∨ i = n := by decide +kernel
end Four

private def indicator (l : List W) (v : W) : ℤ := if v ∈ l then 1 else 0

private theorem card (l : List W) (nd : l.Nodup) :
    (∑ v, indicator l v) = (l.length : ℤ) := by
  induction l with
  | nil => simp [indicator]
  | cons a l ih =>
    obtain ⟨ne,h⟩ := List.nodup_cons.mp nd
    have e (v : W) : indicator (a::l) v =
        indicator l v + (if a=v then 1 else 0) := by
      by_cases s : v=a
      · subst v; simp [indicator,ne]
      · simp [indicator,s,Ne.symm s]
    simp only [e,Finset.sum_add_distrib,Fintype.sum_ite_eq,ih h,List.length_cons]
    omega

private theorem more (f : W → ℤ) (b : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (l : List W) (nd : l.Nodup) (less : (l.length : ℤ) < ∑ v, f v) :
    ∃ t, f t = 1 ∧ t ∉ l := by
  by_contra no
  have bd := monotoneZ f (indicator l) (by
    intro t
    have := b t
    unfold indicator
    split
    next => omega
    next h =>
      have n : f t ≠ 1 := fun e => no ⟨t,e,h⟩
      omega)
  rw [card l nd] at bd
  omega

private theorem exactList (f : W → ℤ) (b : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (l : List W) (nd : l.Nodup) (tot : ∑ v, f v = (l.length : ℤ))
    (inc : ∀ t ∈ l, f t = 1) (t : W) : f t = 1 ↔ t ∈ l := by
  have eq := sharpZ (indicator l) f (by
    intro v
    unfold indicator
    split
    next h => rw [inc _ h]
    next => exact (b v).1) (by rw [card l nd,tot]) t
  rw [← eq]
  simp [indicator]

private theorem chooseThree (f : W → ℤ) (b : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (major : ∃ c : Bool, 3 ≤ (∑ y, if color y = c then f y else 0)) :
    ∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ color u = color v ∧ color u = color w ∧
      f u = 1 ∧ f v = 1 ∧ f w = 1 := by
  obtain ⟨c,m⟩ := major
  let g (y : W) := if color y = c then f y else 0
  have bd (y : W) : 0 ≤ g y ∧ g y ≤ 1 := by
    unfold g; split
    · exact b y
    · decide
  change 3 ≤ (∑ y, g y) at m
  have get (t : W) (e : g t = 1) : color t = c ∧ f t = 1 := by
    unfold g at e; split at e
    · exact ⟨by assumption,e⟩
    · contradiction
  obtain ⟨u,a,_⟩ := more g bd [] (by simp) (by simp; omega)
  obtain ⟨v,b,ne⟩ := more g bd [u] (by simp) (by simp; omega)
  have uv : u ≠ v := by intro h; exact ne (by simp [h])
  obtain ⟨w,d,ne'⟩ := more g bd [u,v] (by simp [uv]) (by simp; omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne'
  obtain ⟨xu,fu⟩ := get _ a
  obtain ⟨xv,fv⟩ := get _ b
  obtain ⟨xw,fw⟩ := get _ d
  exact ⟨u,v,w,uv,Ne.symm ne'.1,Ne.symm ne'.2,xu.trans xv.symm,xu.trans xw.symm,fu,fv,fw⟩

set_option maxHeartbeats 6000000 in
theorem portChart (f h : W → ℤ) (k : ℤ) (caseK : k = 1 ∨ k = 3 ∨ k = 4)
    (fb : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (hb : ∀ y, 0 ≤ h y ∧ h y ≤ 1)
    (tot : (∑ y, f y) = k) (major : k ≠ 1 → ∃ c : Bool, 3 ≤ (∑ y, if color y = c then f y else 0))
    (cap : ∀ c : Bool, (∑ y : W, if color y = c then h y else 0) ≤ 4)
    (need : ∀ y : W, f y = 1 → 3 ≤ A h y)
    (indep : ∀ y z, f y = 1 → f z = 1 → ¬edge y z) :
    ∃ E : N ≃ W, (∀ i j, near i j = true ↔ edge (E i) (E j)) ∧
      ∃ D ∈ charts k, ∀ i : N, D.testBit i.val = true ↔ f (E i) = 1 := by
  by_cases single : k = 1
  · subst single
    obtain ⟨u,hu,_⟩ := more f fb [] (by simp) (by simp; omega)
    let p := Equiv.refl (Fin 5)
    let E := Triple.atlas p u
    have e : E 0 = u := by
      change view p u (bits 0) = _
      rw [bits_zero,view_zero]
    have all := exactList f fb [u] (by simp) (by simpa using tot) (by simpa using hu)
    refine ⟨E,Triple.atlasIso p u,1,by decide,?_⟩
    intro i
    rw [all,List.mem_singleton,←e,E.apply_eq_iff_eq]
    exact (by decide +kernel : ∀ i : N, (1:Nat).testBit i.val = true ↔ i=0) i
  obtain ⟨u,v,w,uv,uw,vw,cv,cw,hu,hv,hw⟩ := chooseThree f fb (major single)
  obtain ⟨E,hE,base⟩ := Triple.tripleChart h hb u v w uv uw vw cv cw cap (need _ hu)
    (need _ hv) (need _ hw)
  have nd : [u,v,w].Nodup := by simp [uv,uw,vw]
  rcases caseK.resolve_left single with rfl|rfl
  · have all := exactList f fb [u,v,w] nd (by simpa using tot) (by simp [hu,hv,hw])
    refine ⟨E,hE,22,by decide,?_⟩
    intro i
    rw [base,all]
    simp
  obtain ⟨z,hz,out⟩ := more f fb [u,v,w] nd (by simp; omega)
  have all := exactList f fb [z,u,v,w] (List.nodup_cons.mpr ⟨out,nd⟩)
    (by simpa using tot) (by simp [hz,hu,hv,hw])
  obtain ⟨n,nz⟩ := E.surjective z
  have dec (i : N) (hi : (22:Nat).testBit i.val = true) : f (E i) = 1 := by
    rcases (base i).mp hi with a|b|c
    · rw [a]; exact hu
    · rw [b]; exact hv
    · rw [c]; exact hw
  have dn : f (E n) = 1 := nz.symm ▸ hz
  have shape : Four.fits n := by
    intro i hi
    have di := dec i hi
    refine ⟨?_, fun ad => indep _ _ di dn ((hE i n).mp ad),?_⟩
    · rintro rfl
      have hit := (base i).mp hi
      rw [nz] at hit
      exact out (by simpa using hit)
    · intro hc
      have co : color (E i) = color (E n) := by
        rw [Four.frameColor E hE i,Four.frameColor E hE n,hc]
      obtain ⟨y,yi,yn⟩ := Triple.meet h hb _ _ co cap (need _ di) (need _ dn)
      obtain ⟨j,rfl⟩ := E.surjective y
      exact ⟨j,(hE _ _).mpr yi,(hE _ _).mpr yn⟩
  rcases Four.extraTable n shape with keep|star
  · obtain ⟨mem,image⟩ := Four.sendTable n keep
    let F := (Four.send n).symm.trans E
    have get (i : N) : F (Four.send n i) = E i := by simp [F]
    refine ⟨F,?_,_,mem,?_⟩
    · intro i j
      obtain ⟨r,rfl⟩ := (Four.send n).surjective i
      obtain ⟨s,rfl⟩ := (Four.send n).surjective j
      rw [get,get,Four.sendIso,hE]
    · intro i
      obtain ⟨r,rfl⟩ := (Four.send n).surjective i
      have hit : r = n ↔ E r = z := by rw [← nz,E.apply_eq_iff_eq]
      rw [get,image,base,all,hit,or_comm]
      simp
  · exact False.elim (Four.noStar h hb E hE n star cap
      (need _ (dec 1 (by decide))) (need _ (dec 2 (by decide)))
      (need _ (dec 4 (by decide))) (need _ dn))

end Pair27
end Q6TwoAxis
end

namespace Q6TwoAxis.Pair27

def endpointTerm (s : N → ℤ) (p z : N) : ℤ := if z = p then s p else 0

def SpinModel (r s : N → ℤ) (p t i j : N) : Prop :=
  r p = 1 ∧ r t = 1 ∧ r i = 1 ∧ r j = 1 ∧
  (∀ v, if r v = 1 then s v = -1 ∨ s v = 1 else s v = 0) ∧
  (∀ z, r z * stencil s z + s z * stencil r z =
    4 * s z - 2 * (endpointTerm s p z + endpointTerm s t z +
      endpointTerm s i z + endpointTerm s j z))

end Q6TwoAxis.Pair27

namespace Q6TwoAxis.Pair27

def labels27 : List (Nat × Nat) :=
  [(1,30),
   (1,534),
   (1,32790),
   (1,16777238),
   (1,134217750),
   (22,489),
   (22,2281),
   (22,2409),
   (22,10345),
   (22,65897),
   (22,67689),
   (22,526441),
   (22,532585),
   (22,33554665),
   (22,33554793),
   (22,33556585),
   (22,33570921),
   (22,100663401),
   (22,2147483881),
   (22,2147484009),
   (22,2147485801),
   (22,2181038185),
   (105,5782),
   (105,132758),
   (105,136342),
   (105,16778902),
   (105,16810646),
   (105,16908950),
   (105,16909462),
   (105,16941206),
   (105,25198742),
   (105,150995606),
   (105,150999190),
   (105,687866006),
   (32790,10473),
   (32790,26729),
   (32790,2147485929),
   (32790,2147493993),
   (16777238,33620329),
   (16777238,100663657),
   (16777238,369098857),
   (134217750,34080873),
   (134217750,100665449),
   (134217750,2148010089),
   (134217750,2181040233),
   (134217750,2248147049)]
end Q6TwoAxis.Pair27

namespace Q6TwoAxis.Pair27

def major (D : Nat) (x : N) : Bool :=
  ((List.range 5).countP x.val.testBit % 2 == 1) == (D != 1 && D != 105)

def oddD (D : Nat) : Bool := D == 1 || D == 22

def endpointWeights (w s : N → ℤ) (p t i j : N) : ℤ :=
  w p * s p + w t * s t + w i * s i + w j * s j

def Sorted (D : Nat) (r s : N → ℤ) (p t i j : N) : Prop :=
  ∀ w : N → ℤ, ∃ a b c d : N,
    r a = 1 ∧ r b = 1 ∧ r c = 1 ∧ r d = 1 ∧
    major D a = true ∧ major D b = true ∧ major D c = true ∧ major D d = oddD D ∧
    (let g := w a + w b
     let f := if oddD D then w c - w d else w c + w d
     let z := endpointWeights w s p t i j
     z = g + f ∨ z = g - f ∨ z = -(g + f) ∨ z = -(g - f))

end Q6TwoAxis.Pair27

namespace Q6TwoAxis.Pair27

def SortedExact (D : Nat) (r s : N → ℤ) (p t i j : N) : Prop :=
  ∃ a b c d : N,
    r a = 1 ∧ r b = 1 ∧ r c = 1 ∧ r d = 1 ∧
    major D a = true ∧ major D b = true ∧ major D c = true ∧ major D d = oddD D ∧
    ((∀ w, endpointWeights w s p t i j = w a + w b + (if oddD D then w c - w d else w c + w d)) ∨
     (∀ w, endpointWeights w s p t i j = w a + w b - (if oddD D then w c - w d else w c + w d)) ∨
     (∀ w, endpointWeights w s p t i j = -(w a + w b + (if oddD D then w c - w d else w c + w d))) ∨
     (∀ w, endpointWeights w s p t i j = -(w a + w b - (if oddD D then w c - w d else w c + w d))))

theorem SortedExact.sorted (D : Nat) (r s : N → ℤ) (p t i j : N)
    (h : SortedExact D r s p t i j) : Sorted D r s p t i j := by
  obtain ⟨a,b,c,d,ra,rb,rc,rd,ma,mb,mc,md,choice⟩ := h
  intro w
  refine ⟨a,b,c,d,ra,rb,rc,rd,ma,mb,mc,md,?_⟩
  rcases choice with z|z|z|z
  · exact .inl (z w)
  · exact .inr (.inl (z w))
  · exact .inr (.inr (.inl (z w)))
  · exact .inr (.inr (.inr (z w)))

end Q6TwoAxis.Pair27

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair27

theorem signedEdge (n : Nat) (x : X) (hx : ordered n x) (i j : Fin 29) :
    (2*wt x i) * (if seq n i j then 1 else 0) =
      wt x i * (if edge (q x i) (q x j) then 1 else 0)
      + (if edge (q x i) (q x j) then wt x j else 0)
      + wt x i * (if q x j = q x i then 1 else 0)
      - (if q x j = q x i then wt x j else 0) := by
  have same := adj n x hx i j
  cases a : x i 0 <;> cases b : x j 0 <;>
    simp only [a,b] at same <;>
    simp [same,wt,a,b,eq_comm (a := q x j) (b := q x i)] <;>
    split_ifs <;> decide

theorem position (n : Nat) (hu : 14 ≤ n ∧ n ≤ 27) (x : X) (hx : ordered n x)
    (i : Fin 29) :
    wt x i * A (mass x) (q x i) + A (spin x) (q x i)
      + wt x i * mass x (q x i) - spin x (q x i) =
      4 * wt x i - 2 * (wt x i * last n i) := by
  have weighted : (2 * wt x i) * (2 - last n i) = 4 * wt x i - 2 * (wt x i * last n i) := by
    rw [Int.mul_sub, Int.mul_assoc 2 (wt x i) (last n i), Int.mul_comm (2 * wt x i) 2]
    omega
  unfold mass spin
  rw [adjPush, adjPush]
  rw [← weighted,← degree n hu, sumL, sumL]
  unfold push
  rw [sumL]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => (signedEdge n x hx i j).symm)

/- Arbitrary projection into the five-dimensional cube. Multiplicity
   counts physical sites, and spin is outer minus inner occupancy.
   At a single site this is the exact signed degree constraint.
   At an internal double it forces the two incident spins to cancel. -/
theorem equation (n : Nat) (hu : 14 ≤ n ∧ n ≤ 27) (x : X) (hx : ordered n x)
    (u : W) :
    mass x u * A (spin x) u + spin x u * A (mass x) u =
    4 * spin x u - 2 * push x (fun i => wt x i * last n i) u := by
  have grouped (i : Fin 29) :
      A (mass x) u * (if q x i = u then wt x i else 0)
        + A (spin x) u * (if q x i = u then 1 else 0)
        + mass x u * (if q x i = u then wt x i else 0)
        - spin x u * (if q x i = u then 1 else 0)
       = 4 * (if q x i = u then wt x i else 0) - 2 * (if q x i = u then wt x i * last n i else 0) := by
    by_cases e : q x i = u
    · subst u
      simp only [ite_true,Int.mul_one]
      rw [Int.mul_comm (A (mass x) _),Int.mul_comm (mass x _)]
      exact position n hu x hx i
    · simp [e]
  have factor : A (mass x) u * spin x u + A (spin x) u * mass x u
      + mass x u * spin x u - spin x u * mass x u =
      4 * spin x u - 2 * push x (fun i => wt x i * last n i) u := by
    unfold mass spin push
    rw [sumL,sumL,sumL,sumL,sumL,sumL]
    simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => grouped i)
  rw [Int.mul_comm (mass x u) (spin x u),Int.add_sub_cancel] at factor
  rw [Int.add_comm,Int.mul_comm (spin x u),Int.mul_comm (mass x u)]
  exact factor

end Q6TwoAxis.Pair27
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair27

theorem siteMass (u : Nat) (x : X) (hx : ordered u x) (i : Fin 29) :
    mass x (q x i) ≠ 0 ∧ (mass x (q x i) = 2 ∨ spin x (q x i) = wt x i) := by
  have occAt : occ x (q x i) = 1 := if_pos ⟨i,rfl⟩
  have t := columnTypes u x hx (q x i)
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

theorem resample (E : N ≃ W) (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (f : W → ℤ) (i : N) :
    stencil (fun j => f (E j)) i = A f (E i) := by
  have e := E.sum_comp (fun v => if edge (E i) v then f v else 0)
  simp only [stencil,hE,A]
  exact e

private theorem lastPush (u : Nat) (hu : 14 ≤ u ∧ u ≤ 27) (x : X)
    (z : W) :
    push x (fun i => wt x i * last u i) z =
      (if q x 0 = z then wt x 0 else 0) +
      (if q x ⟨u,by omega⟩ = z then wt x ⟨u,by omega⟩ else 0) +
      (if q x ⟨u+1,by omega⟩ = z then wt x ⟨u+1,by omega⟩ else 0) +
      (if q x 28 = z then wt x 28 else 0) := by
  let a : Fin 29 := ⟨u,by omega⟩
  let b : Fin 29 := ⟨u+1,by omega⟩
  let f := fun (l i : Fin 29) => if i = l then (if q x i = z then wt x i else 0) else 0
  have expand (i : Fin 29) : (if q x i = z then wt x i * last u i else 0) =
      f 0 i + f a i + f b i + f 28 i := by
    have ha : i.val = u ↔ i = a := by rw [Fin.ext_iff]
    have hb : i.val = u+1 ↔ i = b := by rw [Fin.ext_iff]
    by_cases eq : q x i = z <;> simp only [eq, f,last,ha,hb,Int.mul_add,mul_ite] <;>
      simp
  unfold push
  simp only [expand, f, Finset.sum_add_distrib,Fintype.sum_ite_eq']
  rfl

theorem model_transport (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 27) (hx : ordered u x)
    (single : ∀ i, 1 ≤ last u i → mass x (q x i) = 1)
    (r : N → ℤ) (E : N ≃ W)
    (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (hm : ∀ i, r i = mass x (E i)) :
    let s := fun i => spin x (E i)
    let f := fun i => E.symm (q x i)
    SpinModel r s (f 0) (f ⟨u,by omega⟩) (f ⟨u+1,by omega⟩) (f 28) ∧
      ∀ i, 1 ≤ last u i → s (f i) = wt x i := by
  intro s f
  have l0 : 1 ≤ last u 0 := by unfold last; split_ifs <;> omega
  have la : 1 ≤ last u ⟨u,by omega⟩ := by simp only [last]; split_ifs <;> omega
  have lb : 1 ≤ last u ⟨u+1,by omega⟩ := by simp only [last]; split_ifs <;> omega
  have le : 1 ≤ last u 28 := by unfold last; split_ifs <;> omega
  have actual (i : Fin 29) (hi : 1 ≤ last u i) : s (f i) = wt x i := by
    simp only [s,f,Equiv.apply_symm_apply]
    exact (siteMass u x hx i).2.resolve_left (by rw [single i hi]; decide)
  have r1 (i : Fin 29) (hi : 1 ≤ last u i) : r (f i) = 1 := by
    simp only [hm,f,Equiv.apply_symm_apply,single i hi]
  refine ⟨⟨r1 0 l0,r1 _ la,r1 _ lb,r1 28 le,?_,?_⟩,actual⟩
  · intro i
    have t := columnTypes u x hx (E i)
    dsimp only [s]
    rw [hm]; split <;> omega
  · intro z
    have term (i : Fin 29) (hi : 1 ≤ last u i) :
        endpointTerm s (f i) z = if q x i = E z then wt x i else 0 := by
      have eq : z = f i ↔ q x i = E z := by
        rw [← E.injective.eq_iff]
        simp [f,eq_comm]
      unfold endpointTerm
      rw [actual i hi,if_congr eq rfl rfl]
    rw [term 0 l0,term _ la,term _ lb,term 28 le,← lastPush u hu]
    have rr : r = fun i => mass x (E i) := funext hm
    dsimp only [s]
    rw [rr,resample E hE,resample E hE]
    exact equation u hu x hx (E z)

end Q6TwoAxis.Pair27
end

namespace Q6TwoAxis.Pair27

def bucket1 : List (List N) :=
  (picks 3 [1,2,4,8,16]).flatMap fun a0 =>
    (picks 1 [3,5,6,9,10,12,15,17,18,20,23,24,27,29,30]).map fun a1 => a0 ++ a1

def bucket22 : List (List N) :=
  (picks 2 [7,8,11,13,14,16,19,21,22,25,26,28,31]).map fun a0 => [0,3,5,6] ++ a0

def bucket105 : List (List N) :=
  (picks 3 [9,10,12,15,17,18,20,23,24,27,29,30]).map fun a0 => [1,2,4,7] ++ a0

def bucket32790 : List (List N) :=
  (picks 3 [7,11,13,14,31]).map fun a0 => [0,3,5,6] ++ a0

def bucket16777238 : List (List N) :=
  (picks 3 [8,16,25,26,28]).map fun a0 => [0,3,5,6] ++ a0

def bucket134217750 : List (List N) :=
  (picks 3 [11,19,25,26,31]).map fun a0 => [0,3,5,6] ++ a0

def family (D : Nat) : List (List N) :=
  if D = 1 then bucket1 else
  if D = 22 then bucket22 else
  if D = 105 then bucket105 else
  if D = 32790 then bucket32790 else
  if D = 16777238 then bucket16777238 else
  if D = 134217750 then bucket134217750 else []

end Q6TwoAxis.Pair27

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair27
open Area

structure Shape (k : ℤ) (D : Nat) (f : N → ℤ) : Prop where
  bit : ∀ i, 0 ≤ f i ∧ f i ≤ 1
  total : score f (List.finRange 32) = 3 + k
  cap : ∀ c, score f (side c) ≤ if k = 1 then 3 else 4
  port : ∀ i : N, D.testBit i.val → f i = 0 ∧ 3 ≤ score f (neighbors i)

theorem ofPair (u : Nat) (x : X) (hx : ordered u x) (k : ℤ)
    (total : (∑ y, hole x y) = 3 + k)
    (capacity : ∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ if k = 1 then 3 else 4)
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

end Q6TwoAxis.Pair27
end

namespace Q6TwoAxis.Pair27
open Area

set_option maxHeartbeats 14000000 in
theorem case1 (f : N → ℤ) (h : Shape 1 1 f) :
    ∃ l ∈ family 1, ∀ i, i ∈ l ↔ f i = 1 := by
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
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 3 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0
  have core : score f [1,2,4,8,16] = (3 : Nat) ∧ score f [3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] = (1 : Nat) ∧ f 0 = 0 ∧ f 7 = 0 ∧ f 11 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 19 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 28 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨s0,s1,z0,z7,z11,z13,z14,z19,z21,z22,z25,z26,z28,z31⟩ := core
  have p0 := pick f h.bit [1,2,4,8,16] 3 s0
  have p1 := pick f h.bit [3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] 1 s1
  let yes : List N := []
  let no : List N := [0,7,11,13,14,19,21,22,25,26,28,31]
  let extra : List N := [1,2,4,8,16] ++ [3,5,6,9,10,12,15,17,18,20,23,24,27,29,30]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp [yes]) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z7,z11,z13,z14,z19,z21,z22,z25,z26,z28,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket1
  unfold bucket1
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append]

set_option maxHeartbeats 14000000 in
theorem case22 (f : N → ℤ) (h : Shape 3 22 f) :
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
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t1 t2 t4
  have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [7,8,11,13,14,16,19,21,22,25,26,28,31] = (2 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 12 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b0,b3,b5,b6,s0,z1,z2,z4,z9,z10,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩ := core
  have p0 := pick f h.bit [7,8,11,13,14,16,19,21,22,25,26,28,31] 2 s0
  let yes : List N := [0,3,5,6]
  let no : List N := [1,2,4,9,10,12,15,17,18,20,23,24,27,29,30]
  let extra : List N := [7,8,11,13,14,16,19,21,22,25,26,28,31]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z9,z10,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket22
  unfold bucket22
  refine List.mem_map.mpr ⟨_,p0,?_⟩
  rfl

set_option maxHeartbeats 14000000 in
theorem case105 (f : N → ℤ) (h : Shape 4 105 f) :
    ∃ l ∈ family 105, ∀ i, i ∈ l ↔ f i = 1 := by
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
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t3 t5 t6
  have core : f 1 = 1 ∧ f 2 = 1 ∧ f 4 = 1 ∧ f 7 = 1 ∧ score f [9,10,12,15,17,18,20,23,24,27,29,30] = (3 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 5 = 0 ∧ f 6 = 0 ∧ f 8 = 0 ∧ f 11 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 16 = 0 ∧ f 19 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 28 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,b4,b7,s0,z0,z3,z5,z6,z8,z11,z13,z14,z16,z19,z21,z22,z25,z26,z28,z31⟩ := core
  have p0 := pick f h.bit [9,10,12,15,17,18,20,23,24,27,29,30] 3 s0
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
theorem case32790 (f : N → ℤ) (h : Shape 4 32790 f) :
    ∃ l ∈ family 32790, ∀ i, i ∈ l ↔ f i = 1 := by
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
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t1 t2 t4 t15
  have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [7,11,13,14,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 8 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 12 = 0 ∧ f 15 = 0 ∧ f 16 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 19 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b0,b3,b5,b6,s0,z1,z2,z4,z8,z9,z10,z12,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩ := core
  have p0 := pick f h.bit [7,11,13,14,31] 3 s0
  let yes : List N := [0,3,5,6]
  let no : List N := [1,2,4,8,9,10,12,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]
  let extra : List N := [7,11,13,14,31]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z8,z9,z10,z12,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket32790
  unfold bucket32790
  refine List.mem_map.mpr ⟨_,p0,?_⟩
  rfl

set_option maxHeartbeats 14000000 in
theorem case16777238 (f : N → ℤ) (h : Shape 4 16777238 f) :
    ∃ l ∈ family 16777238, ∀ i, i ∈ l ↔ f i = 1 := by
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
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t1 t2 t4 t24
  have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [8,16,25,26,28] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 7 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 11 = 0 ∧ f 12 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 19 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b0,b3,b5,b6,s0,z1,z2,z4,z7,z9,z10,z11,z12,z13,z14,z15,z17,z18,z19,z20,z21,z22,z23,z24,z27,z29,z30,z31⟩ := core
  have p0 := pick f h.bit [8,16,25,26,28] 3 s0
  let yes : List N := [0,3,5,6]
  let no : List N := [1,2,4,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,27,29,30,31]
  let extra : List N := [8,16,25,26,28]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z7,z9,z10,z11,z12,z13,z14,z15,z17,z18,z19,z20,z21,z22,z23,z24,z27,z29,z30,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket16777238
  unfold bucket16777238
  refine List.mem_map.mpr ⟨_,p0,?_⟩
  rfl

set_option maxHeartbeats 14000000 in
theorem case134217750 (f : N → ℤ) (h : Shape 4 134217750 f) :
    ∃ l ∈ family 134217750, ∀ i, i ∈ l ↔ f i = 1 := by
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
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t1 t2 t4 t27
  have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [11,19,25,26,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 7 = 0 ∧ f 8 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 12 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 15 = 0 ∧ f 16 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b0,b3,b5,b6,s0,z1,z2,z4,z7,z8,z9,z10,z12,z13,z14,z15,z16,z17,z18,z20,z21,z22,z23,z24,z27,z28,z29,z30⟩ := core
  have p0 := pick f h.bit [11,19,25,26,31] 3 s0
  let yes : List N := [0,3,5,6]
  let no : List N := [1,2,4,7,8,9,10,12,13,14,15,16,17,18,20,21,22,23,24,27,28,29,30]
  let extra : List N := [11,19,25,26,31]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z7,z8,z9,z10,z12,z13,z14,z15,z16,z17,z18,z20,z21,z22,z23,z24,z27,z28,z29,z30⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket134217750
  unfold bucket134217750
  refine List.mem_map.mpr ⟨_,p0,?_⟩
  rfl

end Q6TwoAxis.Pair27

namespace Q6TwoAxis.Pair27

def segment (k : Nat) (v : Fin (k+1) → Word) :=
  Function.Injective v ∧ ∀ i j, edge6 (v i) (v j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

theorem glue (u v : Nat) (huv : u + v = 27) (a : Fin (u+1) → Word) (b : Fin (v+1) → Word)
    (ha : segment u a) (hb : segment v b)
    (sep : ∀ i j, a i ≠ b j ∧ ¬edge6 (a i) (b j)) : ∃ x : X, ordered u x := by
  let x := fun i : Fin 29 =>
    if h : i.val ≤ u then a ⟨i.val,by omega⟩ else b ⟨i.val - (u+1),by omega⟩
  have both (i j : Fin 29) : (x i = x j → i = j) ∧ (edge6 (x i) (x j) ↔ seq u i j) := by
    dsimp only [x,seq]
    by_cases hi : i.val ≤ u <;> by_cases hj : j.val ≤ u
    · rw [dif_pos hi,dif_pos hj,ha.2]
      refine ⟨fun e => Fin.ext (congrArg (@Fin.val (u+1)) (ha.1 e)),?_⟩
      dsimp; omega
    · rw [dif_pos hi,dif_neg hj]
      have h := sep ⟨i.val,by omega⟩ ⟨j.val-(u+1),by omega⟩
      exact ⟨fun e => False.elim (h.1 e),⟨fun e => False.elim (h.2 e),by omega⟩⟩
    · rw [dif_neg hi,dif_pos hj]
      have h := sep ⟨j.val,by omega⟩ ⟨i.val-(u+1),by omega⟩
      refine ⟨fun e => False.elim (h.1 e.symm),⟨?_,by omega⟩⟩
      rintro ⟨k,n,e⟩
      exact False.elim (h.2 ⟨k,n.symm,fun d l => (e d l).symm⟩)
    · rw [dif_neg hi,dif_neg hj,hb.2]
      constructor
      · intro e
        have h := congrArg Fin.val (hb.1 e)
        dsimp only at h; omega
      · dsimp; omega
  exact ⟨x,fun {i j} => (both i j).1,fun i j => (both i j).2⟩

end Q6TwoAxis.Pair27

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair27

theorem protected_end (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 27) (hx : ordered u x)
    (sat : ∀ v, doubl x v = 1 → A (hole x) v = 3)
    (i : Fin 29) (hl : 1 ≤ last u i) : mass x (q x i) = 1 := by
  let v := q x i
  have ii : q x i = v := rfl
  by_cases unique : ∀ j, q x j = v → i = j
  · have eq (j : Fin 29) : q x j = v ↔ i = j :=
      ⟨unique j,fun t => by rw [← t,ii]⟩
    change mass x v = 1
    simp only [mass,push,eq,Fintype.sum_ite_eq]
  obtain ⟨j,jj,distinct⟩ : ∃ j, q x j = v ∧ i ≠ j := by
    by_contra none
    exact unique (fun j e => Classical.byContradiction (fun h => none ⟨j,e,h⟩))
  have diff : x i 0 ≠ x j 0 := by
    intro h
    have eq : q x i = q x j := ii.trans jj.symm
    exact distinct (hx.1 (funext fun k => Fin.cases h (fun t => congrFun eq t) k))
  have ij : seq u i j := (adj u x hx i j).mpr (.inr ⟨diff,jj.symm⟩)
  have ji : seq u j i := (adj u x hx j i).mpr (.inr ⟨diff.symm,jj⟩)
  have no : ¬edge v v := by rintro ⟨l,n,_⟩; exact n rfl
  have bound := monotoneZ
    (fun k : Fin 29 => (if edge v (q x k) then 1 else 0) +
      (if i = k then 1 else 0) + (if j = k then 1 else 0))
    (fun k => (if seq u i k then 1 else 0) + (if seq u j k then 1 else 0)) (by
    intro k
    by_cases s : i = k
    · subst k; simp [ii,no,distinct.symm,ji]; split <;> omega
    by_cases t : j = k
    · subst k; simp [jj,no,distinct,ij]; split <;> omega
    rw [if_neg s, if_neg t]
    by_cases link : edge v (q x k)
    · rw [if_pos link]
      by_cases p : x i 0 = x k 0
      · have e := (adj u x hx i k).mpr (.inl ⟨p,ii.symm ▸ link⟩)
        rw [if_pos e]; split <;> omega
      · have r : x j 0 = x k 0 := by
          cases h : x i 0 <;> cases b : x j 0 <;> cases c : x k 0 <;> simp_all
        have e := (adj u x hx j k).mpr (.inl ⟨r,jj.symm ▸ link⟩)
        rw [if_pos e]; split <;> omega
    · rw [if_neg link]; split <;> split <;> omega)
  simp only [Finset.sum_add_distrib,Fintype.sum_ite_eq,degree u hu] at bound
  have lj : 0 ≤ last u j := by unfold last; split_ifs <;> omega
  have upper : A (mass x) v ≤ 1 := by
    unfold mass
    rw [adjPush]; omega
  have two := monotoneZ
    (fun k : Fin 29 => (if i = k then 1 else 0) + (if j = k then 1 else 0))
    (fun k => if q x k = v then 1 else 0) (by
      intro k
      by_cases e : i = k
      · subst k; simp [ii,distinct.symm]
      by_cases t : j = k
      · subst k; simp [jj,distinct]
      rw [if_neg e,if_neg t]; split <;> omega)
  rw [Finset.sum_add_distrib,Fintype.sum_ite_eq,Fintype.sum_ite_eq] at two
  change 1+1 ≤ mass x v at two
  have dbl : doubl x v = 1 := by have := columnTypes u x hx v; omega
  have bottom := monotoneZ
    (fun z : W => if edge v z then (1:ℤ) else 0)
    (fun z => (if edge v z then mass x z else 0) + (if edge v z then hole x z else 0)) (by
      intro z
      have := columnTypes u x hx z
      unfold hole; split <;> omega)
  rw [Finset.sum_add_distrib] at bottom
  change A (fun _ => 1) v ≤ A (mass x) v + A (hole x) v at bottom
  rw [five,sat v dbl] at bottom
  omega

end Q6TwoAxis.Pair27
end

namespace Q6TwoAxis.Pair27

def scoreSign (D : Nat) (z : N) : ℤ := if major D z then 1 else -1
def prod4 (s : N → ℤ) (a b c d : N) := s a * s b * s c * s d

end Q6TwoAxis.Pair27

namespace Q6TwoAxis.Pair27
set_option maxHeartbeats 3000000 in
private theorem sortFrontExact (D : Nat) (r s : N → ℤ) (a b c d : N)
    (z : (N → ℤ) → ℤ) (ha : r a = 1) (hb : r b = 1) (hc : r c = 1) (hd : r d = 1)
    (ma : major D a) (mb : major D b) (mc : major D c) (md : major D d = oddD D)
    (unit : ∀ i, r i = 1 → s i = -1 ∨ s i = 1)
    (pr : prod4 s a b c d = if oddD D then -1 else 1)
    (hz : ∀ w, z w = endpointWeights w s a b c d) :
    ∃ A B C F : N, r A = 1 ∧ r B = 1 ∧ r C = 1 ∧ r F = 1 ∧
      major D A = true ∧ major D B = true ∧ major D C = true ∧ major D F = oddD D ∧
      ((∀ w, z w = w A + w B + (if oddD D then w C - w F else w C + w F)) ∨
      (∀ w, z w = w A + w B - (if oddD D then w C - w F else w C + w F)) ∨
      (∀ w, z w = -(w A + w B + (if oddD D then w C - w F else w C + w F))) ∨
      (∀ w, z w = -(w A + w B - (if oddD D then w C - w F else w C + w F)))) := by
  suffices goal : ∀ A B C, r A = 1 → r B = 1 → r C = 1 →
      major D A → major D B → major D C → s A = s B →
      prod4 s A B C d = (if oddD D then -1 else 1) →
      (∀ w, z w = endpointWeights w s A B C d) →
      ((∀ w, z w = w A + w B + (if oddD D then w C - w d else w C + w d)) ∨
      (∀ w, z w = w A + w B - (if oddD D then w C - w d else w C + w d)) ∨
      (∀ w, z w = -(w A + w B + (if oddD D then w C - w d else w C + w d))) ∨
      (∀ w, z w = -(w A + w B - (if oddD D then w C - w d else w C + w d)))) by
    by_cases ab : s a = s b
    · exact ⟨a,b,c,d,ha,hb,hc,hd,ma,mb,mc,md,goal a b c ha hb hc ma mb mc ab pr hz⟩
    by_cases ac : s a = s c
    · refine ⟨a,c,b,d,ha,hc,hb,hd,ma,mc,mb,md,goal a c b ha hc hb ma mc mb ac ?_ ?_⟩
      · rw [← pr]; unfold prod4; ac_rfl
      · intro w; rw [hz]; unfold endpointWeights; ac_rfl
    have bc : s b = s c := by
      have := unit _ ha; have := unit _ hb; have := unit _ hc; omega
    refine ⟨b,c,a,d,hb,hc,ha,hd,mb,mc,ma,md,goal b c a hb hc ha mb mc ma bc ?_ ?_⟩
    · rw [← pr]; unfold prod4; ac_rfl
    · intro w; rw [hz]; unfold endpointWeights; ac_rfl
  intro A B C hA hB hC _ _ _ e pr' hz'
  clear hz pr
  unfold prod4 at pr'
  rw [e] at pr'
  rcases unit _ hB with y|y <;> rcases unit _ hC with t|t <;>
    rcases unit _ hd with l|l <;> cases m : oddD D <;>
    simp only [y,t,l,m,if_true,if_false,Bool.false_eq_true,Int.mul_neg,Int.mul_one] at pr' ⊢ <;>
    first | omega | (simp only [hz',endpointWeights,e,y,t,l,Int.mul_neg,Int.mul_one]; first
      | exact .inl (by intro w; omega)
      | exact .inr (.inl (by intro w; omega))
      | exact .inr (.inr (.inl (by intro w; omega)))
      | exact .inr (.inr (.inr (by intro w; omega))))

set_option maxHeartbeats 3000000 in
theorem orderExact (D : Nat) (r s : N → ℤ) (p t i j : N)
    (m : SpinModel r s p t i j)
    (pr : prod4 s p t i j = if oddD D then -1 else 1)
    (votes : scoreSign D p + scoreSign D t + scoreSign D i + scoreSign D j =
      if oddD D then 4 else 2) : SortedExact D r s p t i j := by
  obtain ⟨a,b,c,d,all,_⟩ := m
  have unit (x : N) (e : r x = 1) : s x = -1 ∨ s x = 1 := by simpa [e] using all x
  unfold scoreSign at votes
  have forms :
      (major D p ∧ major D t ∧ major D i ∧ major D j = oddD D) ∨
      (major D p ∧ major D t ∧ major D j ∧ major D i = oddD D) ∨
      (major D p ∧ major D j ∧ major D i ∧ major D t = oddD D) ∨
      (major D j ∧ major D t ∧ major D i ∧ major D p = oddD D) := by
    split_ifs at votes <;> simp_all
  rcases forms with ⟨l,e,h,q⟩|⟨l,e,h,q⟩|⟨l,e,h,q⟩|⟨l,e,h,q⟩
  · exact sortFrontExact D r s p t i j (fun w => endpointWeights w s p t i j) a b c d l e h q unit pr (fun _ => rfl)
  · refine sortFrontExact D r s p t j i (fun w => endpointWeights w s p t i j) a b d c l e h q unit ?_ ?_
    · rw [← pr]; unfold prod4; ac_rfl
    · intro w; unfold endpointWeights; ac_rfl
  · refine sortFrontExact D r s p j i t (fun w => endpointWeights w s p t i j) a d c b l e h q unit ?_ ?_
    · rw [← pr]; unfold prod4; ac_rfl
    · intro w; unfold endpointWeights; ac_rfl
  · refine sortFrontExact D r s j t i p (fun w => endpointWeights w s p t i j) d b c a l e h q unit ?_ ?_
    · rw [← pr]; unfold prod4; ac_rfl
    · intro w; unfold endpointWeights; ac_rfl

end Q6TwoAxis.Pair27

namespace Q6TwoAxis.Pair27

def signTest (D H : Nat) : Bool :=
  let signs := (List.finRange 32).map fun i : N => if H.testBit i.val then scoreSign D i else 0
  signs.sum == (if oddD D then -2 else -1)

set_option maxHeartbeats 3000000 in
theorem tested : labels27.all (fun z => signTest z.1 z.2) = true := by decide +kernel

theorem majorParity (D : Nat) (i : N) : major D i =
    (Area.parity i == (D != 1 && D != 105)) := by
  have q : ∀ i : N, ((List.range 5).countP i.val.testBit % 2 == 1) = Area.parity i := by decide +kernel
  unfold major
  rw [q]

theorem votes (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 27) (hx : ordered u x)
    (D H : Nat) (labels : (D,H) ∈ labels27) (E : N ≃ W)
    (adj : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (holes : ∀ i : N, H.testBit i.val = true ↔ hole x (E i) = 1) :
    let f := fun i => E.symm (q x i)
    scoreSign D (f 0) + scoreSign D (f ⟨u,by omega⟩) +
      scoreSign D (f ⟨u+1,by omega⟩) + scoreSign D (f 28) = (if oddD D then 4 else 2) := by
  have s := List.all_eq_true.mp tested (D,H) labels
  change signTest D H = true at s
  unfold signTest at s
  have total := eq_of_beq s
  rw [←List.sum_toFinset _ (List.nodup_finRange 32),
    show (List.finRange 32).toFinset = Finset.univ from by ext; simp] at total
  let k : ℤ := if color (E 0) = (D != 1 && D != 105) then 1 else -1
  have dir (i : N) : scoreSign D i = k * tone (E i) := by
    unfold scoreSign tone
    rw [majorParity,Area.frameColor E adj i]
    dsimp only [k]
    cases color (E 0) <;> cases (D != 1 && D != 105) <;> cases Area.parity i <;> rfl
  have hh (i : N) : (if H.testBit i.val then scoreSign D i else 0) =
      k * (hole x (E i) * tone (E i)) := by
    by_cases z : H.testBit i.val
    · rw [if_pos z,(holes _).mp z,Int.one_mul,dir]
    · have f : hole x (E i) = 0 := by
        have o := mt (holes i).mpr z
        have := columnTypes u x hx (E i)
        unfold hole at o ⊢; omega
      rw [if_neg z,f,Int.zero_mul,Int.mul_zero]
  have ch := congrArg (fun y => k * y) (charge u x hu hx)
  have eval : k * (∑ y, hole x y * tone y) = (if oddD D then -2 else -1) := by
    rw [← E.sum_comp, sumL]
    simp only [← hh]
    exact total
  rw [Int.mul_left_comm k (-2),eval] at ch
  dsimp only
  simp only [dir,Equiv.apply_symm_apply,← Int.mul_add,ch]
  split <;> decide

end Q6TwoAxis.Pair27

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair27
namespace PairStabilizer
open Stabilizer

def zones : List Nat := [1,22,105,32790,16777238,134217750]

def Row (D : Nat) (rules : List Nat) (l : List N) (n : Nat) : Bool :=
  match rules[n]? with
  | some t => labels27.contains (D, bitmap t l)
  | none => false

def Cert (D : Nat) (rules refs : List Nat) : Prop :=
  rules.all (fun t => decide (Rule D t)) = true ∧
  (family D).length = refs.length ∧
  ((family D).zip refs).all (fun a => Row D rules a.1 a.2) = true

instance (D : Nat) (rules refs : List Nat) : Decidable (Cert D rules refs) := by
  unfold Cert
  infer_instance

def rules1 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1530804487568174846533248043246226578850134311142214144,
   1526455054547535516735689985164735679171571149110297120,
   1529451041471011278576686140956149044131415009773801504,
   1529306494106436965612749965350519896370212380810463296,
   1530900852477531365737186836795318132733217603450245376,
   1529451041470651589138000817434821166173696549439606816,
   1529306494106077276174064641829192018412493920476268608,
   1530900663897394314649119918822676262572675626300905728,
   1529450852890514538049933899462179296013154572290267168,
   1530804204697429735743119681005271956672743654916918016,
   1526454771676790405945561622923781056994180492885000992,
   1529306164090567669690933542736072837163256615214286944,
   1530900286736041144156930112313408888378436290999556352,
   1529450475729161367557744092952911921818915236988917792,
   1529305786929214499198743736226805462969017279912937568,
   1530900663896854780491091933540684445636097935799656704,
   1529450852889975003891905914180187479076576881789018144,
   1530900286735861299437587450552744949399577060832502016,
   1529450475728981522838401431192247982840056006821863456,
   1530804204696800279225420364842948170246736349332147200,
   1526454771676160949427862306761457270568173187300230176,
   1529306164089893251993398561133583065992534502087755904,
   1529305786928899770939894078145643569756013627120601216,
   1530611569168245688721247567611417967050270368374217216,
   1529113575706507807800749489715711284570348438042466368,
   1530611474877997318457871446864433092991140149632455424,
   1529113434271135252405685308595233973481653109929824352,
   1526117494492783675696377213177313045551374358637200192,
   1530225732368027683658561292820472865492824022503856640,
   1528727738906289802738063214924766183012902092172105792,
   1528727597470917247342999033804288871924206764059463776,
   1530611569167706154563219582329426150113692677872968192,
   1529113575705968273642721504433719467633770747541217344,
   1530225732367847838939218631059808926513964792336802304,
   1528727738906109958018720553164102244034042862005051456,
   1530611474877367861940172130702109306565132844047684608,
   1529113434270460834708150326992744202310930996803293312,
   1526117494492154219178677897014989259125367053052429376,
   1528727597470602519084149375723126978711203111267127424,
   1530610909135967562719586737100532031699781146680517376,
   1530225449497102728149090268818854304336574136111506176,
   1529112868529105496667400598831332912190294106977886304,
   1528727408890240662096904130549655184827087096408875104,
   1530610909135877640359915406220200062210351531596995584,
   1529112868528970613127893602510834957956149684352604288,
   1528727408890105778557397134229157230592942673783593088,
   1526116787315291442203356991412602703681890412489098336,
   1520462892120087252526945432087939201133622990299732512,
   1520414709665229148205633373552729485213222113978620224,
   1520414568229856592810569192432252174124526785865978208,
   1520462797829838882263569311340954327074492771557970720,
   1520318250465264569299633135735325179313290142594632512,
   1508478567264831034670771002413018367100008212344150560,
   1508430384809972930349458943877808651179607336023038272,
   1508430243374600374954394762757331340090912007910396256,
   1520462892119547718368917446805947384197045299798483488,
   1520414709664689614047605388270737668276644423477371200,
   1508478567264651189951428340652354428121148982177096224,
   1508430384809793085630116282117144712200748105855983936,
   1520414568229182175113034210829762402953804672739447168,
   1520462797829209425745869995178630540648485465973199904,
   1520318250464635112781933819573001392887282837009861696,
   1508430243374285646695545104676169446877908355118059904,
   1520462232087809126525284601577053265783133768606032672,
   1508478284393906079161299978411399805943758325951800096,
   1520414002487826837072284482668351112833167782914040160,
   1508430054793923789708299859502697652993792340259807584,
   1520414002487691953532777486347853158599023360288758144,
   1520462232087719204165613270696721296293704153522510880,
   1508430054793788906168792863182199698759647917634525568,
   1520317543287772335806612913970614837443806196446530656,
   1519739495264937561705603723548907526977120623789220672,
   1508141007209899348912115568664931794500952191703999296,
   1519739448119813376573915663175415089947555514418340448,
   1508140960064775163780427508291439357471387082333119072,
   1519739448119678493034408666854917135713411091793058432,
   1508140960064640280240920511970941403237242659707837056,
   1519739495264847639345932392668575557487691008705698880,
   1519739353829475083950868211548098246398995680593056864]
def refs1 : List Nat :=
  [0,1,2,0,3,4,0,5,6,7,5,0,0,1,2,8,8,9,10,11,12,8,13,14,8,
   8,15,13,10,11,16,16,17,18,19,16,16,20,21,22,16,23,18,20,21,24,24,25,26,27,
   28,24,29,24,30,24,31,26,29,28,32,32,33,34,32,35,32,36,37,38,32,39,36,34,38,
   40,41,40,40,42,43,40,44,45,46,44,47,40,41,47,48,49,48,50,51,52,48,48,53,54,
   48,55,51,52,53,56,57,56,56,58,59,56,60,61,62,56,63,61,62,58,64,64,65,66,64,
   67,64,68,69,70,69,71,64,71,65,72,72,73,74,75,72,72,76,77,78,78,79,79,72,73]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok1 : Cert 1 rules1 refs1 := by decide +kernel

def rules22 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1530804487568174846533248043246226578850134311142214144,
   1526455054547535516735689985164735679171571149110297120,
   1530900852477531365737186836795318132733217603450245376,
   1530804487567815157094562719724898700892415850808019456,
   1526455054547175827297004661643407801213852688776102432,
   1529451041471011278576686140956149044131415009773801504,
   1529306494106436965612749965350519896370212380810463296,
   1529451041470651589138000817434821166173696549439606816,
   1529306494106077276174064641829192018412493920476268608,
   1526406872092677412414377926629525963251170272789184832,
   1526406872092317722975692603108198085293451812454990144]
def refs22 : List Nat :=
  [0,0,1,2,3,3,4,5,0,6,7,0,0,1,2,0,3,4,5,0,6,7,0,0,6,
   0,0,3,8,0,6,7,0,7,1,0,1,9,1,6,7,1,2,6,7,2,0,2,10,2,
   3,4,5,3,8,9,3,3,8,3,8,9,3,9,4,8,9,4,3,5,11,5,0,1,0,
   2,6,7]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok22 : Cert 22 rules22 refs22 := by decide +kernel

def rules105 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1385783832008018416201096534951902764123875563907109123,
   1529306494106436965612749965350519896370212380810463296,
   1239072453166691687663198714621033403236091381055801414,
   1386992730740607671193722261636351151081392236312184899,
   1282515725057333770014879741470538498385906281670559813,
   1286720610713398786848501623946400250303266814739140869,
   1530804487568174846533248043246226578850134311142214144,
   1529451041471011278576686140956149044131415009773801504,
   1385494737278869790273224183740644468601470305980434947,
   1238831540892401166056638421944984823634086999450243110,
   1387233643014898192800282554312399730683396617917747235,
   1282371177692759457050943565864909350624703652707225637,
   1291359138463186742573932033239149445504235234697724453,
   1241827527815876927897634577736398188593930860113740326,
   1234482107871761836259080363863493923955523837418328326,
   1530900852477531365737186836795318132733217603450245376,
   1530804487567815157094562719724898700892415850808019456,
   1291359138462827053135246709717821567546516774363529765,
   1387233643014538503361597230791071852725678157583552547,
   1386992730740247981755036938115023273123673775977990211,
   1526455054547535516735689985164735679171571149110297120,
   1287009705442547412776373975157658545825672072665811461,
   1378245682244470907277294086938159635803865035927241251,
   1234578472781478044901704480933913355796325590060550662,
   1385783832007658726762411211430574886166157103572914435,
   1529451041470651589138000817434821166173696549439606816,
   1282515725056974080576194417949210620428187821336365125,
   1526455054547175827297004661643407801213852688776102432,
   1287009705442187723337688651636330667867953612331616773,
   1529306494106077276174064641829192018412493920476268608,
   1385494737278510100834538860219316590643751845646240259,
   1286720610713039097409816300425072372345548354404946181,
   1282371177692399767612258242343581472666985192373030949,
   1378245682244111217838608763416831757846146575593046563,
   1239072453166331998224513391099705525278372920721606726,
   1238831540892041476617953098423656945676368539116048422,
   1241827527815517238458949254215070310636212399779545638,
   1234482107871402146820395040342166045997805377084133638,
   1234578472781118355463019157412585477838607129726355974]
def refs105 : List Nat :=
  [0,1,0,1,2,3,0,1,4,5,6,7,8,9,10,7,11,9,12,13,1,6,14,0,13,
   14,15,16,17,18,0,11,4,15,16,19,16,1,20,5,20,17,19,9,12,16,18,14,15,0,
   7,21,13,22,6,15,0,21,23,15,21,1,6,23,11,22,12,24,8,22,10,24,25,26,25,
   0,25,4,27,28,29,8,1,6,5,27,28,25,6,23,26,29,10,24,1,7,21,13,22,15,
   4,5,6,15,2,3,6,15,30,31,32,7,11,31,33,34,33,21,1,32,34,32,2,1,6,
   12,30,3,32,15,0,9,23,14,24,6,35,36,37,0,13,37,38,38,39,8,22,36,39,38,
   2,35,6,38,0,3,10,15,1,9,23,14,24,15,16,25,16,25,20,27,32,17,19,31,33,
   16,18,37,38,16,17,28,18,29,32,38,28,25,32,34,26,29,36,39,25,17,28,18,29,38,
   30,35,32,38,16,31,34,37,39,32,25,31,34,37,39,38,0,1,6,15]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok105 : Cert 105 rules105 refs105 := by decide +kernel

def rules32790 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1529451041471011278576686140956149044131415009773801504,
   1529306494106436965612749965350519896370212380810463296,
   1530804487568174846533248043246226578850134311142214144,
   1526455054547535516735689985164735679171571149110297120]
def refs32790 : List Nat :=
  [0,1,0,2,3,4,0,0,1,2]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok32790 : Cert 32790 rules32790 refs32790 := by decide +kernel

def rules16777238 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1529451041471011278576686140956149044131415009773801504,
   1529306494106436965612749965350519896370212380810463296,
   1530804487568174846533248043246226578850134311142214144,
   1526455054547535516735689985164735679171571149110297120,
   1530900852477531365737186836795318132733217603450245376,
   1530804487567815157094562719724898700892415850808019456,
   1526455054547175827297004661643407801213852688776102432]
def refs16777238 : List Nat :=
  [0,1,2,0,3,4,5,6,7,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok16777238 : Cert 16777238 rules16777238 refs16777238 := by decide +kernel

def rules134217750 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1529451041471011278576686140956149044131415009773801504,
   1530900852477531365737186836795318132733217603450245376,
   1529451041470651589138000817434821166173696549439606816]
def refs134217750 : List Nat :=
  [0,1,0,0,0,1,2,2,3,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok134217750 : Cert 134217750 rules134217750 refs134217750 := by decide +kernel

theorem certified (D : Nat) (hD : D ∈ zones) : ∃ rules refs, Cert D rules refs := by
  simp only [zones,List.mem_cons,List.not_mem_nil,or_false] at hD
  rcases hD with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,ok1⟩
  · exact ⟨_,_,ok22⟩
  · exact ⟨_,_,ok105⟩
  · exact ⟨_,_,ok32790⟩
  · exact ⟨_,_,ok16777238⟩
  · exact ⟨_,_,ok134217750⟩

theorem takeRow (D : Nat) (hD : D ∈ zones)
    (l : List N) (hl : l ∈ family D) :
    ∃ t, Rule D t ∧ (D,bitmap t l) ∈ labels27 := by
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

end PairStabilizer

theorem reducePair (k : ℤ) (D : Nat) (hD : D ∈ charts k)
    (l : List N) (hl : l ∈ family D) :
    ∃ H, (D,H) ∈ labels27 ∧ ∃ F : N ≃ N,
      (∀ i j, near i j = near (F i) (F j)) ∧
      (∀ i, D.testBit i.val = D.testBit (F i).val) ∧
      (∀ i : N, H.testBit i.val = true ↔ F i ∈ l) := by
  have hz : D ∈ PairStabilizer.zones := by
    unfold charts at hD
    split at hD
    · exact (by decide : [1] ⊆ PairStabilizer.zones) hD
    split at hD
    · exact (by decide : [22] ⊆ PairStabilizer.zones) hD
    · exact (by decide : [105,32790,16777238,134217750] ⊆ PairStabilizer.zones) hD
  obtain ⟨t,hr,lab⟩ := PairStabilizer.takeRow D hz l hl
  obtain ⟨G,lookup,iso,port⟩ := Stabilizer.sound D t hr
  refine ⟨_,lab,G.symm,?_,?_,Stabilizer.image t G lookup l⟩
  · intro i j
    simpa only [G.apply_symm_apply] using iso (G.symm i) (G.symm j)
  · intro i
    simpa only [G.apply_symm_apply] using port (G.symm i)

end Q6TwoAxis.Pair27
end

noncomputable section
namespace Q6TwoAxis.Pair27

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

private theorem aggregate (r : N → ℤ) (j k : N) (c e : ℤ) (w : List ℤ)
    (ok : valid r j k c e w) (s : N → ℤ) (p t a b : N)
    (h : SpinModel r s p t a b) :
    c * s j + e * s k = -2 * endpointWeights (wtAt w) s p t a b := by
  let z := wtAt w
  let u := fun i => z i * r i
  let v := fun i => z i * (stencil r i - 4)
  let y := fun i => z i * s i
  have shiftTerm (l i : N) : z i * endpointTerm s l i = endpointTerm y l i := by
    unfold endpointTerm
    by_cases a : i = l
    · subst i; simp [y]
    · simp [a]
  have bound (i : N) :
      u i * stencil s i + v i * s i =
        -2 * (endpointTerm y p i + endpointTerm y t i + endpointTerm y a i + endpointTerm y b i) := by
    have eq : (z i * (r i * stencil s i) + z i * (s i * stencil r i)) =
        z i * (4 * s i) - z i * (2 * (endpointTerm s p i + endpointTerm s t i +
          endpointTerm s a i + endpointTerm s b i)) := by
      simpa only [Int.mul_add, Int.mul_sub] using congrArg (fun w => z i * w) (h.2.2.2.2.2 i)
    dsimp only [u,v]
    rw [Int.mul_assoc, Int.mul_assoc, Int.sub_mul, Int.mul_sub,
      Int.mul_comm (stencil r i) (s i)]
    rw [Int.mul_left_comm (z i) 2] at eq
    simp only [Int.mul_add,shiftTerm] at eq
    omega
  have total := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => bound i)
  rw [Finset.sum_add_distrib, stencilShift, ← sumL] at total
  have point (l : N) : ∑ i, endpointTerm y l i = y l := by
    unfold endpointTerm
    exact Fintype.sum_ite_eq' l (fun _ => y l)
  simp only [Finset.sum_add_distrib, point] at total
  rw [← Finset.sum_add_distrib] at total
  have coeff (i : N) :
      stencil u i * s i + v i * s i =
      (if i = j then c * s i else 0) + (if i = k then e * s i else 0) := by
    have ss := h.2.2.2.2.1 i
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

private def residue (n data : Nat) (x : ℤ) : Bool := data.testBit ((x % n).toNat)

private def reject (f : ℤ → Bool) (c e t : ℤ) : Bool :=
  !(f (c+e+2*t) || f (c-e+2*t) || f (-c+e+2*t) || f (-c-e+2*t) ||
    f (c+e-2*t) || f (c-e-2*t) || f (-c+e-2*t) || f (-c-e-2*t))

private theorem incompatible (f : ℤ → Bool) (c e g t z : ℤ)
    (l : f (2*g) = true) (r : reject f c e t)
    (eq : z = g+t ∨ z = g-t ∨ z = -(g+t) ∨ z = -(g-t))
    (comb : c+e = -2*z ∨ c-e = -2*z ∨ -c+e = -2*z ∨ -c-e = -2*z) : False := by
  simp only [reject, Bool.not_eq_true',Bool.or_eq_false_iff] at r
  have ne (a : ℤ) (h : f a = false) : 2*g ≠ a := by
    intro h'
    rw [← h',l] at h
    contradiction
  obtain ⟨⟨⟨⟨⟨⟨⟨v₁,v₂⟩,v₃⟩,v₄⟩,v₅⟩,v₆⟩,v₇⟩,v₈⟩ := r
  have h1 := ne _ v₁
  have h2 := ne _ v₂
  have h3 := ne _ v₃
  have h4 := ne _ v₄
  have h5 := ne _ v₅
  have h6 := ne _ v₆
  have h7 := ne _ v₇
  have h8 := ne _ v₈
  omega

private def values (D : Nat) (r z : N → ℤ) (c : Bool) : List ℤ :=
  ((List.finRange 32).filter (fun i => r i == 1 && major D i == c)).map z

private theorem valuesMem (D : Nat) (r z : N → ℤ) (c : Bool) (i : N)
    (a : r i = 1) (b : major D i = c) : z i ∈ values D r z c := by
  exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,by simp [a,b]⟩, rfl⟩

private def clear (D : Nat) (r : N → ℤ) (j k : N) (c e : ℤ) (w : List ℤ)
    (n data : Nat) : Bool :=
  let z := wtAt w
  let u := values D r z true
  let v := values D r z (oddD D)
  let f := residue n data
  r j == 1 && r k == 1 && valid r j k c e w &&
    u.all (fun a => u.all (fun b => f (2*(a+b)))) &&
    u.all (fun a => v.all (fun b => reject f c e (if oddD D then a-b else a+b)))

private theorem certified (D : Nat) (r : N → ℤ) (j k : N) (c e : ℤ) (w : List ℤ)
    (n data : Nat) (ok : clear D r j k c e w n data)
    (s : N → ℤ) (p t u v : N)
    (h : SpinModel r s p t u v) (orient : Sorted D r s p t u v) : False := by
  let z := wtAt w
  unfold clear at ok
  dsimp only at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨rj,rk⟩,valid⟩,pos⟩,neg⟩ := ok
  have eq := aggregate r j k c e w valid s p t u v h
  obtain ⟨a,b,y,l,ra,rb,ry,rl,ma,mb,my,ml,dis⟩ := orient z
  let va := valuesMem D r z true a ra ma
  let vb := valuesMem D r z true b rb mb
  let vy := valuesMem D r z true y ry my
  let vl := valuesMem D r z _ l rl ml
  have left := List.all_eq_true.mp (List.all_eq_true.mp pos _ va) _ vb
  have right := List.all_eq_true.mp (List.all_eq_true.mp neg _ vy) _ vl
  have sj := h.2.2.2.2.1 j
  have sk := h.2.2.2.2.1 k
  rw [if_pos rj] at sj
  rw [if_pos rk] at sk
  refine incompatible (residue n data) c e (z a+z b)
    (if oddD D then z y-z l else z y + z l) (endpointWeights z s p t u v)
    left right dis ?_
  dsimp only [z]
  rcases sj with y|y <;> rcases sk with l|l <;> rw [y,l] at eq <;>
    simp only [Int.mul_neg,Int.mul_one] at eq <;> omega

private def away (f : ℤ → Bool) (c e t : ℤ) : Bool :=
  !(f (2*t+c+e) || f (2*t+c-e) || f (-(2*t+c)+e) || f (-(2*t+c)-e))

private def ready (D : Nat) (r : N → ℤ) (d j : N) (c e : ℤ) (w : List ℤ)
    (n data : Nat) : Bool :=
  let z := wtAt w
  let u := values D r z true
  let f := residue n data
  r j == 1 && valid r d j c e w &&
    u.all (fun a => u.all (fun b => f (2*(a+b)))) &&
    u.all (fun a => away f c e (a + z d))

private theorem endpointSquare (r s : N → ℤ) (p t i j : N)
    (h : SpinModel r s p t i j) :
    endpointWeights s s p t i j = 4 := by
  have square (b) (m : r b = 1) : s b * s b = 1 := by
    have b' := h.2.2.2.2.1 b
    rw [if_pos m] at b'
    rcases b' with b'|b' <;> rw [b'] <;> decide
  unfold endpointWeights
  rw [square _ h.1,square _ h.2.1,square _ h.2.2.1,square _ h.2.2.2.1]
  decide

private theorem forbid (f : ℤ → Bool) (c e g t z p q : ℤ)
    (l : f (2*g) = true) (r : away f c e t)
    (eq : (z = g+t ∧ p=1) ∨ (z = g-t ∧ p= -1) ∨
      (z = -(g+t) ∧ p= -1) ∨ (z = -(g-t) ∧ p=1))
    (bs : q= -1 ∨ q=1) (comb : c*p + e*q = -2*z) : False := by
  simp only [away,Bool.not_eq_true',Bool.or_eq_false_iff] at r
  have ne (a : ℤ) (h : f a = false) : 2*g ≠ a := by
    intro h'
    rw [← h',l] at h
    contradiction
  obtain ⟨⟨⟨v₁,v₂⟩,v₃⟩,v₄⟩ := r
  have h1 := ne _ v₁
  have h2 := ne _ v₂
  have h3 := ne _ v₃
  have h4 := ne _ v₄
  rcases eq with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;>
    rcases bs with rfl|rfl <;> simp only [Int.mul_neg,Int.mul_one] at comb <;> omega

private theorem adaptive (D : Nat) (r : N → ℤ)
    (evenD : oddD D = false)
    (test : ∀ d, r d = 1 → major D d = false →
      ∃ j c e w n data, ready D r d j c e w n data)
    (s : N → ℤ) (p t u v : N)
    (h : SpinModel r s p t u v) (orient : SortedExact D r s p t u v) : False := by
  obtain ⟨a,b,y,d,ra,rb,ry,rd,ma,mb,my,md,dis⟩ := orient
  rw [evenD] at md
  obtain ⟨j,c,e,w,n,data,ok⟩ := test d rd md
  let z := wtAt w
  unfold ready at ok
  dsimp only at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨rj,good⟩,pos⟩,neg⟩ := ok
  have eq := aggregate r d j c e w good s p t u v h
  have left := List.all_eq_true.mp (List.all_eq_true.mp pos _ (valuesMem D r z true a ra ma))
    _ (valuesMem D r z true b rb mb)
  have right := List.all_eq_true.mp neg _ (valuesMem D r z true y ry my)
  have sj := h.2.2.2.2.1 j
  rw [if_pos rj] at sj
  refine forbid (residue n data) c e (z a + z b) (z y + z d)
    (endpointWeights z s p t u v) (s d) (s j) left right ?_ sj eq
  have bd (l) (r₁ : r l = 1) : s l = -1 ∨ s l = 1 := by
    simpa only [r₁,if_true] using h.2.2.2.2.1 l
  have ba := bd a ra
  have bb := bd b rb
  have by' := bd y ry
  have bt := bd d rd
  simp only [evenD,Bool.false_eq_true,if_false] at dis
  have side := endpointSquare r s p t u v h
  rcases dis with z₁|z₁|z₁|z₁ <;> have part := z₁ s
  · exact .inl ⟨z₁ z,by omega⟩
  · exact .inr (.inl ⟨z₁ z,by omega⟩)
  · exact .inr (.inr (.inl ⟨z₁ z,by omega⟩))
  · exact .inr (.inr (.inr ⟨z₁ z,by omega⟩))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main0 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 1 30) s p t u v)
    (o : Sorted 1 (occupancy 1 30) s p t u v) : False :=
  certified 1 _ 8 27 4 58204 [-1877272, 0, 0, 0, 0, -4671356, -4671356, -14072272, -2808626, -2837742, -2837742, -2837740, 4729558, 4700454, 4700454, 4671368, -2808642, -2837730, -2837730, -2837732, 4729562, 4700462, 4700462, 4671344, 10317726, 945912, 945912, 1004116, -6592282, -6592282, -6592282, 2837736]
    1043 70691052298866196841612309661247930869700124128189954193584687411899517677191852950514727802989783158664943232381030183333874488662578155118821069422408843615272896871996491235340759376559519527730970328868136970124107763512485939228751439289688598375721965803909913888427254623516796637255439685165630711603986434 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main2 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 1 32790) s p t u v)
    (o : Sorted 1 (occupancy 1 32790) s p t u v) : False :=
  certified 1 _ 3 3 780 0 [-48891, 0, 0, 138973, 0, 139129, 139129, 237509, 318929, -138921, -138921, -122507, -139389, -122819, -122819, 0, 24413, 57319, 57319, 24751, 57163, 24439, 24439, -417231, -122845, -73603, -73603, 138869, -73291, 139181, 139181, 106093]
    145 6365419011519425570193593801052192672121417 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main3 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 1 16777238) s p t u v)
    (o : Sorted 1 (occupancy 1 16777238) s p t u v) : False :=
  certified 1 _ 7 7 12 0 [-195, 0, 0, -95, 0, -95, -95, 103, 99, 97, 97, -99, 97, -99, -99, 97, 99, 97, 97, -99, 97, -99, -99, 97, 0, 99, 99, -97, 99, -97, -97, 97]
    17 18585 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main4 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 1 134217750) s p t u v)
    (o : Sorted 1 (occupancy 1 134217750) s p t u v) : False :=
  certified 1 _ 8 8 4 0 [-8535, 0, 0, 2231, 0, 1067, 1067, 9021, 11551, 2225, 2225, -3399, 677, -3981, -3981, -6681, 11535, 2237, 2237, -3391, 681, -3973, -3973, -6705, -11155, -4171, -4171, 0, -3589, 6693, 6693, 9021]
    433 96514171443381181592117154621693982141427855329906036382931618535449448619112765373934538155499292593210845071032290044542976 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main5 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 22 489) s p t u v)
    (o : Sorted 22 (occupancy 22 489) s p t u v) : False :=
  certified 22 _ 11 11 18 0 [0, 3808279, 3829159, 0, 13251259, 0, 0, 0, 0, 19524548, 19496708, 43500, 6933890, -18800700, -18842460, -26459018, 12533220, 5598741, 5570901, -8340968, -6991899, -14622386, -14636306, 1392578, -4177743, -8383906, -8356066, -12562220, 4206752, 580, 28420, 37599660]
    4 1 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main6 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 22 2281) s p t u v)
    (o : Sorted 22 (occupancy 22 2281) s p t u v) : False :=
  certified 22 _ 8 8 68 0 [0, 8070937788, 8352007356, 0, 132354175, 0, 0, 0, 452209986, -16180417818, -16555177242, 0, 33077509988, -16638203626, -17200342762, -16897214162, 99265610, 396940448, 22181024, -49765163414, -77206612, 16505605450, 16318225738, -319855828, -341914860, 16224535882, 16599295306, -99265644, -33033391924, 121992, 374881416, 16941332226]
    633 271943689717185152276286792604688475982060955105634529835569964088205816356706111512746580214474792460661884614165743013828666358205288602157912642853492193289013882910309915797600862208 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main7 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 22 2409) s p t u v)
    (o : Sorted 22 (occupancy 22 2409) s p t u v) : False :=
  certified 22 _ 7 7 112 0 [0, 416556053018, 417157229594, 0, 1092692216364, 0, 0, -1157286605496, 0, -130391734088, -131594087240, 0, 3473062571384, -1219475886300, -1221880592604, -3342671038224, 2443160611528, 129188577168, 127986224016, -4372572998080, -1157286605440, 451559345916, 451559345916, 1028097827344, 900111804256, 386363780264, 387566133416, -1285272628528, -3217090525208, 200928, 1202554080, 3598643084400]
    261 1921933832737635784309077320035416908203415068299996137382109912796329813213764 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main8 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 22 10345) s p t u v)
    (o : Sorted 22 (occupancy 22 10345) s p t u v) : False :=
  certified 22 _ 10 10 8 0 [0, -117078522, -222671151, 0, -222671155, 0, 0, -150168982, 417393088, 173047164, 71275425, 0, -10188945, 0, 38138102, -61109880, 81440840, -5071040, 119602340, 213779349, 119602344, 132314979, -7618262, -239228084, -234133644, -183236044, -81464305, 124696784, 65, 124696780, 23400, 50921000]
    395 41608538383889626801912128762996303792222487695320198544463095104246904200507036345142282550479084616140958666353444896 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main9 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 22 65897) s p t u v)
    (o : Sorted 22 (occupancy 22 65897) s p t u v) : False :=
  certified 22 _ 7 7 28 0 [0, 61197, 64797, 0, 654305, 0, 0, 130044, 0, 527854, 520654, 398260, -658362, -780756, -787956, 130058, 0, 527854, 520654, 398260, -658362, -780756, -787956, 130058, 390160, -267752, -260552, -1178566, 918464, 450, 7650, 910350]
    163 7307524916341997773561979595835013691519230296065 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main10 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 22 67689) s p t u v)
    (o : Sorted 22 (occupancy 22 67689) s p t u v) : False :=
  certified 22 _ 7 7 64 0 [0, 892830826, 914893930, 0, 5577845916, 0, 0, -3725929288, 26037312984, -11067340920, -11111467128, 0, 3637545480, -12963449452, -13007575660, 7429762608, 0, 18607517544, 18563391336, -22156712080, -3725929256, 5555717148, 5511590940, -14881621120, 18541262568, -3792184264, -3748058056, -22289287760, -18497070664, 32832, 44159040, 29696954400]
    399 646192901620869479244000268064827728334905373696596914677187562969748172098426845437725578473336041299568631167894683650 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main11 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 22 526441) s p t u v)
    (o : Sorted 22 (occupancy 22 526441) s p t u v) : False :=
  certified 22 _ 8 8 20 0 [0, -1095438, -1031038, 0, -2047263, 0, 0, -2113278, 2139680, 77612, -51188, 0, 2034062, 77598, -51202, -2113284, 2139688, 77604, -51196, 0, 2034058, 77598, -51202, -2113272, -2060466, -104014, 24786, 2007654, -2139674, 1610, 130410, 2086882]
    209 19283550820387270127958754039354392469736632553317600606557184 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main12 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 22 532585) s p t u v)
    (o : Sorted 22 (occupancy 22 532585) s p t u v) : False :=
  certified 22 _ 7 7 40 0 [0, -16760391, -18996155, 0, -28466945, 0, 0, -30914579, 38097588, -6864587, 9365492, 12077013, 30807997, 0, -4893964, -40385349, 38097588, 12076993, 11866417, 0, 9365492, -6864567, 14047616, -21443769, -33308902, -9789232, -26019311, 37884444, -7077731, 1284, 211860, 23731530]
    189 24521425962287242770542184519381141696460715062668558592 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main13 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 22 33554665) s p t u v)
    (o : Sorted 22 (occupancy 22 33554665) s p t u v) : False :=
  certified 22 _ 10 10 12 0 [0, 4066240, 2884492, 0, -6950729, 0, 0, 0, 4930706, 1677712, 1626884, -10648852, 14740508, -4092046, -4930702, -16418608, 4930702, 1677712, 1626884, -10648856, 14740508, -4092038, -4930706, -16418608, -18045104, 0, 1626108, 13114012, -11487516, 388, 51216, 19671600]
    79 7111292815288465195393 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main14 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 22 33554793) s p t u v)
    (o : Sorted 22 (occupancy 22 33554793) s p t u v) : False :=
  certified 22 _ 7 7 144 0 [0, -82245822, -72564078, 0, 3333324, 0, 0, -151476576, 0, 315968148, 315656838, 158143224, 163862034, 6348420, 12387836, -479832488, 719905612, -12387836, -12699146, -271513066, -164493950, -271513066, 63193644, 176879480, 189580932, 0, -341059742, -151792498, -189264938, 2306, 313616, 454429584]
    325 525747248671260591667867378324157998863727587167071171772541889612434194627635560921771939904 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main15 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 22 33556585) s p t u v)
    (o : Sorted 22 (occupancy 22 33556585) s p t u v) : False :=
  certified 22 _ 7 7 116 0 [0, -154403743161, -135818469934, 0, -298352014442, 0, 0, -292212752552, 288147851835, -16343580517, -16427090222, 0, 304407454529, 20659634487, 32938470365, -288064030032, 98731277136, -24641025441, -24724535146, 140134679953, 321002344377, 94582554674, 115242345181, -296361474956, -271636783790, 0, -33022292110, 345727035543, -353856836861, 156020, 83665725, 238614647700]
    589 134548768928983494361102918119916691014181980668122795353600518481646122889594294596060450226568013840642629456385050607886130335932623397124336424057767639160449146044911978521 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main16 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 22 33570921) s p t u v)
    (o : Sorted 22 (occupancy 22 33570921) s p t u v) : False :=
  certified 22 _ 7 7 36 0 [0, -15040723, -29772216, 0, -53116482, 0, 0, -42581858, 72309550, -46601272, 29728288, -21157682, 76416820, 25530850, 0, -29816126, 17050430, 4461584, 4196860, 4284716, 50885392, 4284716, 51151290, -55347554, -59543836, 0, -21335724, 46689110, -68024256, 578, 265302, 38208690]
    121 5359954502376630687858606622654497 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main17 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 22 100663401) s p t u v)
    (o : Sorted 22 (occupancy 22 100663401) s p t u v) : False :=
  certified 22 _ 8 8 36 0 [0, -30164950, -30053974, 0, -59992339, 0, 0, -54610584, 21866886, -10765816, -10987768, 21866892, 65374100, 27361938, 27361938, -54610596, 21866918, -10765828, -10987780, 21866876, 65374088, 27361934, 27361934, -54610572, -43620480, 0, 0, 76364180, -87354284, 2312, 224264, 32630412]
    239 114311964229400396597338587048583831814293281882469618560155160011866881 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main18 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 22 2147483881) s p t u v)
    (o : Sorted 22 (occupancy 22 2147483881) s p t u v) : False :=
  certified 22 _ 8 8 36 0 [0, 174968758, 304594198, 0, 566761885, 0, 0, 0, -174387482, -175162512, -347996432, 435970412, -697553348, 261191954, 174774994, 871937360, -174387474, -175162524, -347996444, 435970420, -697553360, 261191962, 174775002, 871937384, 1220712328, -522387376, -349553456, -348778416, 3460, 778500, 173612420, 0]
    355 2580190334647281766879617096747295240093235761811378899179692872144242154188279668021706270995214233501952 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main19 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 22 2147484009) s p t u v)
    (o : Sorted 22 (occupancy 22 2147484009) s p t u v) : False :=
  certified 22 _ 7 7 6 0 [0, 63651295, 77191759, 0, 49976767, 0, 0, 81779922, 0, -100042616, -127123544, -54519654, -72693560, -89670, -27170598, 172646506, -81779922, -9176035, -36256963, -27259974, 18173021, -27259974, -27259974, -9086656, 27259977, 27349350, 54430278, 54519654, 294, 89670, 27170598, 0]
    4 1 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main20 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 22 2147485801) s p t u v)
    (o : Sorted 22 (occupancy 22 2147485801) s p t u v) : False :=
  certified 22 _ 7 7 40 0 [0, -184318481904, -167342952944, 0, -219151323946, 0, 0, -217452479092, 265020212184, 118906384240, 84955326320, 0, 74749279756, 28867462248, -5083595672, -193668612516, 67953900320, 71338651128, 37387593208, 186873233100, 169884745980, 15289622996, 15289622996, -241236345628, -278610990316, -44157094864, -10206036944, 132510101292, 9620, 12948520, 33964006440, 0]
    351 74200362206155273712740543003758299637301652350282573133342874447057357618846719779768660022275120054340 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main21 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 22 2181038185) s p t u v)
    (o : Sorted 22 (occupancy 22 2181038185) s p t u v) : False :=
  certified 22 _ 7 7 28 0 [0, -85378274, 52665304, 0, 81500631, 0, 0, -31046627, 28829027, 139709921, -53216554, 1108800, -110887208, 1108800, 28829027, -31046613, 28829027, 139709921, -53216554, 1108800, -110887208, 1108800, 28829027, -31046613, 24393841, 0, -57664354, -55446754, 6300, 2223900, 195150375, 0]
    43 3470870446381 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main22 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 105 5782) s p t u v)
    (o : Sorted 105 (occupancy 105 5782) s p t u v) : False :=
  certified 105 _ 11 11 12 0 [9193374, 0, 0, 124110197, 0, 252780408, 249791224, 0, 12257832, 0, 0, -251286402, 0, 6054032, 75664, -505635700, 248221164, -251361286, -257339654, 3064844, 780, -125605367, -122616183, -3064460, -6128916, -125680641, -128669825, 257415318, 386, 74884, 6053252, 245156706]
    887 3414023389634486904459833630682357575212804796319813662827207903361032427325958471618726858430674371256471186947729081807367220277271827836596592681810380899564770740512022190698892351756115437141432804358303825669756497061729835234992217653376 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main23 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 105 132758) s p t u v)
    (o : Sorted 105 (occupancy 105 132758) s p t u v) : False :=
  certified 105 _ 8 8 16 0 [-23613762799, 0, 0, 169862069005, 0, 1547056106404, 435701109290, 0, -1255321937060, 0, 0, -2029225264292, -725162810506, -482937522748, 1738259449536, -1886017801362, 1643792534148, 0, -2320202943224, 869889206916, -48752401446, -2609661668116, 965869123696, -435704065054, 772390336120, 2318689921280, -3479550864760, 1546293663352, 10272, 5921808, 1518943752, 773903337504]
    749 78382132970517496395760924038658907082155648424156900651467487170172399760765827353824295560480720983912784565281000195998167707516225091001496710046592928033929540754864672553782376997124546609060774016 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main25 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 105 16778902) s p t u v)
    (o : Sorted 105 (occupancy 105 16778902) s p t u v) : False :=
  certified 105 _ 8 8 164 0 [29077638325524, 0, 0, 79751191905555, 0, 110501101833407, 110501101833407, 0, 72552553379638, 0, 0, -75897096584458, 14397276728754, -36163215385060, -36389338102244, -199236437491440, 130368128619698, -86836769072880, -87062891790064, -18081521344398, -14623744407802, -65184064363682, -65184064363682, 10826266060300, 0, -47102542911618, -47102542911618, 39734053680330, 107666, 172480932, 226295198116, 148449650071762]
    1353 374985365832160606077621889915128828271845894650454325506007926588775742004360048290101237224630459709411165799789402126492069513565285781212182107040013623976723082762971129200947025843039851385169292995541139968996873728175901304635601688227201579597193721987394992973393982686795590460020431544832019781761158599816223404366816584898602807868539439360756752477838075564058603714899799684506907049992 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main26 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 105 16810646) s p t u v)
    (o : Sorted 105 (occupancy 105 16810646) s p t u v) : False :=
  certified 105 _ 8 8 32 0 [-136963553814, 0, 0, -48829176849, 0, -9522163709, -98064467490, 0, 156408578592, 0, 254884593250, 79428066872, 19042514410, -77799985688, -78608598552, 0, 117513106956, 274737533532, -98468779570, -38899080692, -19854753290, -196127133252, 78614020648, 156414000672, 0, 117513106988, -157228046912, -157226239552, 5648, 1813008, 810425872, 156412193296]
    1505 137011444176267701300363498106046014907249668548380581980250543416785832792311976418979757467506299220726813245915364330836072586510081294911794467711357952454065151363003635948201720056657226579033943546803472643818689208257812482082872295308568314967296053383682361058493795527867820871823203418781328675627021501596995314751244996169648185421792612917790352712111809487016103977355130099987284689212252312999104660908519531180561491816135351345152 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main27 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 105 16908950) s p t u v)
    (o : Sorted 105 (occupancy 105 16908950) s p t u v) : False :=
  certified 105 _ 14 14 20 0 [-333600372, 0, 0, 1893878420, 0, 2238239388, 2754717733, 0, 4465718178, 0, 677961340, -1022278518, -10760596, -2399722390, -2065997076, -2066079510, 4465718182, 0, 677961340, -1022278514, -10760596, -2399722386, -2065997084, -2066079514, 0, -688638216, -1377442584, -1377360152, 1288, 83720, 21437472, 5487997984]
    69 36912703487647154193 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main28 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 105 16909462) s p t u v)
    (o : Sorted 105 (occupancy 105 16909462) s p t u v) : False :=
  certified 105 _ 8 8 28 0 [8317316482, 0, 0, 15995926800, 0, 15881939101, 15950238299, 0, 15494130896, -16406657088, 0, -7861052929, -227975848, 455951246, -15950082592, -16041459608, 15539663704, 0, -16543255512, -7815520121, -91377452, -15722418608, 182754454, -15950393992, 0, -8089029213, -7906898037, 8317316025, 450, 311850, 319041450, 23355184275]
    1673 728472231560708827054355481649438741728757406025346208525678246653830827650331192968425723956382365923834011396141133555071762893443412481302158957241419169196098449887622678751438504074869646934983343445690193834061073001972594961426628610346351889808152377183416804395727081461127101699817589605882425156692361018028573342890875981760317638799917574132450698855550974367639500920509051812008400759442855946093688092323004277111972552353723971500908934854222612152319742090164517736448 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main29 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 105 16941206) s p t u v)
    (o : Sorted 105 (occupancy 105 16941206) s p t u v) : False :=
  certified 105 _ 9 9 2 0 [-333474884, 0, 0, -416838987, 0, -250091059, -333474882, 0, -333455161, 1003009713, 165445536, 332173747, -168050320, -334817965, 668271874, 0, 665667102, 0, 500222812, 334778526, 166726956, -332213186, -333455168, 665627658, 0, 336099381, -666990460, -666951022, 1252, 40690, 1282674, 330889828]
    1013 5368006987173390145249953056448173986427444513729892110037503530901394151552900517571328314833952942424815855430208914383394630150750465142602827199816447511204466787931793486751630160031846176047659078272947617392601202994002239619444731112072621020728844339675554586702675256171993510219986300305408 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main30 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 105 25198742) s p t u v)
    (o : Sorted 105 (occupancy 105 25198742) s p t u v) : False :=
  certified 105 _ 8 8 28 0 [-30894968, 0, 0, 62034975, 0, 46591425, 46829025, 0, 124560458, -30902398, -31377598, -123579454, -490498, -61805254, -62755654, 0, 124560442, -30902402, -31377602, -123579446, -490502, -61805246, -62755646, 0, 0, 60824250, 61774650, 61789500, 450, 15300, 965700, 62770500]
    120 88269046595092069685018437596741905 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main31 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 105 150995606) s p t u v)
    (o : Sorted 105 (occupancy 105 150995606) s p t u v) : False :=
  certified 105 _ 17 17 24 0 [-58111229328, 0, 0, 58265698595, 0, -1937866517, -2237427591, 0, 232154701406, 0, -599154476, -233353010286, 116821613132, 2981706226, 1198276600, -115932242714, 230666208780, 5359504722, -1188899284, -234841502912, -118614355562, 1493213600, 4175261852, 114139500284, 0, 2682080556, 32280, 0, -236334684232, 4656390, 1788086040, 229173027460]
    1675 4583151174204068804401293884745408846769954030926434041997320797681381156348183829494896637471923977612070183350260597987959386184216183405667270266835033857794442905932473337704664075150266502760976694524727857816836318872508175833198607015473376255767934334763982199275178416121760867653935693627818909885614147125637032214480095670806936590973512484933423472227782739628949300265640628007751678287215695722896799841832172294499325262861277590933872997055765992054055350000041538488880857088 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main32 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 105 150999190) s p t u v)
    (o : Sorted 105 (occupancy 105 150999190) s p t u v) : False :=
  certified 105 _ 9 17 8 1044859400040 [-32643764912552112782, 0, 0, 67919831312117752524, 0, 118736298999311173478, 119246643437570506980, 0, 268520798139476028552, 33154109873241146304, 32133419951863079260, -65287361602740817824, 0, -134819142492509945800, -136860519200687879776, -135839830846598912788, 269573585305736053184, -101600669384711776552, -100579980508193109556, -67392934890401467056, -2105405587726941512, -133766355326249921168, -135807733079287255176, 133733922159070848116, 0, -68414294044225264920, -66372917336047330952, 0, 503099801123160, 32265467245365328, 2073643220282699344, 336967023295938643400]
    3039 521023485417227043063452455482420495436969328677453656230443966240552082307873245067253324278529162120649029695656827035443800334264015834098123392582890462398449925961261225637166532077317543782610895378168045543532010596887388215209433462940319396784948846717530440986220207122101261179742398240709275726447800105903317131996279652196203351590297345718559820961413184700033994497759033589384741894842724824805487963440455768551591698280002926379877892304933802457796106274361197314035680523561592913395493140878443987547023465835143904507492033255036000893356458196668189989581434978048463848502592248330026003386077241349321996627050677220807466576911188685401169753548876246626737950255222303219604032867443838720817999308473365200249277331796585683639799106276086222610582360960230064072683534887002710393233040652656641605727332342123899776262339517228829934550216198697517056 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main33 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 105 687866006) s p t u v)
    (o : Sorted 105 (occupancy 105 687866006) s p t u v) : False :=
  certified 105 _ 9 9 36 0 [-9839943, 0, 0, 1007289, 0, 1017561, 11886630, 0, 32901864, -11886634, -677944, -10487064, -657400, -10528152, -22416084, 21037064, 32901852, -11886590, -677960, -10487076, -657416, -10528164, -22416060, 21037048, 0, -11886612, 1284, 0, 42372, 0, 1357188, 43431300]
    1351 45774569919181648425689160149671405471467388569846343142560659552133433946950270922960260482422760845407940961035815323132757897169780359930914919627247967174467205039184992944148584540950133506743907438506185397750514574326121471133076387127960758678240559829956938367979863531429686102104089378630506553544190660761786102050314330025242219163422288394141355230820191679687569286219204767126650884 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main34 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 32790 10473) s p t u v)
    (o : Sorted 32790 (occupancy 32790 10473) s p t u v) : False :=
  certified 32790 _ 10 10 52 0 [0, -7734134245, 26066824066, 0, 26066824040, 0, 0, 0, -70466529222, -135001910692, 110535832313, 0, -49067113525, 0, 67399994122, -64468031460, 70601484354, -24466206480, -24533492725, 33733672611, -24533492699, -125869273227, 52201125646, 48999635414, 73533191904, 85934797712, -159602945293, 63791, 545, 63765, 67350010, 39934474970]
    2031 62123239360810607677966736917414228795928845724096936446271668664153553101240967151879040195955903337206036904646610220891103702755818102476959796955273099094011246093441289579944044979876592503299452584536640539532001095836987949767352015059453922405895340579531605466212719838613803027760057974722988471756507019346848045037851760607787606630615499572092198327837608432307953840633152795348050345898645002649873964833469959215977450689994017260816283014245149502662562910893572997300273431728908144664432679433807326968427758793750992088576957548482274803457251446058064989301292969348664639730515541506392192 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main35 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 32790 26729) s p t u v)
    (o : Sorted 32790 (occupancy 32790 26729) s p t u v) : False :=
  certified 32790 _ 8 8 24 0 [0, 7048514, 7269218, 0, -7980469, 0, 0, -75577746, 15960520, 14228, 455636, 0, -30043738, 0, 0, -45064992, 15021668, -14794059, -15014763, 30513172, 234924, 13798, 455206, 14552238, 29573898, -30057548, -30498956, 15256584, 418, 6897, 227601, 30043332]
    1652 191710580235369299040874856397118151111886908487817493203862937490673766949422899625979901886803414320542178094021649172971945202169372609579490085469477033433894306710005108333689007626932487534978213318887085616270175472647842632866703002366994777905802154336021207542824416609620440570698566717075472887157039679093039535429463240117666241578290527076357160822830871269515600373473310246648459636481851809304254823210359038007422996878515731803865246622289309280688691379138671263695765504 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main36 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 32790 2147485929) s p t u v)
    (o : Sorted 32790 (occupancy 32790 2147485929) s p t u v) : False :=
  certified 32790 _ 8 8 4 0 [0, -8570711065, -6140657753, 0, -11033407013, 0, 0, 0, 7355649682, 7355787036, 7355787036, 0, 19614701360, -9829202840, -14689309464, -8581569052, 2451975314, 14689446816, 9829340192, -24518375728, 9807488420, -2430259340, 2429847284, -24518787784, -34326275428, 12259188252, 12259188252, 776, 273928, 21852548, 4881959172, 0]
    1321 21827015817906074585660300249524507777185495288535114935118410321109514618153812991120294653731027838402833935537434744359144150341705137223828792834327938700067121361781109503933019103671545849230525455776200455495851312663786754953757100211471155018808729588236191196170163156825840640462671368374468747329613365362998855821303368580116290628072272234240823305052518536873066384805127522304 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main37 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 32790 2147493993) s p t u v)
    (o : Sorted 32790 (occupancy 32790 2147493993) s p t u v) : False :=
  certified 32790 _ 7 7 52 0 [0, -1849657626181, -1341516517829, 0, -1341516517829, 0, 0, -3318441687938, 4210284350060, 1276477815130, 765508695748, 0, 765499675204, 0, -2292760031834, -446854930260, -891838130192, 2038215880118, 384635152982, 512849870280, 384635152982, 512840849736, 2292750967922, -2424731827366, -2807486186082, -510969097698, 21684, 1880794266, 9042228, 1880794266, 1655461521402, 0]
    2045 493118378773666493236005808849669287889066955752069060731832378248718597903740138727323718469028672700282448968107413581894765252935624523421418792309324704061005891590694871668655222069359705117613477648837161372909459316299501103890717101654727787133182888543216935689580475092727226473137465309591137663824129529612372773243487844535658895567855749646914444262180385106510488952027136138974279986060048473272761671408367601135792409486881083808122324529126209698874085373841365855164390252115272719567467213251773493485261500320060051125877023397807647940310009026538683690737108028796381694865672669793091592 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main38 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 16777238 33620329) s p t u v)
    (o : Sorted 16777238 (occupancy 16777238 33620329) s p t u v) : False :=
  certified 16777238 _ 15 15 24 0 [0, 460140563, 313042911, 0, 782944260, 0, 0, -98040, 0, 635846604, 617022928, -303506780, -636047336, -616774346, -313069154, -98032, 0, 635846612, 617022936, -303506780, -636047328, -616774346, -313069162, -98048, 626334414, 0, -626532816, -1252771500, 2316, 298764, 19122440, 1233546376]
    1117 890188108226655448843580294072543507211141971989406043235291456252179995055496107652238723409246023688381853975196882587411270460688298201127466890842104397665970563732983913938121826595331859758718180239315791863975652220514961877194042951684458341077816631046987481621295494334999606352810433958269308908684062158823610521795438837762 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main41 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 134217750 34080873) s p t u v)
    (o : Sorted 134217750 (occupancy 134217750 34080873) s p t u v) : False :=
  certified 134217750 _ 12 12 36 0 [0, 5368617170, 3253100178, 0, 15128751189, 0, 0, 6488648808, -6452983894, -2115516996, -2186285004, 0, -4373689000, -4284250446, -10772894626, 6488648804, -6452983898, -2115516988, -2186284996, 0, -4373689016, -4284250442, -10772894630, 6488648812, 8675491000, 0, 12905963168, -15093086268, 4624, 557192, 71325200, 8568496264]
    17 8977 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main42 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 134217750 100665449) s p t u v)
    (o : Sorted 134217750 (occupancy 134217750 100665449) s p t u v) : False :=
  certified 134217750 _ 8 8 172 0 [0, -4536622337825, -4508534060489, 0, 48630063353809, 0, 0, -86372183904322, 43214221085087, 75652934365121, 75540581255777, 0, -36068109239185, -34140976409437, -34197152964109, -39584906837116, -158339627525839, -17921619769463, -18033972878807, 305903828898594, 151080999029811, -120569336927642, -120513160372970, -133159460971528, -115125406381541, 0, 0, -68394387639398, 59211, 81711180, 112434820524, 154710313277868]
    1773 230862065410320506434609058270218015324164515643651821980928112426339418787201215545129912776666043458063632786822296224682498012372887522058543773447242955817161682274576897053684592297673562563698384820530071080912121347194845383774035747438363000863441633666006968446181234795384617076882095216164319596646442157818023149112350163872912962226039193311936208895682201642174683386255272105647364989910394594922268496099199403535363185432857760748993442496262657874466294877327760657862423049714367974189324459573248 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main43 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 134217750 2148010089) s p t u v)
    (o : Sorted 134217750 (occupancy 134217750 2148010089) s p t u v) : False :=
  certified 134217750 _ 8 8 12 0 [0, -3462999072, -2248624032, 0, -3263765799, 0, 0, -5711623104, 3263799078, 4067024288, 828690848, 0, 1631849492, 404791678, -404791682, -5711623108, 3263799078, 4067024284, 828690844, 0, 1631849488, 404791682, -404791678, -5711623100, -6527564616, -809616900, 809549820, 258, 33540, 12749328, 3251082768, 0]
    891 64740988970692619472766554276094565042186549140567624630181473437827027823970444867993387676205151324964498558390981716427682246131771918950409753199977561784993007557657569441758468192035183221704727314061258802335377507159015641208538910376539547034935908037230849 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main44 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 134217750 2181040233) s p t u v)
    (o : Sorted 134217750 (occupancy 134217750 2181040233) s p t u v) : False :=
  certified 134217750 _ 7 7 52 0 [0, -2501853132762, 9022802394002, 0, 12334339011221, 0, 0, 3209448392604, 3355268309522, 11568387169056, -9832414347974, 0, -13187754171328, 1648437956002, -3296911710546, 1560974638060, 4916242964248, 14865334678196, -6535466838834, -13187790019894, -19781649189608, -1590081357026, 11568422984316, 4857922147200, 11451781350246, 0, -8271547039006, 16666, 35765236, 58392364212, 21459193881242, 0]
    2039 117575766029545240460493123562256725464957110135110220991692761916235288855343369040796041579220186656019876629877058071034602525537186501911630781102741574517402577828417549148953749062228442556893107279018877498022229781147574630613931195613450953021317363658744559773782227456050096375717628174719587738094480928470926353178223296830312711435213179015818013607665626695141670054193448234364099576558238212247360104755665221290596066041979595180019525889053114241626235925991748968709389938678094140649497709439100610143211604710516021677129601054381055022990698862239726752960371130549173388657163239424 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem main45 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 134217750 2248147049) s p t u v)
    (o : Sorted 134217750 (occupancy 134217750 2248147049) s p t u v) : False :=
  certified 134217750 _ 8 8 4 0 [0, -5014317, -151949, 0, 5185818, 0, 0, -5159747, 6568, 14897521, -4551951, -5185921, -10365170, 310466, 10035202, -5159747, 6568, 14897517, -4551955, -5185913, -10365166, 310462, 10035198, -5159747, 19604, 0, 0, 49, 6468, 627396, 20076868, 0]
    745 23134323039194333134686304444535261638670429053705454653242287085047717580360092949652413059717303121301843202655542166335163767805628725245671429031202554424797968985897433417808750948542171553501021004524907684143671803904 (by decide +kernel) s p t u v h o

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem main24 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 105 136342) s p t u v)
    (o : SortedExact 105 (occupancy 105 136342) s p t u v) : False := by
  refine adaptive 105 _ (by decide) ?_ s p t u v h o
  have all : ∀ d, occupancy 105 136342 d = 1 → major 105 d = false →
      d ∈ ([8, 11, 13, 14, 16, 19, 21, 22, 25, 26, 28, 31] : List N) := by decide +kernel
  intro d r₁ m₁
  have mem := all d r₁ m₁
  clear all r₁ m₁
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨8,8,0,[3188434704, 0, 0, 5599863028, 0, 5599863028, 4005651826, 0, 3222911596, -7942362156, 0, -1588300023, 0, 4788239327, -9634257904, -8045768252, 1634421948, 0, -7976661731, -4799884352, -1600122381, -4799884352, 3165450104, -4799884348, 1565492756, -6422850900, 12300, 6376704375, 12300, 165025, 34464600, 6434318600],139,188347288636277685105666803826413111619716,by decide +kernel⟩
  · exact ⟨11,24,0,[9559082756, 0, 0, 16788662510, 0, 16788662498, 12009139564, 0, 9662446196, -23811589136, 0, -4761800939, 0, 14355375067, -28883975160, -24121605680, 4900076728, 0, -23914420935, -14390287428, -4797244929, -14390287404, 9490173800, -14390287416, 4693423624, -19256020324, 36900, 19117670759, 36876, 494753, 103326552, 19290401032],133,255294893832979932451137701091093823544,by decide +kernel⟩
  · exact ⟨13,8,0,[3188434700, 0, 0, 5599863026, 0, 5599863030, 4005651824, 0, 3222911596, -7942362152, 0, -1588300027, 0, 4788239323, -9634257896, -8045768248, 1634421952, 0, -7976661727, -4799884348, -1600122377, -4799884356, 3165450104, -4799884352, 1565492752, -6422850892, 12292, 6376704375, 12300, 165025, 34464600, 6434318600],53,3595829048347846,by decide +kernel⟩
  · exact ⟨14,12,0,[4781096720, 0, 0, 8397062900, 0, 8397062900, 6006523768, 0, 4832795252, -11909668910, 0, -2381675261, 0, 7180023265, -14446687212, -12064727612, 2450835646, 0, -11961101541, -7197485118, -2399403015, -7197485118, 4746631028, -7197485124, 2347475470, -9631143256, 18444, 9561945983, 18444, 247457, 51680088, 9648339208],65,20149281777977930115,by decide +kernel⟩
  · exact ⟨16,8,0,[3188434700, 0, 0, 5599863022, 0, 5599863022, 4005651824, 0, 3222911604, -7942362144, 0, -1588300027, 0, 4788239323, -9634257896, -8045768248, 1634421952, 0, -7976661719, -4799884348, -1600122369, -4799884348, 3165450096, -4799884352, 1565492744, -6422850900, 12300, 6376704375, 12300, 165025, 34464600, 6434318600],16,20501,by decide +kernel⟩
  · exact ⟨19,24,0,[9559082772, 0, 0, 16788662528, 0, 16788662528, 12009139574, 0, 9662446188, -23811589180, 0, -4761800967, 0, 14355375071, -28883975136, -24121605700, 4900076740, 0, -23914420979, -14390287416, -4797244941, -14390287440, 9490173824, -14390287428, 4693423636, -19256020292, 36852, 19117670791, 36876, 494753, 103326552, 19290401032],105,6368122704718513447451804571648,by decide +kernel⟩
  · exact ⟨21,8,0,[3188434700, 0, 0, 5599863024, 0, 5599863024, 4005651826, 0, 3222911604, -7942362148, 0, -1588300023, 0, 4788239327, -9634257904, -8045768252, 1634421948, 0, -7976661723, -4799884352, -1600122373, -4799884344, 3165450096, -4799884348, 1565492748, -6422850908, 12308, 6376704375, 12300, 165025, 34464600, 6434318600],25,2228497,by decide +kernel⟩
  · exact ⟨22,12,0,[4781096712, 0, 0, 8397062894, 0, 8397062894, 6006523760, 0, 4832795244, -11909668894, 0, -2381675253, 0, 7180023257, -14446687212, -12064727608, 2450835646, 0, -11961101525, -7197485118, -2399403015, -7197485118, 4746631028, -7197485112, 2347475470, -9631143248, 18444, 9561945967, 18444, 247457, 51680088, 9648339208],91,87081692674029638187488016,by decide +kernel⟩
  · exact ⟨25,24,0,[10355413768, 0, 0, 18187262440, 0, 18187262440, 13009575542, 0, 10467388036, -25795242508, 0, -5158488583, 0, 15551267039, -31290189792, -26131085380, 5308283588, 0, -25906640859, -15589087800, -5196885237, -15589087800, 10280764264, -15589087812, 5084414972, -20860166492, 39948, 20710291591, 39948, 535969, 111934296, 20897411336],93,3191876292276117098172522892,by decide +kernel⟩
  · exact ⟨26,2,0,[799441676, 0, 0, 1404063217, 0, 1404063217, 1004343921, 0, 808086128, -1991402023, 0, -398237176, 0, 1200563422, -2415613934, -2017329210, 409801405, 0, -2000002012, -1203483199, -401201416, -1203483197, 793678708, -1203483198, 392518671, -1610412374, 3086, 1598841975, 3084, 41377, 8641368, 1613287688],95,35380509534888408485586060484,by decide +kernel⟩
  · exact ⟨28,12,0,[7966420752, 0, 0, 13991462650, 0, 13991462650, 10008267634, 0, 8052562536, -19844282426, 0, -3968425725, 0, 11963591137, -24071545836, -20102646332, 4083663038, 0, -19929981169, -11992686654, -3997964295, -11992686666, 7908992896, -11992686660, 3911440922, -16047727948, 30720, 15932429183, 30732, 412321, 86111064, 16076380424],107,84151496019205581328864889693284,by decide +kernel⟩
  · exact ⟨31,4,0,[1595772684, 0, 0, 2802663152, 0, 2802663152, 2004779888, 0, 1613027952, -3975055398, 0, -794924793, 0, 2396455389, -4821828588, -4026808888, 818008254, 0, -3992221917, -2402283582, -800841735, -2402283582, 1584269172, -2402283580, 783510030, -3214558548, 6156, 3191462775, 6156, 82593, 17249112, 3220297992],125,9309148107519707254622564454880034896,by decide +kernel⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem main39 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 16777238 100663657) s p t u v)
    (o : SortedExact 16777238 (occupancy 16777238 100663657) s p t u v) : False := by
  refine adaptive 16777238 _ (by decide) ?_ s p t u v h o
  have all : ∀ d, occupancy 16777238 100663657 d = 1 → major 16777238 d = false →
      d ∈ ([9, 10, 12, 15, 17, 18, 20, 23, 27, 29, 30] : List N) := by decide +kernel
  intro d r₁ m₁
  have mem := all d r₁ m₁
  clear all r₁ m₁
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨9,8,0,[0, 54992517926, 55024989924, 0, 70790755799, 0, 0, 15716788300, 0, -31368628498, -31498516498, -78583933296, -78714364548, -31401102548, -31466046552, 110082722446, -204448654544, 62997305648, 62867417648, 15716784196, 15651569598, 15749528848, 15814472852, -78649145846, 31466180825, 0, 0, -47215577450, 2050, 270600, 130158600, 15651571650],73,6394481157454653727042,by decide +kernel⟩
  · exact ⟨10,8,0,[0, 54992517924, 55024989926, 0, 70790755799, 0, 0, 15716788300, 0, -31368628498, -31498516498, -78583933296, -78714364548, -31401102552, -31466046548, 110082722446, -204448654544, 62997305648, 62867417648, 15716784196, 15651569598, 15749528852, 15814472848, -78649145846, 31466180825, 0, 0, -47215577450, 2050, 270600, 130158600, 15651571650],141,2700554636829553232070131330859570653458441,by decide +kernel⟩
  · exact ⟨12,8,0,[0, 54992517924, 55024989924, 0, 70790755801, 0, 0, 15716788300, 0, -31368628498, -31498516498, -78583933300, -78714364548, -31401102548, -31466046548, 110082722446, -204448654544, 62997305648, 62867417648, 15716784200, 15651569598, 15749528848, 15814472848, -78649145846, 31466180825, 0, 0, -47215577450, 2050, 270600, 130158600, 15651571650],235,2214192634207688227716310214492310829524899263498863597661211738802176,by decide +kernel⟩
  · exact ⟨15,8,0,[0, 315952134703, 316138698223, 0, 406718791141, 0, 0, 90298698832, 0, -180224247070, -180970501150, -451493447044, -452242822296, -180410822362, -180783949402, 632465514670, -1174632318724, 361942568768, 361196314688, 90298675280, 89923993542, 90486805270, 90859932310, -451868117006, 180784720863, 0, 0, -271270766450, 11778, 1554696, 747808776, 89924005314],141,302171738787477651054708841285810533967672,by decide +kernel⟩
  · exact ⟨17,8,0,[0, 54992517928, 55024989926, 0, 70790755801, 0, 0, 15716788300, 0, -31368628502, -31498516502, -78583933304, -78714364552, -31401102552, -31466046548, 110082722454, -204448654556, 62997305652, 62867417652, 15716784204, 15651569602, 15749528852, 15814472848, -78649145854, 31466180825, 0, 0, -47215577450, 2050, 270600, 130158600, 15651571650],71,675833457192904869129,by decide +kernel⟩
  · exact ⟨18,8,0,[0, 54992517926, 55024989928, 0, 70790755801, 0, 0, 15716788300, 0, -31368628502, -31498516502, -78583933304, -78714364552, -31401102548, -31466046552, 110082722454, -204448654556, 62997305652, 62867417652, 15716784204, 15651569602, 15749528848, 15814472852, -78649145854, 31466180825, 0, 0, -47215577450, 2050, 270600, 130158600, 15651571650],109,22860574903189853319986940609096,by decide +kernel⟩
  · exact ⟨20,8,0,[0, 54992517926, 55024989926, 0, 70790755803, 0, 0, 15716788300, 0, -31368628502, -31498516502, -78583933300, -78714364552, -31401102552, -31466046552, 110082722454, -204448654556, 62997305652, 62867417652, 15716784200, 15651569602, 15749528852, 15814472852, -78649145854, 31466180825, 0, 0, -47215577450, 2050, 270600, 130158600, 15651571650],55,3452760215265585,by decide +kernel⟩
  · exact ⟨23,8,0,[0, 151135534635, 151224777195, 0, 194553716193, 0, 0, 43194334288, 0, -86210172182, -86567142422, -215971648892, -216330112144, -86299420378, -86477905498, 302539540638, -561884741356, 173135034168, 172778063928, 43194323016, 43015094206, 43284314902, 43462800022, -216150872062, 86478274527, 0, 0, -129762226034, 5634, 743688, 357713928, 43015099842],169,719789556385558526548838179220776076407800055480733,by decide +kernel⟩
  · exact ⟨27,8,0,[0, 233543834651, 233681737691, 0, 300636253645, 0, 0, 66746516552, 0, -133217209614, -133768821774, -333732547940, -334286467192, -133355121362, -133630927442, 467502527614, -868258529972, 267538801448, 266987189288, 66746499144, 66469543870, 66885560078, 67161366158, -334009494510, 133631497683, 0, 0, -200516496226, 8706, 1149192, 552761352, 66469552578],253,14356087354364596172194541793404280027843124237328571005312424831058192401,by decide +kernel⟩
  · exact ⟨29,8,0,[0, 233543834651, 233681737693, 0, 300636253643, 0, 0, 66746516552, 0, -133217209614, -133768821774, -333732547944, -334286467192, -133355121358, -133630927442, 467502527614, -868258529972, 267538801448, 266987189288, 66746499140, 66469543870, 66885560082, 67161366158, -334009494510, 133631497683, 0, 0, -200516496226, 8706, 1149192, 552761352, 66469552578],193,73824306800242123482068965004097535677042346754916238080,by decide +kernel⟩
  · exact ⟨30,8,0,[0, 233543834653, 233681737691, 0, 300636253643, 0, 0, 66746516552, 0, -133217209614, -133768821774, -333732547944, -334286467192, -133355121362, -133630927438, 467502527614, -868258529972, 267538801448, 266987189288, 66746499140, 66469543870, 66885560078, 67161366162, -334009494510, 133631497683, 0, 0, -200516496226, 8706, 1149192, 552761352, 66469552578],223,2320393027550929788231106969420299077687608995717323131223207055396,by decide +kernel⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem main40 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 16777238 369098857) s p t u v)
    (o : SortedExact 16777238 (occupancy 16777238 369098857) s p t u v) : False := by
  refine adaptive 16777238 _ (by decide) ?_ s p t u v h o
  have all : ∀ d, occupancy 16777238 369098857 d = 1 → major 16777238 d = false →
      d ∈ ([9, 10, 12, 15, 17, 18, 20, 23, 27, 29, 30] : List N) := by decide +kernel
  intro d r₁ m₁
  have mem := all d r₁ m₁
  clear all r₁ m₁
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨9,4,0,[0, 27399844, 27670707, 0, 55646649, 0, 0, 36905220, -1023, 38023559, 36940103, -74387052, -74963665, -18435168, -17893442, 36905222, -1029, 38023561, 36940105, -74387052, -74963663, -18435168, -17893438, 36905218, 513, 0, 0, -111868884, 0, 34884, 1118340, 36905220],45,3518001165113,by decide +kernel⟩
  · exact ⟨10,4,0,[0, 27399843, 27670708, 0, 55646649, 0, 0, 36905220, -1023, 38023559, 36940103, -74387052, -74963665, -18435170, -17893440, 36905222, -1029, 38023561, 36940105, -74387052, -74963663, -18435166, -17893440, 36905218, 513, 0, 0, -111868884, 0, 34884, 1118340, 36905220],49,9483875094807,by decide +kernel⟩
  · exact ⟨12,4,0,[0, 27399843, 27670707, 0, 55646650, 0, 0, 36905220, -1023, 38023559, 36940103, -74387054, -74963665, -18435168, -17893440, 36905222, -1029, 38023561, 36940105, -74387050, -74963663, -18435168, -17893440, 36905218, 513, 0, 0, -111868884, 0, 34884, 1118340, 36905220],61,72360042262955084,by decide +kernel⟩
  · exact ⟨8,4,12518848004,[0, 12202753399232669, 12323385019072829, 0, 24782712209154810, 0, 0, 16436058203221802, -472586513950, 16934129962152406, 16451603482791766, -33128909277133878, -33385705277536158, -8210254896969916, -7968991657289596, 16436039424949792, -428770545924, 16934111183880396, 16451584704519756, -33128921795981886, -33385724055808168, -8210267415817924, -7969004176137604, 16436076981493812, 228468976970, 0, 0, -49821772869893964, 0, 15535890433960, 498062369794600, 16436058203221800],313,130625553879802328441009536810439099947534015838483198318494965275273304413096889435286668868,by decide +kernel⟩
  · exact ⟨17,4,0,[0, 27399844, 27670707, 0, 55646649, 0, 0, 36905220, -1029, 38023561, 36940105, -74387052, -74963663, -18435168, -17893438, 36905218, -1023, 38023559, 36940103, -74387052, -74963665, -18435168, -17893442, 36905222, 513, 0, 0, -111868884, 0, 34884, 1118340, 36905220],45,3518001165113,by decide +kernel⟩
  · exact ⟨18,4,0,[0, 27399843, 27670708, 0, 55646649, 0, 0, 36905220, -1029, 38023561, 36940105, -74387052, -74963663, -18435166, -17893440, 36905218, -1023, 38023559, 36940103, -74387052, -74963665, -18435170, -17893440, 36905222, 513, 0, 0, -111868884, 0, 34884, 1118340, 36905220],49,9483875094807,by decide +kernel⟩
  · exact ⟨20,4,0,[0, 27399843, 27670707, 0, 55646650, 0, 0, 36905220, -1029, 38023561, 36940105, -74387050, -74963663, -18435168, -17893440, 36905218, -1023, 38023559, 36940103, -74387054, -74963665, -18435168, -17893440, 36905222, 513, 0, 0, -111868884, 0, 34884, 1118340, 36905220],61,72360042262955084,by decide +kernel⟩
  · exact ⟨8,4,12518848004,[0, 12202753399232669, 12323385019072829, 0, 24782712209154810, 0, 0, 16436058203221802, -472586513938, 16934129962152402, 16451603482791762, -33128909277133882, -33385705277536162, -8210254896969920, -7968991657289600, 16436039424949800, -428770545936, 16934111183880400, 16451584704519760, -33128921795981882, -33385724055808164, -8210267415817920, -7969004176137600, 16436076981493804, 228468976970, 0, 0, -49821772869893964, 0, 15535890433960, 498062369794600, 16436058203221800],225,1782081436927462222483154435966020612232477003222367111827090884608,by decide +kernel⟩
  · exact ⟨27,4,0,[0, 27399842, 27670706, 0, 55646648, 0, 0, 36905218, -1027, 38023559, 36940103, -74387048, -74963661, -18435168, -17893440, 36905218, -1027, 38023559, 36940103, -74387048, -74963661, -18435168, -17893440, 36905218, 513, 0, 0, -111868880, 0, 34884, 1118340, 36905220],35,5381860010,by decide +kernel⟩
  · exact ⟨29,4,0,[0, 27399842, 27670707, 0, 55646647, 0, 0, 36905218, -1027, 38023559, 36940103, -74387050, -74963661, -18435166, -17893440, 36905218, -1027, 38023559, 36940103, -74387050, -74963661, -18435166, -17893440, 36905218, 513, 0, 0, -111868880, 0, 34884, 1118340, 36905220],63,4919225541313298436,by decide +kernel⟩
  · exact ⟨30,4,0,[0, 27399843, 27670706, 0, 55646647, 0, 0, 36905218, -1027, 38023559, 36940103, -74387050, -74963661, -18435168, -17893438, 36905218, -1027, 38023559, 36940103, -74387050, -74963661, -18435168, -17893438, 36905218, 513, 0, 0, -111868880, 0, 34884, 1118340, 36905220],73,4279688009974546432,by decide +kernel⟩
private def uniform (r : N → ℤ) (j : N) (c e : ℤ) (w : List ℤ) : Bool :=
  let z := wtAt w
  (List.finRange 32).all (fun i => (r i != 1) ||
    (localSum (fun l => z l * r l) i + z i * (localSum r i - 4) ==
      c + (if i = j then e else 0)))

private theorem summed (r : N → ℤ) (j : N) (c e : ℤ) (w : List ℤ)
    (ok : uniform r j c e w) (s : N → ℤ) (p t a b : N)
    (h : SpinModel r s p t a b) :
    c * (∑ i, s i) + e * s j = -2 * endpointWeights (wtAt w) s p t a b := by
  let z := wtAt w
  let u := fun i => z i * r i
  let v := fun i => z i * (stencil r i - 4)
  let y := fun i => z i * s i
  have shiftTerm (l i : N) : z i * endpointTerm s l i = endpointTerm y l i := by
    unfold endpointTerm
    by_cases a : i = l
    · subst i; simp [y]
    · simp [a]
  have bound (i : N) :
      u i * stencil s i + v i * s i =
        -2 * (endpointTerm y p i + endpointTerm y t i + endpointTerm y a i + endpointTerm y b i) := by
    have eq : (z i * (r i * stencil s i) + z i * (s i * stencil r i)) =
        z i * (4 * s i) - z i * (2 * (endpointTerm s p i + endpointTerm s t i +
          endpointTerm s a i + endpointTerm s b i)) := by
      simpa only [Int.mul_add, Int.mul_sub] using congrArg (fun w => z i * w) (h.2.2.2.2.2 i)
    dsimp only [u,v]
    rw [Int.mul_assoc, Int.mul_assoc, Int.sub_mul, Int.mul_sub,
      Int.mul_comm (stencil r i) (s i)]
    rw [Int.mul_left_comm (z i) 2] at eq
    simp only [Int.mul_add,shiftTerm] at eq
    omega
  have total := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => bound i)
  rw [Finset.sum_add_distrib, stencilShift, ← sumL] at total
  have point (l : N) : ∑ i, endpointTerm y l i = y l := by
    unfold endpointTerm
    exact Fintype.sum_ite_eq' l (fun _ => y l)
  simp only [Finset.sum_add_distrib, point] at total
  rw [← Finset.sum_add_distrib] at total
  have coeff (i : N) :
      stencil u i * s i + v i * s i =
      c * s i + (if i = j then e * s i else 0) := by
    have ss := h.2.2.2.2.1 i
    by_cases h : r i = 1
    · have x := List.all_eq_true.mp ok i (List.mem_finRange i)
      simp only [h,bne_self_eq_false,Bool.false_or,beq_iff_eq] at x
      rw [← Int.add_mul]
      have replace : stencil u i + v i = c + (if i = j then e else 0) := by
        dsimp only [v]
        rw [localSum_eq,localSum_eq]
        exact x
      rw [replace,Int.add_mul]; split <;> simp
    · rw [if_neg h] at ss
      simp [ss]
  simp only [coeff,Finset.sum_add_distrib,Fintype.sum_ite_eq'] at total
  rw [sumL]
  exact total

private def blend (r : N → ℤ) (j : N) (c e : ℤ) (w : List ℤ) (n data : Nat) : Bool :=
  let z := wtAt w
  let u := values 1 r z true
  let f := residue n data
  r j == 1 && uniform r j c e w && u.all (fun a => u.all (fun b => f (2*(a+b)))) &&
    u.all (fun a => u.all (fun b => (List.range 32).all
      (fun i => !f (-c * ((i:ℤ) + 1) - 2 * (a-b) + e)
        && !f (-c * ((i:ℤ) + 1) - 2 * (a-b) - e))))

private theorem massCert (r : N → ℤ) (j : N) (c e : ℤ) (w : List ℤ) (n data : Nat)
    (ok : blend r j c e w n data) (s : N → ℤ) (p t u v : N)
    (h : SpinModel r s p t u v) (orient : SortedExact 1 r s p t u v)
    (halves : (s p+s t+s u+s v) * (∑ i, s i) > 0) : False := by
  let z := wtAt w
  let total := ∑ i, s i
  have bd (i : N) : -1 ≤ s i ∧ s i ≤ 1 := by
    have g := h.2.2.2.2.1 i
    split at g <;> omega
  have lo : -32 ≤ total := by
    have l := monotoneZ (fun _ => -1) s (fun i => (bd i).1)
    simpa [N] using l
  have hi : total ≤ 32 := by
    have l := monotoneZ s (fun _ => 1) (fun i => (bd i).2)
    simpa [N] using l
  unfold blend at ok
  dsimp only at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨h₁,valid⟩,pos⟩,neg⟩ := ok
  have eq : c * total + e * s j = -2 * endpointWeights z s p t u v :=
    summed r j c e w valid s p t u v h
  obtain ⟨a,b,y,d,ra,rb,ry,rd,ma,mb,my,md,dis⟩ := orient
  have left := List.all_eq_true.mp (List.all_eq_true.mp pos _ (valuesMem 1 r z true a ra ma))
    _ (valuesMem 1 r z true b rb mb)
  have sidej := h.2.2.2.2.1 j
  rw [if_pos (beq_iff_eq.mp h₁)] at sidej
  have no (l t : N) (rl : r l = 1) (rt : r t = 1)
      (ml : major 1 l = true) (mt : major 1 t = true)
      (g : ℤ) (lg : 0 < g) (hg : g ≤ 32)
      (cut : 2 * (z a + z b) = -c * g - 2 * (z l - z t) + e ∨
         2 * (z a + z b) = -c * g - 2 * (z l - z t) - e) : False := by
    have right := List.all_eq_true.mp (List.all_eq_true.mp neg _ (valuesMem 1 r z true l rl ml))
      _ (valuesMem 1 r z true t rt mt)
    have clash := List.all_eq_true.mp right (g-1).toNat (List.mem_range.mpr (by omega))
    have nn : (((g-1).toNat : ℤ) + 1) = g := by omega
    simp only [nn,Bool.and_eq_true,Bool.not_eq_true'] at clash
    rcases cut with cut|cut
    · rw [cut,clash.1] at left; contradiction
    · rw [cut,clash.2] at left; contradiction
  have full (sign : ℤ) (h₁ : s p+s t+s u+s v = sign) : 0 < sign*total := by
    rw [← h₁]; exact halves
  have odd : oddD 1 = true := rfl
  simp only [odd,if_true] at dis
  rcases dis with h1|h1|h1|h1 <;>
    have on := h1 z <;>
    have all := h1 (fun _ => 1) <;>
    simp only [endpointWeights,Int.one_mul] at all <;>
    have side := full _ all <;>
    rw [on] at eq
  · exact no y d ry rd my md total (by omega) hi (by rw [Int.neg_mul]; rcases sidej with v|v <;> rw [v] at eq <;> simp only [Int.mul_neg,Int.mul_one] at eq <;> omega)
  · exact no d y rd ry md my total (by omega) hi (by rw [Int.neg_mul]; rcases sidej with v|v <;> rw [v] at eq <;> simp only [Int.mul_neg,Int.mul_one] at eq <;> omega)
  · exact no y d ry rd my md (-total) (by omega) (by omega) (by rw [Int.neg_mul, Int.mul_neg]; rcases sidej with v|v <;> rw [v] at eq <;> simp only [Int.mul_neg,Int.mul_one] at eq <;> omega)
  · exact no d y rd ry md my (-total) (by omega) (by omega) (by rw [Int.neg_mul, Int.mul_neg]; rcases sidej with v|v <;> rw [v] at eq <;> simp only [Int.mul_neg,Int.mul_one] at eq <;> omega)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem main1 (s : N → ℤ) (p t u v : N)
    (h : SpinModel (occupancy 1 534) s p t u v)
    (o : SortedExact 1 (occupancy 1 534) s p t u v)
    (halves : (s p+s t+s u+s v) * (∑ i, s i) > 0) : False :=
  massCert _ 27 62 17407895310 [-3480456247204, 0, 0, 3476974668173, 0, 3483937826297, -135388512915, 4318899167752, 7096301007416, 0, 2364273142764, 1251571617386, 2378199459012, 1255053196448, -5148638140552, -5995785008662, 4598380141206, 4589676193582, -979053801994, -2093496116903, -968609064808, -2090014537841, 694350459947, -5148638140583, -4877861114722, -414869486400, -3199234484188, 154537197787, -3202716063250, 133647723415, 6537339060415, 4318899167690]
    30797 0x400000000000080000000000000020000000000000000000000000080000000000000000000000000000000000000000000000000000000000100200000000000040000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000008000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000040000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000200000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000008000000000080000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000020000200000000000000000000001000010000000000000004000000000000000000000000010000000000000000000000000000000000000000000000000000002000000000000000800000000000000000002000000000000000000000000000000000000000000000000000020000000000000000000000000001000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000400000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000010000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000008000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400004000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000020000000000000000000000000001000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000002000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000040000000000000000000000000000000080000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000040000000000000000000000000002000000000000010000000000000000000000000000000000000000000000000000000000080000000 (by decide +kernel) s p t u v h o halves

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem noModel27 (D H : Nat) (h : (D,H) ∈ labels27) (s : N → ℤ) (p t u v : N)
    (hM : SpinModel (occupancy D H) s p t u v)
    (hO : SortedExact D (occupancy D H) s p t u v)
    (hL : D = 1 → (s p+s t+s u+s v) * (∑ z, s z) > 0) : False := by
  have hS := hO.sorted
  simp only [labels27,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact main0 s p t u v hM hS
  · exact main1 s p t u v hM hO (hL rfl)
  · exact main2 s p t u v hM hS
  · exact main3 s p t u v hM hS
  · exact main4 s p t u v hM hS
  · exact main5 s p t u v hM hS
  · exact main6 s p t u v hM hS
  · exact main7 s p t u v hM hS
  · exact main8 s p t u v hM hS
  · exact main9 s p t u v hM hS
  · exact main10 s p t u v hM hS
  · exact main11 s p t u v hM hS
  · exact main12 s p t u v hM hS
  · exact main13 s p t u v hM hS
  · exact main14 s p t u v hM hS
  · exact main15 s p t u v hM hS
  · exact main16 s p t u v hM hS
  · exact main17 s p t u v hM hS
  · exact main18 s p t u v hM hS
  · exact main19 s p t u v hM hS
  · exact main20 s p t u v hM hS
  · exact main21 s p t u v hM hS
  · exact main22 s p t u v hM hS
  · exact main23 s p t u v hM hS
  · exact main24 s p t u v hM hO
  · exact main25 s p t u v hM hS
  · exact main26 s p t u v hM hS
  · exact main27 s p t u v hM hS
  · exact main28 s p t u v hM hS
  · exact main29 s p t u v hM hS
  · exact main30 s p t u v hM hS
  · exact main31 s p t u v hM hS
  · exact main32 s p t u v hM hS
  · exact main33 s p t u v hM hS
  · exact main34 s p t u v hM hS
  · exact main35 s p t u v hM hS
  · exact main36 s p t u v hM hS
  · exact main37 s p t u v hM hS
  · exact main38 s p t u v hM hS
  · exact main39 s p t u v hM hO
  · exact main40 s p t u v hM hO
  · exact main41 s p t u v hM hS
  · exact main42 s p t u v hM hS
  · exact main43 s p t u v hM hS
  · exact main44 s p t u v hM hS
  · exact main45 s p t u v hM hS

end Q6TwoAxis.Pair27
end

namespace Q6TwoAxis.Pair27

theorem pairCover (u : Nat) (x : X) (hx : ordered u x) (k : ℤ)
    (hk : k=1 ∨ k=3 ∨ k=4) (D : Nat) (hd : D ∈ charts k) (E : N ≃ W)
    (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (db : ∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1)
    (shape : Shape k D (fun i => hole x (E i))) :
    ∃ H, (D,H) ∈ labels27 ∧ ∃ G : N ≃ W,
      (∀ i j, near i j = true ↔ edge (G i) (G j)) ∧
      (∀ i : N, H.testBit i.val = true ↔ hole x (G i) = 1) ∧
      ∀ i, occupancy D H i = mass x (G i) := by
  have rows : ∃ l ∈ family D, ∀ i, i ∈ l ↔ hole x (E i) = 1 := by
    rcases hk with rfl|rfl|rfl
    · change D ∈ ([1] : List Nat) at hd
      simp only [List.mem_singleton] at hd
      subst D
      exact case1 _ shape
    · change D ∈ ([22] : List Nat) at hd
      simp only [List.mem_singleton] at hd
      subst D
      exact case22 _ shape
    · change D ∈ ([105,32790,16777238,134217750] : List Nat) at hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl|rfl
      · exact case105 _ shape
      · exact case32790 _ shape
      · exact case16777238 _ shape
      · exact case134217750 _ shape
  obtain ⟨l,h,inl⟩ := rows
  obtain ⟨H,hl,F,adj,fix,hit⟩ := reducePair k D hd l h
  refine ⟨H,hl,F.trans E,fun i j => ?_,fun i => (hit i).trans (inl (F i)),fun i => ?_⟩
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

theorem chart_properties (k : ℤ) (D : Nat) (hk : k=1 ∨ k=3 ∨ k=4)
    (hd : D ∈ charts k) : (oddD D = true ↔ k ≠ 4) ∧ (D=1 → k=1) := by
  rcases hk with rfl|rfl|rfl <;> simp [charts,oddD] at hd ⊢ <;> omega

set_option maxHeartbeats 3000000 in
theorem closed (reject : ∀ D H, (D,H) ∈ labels27 → ∀ s p t i j,
    SpinModel (occupancy D H) s p t i j → SortedExact D (occupancy D H) s p t i j →
    (D = 1 → (s p + s t + s i + s j) * (∑ z, s z) > 0) → False)
    (cap : ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False)
    (u v : Nat) (huv : u + v = 27) (hle : 14 ≤ u)
    (a : Fin (u+1) → Word) (b : Fin (v+1) → Word)
    (ha : segment u a) (hb : segment v b)
    (sep : ∀ i j, a i ≠ b j ∧ ¬edge6 (a i) (b j)) : False := by
  have hu : 14 ≤ u ∧ u ≤ 27 := by omega
  obtain ⟨w,hw⟩ := glue u v huv a b ha hb sep
  obtain ⟨x,hx,lo,hi⟩ := minimum u w hu hw cap
  obtain ⟨fb,hb,tot,ct,capH,need,indep⟩ := bounds u x hu hx hi
  obtain ⟨hk,major,sat⟩ := pigeonholes (doubl x) (hole x) (count u x) lo hi fb hb tot ct capH need
  obtain ⟨E,hE,D,hd,db⟩ := portChart (doubl x) (hole x) (count u x) hk fb hb tot major
    (fun c => (capH c).trans (by split <;> omega)) need indep
  have shape := ofPair u x hx (count u x) ct
    (fun c => (capH c).trans (by split_ifs <;> omega)) need E hE D db
  obtain ⟨H,labels,G,hG,holes,hm⟩ := pairCover u x hx (count u x) hk D hd E hE db shape
  have single := protected_end u x hu hx sat
  let s := fun i => spin x (G i)
  let f := fun i => G.symm (q x i)
  let r : Fin 29 := ⟨u,by omega⟩
  let t : Fin 29 := ⟨u+1,by omega⟩
  obtain ⟨model,wts⟩ := model_transport u x hu hx single (occupancy D H) G hG hm
  have w0 : s (f 0) = wt x 0 := wts 0 (by unfold last; split_ifs <;> omega)
  have wa : s (f r) = wt x r := wts r (by simp only [last,r]; split_ifs <;> omega)
  have wb : s (f t) = wt x t := wts t (by simp only [last,t]; split_ifs <;> omega)
  have we : s (f 28) = wt x 28 := wts 28 (by unfold last; split_ifs <;> omega)
  have prop := chart_properties _ _ hk hd
  have pr : prod4 s (f 0) (f r) (f t) (f 28) = if oddD D then -1 else 1 := by
    rw [prod4,w0,wa,wb,we]
    unfold r t
    simp only [endSign u x hu hk,prop.1]
    split_ifs <;> omega
  refine reject D H labels s (f 0) (f r) (f t) (f 28) model
    (orderExact _ _ _ _ _ _ _ model pr (votes u x hu hx D H labels G hG holes)) ?_
  intro eq
  rw [w0,wa,wb,we]
  exact mass_one u x hu hx (prop.2 eq) cap G

end Q6TwoAxis.Pair27

open Q6TwoAxis
theorem Q6TwoAxis.Pair27.from_cap (h : SnakeInBox.LongestSnakeInTheBox 5 ≤ 13) :
    ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False := by
  intro z inj rel
  have := FiveWordBridge.from_graph h 14 z ⟨inj,rel⟩
  omega

open private OMA.R_SnakeInBox_snake_small_dimensions_R1.hi5 from OMAReductions.R_SnakeInBox_snake_small_dimensions_R1

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1.H4 := by
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  have oriented (a c : Nat) (l : Fin (a+1) → Fin 6 → Bool)
      (r : Fin (c+1) → Fin 6 → Bool)
      (hl : ord a l) (hr : ord c r)
      (sep : ∀ i j, l i ≠ r j ∧ ¬ edge (l i) (r j)) (long : c ≤ a) :
      a + c ≤ 26 := by
    apply Classical.byContradiction
    intro hTooLong
    let u := min 27 a
    let v := 27 - u
    have upl : u ≤ a := by dsimp [u]; omega
    have vpr : v ≤ c := by dsimp [v,u]; omega
    have length : u + v = 27 := by dsimp [v,u]; omega
    have range : 14 ≤ u ∧ u ≤ 27 := by dsimp [u]; omega
    let x := fun i : Fin (u+1) => l ⟨i.val,by omega⟩
    let y := fun j : Fin (v+1) => r ⟨j.val,by omega⟩
    have hx : ord u x := by
      constructor
      · intro i j e
        exact Fin.ext (congrArg (@Fin.val (a+1)) (hl.1 e))
      · intro i j
        exact hl.2 ⟨i.val,by omega⟩ ⟨j.val,by omega⟩
    have hy : ord v y := by
      constructor
      · intro i j e
        exact Fin.ext (congrArg (@Fin.val (c+1)) (hr.1 e))
      · intro i j
        exact hr.2 ⟨i.val,by omega⟩ ⟨j.val,by omega⟩
    exact Pair27.closed Pair27.noModel27
      (Pair27.from_cap OMA.R_SnakeInBox_snake_small_dimensions_R1.hi5)
      u v length range.1 x y hx hy
      (fun i j => sep ⟨i.val,by omega⟩ ⟨j.val,by omega⟩)
  intro a c l r hl hr sep
  by_cases h : c ≤ a
  · exact oriented a c l r hl hr sep h
  · have rev (j) (i) : r j ≠ l i ∧ ¬ edge (r j) (l i) := by
      refine ⟨fun e => (sep i j).1 e.symm, ?_⟩
      rintro ⟨k,ne,same⟩
      exact (sep i j).2 ⟨k,Ne.symm ne,fun t ht => (same t ht).symm⟩
    rw [Nat.add_comm]
    exact oriented c a r l hr hl rev (by omega)
