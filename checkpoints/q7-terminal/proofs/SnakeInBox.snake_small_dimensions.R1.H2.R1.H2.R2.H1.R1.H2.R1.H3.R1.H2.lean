import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1
import Mathlib

/- Singleton and 26-edge run. Project on a least-used coordinate.
  Include unbalanced 3+5 hole distributions. Occupancy certificates
  give two supports, both transported to the same archived donor.
  Light-side degree certificates exclude every endpoint placement. -/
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
namespace Q6TwoAxis.Pair26

abbrev Word := Fin 6 → Bool
abbrev X := Fin 28 → Word

def edge6 (x y : Word) := ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

def seq (u : Nat) (i j : Fin 28) :=
  (i.val + 1 = j.val ∧ i.val ≠ u) ∨ (j.val + 1 = i.val ∧ j.val ≠ u)

def ordered (u : Nat) (x : X) :=
  Function.Injective x ∧ ∀ i j, edge6 (x i) (x j) ↔ seq u i j

def q (x : X) (i : Fin 28) : W := fun a => x i a.succ
def wt (x : X) (i : Fin 28) : ℤ := if x i 0 then -1 else 1

def last (u : Nat) (i : Fin 28) : ℤ :=
  (if i = 0 then 1 else 0) + (if i.val = u then 1 else 0) +
  (if i.val = u+1 then 1 else 0) + (if i = 27 then 1 else 0)

def push (x : X) (f : Fin 28 → ℤ) (v : W) : ℤ :=
  ∑ i, if q x i = v then f i else 0

def mass (x : X) := push x (fun _ => 1)
def spin (x : X) := push x (wt x)
def occ (x : X) (v : W) : ℤ := if ∃ i, q x i = v then 1 else 0
def hole (x : X) (v : W) : ℤ := 1 - occ x v
def doubl (x : X) (v : W) : ℤ := mass x v - occ x v

def flips (u : Nat) (x : X) (a : Fin 6) : ℤ :=
  ∑ i : Fin 27, if i.val ≠ u ∧ x i.castSucc a ≠ x i.succ a then 1 else 0
def count (u : Nat) (x : X) : ℤ := flips u x 0

end Q6TwoAxis.Pair26
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

theorem adjPush (x : X) (f : Fin 28 → ℤ) (u : W) :
    A (push x f) u = ∑ i, if edge u (q x i) then f i else 0 := by
  unfold A push
  calc
    _ = ∑ v, ∑ i, if q x i = v then (if edge u v then f i else 0) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro v _
      by_cases h : edge u v <;> simp [h]
    _ = _ := by rw [Finset.sum_comm]; simp

theorem adj (u : Nat) (x : X) (hx : ordered u x) (i j : Fin 28) :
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

theorem degree (u : Nat) (hu : 14 ≤ u ∧ u ≤ 26) (i : Fin 28) :
    (∑ j, if seq u i j then (1 : ℤ) else 0) = 2 - last u i := by
  have prev : (∑ j : Fin 28, if j.val+1=i.val ∧ j.val ≠ u then (1:ℤ) else 0) =
      if i = 0 ∨ i.val = u+1 then 0 else 1 := by
    by_cases z : i = 0 ∨ i.val = u+1
    · have no (j : Fin 28) : ¬(j.val+1=i.val ∧ j.val ≠ u) := by omega
      rw [if_pos z]; simp [no]
    · let p : Fin 28 := ⟨i.val-1,by omega⟩
      have e (j : Fin 28) : j.val+1=i.val ∧ j.val ≠ u ↔ j=p := by
        rw [Fin.ext_iff]; dsimp [p]; omega
      rw [if_neg z]; simp only [e,Fintype.sum_ite_eq']
  have next : (∑ j : Fin 28, if i.val+1=j.val ∧ i.val ≠ u then (1:ℤ) else 0) =
      if i = 27 ∨ i.val = u then 0 else 1 := by
    by_cases z : i = 27 ∨ i.val = u
    · have no (j : Fin 28) : ¬(i.val+1=j.val ∧ i.val ≠ u) := by omega
      rw [if_pos z]; simp [no]
    · let p : Fin 28 := ⟨i.val+1,by omega⟩
      have e (j : Fin 28) : i.val+1=j.val ∧ i.val ≠ u ↔ j=p := by
        rw [Fin.ext_iff]; dsimp [p]; omega
      rw [if_neg z]; simp only [e,Fintype.sum_ite_eq']
  have split (j : Fin 28) : (if seq u i j then (1:ℤ) else 0) =
      (if i.val+1=j.val ∧ i.val ≠ u then 1 else 0) +
      (if j.val+1=i.val ∧ j.val ≠ u then 1 else 0) := by
    unfold seq
    split <;> split <;> split <;> omega
  simp only [split,Finset.sum_add_distrib,prev,next]
  unfold last
  split <;> split <;> split <;> split <;> try omega

theorem atMostTwo (u : Nat) (x : X) (hx : ordered u x) (i j : Fin 28) (e : q x i = q x j) :
    i = j ∨ seq u i j := by
  by_cases z : x i 0 = x j 0
  · exact .inl (hx.1 (funext fun k => Fin.cases z (fun t => congrFun e t) k))
  · exact .inr ((adj u x hx i j).mpr (.inr ⟨z,e⟩))

theorem crossing (u : Nat) (x : X) (hx : ordered u x) (i : Fin 27) :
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
  by_cases two : ∃ i : Fin 27, q x i.castSucc = v ∧ q x i.succ = v
  · right; right
    obtain ⟨i,hi,hj⟩ := two
    have sites (j : Fin 28) : q x j = v ↔ j = i.castSucc ∨ j = i.succ := by
      constructor
      · intro h
        have l := atMostTwo u x hx j i.castSucc (h.trans hi.symm)
        have r := atMostTwo u x hx j i.succ (h.trans hj.symm)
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

    have ne := ((crossing u x hx i).mp (hi.trans hj.symm)).2
    have me : mass x v = 2 := by unfold mass; rw [pushTwo]; rfl
    have oe : occ x v = 1 := if_pos ⟨_,hi⟩
    refine ⟨oe,me,?_,by unfold doubl; rw [me,oe]; decide⟩
    unfold spin; rw [pushTwo]; unfold wt
    cases h : x i.castSucc 0 <;> cases e : x i.succ 0 <;>
      simp only [e,h] at ne <;> first | contradiction | decide
  have notBoth (i : Fin 27) : ¬ (q x i.castSucc = v ∧ q x i.succ = v) := fun t => two ⟨_,t⟩
  by_cases yes : ∃ i, q x i = v
  · right; left
    obtain ⟨i,hi⟩ := yes
    have unique (j) : q x j = v ↔ j=i := by
      refine ⟨?_, fun h => h.symm ▸ hi⟩
      intro h
      rcases atMostTwo u x hx j i (h.trans hi.symm) with eq | e | e
      · exact eq
      · let k : Fin 27 := ⟨j.val,by omega⟩
        have a : k.castSucc = j := Fin.ext rfl
        have b : k.succ = i := Fin.ext e.1
        exact False.elim (notBoth k (by rw [a,b]; exact ⟨h,hi⟩))
      · let k : Fin 27 := ⟨i.val,by omega⟩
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

namespace Q6TwoAxis.Pair26

def segment (k : Nat) (v : Fin (k+1) → Word) :=
  Function.Injective v ∧ ∀ i j, edge6 (v i) (v j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

theorem glue (u v : Nat) (huv : u + v = 26) (a : Fin (u+1) → Word) (b : Fin (v+1) → Word)
    (ha : segment u a) (hb : segment v b)
    (sep : ∀ i j, a i ≠ b j ∧ ¬edge6 (a i) (b j)) : ∃ x : X, ordered u x := by
  let x := fun i : Fin 28 =>
    if h : i.val ≤ u then a ⟨i.val,by omega⟩ else b ⟨i.val - (u+1),by omega⟩
  have both (i j : Fin 28) : (x i = x j → i = j) ∧ (edge6 (x i) (x j) ↔ seq u i j) := by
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

end Q6TwoAxis.Pair26

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

theorem allFlips (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 26) (hx : ordered u x) :
    (∑ i, flips u x i) = 26 := by
  have uniq (i : Fin 27) :
      (∑ a, if i.val ≠ u ∧ x i.castSucc a ≠ x i.succ a then (1:ℤ) else 0) =
      1 - (if (⟨u,by omega⟩ : Fin 27) = i then 1 else 0) := by
    by_cases h : i.val = u
    · simp [h,show (⟨u,by omega⟩ : Fin 27) = i from Fin.ext h.symm]
    obtain ⟨a,n,same⟩ := (hx.2 i.castSucc i.succ).mpr (.inl ⟨rfl,h⟩)
    have e (j : Fin 6) : (i.val ≠ u ∧ x i.castSucc j ≠ x i.succ j) ↔ a = j :=
      ⟨fun t => Classical.byContradiction (fun ne => t.2 (same j (Ne.symm ne))),
       fun d => ⟨h,d ▸ n⟩⟩
    have d : (⟨u,by omega⟩ : Fin 27) ≠ i := fun a => h (congrArg Fin.val a.symm)
    simp only [e,Fintype.sum_ite_eq,if_neg d,Int.sub_zero]
  unfold flips
  rw [Finset.sum_comm]
  simp only [uniq,Finset.sum_sub_distrib,Fintype.sum_ite_eq]
  simp

theorem positive (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 26) (hx : ordered u x)
    (cap : ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False) :
    1 ≤ count u x := by
  by_contra h
  let f (j : Fin 27) : ℤ := if j.val ≠ u ∧ x j.castSucc 0 ≠ x j.succ 0 then 1 else 0
  have top : ∑ j, f j ≤ ∑ _ : Fin 27, (0:ℤ) := by
    rw [Finset.sum_const_zero]
    change count u x ≤ 0
    omega
  have zero := sharpZ (fun _ : Fin 27 => 0) f (by intro i; unfold f; split <;> omega) top
  have fixed (n : Nat) (hn : n ≤ 14) : x ⟨n,by omega⟩ 0 = x 0 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let i : Fin 27 := ⟨n,by omega⟩
      have e : x i.castSucc 0 = x i.succ 0 := by
        by_contra d
        have z := zero i
        unfold f at z
        rw [if_pos ⟨show i.val ≠ u from by dsimp [i]; omega,d⟩] at z
        omega
      exact e.symm.trans (ih (by omega))
  let pos (i : Fin 15) : Fin 28 := ⟨i.val, by omega⟩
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

theorem minimum (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 26) (hx : ordered u x)
    (cap : ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False) :
    ∃ y, ordered u y ∧ 1 ≤ count u y ∧ count u y ≤ 4 ∧ (∀ a, count u y ≤ flips u y a) := by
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
  exact ⟨by omega,fun i => eq.symm ▸ h (p i) (Finset.mem_univ _)⟩

end Q6TwoAxis.Pair26
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

theorem dblSteps (u : Nat) (x : X) (hx : ordered u x) (v : W) :
    doubl x v = ∑ i : Fin 27, if q x i.castSucc = v ∧ q x i.succ = v then 1 else 0 := by
  by_cases two : ∃ i : Fin 27, q x i.castSucc = v ∧ q x i.succ = v
  · obtain ⟨i,hi,hj⟩ := two
    have sites (j : Fin 28) : q x j = v ↔ j = i.castSucc ∨ j = i.succ := by
      constructor
      · intro h
        have l := atMostTwo u x hx j i.castSucc (h.trans hi.symm)
        have r := atMostTwo u x hx j i.succ (h.trans hj.symm)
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

    have row (j : Fin 27) : q x j.castSucc = v ∧ q x j.succ = v ↔ j=i := by
      have a : i.castSucc.val = i.val := rfl
      have b : j.castSucc.val = j.val := rfl
      have c : i.succ.val = i.val + 1 := rfl
      have d : j.succ.val = j.val + 1 := rfl
      rw [sites,sites]; omega

    have me : mass x v = 2 := by unfold mass; rw [pushTwo]; rfl
    have oe : occ x v = 1 := if_pos ⟨_,hi⟩
    simp only [doubl,me,oe,row,Fintype.sum_ite_eq']
    decide
  have no (i : Fin 27) : ¬(q x i.castSucc = v ∧ q x i.succ = v) :=
    fun h => two ⟨i,h⟩
  have z : doubl x v = 0 := by
    have notBoth (i : Fin 27) : ¬ (q x i.castSucc = v ∧ q x i.succ = v) := fun t => two ⟨_,t⟩
    by_cases yes : ∃ i, q x i = v
    · obtain ⟨i,hi⟩ := yes
      have unique (j) : q x j = v ↔ j=i := by
        refine ⟨?_, fun h => h.symm ▸ hi⟩
        intro h
        rcases atMostTwo u x hx j i (h.trans hi.symm) with eq | e | e
        · exact eq
        · let k : Fin 27 := ⟨j.val,by omega⟩
          have a : k.castSucc = j := Fin.ext rfl
          have b : k.succ = i := Fin.ext e.1
          exact False.elim (notBoth k (by rw [a,b]; exact ⟨h,hi⟩))
        · let k : Fin 27 := ⟨i.val,by omega⟩
          have a : k.castSucc = i := Fin.ext rfl
          have b : k.succ = j := Fin.ext e.1
          exact False.elim (notBoth k (by rw [a,b]; exact ⟨hi,h⟩))

      have me : mass x v = 1 := by simp only [mass,push,unique,Fintype.sum_ite_eq']
      have oe : occ x v = 1 := if_pos ⟨_,hi⟩
      unfold doubl; rw [me,oe]; decide
    · have never (i) : q x i ≠ v := fun e => yes ⟨i,e⟩
      simp [doubl,mass,push,never,occ]
  simp [no,z]

def crossed (x : X) (i : Fin 27) : Prop := q x i.castSucc = q x i.succ

theorem sumDoubl (u : Nat) (x : X) (hx : ordered u x) (f : W → ℤ) :
    ∑ v, doubl x v * f v =
      ∑ i : Fin 27, if crossed x i then f (q x i.castSucc) else 0 := by
  have dist (v : W) : doubl x v * f v =
      ∑ i : Fin 27, if q x i.castSucc = v then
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

theorem sumPush (x : X) (g : Fin 28 → ℤ) (f : W → ℤ) :
    ∑ v, push x g v * f v = ∑ i, g i * f (q x i) := by
  simp only [push,Int.mul_comm (∑ _ : Fin 28, _),sumL,mul_ite,Int.mul_zero]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq,Int.mul_comm]

theorem massEq (x : X) (v : W) : mass x v = occ x v + doubl x v := by
  unfold doubl; omega

theorem total (u : Nat) (x : X) (hx : ordered u x) :
    (∑ v, doubl x v) = count u x ∧ (∑ v, hole x v) = 4 + count u x := by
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

theorem charge (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 26) (hx : ordered u x) :
    tone (q x 0) + tone (q x ⟨u,by omega⟩) + tone (q x ⟨u+1,by omega⟩) + tone (q x 27)
      = -2 * ∑ v, hole x v * tone v := by
  let j : Fin 27 := ⟨u,by omega⟩
  have alt (i : Fin 27) : tone (q x i.castSucc) + tone (q x i.succ) =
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
  have b := finS (fun i : Fin 28 => tone (q x i))
  have c := finE (fun i : Fin 28 => tone (q x i))
  rw [show Fin.last 27 = 27 from rfl] at c
  have d := Finset.sum_congr (s₁ := Finset.univ) rfl (fun (i : Fin 27) _ => alt i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← sumL,Fintype.sum_ite_eq'] at d
  have e : 2 * (∑ i : Fin 28, tone (q x i)) =
      2 * (∑ i : Fin 27, if crossed x i then tone (q x i.castSucc) else 0) +
      (tone (q x j.castSucc) + tone (q x j.succ)) + tone (q x 0) + tone (q x 27) := by
    rw [← d, show ∀ n : ℤ, 2*n=n+n from fun n => by omega]
    refine (congrArg₂ (· + ·) b c).trans ?_
    exact (show ∀ a b c d : ℤ, (a+b)+(d+c)=c+b+a+d by intros; omega) _ _ _ _
  change tone (q x 0) + tone (q x j.castSucc) + tone (q x j.succ) + tone (q x 27) = _
  simp only [hole,Int.sub_mul,Int.one_mul,Finset.sum_sub_distrib,tonesSum]
  omega

end Q6TwoAxis.Pair26
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

theorem massNear (n : Nat) (x : X) (hn : 14 ≤ n ∧ n ≤ 26) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
    A (mass x) u ≤ 2 := by
  obtain ⟨a,h₁,h₂⟩ : ∃ a : Fin 27, q x a.castSucc = u ∧ q x a.succ = u := by
    by_contra h
    have z (a : Fin 27) : ¬(q x a.castSucc = u ∧ q x a.succ = u) := fun w => h ⟨a,w⟩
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
    (fun k : Fin 28 => (if edge u (q x k) then 1 else 0) +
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
  have pos (i : Fin 28) : 0 ≤ last n i := by unfold last; split <;> split <;> split <;> split <;> omega
  have gi := pos i
  have gj := pos j
  omega

theorem need3 (n : Nat) (x : X) (hn : 14 ≤ n ∧ n ≤ 26) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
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

theorem stepOfDouble (n : Nat) (x : X) (_hn : 14 ≤ n ∧ n ≤ 26) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
    ∃ a : Fin 27, q x a.castSucc = u ∧ q x a.succ = u := by
  by_contra h
  have no (a : Fin 27) : ¬(q x a.castSucc = u ∧ q x a.succ = u) :=
    fun w => h ⟨a,w⟩
  rw [dblSteps n x hx u] at hu; simp [no] at hu

theorem independent (n : Nat) (x : X) (hn : 14 ≤ n ∧ n ≤ 26) (hx : ordered n x) (u v : W)
    (hu : doubl x u = 1) (hv : doubl x v = 1) : ¬edge u v := by
  obtain ⟨a,ha,ha'⟩ := stepOfDouble n x hn hx u hu
  obtain ⟨b,hb,hb'⟩ := stepOfDouble n x hn hx v hv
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
  have sides := ((crossing n x hx b).mp (hb.trans hb'.symm)).2
  have around (i : Fin 28) (h : q x i = u) : seq n i b.castSucc ∨ seq n i b.succ := by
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
      4 + count u x + (if c then -1 else 1) * (∑ y, hole x y * tone y) := by
  have b (v : W) :
      2 * (if color v = c then hole x v else 0) =
      hole x v + (if c then -1 else 1) * (hole x v * tone v) := by
    unfold tone
    cases color v <;> cases c <;> simp <;> omega
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => b v)
  rw [← sumL, Finset.sum_add_distrib, ← sumL, (total u x hx).2] at eq
  exact eq

theorem toneBound (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 26) (hx : ordered u x) :
    -2 ≤ (∑ v, hole x v * tone v) ∧ (∑ v, hole x v * tone v) ≤ 2 := by
  have l (y : W) : -1 ≤ tone y ∧ tone y ≤ 1 := by unfold tone; split <;> omega
  have q0 := l (q x 0)
  have q1 := l (q x ⟨u,by omega⟩)
  have q2 := l (q x ⟨u+1,by omega⟩)
  have q3 := l (q x 27)
  have h := charge u x hu hx
  omega

theorem capBound (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 26) (hx : ordered u x)
    (hi : count u x ≤ 4) (c : Bool) :
    (∑ y, if color y = c then hole x y else 0) ≤ (if count u x ≤ 1 then 3 else if count u x ≤ 3 then 4 else 5) := by
  have b := toneBound u x hu hx
  have h := colorEq u x hx c
  cases c <;> simp only [Bool.false_eq_true,if_true,if_false,Int.neg_mul,Int.one_mul] at h <;>
    split <;> omega

theorem bounds (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 26) (hx : ordered u x)
    (hi : count u x ≤ 4) :
    (∀ y, 0 ≤ doubl x y ∧ doubl x y ≤ 1) ∧
    (∀ y, 0 ≤ hole x y ∧ hole x y ≤ 1) ∧
    (∑ y, doubl x y) = count u x ∧ (∑ y, hole x y) = 4 + count u x ∧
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
theorem rotateMin (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 26) (hx : ordered u x)
    (cap : ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False) :
    ∃ p : Fin 6 ≃ Fin 6, let y : X := fun i j => x i (p j); ordered u y ∧ 1 ≤ count u y ∧ count u y ≤ 4 ∧ (∀ a, count u y ≤ flips u y a) := by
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
  refine ⟨p,hy,positive u y hu hy cap,?_⟩
  have eq : count u y = flips u x a := by simp only [count,flips,y,p,Equiv.swap_apply_left]
  exact ⟨by change count u y ≤ 4; omega,fun i => eq.symm ▸ h (p i) (Finset.mem_univ _)⟩

end Q6TwoAxis.Pair26

namespace Q6TwoAxis.Pair26
def bucket1 : List (List N) :=
  ((picks 3 [1,2,4,8,16]).flatMap fun a0 =>
    (picks 2 [3,5,6,9,10,12,15,17,18,20,23,24,27,29,30]).map fun a1 => [] ++ a0 ++ a1)

def bucket9 : List (List N) :=
  ((picks 1 [4,8,16]).flatMap fun a0 =>
    (picks 1 [7,11,19]).flatMap fun a1 =>
    (picks 2 [5,6,9,10,12,15,17,18,20,23,24,27,29,30]).map fun a2 => [1,2] ++ a0 ++ a1 ++ a2)

def bucket129 : List (List N) :=
  ((picks 3 [1,2,4,8,16]).flatMap fun a0 =>
    (picks 3 [3,5,6,15,23]).map fun a1 => [] ++ a0 ++ a1)

def bucket2147483649 : List (List N) :=
  ((picks 3 [1,2,4,8,16]).flatMap fun a0 =>
    (picks 3 [15,23,27,29,30]).map fun a1 => [] ++ a0 ++ a1)

def bucket22 : List (List N) :=
  ((picks 3 [7,8,11,13,14,16,19,21,22,25,26,28,31]).map fun a0 => [0,3,5,6] ++ a0)

def bucket8201 : List (List N) :=
  ((picks 1 [4,8,16]).flatMap fun a0 =>
    (picks 1 [7,11,19]).flatMap fun a1 =>
    (picks 3 [5,9,12,15,29]).map fun a2 => [1,2] ++ a0 ++ a1 ++ a2)

def bucket268435465 : List (List N) :=
  ((picks 1 [4,8,16]).flatMap fun a0 =>
    (picks 1 [7,11,19]).flatMap fun a1 =>
    (picks 3 [12,20,24,29,30]).map fun a2 => [1,2] ++ a0 ++ a1 ++ a2)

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

def family (D : Nat) : List (List N) :=
  if D = 1 then bucket1 else
  if D = 9 then bucket9 else
  if D = 129 then bucket129 else
  if D = 2147483649 then bucket2147483649 else
  if D = 22 then bucket22 else
  if D = 8201 then bucket8201 else
  if D = 268435465 then bucket268435465 else
  if D = 105 then bucket105 else
  if D = 32790 then bucket32790 else
  if D = 16777238 then bucket16777238 else
  if D = 134217750 then bucket134217750 else
  if D = 24585 then bucket24585 else
  if D = 2105353 then bucket2105353 else
  if D = 268443657 then bucket268443657 else
  if D = 2415919113 then bucket2415919113 else []

def zones : List Nat := [1, 9, 129, 2147483649, 22, 8201, 268435465, 105, 32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113]
def labels26 : List (Nat × Nat) := [(1,62),(1,302),(1,65834),(1,316),(1,65836),(1,4126),(1,69646),(1,69658),(1,32798),(1,98318),(1,33050),(1,98330),(1,98584),(1,536870942),(1,536871194),(1,536871196),(1,536936728),(1,8421398),(1,8421638),(1,8487170),(9,246),(9,2166),(9,2406),(9,524646),(9,694),(9,2614),(9,524854),(9,590374),(9,1206),(9,3126),(9,525366),(9,590886),(9,4278),(9,6198),(9,528438),(9,4518),(9,69798),(9,6438),(9,528678),(9,71718),(9,593958),(9,16777398),(9,16779318),(9,16777638),(9,16779558),(9,17301798),(9,536871094),(9,536873014),(9,536873254),(9,537395494),(9,1073742006),(9,1073743926),(9,1073744166),(9,1074266406),(9,37014),(9,38934),(9,561174),(9,626694),(9,1052822),(9,1054742),(9,1053062),(9,1054982),(9,1577222),(9,8392854),(9,8394774),(9,8917014),(9,8395014),(9,8917254),(9,8460294),(9,536875158),(9,536877078),(9,537399318),(9,536940678),(9,537464838),(9,1610612886),(9,1610614806),(129,126),(129,366),(129,65898),(129,33070),(129,98350),(129,98602),(129,33084),(129,98364),(129,98604),(129,8487178),(129,8487192),(2147483649,142639126),(2147483649,142639378),(2147483649,142704912),(22,2537),(22,66025),(22,524777),(22,33554921),(22,2147484137),(22,10473),(22,526569),(22,2099433),(22,33556713),(22,268437737),(22,2147485929),(22,100663529),(22,2181038313),(22,10601),(22,67945),(22,526697),(22,2099561),(22,33556841),(22,268437865),(22,2147486057),(22,33620329),(22,2147549545),(22,2621801),(22,34079081),(22,268960105),(22,2148008297),(22,100663657),(22,2181038441),(22,26729),(22,534633),(22,4204649),(22,33564777),(22,67119209),(22,2147493993),(22,34080873),(22,268961897),(22,2148010089),(22,35653737),(22,69208169),(22,2149582953),(22,100665449),(22,301992041),(22,2181040233),(22,2415921257),(22,369098857),(22,2248147049),(8201,4790),(8201,6710),(8201,528950),(8201,70310),(8201,594470),(8201,536871606),(8201,536873526),(8201,537395766),(8201,537461286),(8201,37046),(8201,38966),(8201,561206),(8201,39206),(8201,561446),(8201,626726),(8201,536875190),(8201,536877110),(8201,537399350),(8201,536875430),(8201,536940710),(8201,536877350),(8201,537399590),(8201,536942630),(8201,537464870),(8201,536907926),(8201,536909846),(8201,537432086),(8201,537497606),(268435465,17830038),(268435465,17831958),(268435465,537923734),(268435465,537925654),(268435465,537923974),(268435465,537925894),(268435465,538448134),(268435465,1610616982),(268435465,1610618902),(268435465,1611141142),(268435465,1610682502),(268435465,1611206662),(105,38550),(105,136854),(105,8394390),(105,16782998),(105,134223510),(105,394902),(105,1181334),(105,16909974),(105,537003670),(105,1073874582),(105,9438870),(105,17827478),(105,135267990),(105,537921174),(105,150996630),(105,553649814),(105,1610614422),(105,151126678),(105,1090650774),(105,151257750),(105,553910934),(105,1610875542),(105,687866518),(105,1224737430),(105,1761607830),(32790,10729),(32790,2147486185),(32790,26857),(32790,76009),(32790,534761),(32790,4204777),(32790,33564905),(32790,67119337),(32790,2147494121),(32790,2147551465),(32790,2148010217),(32790,2149583081),(32790,2181040361),(32790,2415921385),(32790,26985),(32790,2147494249),(32790,92265),(32790,551017),(32790,33581161),(32790,2147510377),(32790,2147559529),(32790,2148018281),(32790,2151688297),(32790,2181048425),(32790,2214602857),(16777238,33620457),(16777238,100663785),(16777238,369098985),(16777238,33622377),(16777238,268503401),(16777238,100665705),(16777238,301992297),(16777238,100729193),(16777238,2181103977),(16777238,101187945),(16777238,302514537),(16777238,369099113),(16777238,2248147305),(16777238,369100905),(16777238,2516582505),(134217750,34081001),(134217750,2148010217),(134217750,100665577),(134217750,2181040361),(134217750,2248147177),(134217750,34081129),(134217750,2148010345),(134217750,100665705),(134217750,2181040489),(134217750,101187945),(134217750,2181562729),(134217750,2248147305),(134217750,34089065),(134217750,67643497),(134217750,2148018281),(134217750,100673641),(134217750,2181048425),(134217750,2214602857),(134217750,101189737),(134217750,302516329),(134217750,2181564521),(134217750,2416445545),(134217750,102762601),(134217750,2183137385),(134217750,2216691817),(134217750,369100905),(134217750,2248149097),(134217750,2449475689),(134217750,2248155241),(134217750,2516582505),(24585,37110),(24585,39030),(24585,561270),(24585,39270),(24585,561510),(24585,626790),(24585,39990),(24585,562230),(24585,627750),(24585,1074303030),(24585,1074303270),(24585,1074368550),(24585,1611239430),(2105353,537002678),(2105353,537004598),(2105353,537004838),(2105353,537527078),(2105353,537922102),(2105353,538444342),(2105353,537985702),(2105353,537922342),(2105353,538444582),(2105353,537987622),(2105353,538509862),(2105353,537925926),(2105353,538448166),(2105353,545788198),(2105353,545331238),(268443657,537923766),(268443657,537925686),(268443657,538447926),(268443657,537924006),(268443657,537989286),(268443657,537925926),(268443657,538448166),(268443657,537991206),(268443657,538513446),(268443657,553654326),(268443657,554176566),(268443657,553652646),(268443657,553717926),(268443657,554176806),(268443657,553719846),(268443657,554242086),(268443657,1611141174),(268443657,1610682534),(268443657,1611141414),(268443657,1610684454),(268443657,1611206694),(268443657,538022022),(268443657,538023942),(268443657,538546182),(268443657,1611239430),(2415919113,1610649750),(2415919113,1610651670),(2415919113,1611173910),(2415919113,1611239430),(2415919113,1619007510),(2415919113,1619529750),(2415919113,1619529990),(2415919113,1619073030)]
end Q6TwoAxis.Pair26

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
open Area

structure Shape (k : ℤ) (D : Nat) (f : N → ℤ) : Prop where
  bit : ∀ i, 0 ≤ f i ∧ f i ≤ 1
  total : score f (List.finRange 32) = 4 + k
  cap : ∀ c, score f (side c) ≤ if k = 1 then 3 else 4
  port : ∀ i : N, D.testBit i.val → f i = 0 ∧ 3 ≤ score f (neighbors i)

theorem ofPair (u : Nat) (x : X) (hx : ordered u x) (k : ℤ)
    (total : (∑ y, hole x y) = 4 + k)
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

end Q6TwoAxis.Pair26
end

namespace Q6TwoAxis.Pair26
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
  have core : score f [1,2,4,8,16] = (3 : Nat) ∧ score f [3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] = (2 : Nat) ∧ f 0 = 0 ∧ f 7 = 0 ∧ f 11 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 19 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 28 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨s0,s1,z0,z7,z11,z13,z14,z19,z21,z22,z25,z26,z28,z31⟩ := core
  have p0 := pick f h.bit [1,2,4,8,16] 3 s0
  have p1 := pick f h.bit [3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] 2 s1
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
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case9 (f : N → ℤ) (h : Shape 2 9 f) :
    ∃ l ∈ family 9, ∀ i, i ∈ l ↔ f i = 1 := by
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
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t3
  have core : f 1 = 1 ∧ f 2 = 1 ∧ score f [4,8,16] = (1 : Nat) ∧ score f [7,11,19] = (1 : Nat) ∧ score f [5,6,9,10,12,15,17,18,20,23,24,27,29,30] = (2 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 28 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,s0,s1,s2,z0,z3,z13,z14,z21,z22,z25,z26,z28,z31⟩ := core
  have p0 := pick f h.bit [4,8,16] 1 s0
  have p1 := pick f h.bit [7,11,19] 1 s1
  have p2 := pick f h.bit [5,6,9,10,12,15,17,18,20,23,24,27,29,30] 2 s2
  let yes : List N := [1,2]
  let no : List N := [0,3,13,14,21,22,25,26,28,31]
  let extra : List N := [4,8,16] ++ [7,11,19] ++ [5,6,9,10,12,15,17,18,20,23,24,27,29,30]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z13,z14,z21,z22,z25,z26,z28,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket9
  unfold bucket9
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case129 (f : N → ℤ) (h : Shape 2 129 f) :
    ∃ l ∈ family 129, ∀ i, i ∈ l ↔ f i = 1 := by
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
  obtain ⟨e7,t7⟩ := h.port 7 (by decide)
  rw [show neighbors 7 = [3,5,6,15,23] from by decide +kernel] at t7
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t7
  have core : score f [1,2,4,8,16] = (3 : Nat) ∧ score f [3,5,6,15,23] = (3 : Nat) ∧ f 0 = 0 ∧ f 7 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 11 = 0 ∧ f 12 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 19 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 29 = 0 ∧ f 30 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨s0,s1,z0,z7,z9,z10,z11,z12,z13,z14,z17,z18,z19,z20,z21,z22,z24,z25,z26,z27,z28,z29,z30,z31⟩ := core
  have p0 := pick f h.bit [1,2,4,8,16] 3 s0
  have p1 := pick f h.bit [3,5,6,15,23] 3 s1
  let yes : List N := []
  let no : List N := [0,7,9,10,11,12,13,14,17,18,19,20,21,22,24,25,26,27,28,29,30,31]
  let extra : List N := [1,2,4,8,16] ++ [3,5,6,15,23]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp [yes]) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z7,z9,z10,z11,z12,z13,z14,z17,z18,z19,z20,z21,z22,z24,z25,z26,z27,z28,z29,z30,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket129
  unfold bucket129
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case2147483649 (f : N → ℤ) (h : Shape 2 2147483649 f) :
    ∃ l ∈ family 2147483649, ∀ i, i ∈ l ↔ f i = 1 := by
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
  obtain ⟨e31,t31⟩ := h.port 31 (by decide)
  rw [show neighbors 31 = [15,23,27,29,30] from by decide +kernel] at t31
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t31
  have core : score f [1,2,4,8,16] = (3 : Nat) ∧ score f [15,23,27,29,30] = (3 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 5 = 0 ∧ f 6 = 0 ∧ f 7 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 11 = 0 ∧ f 12 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 19 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 28 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨s0,s1,z0,z3,z5,z6,z7,z9,z10,z11,z12,z13,z14,z17,z18,z19,z20,z21,z22,z24,z25,z26,z28,z31⟩ := core
  have p0 := pick f h.bit [1,2,4,8,16] 3 s0
  have p1 := pick f h.bit [15,23,27,29,30] 3 s1
  let yes : List N := []
  let no : List N := [0,3,5,6,7,9,10,11,12,13,14,17,18,19,20,21,22,24,25,26,28,31]
  let extra : List N := [1,2,4,8,16] ++ [15,23,27,29,30]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp [yes]) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z5,z6,z7,z9,z10,z11,z12,z13,z14,z17,z18,z19,z20,z21,z22,z24,z25,z26,z28,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket2147483649
  unfold bucket2147483649
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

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
  have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [7,8,11,13,14,16,19,21,22,25,26,28,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 12 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b0,b3,b5,b6,s0,z1,z2,z4,z9,z10,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩ := core
  have p0 := pick f h.bit [7,8,11,13,14,16,19,21,22,25,26,28,31] 3 s0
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
theorem case8201 (f : N → ℤ) (h : Shape 3 8201 f) :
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
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t3 t13
  have core : f 1 = 1 ∧ f 2 = 1 ∧ score f [4,8,16] = (1 : Nat) ∧ score f [7,11,19] = (1 : Nat) ∧ score f [5,9,12,15,29] = (3 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 6 = 0 ∧ f 10 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 30 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,s0,s1,s2,z0,z3,z6,z10,z13,z14,z17,z18,z20,z21,z22,z23,z24,z25,z26,z27,z28,z30,z31⟩ := core
  have p0 := pick f h.bit [4,8,16] 1 s0
  have p1 := pick f h.bit [7,11,19] 1 s1
  have p2 := pick f h.bit [5,9,12,15,29] 3 s2
  let yes : List N := [1,2]
  let no : List N := [0,3,6,10,13,14,17,18,20,21,22,23,24,25,26,27,28,30,31]
  let extra : List N := [4,8,16] ++ [7,11,19] ++ [5,9,12,15,29]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z6,z10,z13,z14,z17,z18,z20,z21,z22,z23,z24,z25,z26,z27,z28,z30,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket8201
  unfold bucket8201
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case268435465 (f : N → ℤ) (h : Shape 3 268435465 f) :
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
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t3 t28
  have core : f 1 = 1 ∧ f 2 = 1 ∧ score f [4,8,16] = (1 : Nat) ∧ score f [7,11,19] = (1 : Nat) ∧ score f [12,20,24,29,30] = (3 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 5 = 0 ∧ f 6 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,s0,s1,s2,z0,z3,z5,z6,z9,z10,z13,z14,z15,z17,z18,z21,z22,z23,z25,z26,z27,z28,z31⟩ := core
  have p0 := pick f h.bit [4,8,16] 1 s0
  have p1 := pick f h.bit [7,11,19] 1 s1
  have p2 := pick f h.bit [12,20,24,29,30] 3 s2
  let yes : List N := [1,2]
  let no : List N := [0,3,5,6,9,10,13,14,15,17,18,21,22,23,25,26,27,28,31]
  let extra : List N := [4,8,16] ++ [7,11,19] ++ [12,20,24,29,30]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z5,z6,z9,z10,z13,z14,z15,z17,z18,z21,z22,z23,z25,z26,z27,z28,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket268435465
  unfold bucket268435465
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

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
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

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
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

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
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case24585 (f : N → ℤ) (h : Shape 4 24585 f) :
    ∃ l ∈ family 24585, ∀ i, i ∈ l ↔ f i = 1 := by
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
  change score f _ ≤ 4 at cap0 cap1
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
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case2105353 (f : N → ℤ) (h : Shape 4 2105353 f) :
    ∃ l ∈ family 2105353, ∀ i, i ∈ l ↔ f i = 1 := by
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
  change score f _ ≤ 4 at cap0 cap1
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
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case268443657 (f : N → ℤ) (h : Shape 4 268443657 f) :
    ∃ l ∈ family 268443657, ∀ i, i ∈ l ↔ f i = 1 := by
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
  change score f _ ≤ 4 at cap0 cap1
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
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case2415919113 (f : N → ℤ) (h : Shape 4 2415919113 f) :
    ∃ l ∈ family 2415919113, ∀ i, i ∈ l ↔ f i = 1 := by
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
  change score f _ ≤ 4 at cap0 cap1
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
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

end Q6TwoAxis.Pair26

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
namespace Stabilizer26
open Stabilizer

def Row (D : Nat) (rules : List Nat) (l : List N) (n : Nat) : Bool :=
  match rules[n]? with
  | some t => labels26.contains (D, bitmap t l)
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
   1529451041471011278576686140956149044131415009773801504,
   1530900663897394314649119918822676262572675626300905728,
   1529450852890514538049933899462179296013154572290267168,
   1530900663896854780491091933540684445636097935799656704,
   1529450852889975003891905914180187479076576881789018144,
   1530900852477531365737186836795318132733217603450245376,
   1530900286736041144156930112313408888378436290999556352,
   1529306494106436965612749965350519896370212380810463296,
   1530611569168245688721247567611417967050270368374217216,
   1530804487568174846533248043246226578850134311142214144,
   1529113575706507807800749489715711284570348438042466368,
   1530611569167706154563219582329426150113692677872968192,
   1530804487567815157094562719724898700892415850808019456,
   1529113575705968273642721504433719467633770747541217344,
   1530225732368027683658561292820472865492824022503856640,
   1526455054547535516735689985164735679171571149110297120,
   1520462892120087252526945432087939201133622990299732512,
   1520414709665229148205633373552729485213222113978620224,
   1526455054547175827297004661643407801213852688776102432,
   1520462892119547718368917446805947384197045299798483488,
   1520414709664689614047605388270737668276644423477371200,
   1508478567264831034670771002413018367100008212344150560,
   1526406872092677412414377926629525963251170272789184832,
   1529306164090567669690933542736072837163256615214286944,
   1529113434271135252405685308595233973481653109929824352,
   1530804204697429735743119681005271956672743654916918016,
   1530610909135967562719586737100532031699781146680517376,
   1530803827536076565250929874496004582478504319615568640,
   1530225638077779313395185172073487991433693803762094848,
   1529112868529105496667400598831332912190294106977886304,
   1520414568229856592810569192432252174124526785865978208,
   1526454771676790405945561622923781056994180492885000992,
   1530803827535806798171915881855008674010215474364992512,
   1520462232087809126525284601577053265783133768606032672,
   1508478472974582664407394881666033493040877993602388768,
   1520414002487826837072284482668351112833167782914040160,
   1526454394515437235453371816414513682799941157583651616,
   1526406542076808116492561504015078904044214507193008480,
   1526117494492783675696377213177313045551374358637200192,
   1530225638077509546316171179432492082965404958511518720,
   1508478472974312897328380889025037584572589148351812640,
   1519739495264937561705603723548907526977120623789220672,
   1519739448119813376573915663175415089947555514418340448,
   1526117447347659490564689152803820608521809249266319968,
   1525731657692565670633690938386367943993928012766839616,
   1508333925610008351443458706060404345279675364639050560,
   1530804204696800279225420364842948170246736349332147200,
   1526454771676160949427862306761457270568173187300230176,
   1526117494492154219178677897014989259125367053052429376,
   1526116787315291442203356991412602703681890412489098336,
   1529306164089893251993398561133583065992534502087755904,
   1529113434270460834708150326992744202310930996803293312,
   1529112868528970613127893602510834957956149684352604288,
   1520414568229182175113034210829762402953804672739447168,
   1520414002487691953532777486347853158599023360288758144,
   1526454394515167468374357823773517774331652312333075488,
   1526406542076133698795026522412589132873492394066477440,
   1519739448119678493034408666854917135713411091793058432,
   1526117447346985072867154171201330837351087136139788928,
   1525731657692295903554676945745372035525639167516263488,
   1508333925609738584364444713419408436811386519388474432,
   1526116787315246481023521325972436718937175604947338112,
   1525731327676426607632860523130924976318683401920087136,
   1508333595593869288442628290804961377604430753792298080,
   1530900286735861299437587450552744949399577060832502016,
   1529450475728981522838401431192247982840056006821863456,
   1530611474877997318457871446864433092991140149632455424,
   1520462797829838882263569311340954327074492771557970720,
   1530225449497012805789418937938522334847144521027984384,
   1508478284393816156801628647531067836454328710868278304,
   1525731610547441485502002878012875506964362903395959392,
   1508333878464884166311770645686911908250110255268170336,
   1529305786928899770939894078145643569756013627120601216,
   1526406164915140217741522039424649636636971519099322752,
   1519739353829430122771032546107932261654280873051296640,
   1529451041470651589138000817434821166173696549439606816,
   1529450475729161367557744092952911921818915236988917792,
   1529306494106077276174064641829192018412493920476268608,
   1530611474877367861940172130702109306565132844047684608,
   1530225732367847838939218631059808926513964792336802304,
   1520462797829209425745869995178630540648485465973199904,
   1508478567264651189951428340652354428121148982177096224,
   1526406872092317722975692603108198085293451812454990144,
   1529305786929214499198743736226805462969017279912937568,
   1530610909135877640359915406220200062210351531596995584,
   1530225449497102728149090268818854304336574136111506176,
   1520462232087719204165613270696721296293704153522510880,
   1508478284393906079161299978411399805943758325951800096,
   1526406164915454946000371697505811529849975171891659104,
   1519739495264847639345932392668575557487691008705698880,
   1519739353829475083950868211548098246398995680593056864,
   1525731610547126757243153219931713613751359250603623040,
   1508333878464569438052920987605750015037106602475833984,
   1525731327676381646453024857690758991573968594378326912,
   1508333595593824327262792625364795392859715946250537856,
   1528727738906109958018720553164102244034042862005051456,
   1520318250465264569299633135735325179313290142594632512,
   1508430384809972930349458943877808651179607336023038272,
   1528727408890240662096904130549655184827087096408875104,
   1520318203320140384167945075361832742283725033223752288,
   1508430243374600374954394762757331340090912007910396256,
   1528727597470602519084149375723126978711203111267127424,
   1528727408890105778557397134229157230592942673783593088,
   1520318203319465966470410093759342971113002920097221248,
   1520317543287727374626777248530448852699091388904770432,
   1508141007209809426552444237784599825011522576620477504,
   1508140865774436871157380056664122513922827248507835488,
   1528727738906289802738063214924766183012902092172105792,
   1520318250464635112781933819573001392887282837009861696,
   1508430384809793085630116282117144712200748105855983936,
   1528727597470917247342999033804288871924206764059463776,
   1520317543287772335806612913970614837443806196446530656,
   1508430243374285646695545104676169446877908355118059904,
   1508141007209899348912115568664931794500952191703999296,
   1508140865774391909977544391223956529178112440966075264,
   1508430054793923789708299859502697652993792340259807584,
   1508430054793788906168792863182199698759647917634525568,
   1508140960064775163780427508291439357471387082333119072,
   1508140960064640280240920511970941403237242659707837056]
def refs1 : List Nat :=
  [0,1,2,3,0,0,4,5,6,6,7,7,0,1,8,9,10,11,10,12,13,14,13,15,10,
   15,8,16,17,18,16,19,20,21,19,22,16,23,22,24,25,26,27,28,29,26,30,28,29,24,
   31,32,33,34,35,32,36,37,38,35,39,40,41,42,39,43,44,45,46,47,48,49,0,50,2,
   9,17,51,52,47,53,33,40,51,54,48,55,56,57,41,49,58,59,60,61,62,4,12,20,50,
   63,64,27,34,42,0,1,2,3,2,2,65,66,6,6,7,7,2,3,8,67,32,11,10,12,
   13,14,13,15,10,15,8,26,68,18,16,47,20,21,19,22,16,23,22,24,25,26,27,28,29,
   26,30,28,29,24,31,32,37,34,35,32,36,37,38,35,44,69,70,42,39,43,44,71,72,33,
   56,49,0,50,2,67,68,73,52,47,53,33,69,73,54,48,55,56,74,70,49,75,59,60,61,
   62,65,12,20,50,63,64,27,34,43,6,76,7,77,0,0,4,5,4,4,65,65,4,5,78,
   9,10,11,10,79,48,14,13,80,13,80,78,26,17,18,16,47,81,21,19,82,19,83,82,84,
   25,26,85,56,86,28,30,28,86,84,31,32,33,87,88,37,36,37,89,88,39,40,41,90,39,
   91,44,45,46,47,48,49,6,50,7,9,17,51,52,47,53,33,40,51,54,48,55,56,57,41,
   59,58,59,92,93,62,4,79,81,62,94,95,85,87,58,10,1,26,3,39,0,4,5,6,6,
   7,7,0,1,8,9,9,11,9,80,13,96,13,15,9,15,11,67,17,97,23,79,20,21,83,
   98,16,23,98,24,25,67,86,28,29,67,99,28,29,25,100,38,85,34,101,32,36,89,38,101,
   39,45,46,42,39,43,44,45,46,40,48,60,10,63,26,9,97,51,102,79,103,85,40,102,104,
   48,105,56,57,41,49,58,92,60,106,94,4,80,21,50,63,107,86,36,42,13,76,2,3,0,
   0,47,5,49,6,65,65,6,76,78,15,10,108,10,12,12,14,12,80,12,80,14,67,17,18,
   23,79,20,109,83,110,19,83,110,24,111,67,69,27,60,29,99,27,29,111,100,32,33,87,61,
   32,112,37,38,35,39,40,113,90,45,43,71,45,114,79,48,49,13,63,2,15,18,51,52,79,
   103,33,40,52,104,57,55,74,57,113,49,58,59,60,61,94,47,12,109,62,94,115,69,55,90,
   0,1,28,77,2,2,33,66,4,4,50,7,7,77,8,29,9,108,9,40,12,96,12,63,15,
   15,108,26,68,97,16,47,81,109,19,64,16,23,22,84,111,26,27,27,86,27,30,27,86,30,
   31,38,85,34,116,37,112,89,89,116,44,69,117,42,45,91,71,71,118,85,56,60,0,50,28,
   29,31,73,102,47,53,85,69,53,54,57,105,74,74,117,59,75,92,92,119,62,33,40,54,50,
   63,64,27,112,91,0,16,2,32,97,1,4,5,76,76,77,77,0,1,23,9,68,39,8,12,
   78,14,78,108,10,108,8,17,17,18,17,19,82,110,19,22,17,18,22,38,44,24,27,84,111,
   26,30,84,111,24,31,68,37,88,35,68,116,37,31,35,97,45,46,114,97,118,100,45,46,47,
   41,61,16,64,32,39,17,57,59,47,62,33,40,51,113,81,117,87,113,41,109,119,93,90,61,
   95,5,14,82,112,91,64,30,88,114,6,19,2,3,1,1,4,48,109,76,66,66,6,76,83,
   9,8,11,8,12,81,49,78,96,13,96,78,16,22,98,16,20,20,21,20,82,20,21,82,38,
   44,26,85,56,60,26,50,28,29,24,101,68,73,70,61,35,116,34,101,35,97,102,41,106,46,
   118,72,42,46,47,81,109,19,64,3,11,22,57,59,51,53,73,102,51,54,81,117,56,54,41,
   109,119,104,60,61,95,48,49,20,105,75,95,53,70,106,0,1,7,37,3,3,65,56,5,5,
   112,77,7,77,23,67,32,39,10,79,48,49,13,63,10,15,8,24,35,98,17,51,41,110,20,
   64,22,98,22,89,25,24,27,87,99,28,50,84,99,84,101,32,34,34,88,34,36,34,36,88,
   100,103,70,114,46,107,72,43,72,33,87,61,1,112,37,25,35,74,52,51,62,73,103,73,113,
   48,55,87,55,70,104,115,93,58,93,105,56,52,41,112,63,64,50,34,107,10,16,26,32,39,
   0,47,48,49,6,50,7,0,1,8,15,11,45,11,80,14,60,14,91,15,108,108,25,22,46,
   18,52,82,61,21,107,22,98,98,24,71,25,86,30,90,29,63,30,111,111,72,31,53,88,106,
   35,64,36,101,101,39,42,114,42,42,43,43,42,114,40,41,90,8,91,24,45,46,51,92,52,
   94,53,102,102,93,54,95,55,113,113,49,58,58,90,106,75,51,60,61,50,91,107,63,64,42]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok1 : Cert 1 rules1 refs1 := by decide +kernel

def rules9 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1387233643014898192800282554312399730683396617917747235,
   1530900852477531365737186836795318132733217603450245376,
   1387233643014538503361597230791071852725678157583552547,
   1385783832008018416201096534951902764123875563907109123,
   1529451041471011278576686140956149044131415009773801504,
   1385783832007658726762411211430574886166157103572914435,
   1529451041470651589138000817434821166173696549439606816,
   1530900663897394314649119918822676262572675626300905728,
   1387233454434401452273530312818429982565136180434212899,
   1530900286736041144156930112313408888378436290999556352,
   1387233077273048281781340506309162608370896845132863523,
   1529450852890514538049933899462179296013154572290267168,
   1385783643427521675674344293457933016005615126423574787,
   1385783266266168505182154486948665641811375791122225411,
   1529450475729161367557744092952911921818915236988917792,
   1530900663896854780491091933540684445636097935799656704,
   1529450852889975003891905914180187479076576881789018144,
   1387233454433861918115502327536438165628558489932963875,
   1385783643426982141516316308175941199069037435922325763,
   1530900286735861299437587450552744949399577060832502016,
   1387233077272868437061997844548498669392037614965809187,
   1529450475728981522838401431192247982840056006821863456,
   1385783266265988660462811825188001702832516560955171075]
def refs9 : List Nat :=
  [0,0,0,0,1,2,2,2,3,0,1,0,0,4,4,5,4,6,6,7,6,5,4,4,4,
   8,8,9,10,10,8,9,10,11,8,8,12,13,14,14,12,13,15,14,13,13,0,16,17,0,
   0,8,8,0,5,18,19,4,4,13,13,1,4,16,16,18,20,21,16,16,17,19,22,23,19,
   19,2,16,16,2,7,19,19,3,6,10,10,15,11,14,0,0,0,0,0,1,2,2,2,3,
   0,1,0,0,5,13,5,4,7,7,7,6,5,4,5,5,13,8,9,11,11,8,9,10,11,
   9,9,12,13,14,14,12,13,15,14,13,13,0,16,17,0,0,8,14,0,5,21,23,2,4,
   13,13,9,13,16,16,18,20,21,16,16,17,19,22,23,23,23,2,16,16,2,7,19,23,3,
   6,14,10,15,11,14,0,2,0,0,0,1,2,2,2,3,2,3,2,2,5,5,5,4,7,
   19,7,6,7,6,7,7,8,8,9,21,23,8,11,10,11,8,8,12,13,21,23,12,14,15,
   14,14,14,0,16,17,2,0,8,8,0,5,18,19,2,6,13,14,1,4,19,16,18,20,21,
   18,18,17,19,22,23,19,19,2,16,23,2,7,19,19,18,19,23,20,22,21,23,2,4,8,
   1,0,1,3,3,2,3,0,1,1,1,4,4,5,4,6,6,7,6,5,4,4,4,8,8,
   9,10,10,8,9,10,11,8,8,12,13,15,15,12,13,15,14,12,12,4,20,22,0,6,8,
   8,8,12,18,19,4,4,10,13,1,4,19,16,18,20,21,20,20,17,19,22,23,19,19,6,
   20,16,2,7,19,19,3,6,10,10,15,11,14,4,0,8,13,0,1,2,2,2,3,0,1,
   0,0,8,13,5,4,6,6,7,6,5,4,4,4,8,8,9,10,10,8,9,10,11,8,8,
   12,13,14,14,12,13,15,14,13,13,8,20,22,0,0,8,8,8,12,21,23,4,4,13,13,
   9,13,20,16,18,20,21,20,20,17,19,22,23,23,23,2,20,23,2,7,20,23,3,6,10,
   10,15,11,14,8,0,8,12,0,1,18,19,2,3,0,3,0,0,8,12,5,4,18,19,7,
   6,5,6,6,6,10,8,9,10,10,10,11,10,11,10,10,12,13,15,23,15,14,15,14,15,
   15,8,20,22,0,0,10,8,8,12,21,23,4,6,10,14,9,13,23,16,18,20,21,21,21,
   17,19,22,23,23,23,19,20,23,16,17,19,23,18,19,10,10,15,21,23,10,6,1,1,0,
   1,16,3,2,3,2,3,3,3,4,4,5,4,6,6,7,6,7,6,6,6,13,8,9,20,
   22,10,9,10,11,10,10,12,13,20,22,15,13,15,14,13,13,4,16,17,2,6,10,8,0,
   5,18,19,4,6,13,13,1,4,16,16,18,20,21,16,16,17,19,22,23,17,17,6,16,16,
   16,17,20,19,3,6,20,20,22,21,23,6,4,9,13,0,1,16,17,2,3,2,1,2,2,
   9,13,5,4,16,17,7,6,7,4,4,4,14,8,9,20,11,10,11,10,11,11,11,12,13,
   14,14,15,14,15,14,14,14,13,20,22,2,0,10,14,8,12,21,23,4,4,13,14,9,13,
   20,16,18,20,21,20,20,17,19,22,23,22,22,16,20,16,16,17,20,23,18,19,14,20,22,
   11,14,14,2,0,0,0,1,16,19,2,3,2,3,2,2,4,4,5,4,16,19,7,6,7,
   6,6,6,10,8,9,20,23,10,11,10,11,10,10,12,13,20,23,15,14,15,14,14,14,0,
   16,17,2,6,10,14,0,5,18,19,2,6,10,14,1,4,16,16,18,20,21,16,16,17,19,
   22,23,19,19,16,16,16,16,17,19,19,18,19,20,20,22,21,23,16]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok9 : Cert 9 rules9 refs9 := by decide +kernel

def rules129 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1192488646987999530506585356374485795365229990814204455,
   1192488646987639841067900032853157917407511530480009767,
   1188139213967360200709027298292994895686666828782291463,
   1188139213967000511270341974771667017728948368448096775,
   1189637207429098081629525376188701578166588759114041415,
   1188042849057643992066403181222575463845865076140069127,
   1188042849057284302627717857701247585888146615805874439,
   1189492660064523768665589200583072430405386130150707239,
   1530900852477531365737186836795318132733217603450245376,
   1529451041471011278576686140956149044131415009773801504,
   1529451041470651589138000817434821166173696549439606816,
   1529306494106436965612749965350519896370212380810463296,
   1192536829442857634827897414909695511285630867135316295,
   1189637207428738392190840052667373700208870298779846727,
   1529306494106077276174064641829192018412493920476268608,
   1192536829442497945389212091388367633327912406801121607,
   1530804487568174846533248043246226578850134311142214144,
   1530804487567815157094562719724898700892415850808019456,
   1189492660064164079226903877061744552447667669816512551,
   1526455054547535516735689985164735679171571149110297120,
   1526455054547175827297004661643407801213852688776102432,
   1526406872092677412414377926629525963251170272789184832,
   1526406872092317722975692603108198085293451812454990144]
def refs129 : List Nat :=
  [0,1,2,3,4,5,6,7,8,6,0,0,9,10,11,5,12,5,13,5,9,0,9,10,11,
   14,12,15,16,14,17,17,18,10,8,1,8,8,8,8,18,17,18,10,11,2,19,19,19,19,
   0,0,9,10,11,0,12,15,17,20,20,0,6,3,3,3,6,6,6,6,21,0,9,4,4,
   4,7,7,7,7,10,0,9,10,11,10,22,23,17,3,12,17,18,20,21,0,12,15,8,6]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok129 : Cert 129 rules129 refs129 := by decide +kernel

def rules2147483649 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1530804487568174846533248043246226578850134311142214144,
   1526455054547535516735689985164735679171571149110297120,
   1530804204697429735743119681005271956672743654916918016,
   1526454771676790405945561622923781056994180492885000992,
   1526117494492783675696377213177313045551374358637200192,
   1530804204696800279225420364842948170246736349332147200,
   1526454771676160949427862306761457270568173187300230176,
   1526117494492154219178677897014989259125367053052429376,
   1526116787315291442203356991412602703681890412489098336,
   1530900663897394314649119918822676262572675626300905728,
   1526117447347659490564689152803820608521809249266319968,
   1530803827535806798171915881855008674010215474364992512,
   1526454394515167468374357823773517774331652312333075488,
   6378046373734639179669130135319924493372069130945631,
   1530900663896854780491091933540684445636097935799656704,
   1530804487567815157094562719724898700892415850808019456,
   1526455054547175827297004661643407801213852688776102432,
   1530803827536076565250929874496004582478504319615568640,
   1526454394515437235453371816414513682799941157583651616,
   6378093518229367793657874346488575096929872917316223,
   6378046373105182661969813972996138067364763546436447,
   1530611569168245688721247567611417967050270368374217216,
   1526406872092677412414377926629525963251170272789184832,
   1530611474877997318457871446864433092991140149632455424,
   1526406542076808116492561504015078904044214507193008480,
   6040769189727908930484720388851913050565934883177535,
   1530225638077509546316171179432492082965404958511518720,
   6041146350721389983989203376791409287086809850102847,
   1530900852477531365737186836795318132733217603450245376,
   1530611569167706154563219582329426150113692677872968192,
   1526406872092317722975692603108198085293451812454990144,
   1530225638077779313395185172073487991433693803762094848,
   6041146350451622904975210735795500818797964599558975,
   1530611474877367861940172130702109306565132844047684608,
   6088998789080741865785523135230279574524614990659967,
   6040769189098452412785404226528126624558629298668351,
   1530900286736041144156930112313408888378436290999556352,
   1530225732368027683658561292820472865492824022503856640,
   1530610909135967562719586737100532031699781146680517376,
   6088668773571135382654424042111098325287309728481631,
   6040486318713031061342365506901382404886433407369791,
   1530610909135877640359915406220200062210351531596995584,
   6088668773211445943969100520783220367568849394516319,
   6040486318353341622657041985573504447167973073404479,
   1529451041471011278576686140956149044131415009773801504,
   1529306494106436965612749965350519896370212380810463296,
   1884631730011217998431620930109121408387590586129439,
   1529306164090567669690933542736072837163256615214286944,
   1884065988520996418174896448199877053606278135698463,
   1691336169088579132926662307361013372002772851264543,
   2269902788379312042175847717817100653334163671405599,
   1691713330082060186431145295300509608523647818189855,
   1529451041470651589138000817434821166173696549439606816,
   1529306494106077276174064641829192018412493920476268608,
   1884631729921295638760290049777151918957975502611231,
   2269902788109544963161855076821192185045318420861727,
   1691713329812293107417152654304601140234802567645983,
   3189376775321188667413484414236346455482506969385087,
   1884065987891539900475580285876090627598972551189279,
   1691336168459122615227346145037226945995467266755359,
   1529450475729161367557744092952911921818915236988917792,
   2269808497861174699785734329836318125915099679103519,
   3189046759811582184282385321117165206245201707206751,
   1883971698182703795127444820883033505046444310422047,
   1691053298073701263784307425410482726323271375456799,
   3189046759451892745597061799789287248526741373241439,
   1883971697643169637099459538891216568468753809431071,
   1691053297714011825098983904082604768604811041491487,
   3045065136727490800602934197397261799823885194303551,
   1595254129847714201416914836900295240302831183665439,
   3044499395237269220346209715488017445042572743872575,
   1594688388357492621160190354991050885521518733234463,
   1594876969034077867255093609624737982641186383765791,
   3044499394877579781660886194160139487324112409907263,
   1594688387997803182474866833663172927803058399269151,
   1594876968494543709227108327632921046063495882774815]
def refs2147483649 : List Nat :=
  [0,1,2,3,4,5,6,7,8,9,10,1,2,3,4,11,12,13,8,14,15,16,17,18,19,
   5,6,7,20,21,0,22,23,24,25,26,27,7,28,26,29,30,31,32,4,33,34,35,36,36,
   37,38,2,39,40,41,42,43,44,44,45,46,47,48,49,50,6,51,52,50,53,54,55,3,56,
   57,58,59,60,60,61,1,62,63,64,65,66,67,68,68,0,69,70,71,72,73,74,75,76,75]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok2147483649 : Cert 2147483649 rules2147483649 refs2147483649 := by decide +kernel

def rules22 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1530804487568174846533248043246226578850134311142214144,
   1526455054547535516735689985164735679171571149110297120,
   1529451041471011278576686140956149044131415009773801504,
   1529306494106436965612749965350519896370212380810463296,
   1530900852477531365737186836795318132733217603450245376,
   1530804487567815157094562719724898700892415850808019456,
   1526455054547175827297004661643407801213852688776102432,
   1529451041470651589138000817434821166173696549439606816,
   1529306494106077276174064641829192018412493920476268608,
   1526406872092677412414377926629525963251170272789184832,
   1526406872092317722975692603108198085293451812454990144]
def refs22 : List Nat :=
  [0,1,2,0,0,1,2,0,3,4,0,0,3,5,0,0,3,0,3,0,0,4,6,5,1,
   4,1,1,4,1,7,8,9,2,2,2,10,2,5,6,7,5,8,9,5,5,8,5,8,5,
   5,9,6,6,9,6,7,7,11,7,0,1,0,2,3,4,0,3,0,0,0,3,0,3,0,
   0,4,1,1,1,4,1,1,4,1,2,2,10,2,2,2,10,2,5,6,7,0,3,4,0,
   0,3,0,3,0,0,4,1,1,4,1,2,2,10,2,0,1,0,2,3,4,0,5,0,1,
   0,0,0,1,0,8,3,3,2,3,3,2,3,5,6,7,5,8,5,5,5,8,0,3,0,
   0,9,0,0,6,0,3,3,7,3,0,0,0,3,3,0,9,4,4,10,4,10,4,4,5,
   6,11,6,6,9,6,6,8,5,5,1,5,9,1,1,4,1,4,11,4,4,1,1,1,4,
   1,4,8,9,7,7,7,11,7,5,7,8,8,2,8,11,9,10,9,9,2,2,10,2,2,
   10,2,2,2,10,5,8,5,8,5,5,9,6,6,9,6,7,7,11,7,5,6,5,7,8,
   9,5,5,5,6,5,8,8,7,8,5,5,5,8,8,5,9,11,9,9,6,6,6,9,6,
   9,7,11,7,7,7,11,0,0,1,2]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok22 : Cert 22 rules22 refs22 := by decide +kernel

def rules8201 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1387233643014898192800282554312399730683396617917747235,
   1530900663897394314649119918822676262572675626300905728,
   1387233454434401452273530312818429982565136180434212899]
def refs8201 : List Nat :=
  [0,1,0,0,0,1,2,2,3,0,0,3,0,0,0,1,3,2,3,0,0,1,0,0,0,
   1,2,2,3,0,2,1,2,1,0,1,2,2,3,2,2,3,2,0,0,1,2,2,3,2,
   2,3,2,0,0,1,2,2,3,2,0,1,1,1,0,1,3,2,3,1,2,3,3,1,0,
   1,3,2,3,3,0,1,0,0,0,1,2,2,3,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok8201 : Cert 8201 rules8201 refs8201 := by decide +kernel

def rules268435465 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1529451041471011278576686140956149044131415009773801504,
   1530900663897394314649119918822676262572675626300905728,
   1529450852890514538049933899462179296013154572290267168,
   1530900663896854780491091933540684445636097935799656704,
   1529450852889975003891905914180187479076576881789018144,
   1530900852477531365737186836795318132733217603450245376,
   1530900286736041144156930112313408888378436290999556352,
   1529451041470651589138000817434821166173696549439606816,
   1530900286735861299437587450552744949399577060832502016,
   1529450475728981522838401431192247982840056006821863456,
   1529450475729161367557744092952911921818915236988917792]
def refs268435465 : List Nat :=
  [0,0,1,2,3,0,4,5,6,7,0,0,1,2,3,0,4,5,6,7,6,6,8,2,3,
   0,4,5,6,9,2,0,1,2,3,2,9,10,6,7,2,0,1,2,3,2,9,10,6,7,
   7,0,1,7,11,2,9,10,4,7,4,6,8,7,11,0,4,5,4,9,9,6,8,7,11,
   2,9,10,4,9,4,6,8,7,11,0,4,5,4,9]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok268435465 : Cert 268435465 rules268435465 refs268435465 := by decide +kernel

def rules105 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1529451041471011278576686140956149044131415009773801504,
   1529306494106436965612749965350519896370212380810463296,
   1530804487568174846533248043246226578850134311142214144,
   1526455054547535516735689985164735679171571149110297120,
   1387233643014898192800282554312399730683396617917747235,
   1385783832008018416201096534951902764123875563907109123,
   1239072453166691687663198714621033403236091381055801414,
   1291359138463186742573932033239149445504235234697724453,
   1287009705442547412776373975157658545825672072665811461,
   1386992730740607671193722261636351151081392236312184899,
   1286720610713398786848501623946400250303266814739140869,
   1238831540892401166056638421944984823634086999450243110,
   1385494737278869790273224183740644468601470305980434947,
   1241827527815876927897634577736398188593930860113740326,
   1530900852477531365737186836795318132733217603450245376,
   1286720610713039097409816300425072372345548354404946181,
   1387233643014538503361597230791071852725678157583552547,
   1386992730740247981755036938115023273123673775977990211,
   1291214591098612429609995857633520297743032605734388037,
   1239072453166331998224513391099705525278372920721606726,
   1241972075180451240861570753342027336355133489077076294,
   1238831540892041476617953098423656945676368539116048422,
   1530804487567815157094562719724898700892415850808019456,
   1291359138462827053135246709717821567546516774363529765,
   1291214591098252740171310534112192419785314145400193349,
   1234482107871402146820395040342166045997805377084133638,
   1526455054547175827297004661643407801213852688776102432,
   1526406872092317722975692603108198085293451812454990144,
   1287009705442187723337688651636330667867953612331616773,
   1529451041470651589138000817434821166173696549439606816,
   1385783832007658726762411211430574886166157103572914435,
   1529306494106077276174064641829192018412493920476268608,
   1385494737278510100834538860219316590643751845646240259,
   1241972075180091551422885429820699458397415028742881606,
   1241827527815517238458949254215070310636212399779545638,
   1234482107871761836259080363863493923955523837418328326,
   1282515725057333770014879741470538498385906281670559813,
   1282371177692759457050943565864909350624703652707225637,
   1378245682244470907277294086938159635803865035927241251,
   1234578472781478044901704480933913355796325590060550662,
   1526406872092677412414377926629525963251170272789184832,
   1282515725056974080576194417949210620428187821336365125,
   1378293864699329011598606145473369351724265912248353091,
   1282371177692399767612258242343581472666985192373030949,
   1378293864698969322159920821952041473766547451914158403,
   1378245682244111217838608763416831757846146575593046563,
   1234578472781118355463019157412585477838607129726355974]
def refs105 : List Nat :=
  [0,0,1,2,0,0,0,3,4,5,6,6,7,6,6,8,9,0,0,5,0,5,0,0,1,
   6,1,6,6,6,0,0,0,0,1,6,6,5,6,0,0,1,5,6,0,10,11,11,12,13,
   14,11,11,15,3,10,3,3,10,3,2,3,3,3,3,2,16,2,13,13,13,13,10,13,13,
   3,3,2,10,3,13,17,18,8,8,8,19,8,8,20,8,8,8,21,22,19,14,14,14,14,
   21,14,14,8,19,8,8,21,14,15,17,15,17,15,15,18,23,23,18,23,24,24,25,24,0,
   3,0,8,5,10,26,27,27,28,27,29,29,20,29,0,0,30,5,31,0,16,22,16,16,3,
   3,32,10,3,33,8,19,8,8,34,35,0,0,3,8,36,37,38,36,39,40,36,36,30,32,
   4,4,4,41,4,4,42,4,4,4,43,44,41,39,39,39,39,43,39,39,4,41,4,4,43,
   39,31,9,7,9,9,7,9,37,9,9,9,9,37,26,37,40,40,40,40,7,40,40,9,9,
   37,7,9,40,30,31,30,31,31,31,16,23,23,23,32,24,24,24,34,6,15,1,17,6,6,
   42,27,27,27,45,29,29,29,42,6,1,4,6,9,37,44,26,26,26,4,28,4,4,43,46,
   9,9,37,20,9,47,6,6,4,9,11,11,12,11,12,11,11,38,36,38,36,36,36,11,11,
   11,11,38,36,36,12,36,11,11,38,12,36,11,32,31,15,15,15,30,16,32,33,33,33,25,
   35,35,35,23,13,2,18,13,13,44,28,46,46,46,42,47,47,47,27,41,39,39,45,39,16,
   16,16,44,2,13,39,11,38,11,11,11,38,22,26,11,13,39,11,11,15,20,31,31,17,31,
   22,33,18,33,33,35,34,35,35,24,25,14,14,21,14,26,46,45,46,46,47,20,47,47,29,
   40,42,7,40,40,26,26,22,26,36,16,44,12,36,36,7,12,36,14,40,36,14,40,36,36,
   15,15,15,23,27,31,31,24,29,15,15,30,17,31,15,33,35,16,16,23,23,32,18,23,33,
   24,25,24,24,34,35,15,15,23,24,46,47,26,26,27,28,27,27,45,46,29,29,42,20,29,
   47,31,31,27,29,16,16,44,22,26,16,33,46,16,16,35,47,26,26,0]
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
  [0,0,1,2,0,0,0,0,3,0,0,0,3,1,1,1,1,4,1,1,4,0,0,0,0,
   1,0,1,0,2,2,2,2,5,2,5,2,3,3,3,3,2,3,3,2,4,4,4,5,4,
   4,4,5,0,0,0,3,4,0,1,2,0,0,0,3,0,0,0,3,1,1,1,1,4,1,
   1,4,2,2,2,2,5,2,5,2]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok32790 : Cert 32790 rules32790 refs32790 := by decide +kernel

def rules16777238 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1530804487568174846533248043246226578850134311142214144,
   1526455054547535516735689985164735679171571149110297120,
   1530900852477531365737186836795318132733217603450245376,
   1530804487567815157094562719724898700892415850808019456,
   1526455054547175827297004661643407801213852688776102432,
   1529451041471011278576686140956149044131415009773801504,
   1529451041470651589138000817434821166173696549439606816,
   1529306494106436965612749965350519896370212380810463296,
   1526406872092677412414377926629525963251170272789184832,
   1529306494106077276174064641829192018412493920476268608,
   1526406872092317722975692603108198085293451812454990144]
def refs16777238 : List Nat :=
  [0,1,2,0,3,0,0,1,2,3,4,5,0,6,6,1,2,7,4,5,6,8,0,8,9,
   3,10,11,8,0,0,1,2,0,1,2,0,1,0,1,9,0,1,9,1,2,6,8,2,6,
   8,2,2,3,3,4,5,3,4,5,3,4,3,4,11,3,4,11,4,5,7,10,5,7,10,
   5,5,0,0,1,2,3,4,5,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok16777238 : Cert 16777238 rules16777238 refs16777238 := by decide +kernel

def rules134217750 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1529451041471011278576686140956149044131415009773801504,
   1530900852477531365737186836795318132733217603450245376,
   1529451041470651589138000817434821166173696549439606816]
def refs134217750 : List Nat :=
  [0,0,1,0,2,0,0,0,1,2,2,3,0,1,1,0,1,3,2,3,1,0,0,0,1,
   2,2,3,0,0,0,0,1,2,0,1,0,0,0,0,1,2,0,1,0,1,1,0,1,3,
   0,1,1,2,0,2,3,2,2,3,2,2,0,2,3,2,2,3,2,3,1,2,3,3,2,
   3,3,0,0,0,1,2,2,3,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok134217750 : Cert 134217750 rules134217750 refs134217750 := by decide +kernel

def rules24585 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   891238079071159716998858192005836405392464526754486541,
   838999576229522766409436931922930079044721549433673998,
   1530900663897394314649119918822676262572675626300905728,
   1529451041471011278576686140956149044131415009773801504,
   1385783643427521675674344293457933016005615126423574787,
   843348820669665355680242748510451230605024273982083118,
   886888646050520387201300133924345505713901364722571309,
   838999387649026025882684690428960330926461111950168334,
   1529450852890514538049933899462179296013154572290267168,
   1385783832008018416201096534951902764123875563907109123,
   1387233643014898192800282554312399730683396617917747235,
   843349009250162096206994990004420978723284711465588782,
   891237890490662976472105950511866657274204089270980877,
   886888457470023646674547892430375757595640927239065645,
   1387233454434401452273530312818429982565136180434212899]
def refs24585 : List Nat :=
  [0,1,1,2,3,1,2,2,1,0,0,1,4,5,6,7,8,8,0,0,0,4,3,3,4,
   9,1,10,11,12,10,3,13,2,14,13,0,8,13,13,13,13,8,8,13,0,9,0,3,3,
   13,4,14,13,10,11,11,10,5,15,10,5,2,10,5,11,15,5,6,10,8,8,0,0,0,
   10,3,3,10,5,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok24585 : Cert 24585 rules24585 refs24585 := by decide +kernel

def rules2105353 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   901048960338315929977707937512106566115082261916423277,
   517936401770334963642802321500783152761643739605128309,
   901048960338181046438200941191608611880937839291143053,
   517936401770200080103295325180285198527499316979848085,
   1530900852477531365737186836795318132733217603450245376,
   1387233643014538503361597230791071852725678157583552547,
   1387233643014898192800282554312399730683396617917747235]
def refs2105353 : List Nat :=
  [0,1,2,3,1,1,4,3,2,0,0,1,5,1,1,6,1,1,5,0,7,5,3,3,3,
   3,3,7,2,7,5,2,2,6,2,2,0,0,7,5,0,1,6,2,7,0,0,7,5,0,
   0,6,5,6,6,0,7,4,4,4,6,4,4,5,0,7,5,5,0,6,5,7,5,0,7,
   5,5,4,6,3,6]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok2105353 : Cert 2105353 rules2105353 refs2105353 := by decide +kernel

def rules268443657 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   890562864670778208139157211121682477666933421481565197,
   1530900663897394314649119918822676262572675626300905728,
   890562676090281467612404969627712729548672983998059533]
def refs268443657 : List Nat :=
  [0,1,1,1,2,1,1,1,1,0,0,1,2,2,1,1,1,1,0,0,0,2,2,2,1,
   1,1,0,0,3,2,2,3,3,3,3,0,3,3,3,2,3,3,3,3,0,0,0,2,2,
   2,3,3,3,0,0,0,2,2,2,0,2,1,0,0,0,2,2,2,0,2,3,0,0,0,
   2,2,2,0,2,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok268443657 : Cert 268443657 rules268443657 refs268443657 := by decide +kernel

def rules2415919113 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1595254129847714201416914836900295240302831183665439,
   146712274599900197895535201962307480786222561228022044,
   146712274599720353176192540201643541807363331060996380,
   1530900852477531365737186836795318132733217603450245376,
   1595254130027558920759576597564234219162061350691103,
   1530900286736041144156930112313408888378436290999556352,
   1385783266266168505182154486948665641811375791122225411,
   1530900663896854780491091933540684445636097935799656704,
   1385783643427521675674344293457933016005615126423574787,
   1385783643426982141516316308175941199069037435922325763,
   1530900663897394314649119918822676262572675626300905728,
   1594876968494543709227108327632921046063495882774815,
   1385783266265988660462811825188001702832516560955171075,
   1385783832008018416201096534951902764123875563907109123,
   1385783832007658726762411211430574886166157103572914435,
   146711897438906716842030718974367984549701686261096732,
   1594688388357492621160190354991050885521518733234463,
   1594876969034077867255093609624737982641186383765791,
   146711708858230131595935815719734297452582018610565404,
   1594688387997803182474866833663172927803058399269151,
   146711897438367182684002733692376167613123995760105756,
   1530900286735861299437587450552744949399577060832502016,
   146711708857870442157250492198406419494863558276600092]
def refs2415919113 : List Nat :=
  [0,1,2,3,4,3,5,1,6,0,0,7,4,4,8,9,10,7,0,0,11,4,4,3,9,
   12,13,14,15,11,14,15,8,6,10,6,11,16,17,18,4,17,19,19,19,11,0,20,14,10,
   20,19,19,6,14,15,11,14,15,21,9,1,22,9,0,17,14,8,17,23,23,7,0,12,20,
   21,21,20,23,23,23]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok2415919113 : Cert 2415919113 rules2415919113 refs2415919113 := by decide +kernel

theorem certified (D : Nat) (hD : D ∈ zones) : ∃ rules refs, Cert D rules refs := by
  simp only [zones,List.mem_cons,List.not_mem_nil,or_false] at hD
  rcases hD with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,ok1⟩
  · exact ⟨_,_,ok9⟩
  · exact ⟨_,_,ok129⟩
  · exact ⟨_,_,ok2147483649⟩
  · exact ⟨_,_,ok22⟩
  · exact ⟨_,_,ok8201⟩
  · exact ⟨_,_,ok268435465⟩
  · exact ⟨_,_,ok105⟩
  · exact ⟨_,_,ok32790⟩
  · exact ⟨_,_,ok16777238⟩
  · exact ⟨_,_,ok134217750⟩
  · exact ⟨_,_,ok24585⟩
  · exact ⟨_,_,ok2105353⟩
  · exact ⟨_,_,ok268443657⟩
  · exact ⟨_,_,ok2415919113⟩

theorem takeRow (D : Nat) (hD : D ∈ zones)
    (l : List N) (hl : l ∈ family D) :
    ∃ t, Rule D t ∧ (D,bitmap t l) ∈ labels26 := by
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

end Stabilizer26

theorem reduce26 (D : Nat) (hD : D ∈ zones)
    (l : List N) (hl : l ∈ family D) :
    ∃ H, (D,H) ∈ labels26 ∧ ∃ F : N ≃ N,
      (∀ i j, near i j = near (F i) (F j)) ∧
      (∀ i, D.testBit i.val = D.testBit (F i).val) ∧
      (∀ i : N, H.testBit i.val = true ↔ F i ∈ l) := by
  obtain ⟨t,hr,lab⟩ := Stabilizer26.takeRow D hD l hl
  obtain ⟨G,lookup,iso,port⟩ := Stabilizer.sound D t hr
  refine ⟨_,lab,G.symm,?_,?_,Stabilizer.image t G lookup l⟩
  · intro i j
    simpa only [G.apply_symm_apply] using iso (G.symm i) (G.symm j)
  · intro i
    simpa only [G.apply_symm_apply] using port (G.symm i)

end Q6TwoAxis.Pair26
end

namespace Q6TwoAxis.Pair26.Extra
def bucket105 : List (List N) :=
  ((picks 1 [8,11,13,14,16,19,21,22,25,26,28,31]).flatMap fun a0 =>
    (picks 3 [9,10,12,15,17,18,20,23,24,27,29,30]).map fun a1 => [1,2,4,7] ++ a0 ++ a1)

def bucket278 : List (List N) :=
  ((picks 3 [7,11,13,14,16,19,21,22,25,26,28,31]).map fun a0 => [0,3,5,10,12] ++ a0) ++
  ((picks 3 [7,11,13,14,16,19,21,22,25,26,28,31]).map fun a0 => [0,3,6,9,12] ++ a0) ++
  ((picks 3 [7,11,13,14,16,19,21,22,25,26,28,31]).map fun a0 => [0,5,6,9,10] ++ a0)

def bucket32790 : List (List N) :=
  ((picks 1 [9,10,12,17,18,20,23,24,27,29,30]).flatMap fun a0 =>
    (picks 3 [7,11,13,14,31]).map fun a1 => [0,3,5,6] ++ a0 ++ a1) ++
  ((picks 1 [9,17]).flatMap fun a0 =>
    (picks 1 [10,18]).flatMap fun a1 =>
    (picks 3 [7,11,13,14,31]).map fun a2 => [0,5,6] ++ a0 ++ a1 ++ a2) ++
  ((picks 1 [9,17]).flatMap fun a0 =>
    (picks 1 [12,20]).flatMap fun a1 =>
    (picks 3 [7,11,13,14,31]).map fun a2 => [0,3,6] ++ a0 ++ a1 ++ a2) ++
  ((picks 1 [10,18]).flatMap fun a0 =>
    (picks 1 [12,20]).flatMap fun a1 =>
    (picks 3 [7,11,13,14,31]).map fun a2 => [0,3,5] ++ a0 ++ a1 ++ a2)

def bucket16777238 : List (List N) :=
  ((picks 1 [9,10,12,15,17,18,20,23,27,29,30]).flatMap fun a0 =>
    (picks 3 [8,16,25,26,28]).map fun a1 => [0,3,5,6] ++ a0 ++ a1) ++
  ((picks 1 [9,17]).flatMap fun a0 =>
    (picks 1 [10,18]).flatMap fun a1 =>
    (picks 3 [8,16,25,26,28]).map fun a2 => [0,5,6] ++ a0 ++ a1 ++ a2) ++
  ((picks 1 [9,17]).flatMap fun a0 =>
    (picks 1 [12,20]).flatMap fun a1 =>
    (picks 3 [8,16,25,26,28]).map fun a2 => [0,3,6] ++ a0 ++ a1 ++ a2) ++
  ((picks 1 [10,18]).flatMap fun a0 =>
    (picks 1 [12,20]).flatMap fun a1 =>
    (picks 3 [8,16,25,26,28]).map fun a2 => [0,3,5] ++ a0 ++ a1 ++ a2)

def bucket134217750 : List (List N) :=
  ((picks 1 [9,10,12,15,17,18,20,23,24,29,30]).flatMap fun a0 =>
    (picks 3 [11,19,25,26,31]).map fun a1 => [0,3,5,6] ++ a0 ++ a1) ++
  ((picks 1 [9,17]).flatMap fun a0 =>
    (picks 1 [10,18]).flatMap fun a1 =>
    (picks 3 [11,19,25,26,31]).map fun a2 => [0,5,6] ++ a0 ++ a1 ++ a2) ++
  ((picks 1 [9,17]).flatMap fun a0 =>
    (picks 1 [12,20]).flatMap fun a1 =>
    (picks 3 [11,19,25,26,31]).map fun a2 => [0,3,6] ++ a0 ++ a1 ++ a2) ++
  ((picks 1 [10,18]).flatMap fun a0 =>
    (picks 1 [12,20]).flatMap fun a1 =>
    (picks 3 [11,19,25,26,31]).map fun a2 => [0,3,5] ++ a0 ++ a1 ++ a2)

def family (D : Nat) : List (List N) :=
  if D = 105 then bucket105 else
  if D = 278 then bucket278 else
  if D = 32790 then bucket32790 else
  if D = 16777238 then bucket16777238 else
  if D = 134217750 then bucket134217750 else []

def zones : List Nat := [105, 278, 32790, 16777238, 134217750]
def labels26 : List (Nat × Nat) := [(105,6038),(105,7830),(105,71318),(105,530070),(105,33560214),(105,2147489430),(105,133014),(105,140950),(105,149142),(105,198294),(105,2229910),(105,4327062),(105,33687190),(105,67241622),(105,268568214),(105,1050518),(105,1052310),(105,1058454),(105,1115798),(105,1574550),(105,3147414),(105,34604694),(105,269485718),(105,2148533910),(105,16779158),(105,16780950),(105,16787094),(105,16844438),(105,17303190),(105,18876054),(105,50333334),(105,285214358),(105,2164262550),(105,536872854),(105,536880790),(105,536888982),(105,536938134),(105,538969750),(105,541066902),(105,570427030),(105,603981462),(105,805308054),(105,16909206),(105,16910998),(105,16925334),(105,50463382),(105,84017814),(105,2164392598),(105,1073873814),(105,1073889942),(105,1107427990),(105,1140982422),(105,17040278),(105,17042070),(105,17048214),(105,17056406),(105,50594454),(105,285475478),(105,2164523670),(105,537133974),(105,537141910),(105,537150102),(105,537199254),(105,539230870),(105,541328022),(105,570688150),(105,604242582),(105,805569174),(105,150995862),(105,151003798),(105,151011990),(105,151061142),(105,153092758),(105,155189910),(105,184550038),(105,218104470),(105,419431062),(105,1090519958),(105,1090521750),(105,1090536086),(105,1090585238),(105,1091043990),(105,1094714006),(105,1124074134),(105,1157628566),(105,3238003350),(105,687866262),(105,687882390),(105,721420438),(105,754974870),(278,15529),(278,72873),(278,531625),(278,2104489),(278,4201641),(278,268442793),(278,2147490985),(278,87209),(278,545961),(278,4215977),(278,33576105),(278,2147505321),(278,595113),(278,4265129),(278,33625257),(278,67179689),(278,2147554473),(278,2626729),(278,4723881),(278,34084009),(278,67638441),(278,268965033),(278,2148013225),(278,37754025),(278,71308457),(278,2151683241),(278,100668585),(278,2181043369),(278,335549609),(278,2214597801),(278,2692137),(278,4789289),(278,269030441),(278,2148078633),(278,37819433),(278,2151748649),(278,6820905),(278,36181033),(278,69735465),(278,2150110249),(278,38278185),(278,273159209),(278,2152207401),(278,2416448553),(278,2185237545),(32790,10985),(32790,19177),(32790,2147486441),(32790,2147500777),(32790,27241),(32790,2147494505),(32790,2147502697),(32790,141545),(32790,149737),(32790,2147617001),(32790,2147631337),(32790,157801),(32790,2147625065),(32790,2147633257),(32790,8399081),(32790,2155874537),(32790,8415337),(32790,2155882601),(32790,16787689),(32790,2164263145),(32790,16803945),(32790,2164271209),(32790,134228201),(32790,2281703657),(32790,134242537),(32790,2281709801),(32790,134244457),(32790,2281711721),(32790,2281726057),(32790,15529),(32790,23721),(32790,2147490985),(32790,2147505321),(32790,31785),(32790,2147499049),(32790,2147507241),(32790,1060009),(32790,1068201),(32790,2148535465),(32790,1074345),(32790,2148541609),(32790,2148549801),(32790,1076265),(32790,2148543529),(32790,2148551721),(32790,2148557865),(32790,1321129),(32790,1329321),(32790,2148796585),(32790,2148810921),(32790,1337385),(32790,2148804649),(32790,2148812841),(16777238,33620841),(16777238,67175273),(16777238,100664169),(16777238,335545193),(16777238,100729449),(16777238,335610473),(16777238,369099369),(16777238,33653097),(16777238,100696425),(16777238,100761705),(16777238,369131625),(16777238,167838057),(16777238,402719081),(16777238,234881385),(16777238,436207977),(16777238,503316585),(16777238,33625385),(16777238,67179817),(16777238,100668713),(16777238,335549737),(16777238,100733993),(16777238,335615017),(16777238,369103913),(16777238,34669865),(16777238,68224297),(16777238,101713193),(16777238,303039785),(16777238,336594217),(16777238,370148393),(134217750,34081385),(134217750,67635817),(134217750,2148010601),(134217750,100665961),(134217750,2181040745),(134217750,2214595177),(134217750,101188201),(134217750,2181562985),(134217750,2215117417),(134217750,2248147561),(134217750,34084969),(134217750,2148014185),(134217750,100669545),(134217750,2181044329),(134217750,101191785),(134217750,2181566569),(134217750,2248151145),(134217750,34113641),(134217750,2148042857),(134217750,100698217),(134217750,2181073001),(134217750,101220457),(134217750,2181595241),(134217750,2248179817),(134217750,50858089),(134217750,2164787305),(134217750,117442665),(134217750,2197817449),(134217750,2264924265),(134217750,570951785),(134217750,604506217),(134217750,2684881001),(134217750,637536361),(134217750,2717911145),(134217750,2751465577),(134217750,2785017961),(134217750,34085929),(134217750,67640361),(134217750,2148015145),(134217750,100670505),(134217750,2181045289),(134217750,2214599721),(134217750,101192745),(134217750,2181567529),(134217750,2215121961),(134217750,2248152105),(134217750,35130409),(134217750,68684841),(134217750,2149059625),(134217750,101714985),(134217750,2182089769),(134217750,2215644201),(134217750,102237225),(134217750,2182612009),(134217750,2216166441),(134217750,2249196585),(134217750,34082401),(134217750,2148011617),(134217750,100666977),(134217750,2181041761),(134217750,101189217),(134217750,2181564001),(134217750,2248148577),(134217750,34343521),(134217750,2148272737),(134217750,100928097),(134217750,2181302881),(134217750,2214857313),(134217750,2248409697)]
end Q6TwoAxis.Pair26.Extra

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Wide
open Area

structure Shape (k : ℤ) (D : Nat) (f : N → ℤ) : Prop where
  bit : ∀ i, 0 ≤ f i ∧ f i ≤ 1
  total : score f (List.finRange 32) = 4 + k
  cap : ∀ c, score f (side c) ≤ 5
  port : ∀ i : N, D.testBit i.val → f i = 0 ∧ 3 ≤ score f (neighbors i)

theorem ofPair (u : Nat) (x : X) (hx : ordered u x) (k : ℤ)
    (total : (∑ y, hole x y) = 4 + k)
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

namespace Q6TwoAxis.Pair26
open Area
namespace Extra
set_option maxHeartbeats 50000000 in
theorem case105 (f : N → ℤ) (h : Wide.Shape 4 105 f) (hExcess : score f (side false) > 4 ∨ score f (side true) > 4) :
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
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0 hExcess
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1 hExcess
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total hExcess t0 t3 t5 t6
  have core : f 1 = 1 ∧ f 2 = 1 ∧ f 4 = 1 ∧ f 7 = 1 ∧ score f [8,11,13,14,16,19,21,22,25,26,28,31] = (1 : Nat) ∧ score f [9,10,12,15,17,18,20,23,24,27,29,30] = (3 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 5 = 0 ∧ f 6 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,b4,b7,s0,s1,z0,z3,z5,z6⟩ := core
  have p0 := pick f h.bit [8,11,13,14,16,19,21,22,25,26,28,31] 1 s0
  have p1 := pick f h.bit [9,10,12,15,17,18,20,23,24,27,29,30] 3 s1
  let yes : List N := [1,2,4,7]
  let no : List N := [0,3,5,6]
  let extra : List N := [8,11,13,14,16,19,21,22,25,26,28,31] ++ [9,10,12,15,17,18,20,23,24,27,29,30]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2,b4,b7⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z5,z6⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket105
  unfold bucket105
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
set_option maxHeartbeats 50000000 in
theorem case278 (f : N → ℤ) (h : Wide.Shape 4 278 f) (hExcess : score f (side false) > 4 ∨ score f (side true) > 4) :
    ∃ l ∈ family 278, ∀ i, i ∈ l ↔ f i = 1 := by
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
  obtain ⟨e8,t8⟩ := h.port 8 (by decide)
  rw [show neighbors 8 = [0,9,10,12,24] from by decide +kernel] at t8
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0 hExcess
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1 hExcess
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total hExcess t1 t2 t4 t8
  have choice : (f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 10 = 1 ∧ f 12 = 1) ∨ (f 0 = 1 ∧ f 3 = 1 ∧ f 6 = 1 ∧ f 9 = 1 ∧ f 12 = 1) ∨ (f 0 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ f 9 = 1 ∧ f 10 = 1) := by omega
  rcases choice with c|c|c
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 10 = 1 ∧ f 12 = 1 ∧ score f [7,11,13,14,16,19,21,22,25,26,28,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 6 = 0 ∧ f 8 = 0 ∧ f 9 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b5,b10,b12,s0,z1,z2,z4,z6,z8,z9,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩ := core
    have p0 := pick f h.bit [7,11,13,14,16,19,21,22,25,26,28,31] 3 s0
    let yes : List N := [0,3,5,10,12]
    let no : List N := [1,2,4,6,8,9,15,17,18,20,23,24,27,29,30]
    let extra : List N := [7,11,13,14,16,19,21,22,25,26,28,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b10,b12⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z6,z8,z9,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket278
    unfold bucket278
    apply List.mem_append_left
    apply List.mem_append_left
    refine List.mem_map.mpr ⟨_,p0,?_⟩
    rfl
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 6 = 1 ∧ f 9 = 1 ∧ f 12 = 1 ∧ score f [7,11,13,14,16,19,21,22,25,26,28,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 8 = 0 ∧ f 10 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b6,b9,b12,s0,z1,z2,z4,z5,z8,z10,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩ := core
    have p0 := pick f h.bit [7,11,13,14,16,19,21,22,25,26,28,31] 3 s0
    let yes : List N := [0,3,6,9,12]
    let no : List N := [1,2,4,5,8,10,15,17,18,20,23,24,27,29,30]
    let extra : List N := [7,11,13,14,16,19,21,22,25,26,28,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b6,b9,b12⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z5,z8,z10,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket278
    unfold bucket278
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_map.mpr ⟨_,p0,?_⟩
    rfl
  · have core : f 0 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ f 9 = 1 ∧ f 10 = 1 ∧ score f [7,11,13,14,16,19,21,22,25,26,28,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 8 = 0 ∧ f 12 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b5,b6,b9,b10,s0,z1,z2,z3,z4,z8,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩ := core
    have p0 := pick f h.bit [7,11,13,14,16,19,21,22,25,26,28,31] 3 s0
    let yes : List N := [0,5,6,9,10]
    let no : List N := [1,2,3,4,8,12,15,17,18,20,23,24,27,29,30]
    let extra : List N := [7,11,13,14,16,19,21,22,25,26,28,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b5,b6,b9,b10⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z3,z4,z8,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket278
    unfold bucket278
    apply List.mem_append_right
    refine List.mem_map.mpr ⟨_,p0,?_⟩
    rfl
set_option maxHeartbeats 50000000 in
theorem case32790 (f : N → ℤ) (h : Wide.Shape 4 32790 f) (hExcess : score f (side false) > 4 ∨ score f (side true) > 4) :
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
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0 hExcess
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1 hExcess
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total hExcess t1 t2 t4 t15
  have choice : (f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1) ∨ (f 0 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ f 3 = 0) ∨ (f 0 = 1 ∧ f 3 = 1 ∧ f 6 = 1 ∧ f 5 = 0) ∨ (f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 0) := by omega
  rcases choice with c|c|c|c
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [9,10,12,17,18,20,23,24,27,29,30] = (1 : Nat) ∧ score f [7,11,13,14,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 8 = 0 ∧ f 15 = 0 ∧ f 16 = 0 ∧ f 19 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 28 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b5,b6,s0,s1,z1,z2,z4,z8,z15,z16,z19,z21,z22,z25,z26,z28⟩ := core
    have p0 := pick f h.bit [9,10,12,17,18,20,23,24,27,29,30] 1 s0
    have p1 := pick f h.bit [7,11,13,14,31] 3 s1
    let yes : List N := [0,3,5,6]
    let no : List N := [1,2,4,8,15,16,19,21,22,25,26,28]
    let extra : List N := [9,10,12,17,18,20,23,24,27,29,30] ++ [7,11,13,14,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z8,z15,z16,z19,z21,z22,z25,z26,z28⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket32790
    unfold bucket32790
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
  · have core : f 0 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [9,17] = (1 : Nat) ∧ score f [10,18] = (1 : Nat) ∧ score f [7,11,13,14,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 8 = 0 ∧ f 12 = 0 ∧ f 15 = 0 ∧ f 16 = 0 ∧ f 19 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b5,b6,s0,s1,s2,z1,z2,z3,z4,z8,z12,z15,z16,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩ := core
    have p0 := pick f h.bit [9,17] 1 s0
    have p1 := pick f h.bit [10,18] 1 s1
    have p2 := pick f h.bit [7,11,13,14,31] 3 s2
    let yes : List N := [0,5,6]
    let no : List N := [1,2,3,4,8,12,15,16,19,20,21,22,23,24,25,26,27,28,29,30]
    let extra : List N := [9,17] ++ [10,18] ++ [7,11,13,14,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z3,z4,z8,z12,z15,z16,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket32790
    unfold bucket32790
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 6 = 1 ∧ score f [9,17] = (1 : Nat) ∧ score f [12,20] = (1 : Nat) ∧ score f [7,11,13,14,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 8 = 0 ∧ f 10 = 0 ∧ f 15 = 0 ∧ f 16 = 0 ∧ f 18 = 0 ∧ f 19 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b6,s0,s1,s2,z1,z2,z4,z5,z8,z10,z15,z16,z18,z19,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩ := core
    have p0 := pick f h.bit [9,17] 1 s0
    have p1 := pick f h.bit [12,20] 1 s1
    have p2 := pick f h.bit [7,11,13,14,31] 3 s2
    let yes : List N := [0,3,6]
    let no : List N := [1,2,4,5,8,10,15,16,18,19,21,22,23,24,25,26,27,28,29,30]
    let extra : List N := [9,17] ++ [12,20] ++ [7,11,13,14,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z5,z8,z10,z15,z16,z18,z19,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket32790
    unfold bucket32790
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ score f [10,18] = (1 : Nat) ∧ score f [12,20] = (1 : Nat) ∧ score f [7,11,13,14,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 6 = 0 ∧ f 8 = 0 ∧ f 9 = 0 ∧ f 15 = 0 ∧ f 16 = 0 ∧ f 17 = 0 ∧ f 19 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b5,s0,s1,s2,z1,z2,z4,z6,z8,z9,z15,z16,z17,z19,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩ := core
    have p0 := pick f h.bit [10,18] 1 s0
    have p1 := pick f h.bit [12,20] 1 s1
    have p2 := pick f h.bit [7,11,13,14,31] 3 s2
    let yes : List N := [0,3,5]
    let no : List N := [1,2,4,6,8,9,15,16,17,19,21,22,23,24,25,26,27,28,29,30]
    let extra : List N := [10,18] ++ [12,20] ++ [7,11,13,14,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z6,z8,z9,z15,z16,z17,z19,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket32790
    unfold bucket32790
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
set_option maxHeartbeats 50000000 in
theorem case16777238 (f : N → ℤ) (h : Wide.Shape 4 16777238 f) (hExcess : score f (side false) > 4 ∨ score f (side true) > 4) :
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
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0 hExcess
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1 hExcess
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total hExcess t1 t2 t4 t24
  have choice : (f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1) ∨ (f 0 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ f 3 = 0) ∨ (f 0 = 1 ∧ f 3 = 1 ∧ f 6 = 1 ∧ f 5 = 0) ∨ (f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 0) := by omega
  rcases choice with c|c|c|c
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [9,10,12,15,17,18,20,23,27,29,30] = (1 : Nat) ∧ score f [8,16,25,26,28] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 7 = 0 ∧ f 11 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 19 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 24 = 0 ∧ f 31 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b5,b6,s0,s1,z1,z2,z4,z7,z11,z13,z14,z19,z21,z22,z24,z31⟩ := core
    have p0 := pick f h.bit [9,10,12,15,17,18,20,23,27,29,30] 1 s0
    have p1 := pick f h.bit [8,16,25,26,28] 3 s1
    let yes : List N := [0,3,5,6]
    let no : List N := [1,2,4,7,11,13,14,19,21,22,24,31]
    let extra : List N := [9,10,12,15,17,18,20,23,27,29,30] ++ [8,16,25,26,28]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z7,z11,z13,z14,z19,z21,z22,z24,z31⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket16777238
    unfold bucket16777238
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
  · have core : f 0 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [9,17] = (1 : Nat) ∧ score f [10,18] = (1 : Nat) ∧ score f [8,16,25,26,28] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 7 = 0 ∧ f 11 = 0 ∧ f 12 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 15 = 0 ∧ f 19 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 ∧ f 31 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b5,b6,s0,s1,s2,z1,z2,z3,z4,z7,z11,z12,z13,z14,z15,z19,z20,z21,z22,z23,z24,z27,z29,z30,z31⟩ := core
    have p0 := pick f h.bit [9,17] 1 s0
    have p1 := pick f h.bit [10,18] 1 s1
    have p2 := pick f h.bit [8,16,25,26,28] 3 s2
    let yes : List N := [0,5,6]
    let no : List N := [1,2,3,4,7,11,12,13,14,15,19,20,21,22,23,24,27,29,30,31]
    let extra : List N := [9,17] ++ [10,18] ++ [8,16,25,26,28]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z3,z4,z7,z11,z12,z13,z14,z15,z19,z20,z21,z22,z23,z24,z27,z29,z30,z31⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket16777238
    unfold bucket16777238
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 6 = 1 ∧ score f [9,17] = (1 : Nat) ∧ score f [12,20] = (1 : Nat) ∧ score f [8,16,25,26,28] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 7 = 0 ∧ f 10 = 0 ∧ f 11 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 15 = 0 ∧ f 18 = 0 ∧ f 19 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 ∧ f 31 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b6,s0,s1,s2,z1,z2,z4,z5,z7,z10,z11,z13,z14,z15,z18,z19,z21,z22,z23,z24,z27,z29,z30,z31⟩ := core
    have p0 := pick f h.bit [9,17] 1 s0
    have p1 := pick f h.bit [12,20] 1 s1
    have p2 := pick f h.bit [8,16,25,26,28] 3 s2
    let yes : List N := [0,3,6]
    let no : List N := [1,2,4,5,7,10,11,13,14,15,18,19,21,22,23,24,27,29,30,31]
    let extra : List N := [9,17] ++ [12,20] ++ [8,16,25,26,28]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z5,z7,z10,z11,z13,z14,z15,z18,z19,z21,z22,z23,z24,z27,z29,z30,z31⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket16777238
    unfold bucket16777238
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ score f [10,18] = (1 : Nat) ∧ score f [12,20] = (1 : Nat) ∧ score f [8,16,25,26,28] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 6 = 0 ∧ f 7 = 0 ∧ f 9 = 0 ∧ f 11 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 19 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 ∧ f 31 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b5,s0,s1,s2,z1,z2,z4,z6,z7,z9,z11,z13,z14,z15,z17,z19,z21,z22,z23,z24,z27,z29,z30,z31⟩ := core
    have p0 := pick f h.bit [10,18] 1 s0
    have p1 := pick f h.bit [12,20] 1 s1
    have p2 := pick f h.bit [8,16,25,26,28] 3 s2
    let yes : List N := [0,3,5]
    let no : List N := [1,2,4,6,7,9,11,13,14,15,17,19,21,22,23,24,27,29,30,31]
    let extra : List N := [10,18] ++ [12,20] ++ [8,16,25,26,28]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z6,z7,z9,z11,z13,z14,z15,z17,z19,z21,z22,z23,z24,z27,z29,z30,z31⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket16777238
    unfold bucket16777238
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
set_option maxHeartbeats 50000000 in
theorem case134217750 (f : N → ℤ) (h : Wide.Shape 4 134217750 f) (hExcess : score f (side false) > 4 ∨ score f (side true) > 4) :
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
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0 hExcess
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1 hExcess
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total hExcess t1 t2 t4 t27
  have choice : (f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1) ∨ (f 0 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ f 3 = 0) ∨ (f 0 = 1 ∧ f 3 = 1 ∧ f 6 = 1 ∧ f 5 = 0) ∨ (f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 0) := by omega
  rcases choice with c|c|c|c
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [9,10,12,15,17,18,20,23,24,29,30] = (1 : Nat) ∧ score f [11,19,25,26,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 7 = 0 ∧ f 8 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 16 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 27 = 0 ∧ f 28 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b5,b6,s0,s1,z1,z2,z4,z7,z8,z13,z14,z16,z21,z22,z27,z28⟩ := core
    have p0 := pick f h.bit [9,10,12,15,17,18,20,23,24,29,30] 1 s0
    have p1 := pick f h.bit [11,19,25,26,31] 3 s1
    let yes : List N := [0,3,5,6]
    let no : List N := [1,2,4,7,8,13,14,16,21,22,27,28]
    let extra : List N := [9,10,12,15,17,18,20,23,24,29,30] ++ [11,19,25,26,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z7,z8,z13,z14,z16,z21,z22,z27,z28⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket134217750
    unfold bucket134217750
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
  · have core : f 0 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [9,17] = (1 : Nat) ∧ score f [10,18] = (1 : Nat) ∧ score f [11,19,25,26,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 7 = 0 ∧ f 8 = 0 ∧ f 12 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 15 = 0 ∧ f 16 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b5,b6,s0,s1,s2,z1,z2,z3,z4,z7,z8,z12,z13,z14,z15,z16,z20,z21,z22,z23,z24,z27,z28,z29,z30⟩ := core
    have p0 := pick f h.bit [9,17] 1 s0
    have p1 := pick f h.bit [10,18] 1 s1
    have p2 := pick f h.bit [11,19,25,26,31] 3 s2
    let yes : List N := [0,5,6]
    let no : List N := [1,2,3,4,7,8,12,13,14,15,16,20,21,22,23,24,27,28,29,30]
    let extra : List N := [9,17] ++ [10,18] ++ [11,19,25,26,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z3,z4,z7,z8,z12,z13,z14,z15,z16,z20,z21,z22,z23,z24,z27,z28,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket134217750
    unfold bucket134217750
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 6 = 1 ∧ score f [9,17] = (1 : Nat) ∧ score f [12,20] = (1 : Nat) ∧ score f [11,19,25,26,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 7 = 0 ∧ f 8 = 0 ∧ f 10 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 15 = 0 ∧ f 16 = 0 ∧ f 18 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b6,s0,s1,s2,z1,z2,z4,z5,z7,z8,z10,z13,z14,z15,z16,z18,z21,z22,z23,z24,z27,z28,z29,z30⟩ := core
    have p0 := pick f h.bit [9,17] 1 s0
    have p1 := pick f h.bit [12,20] 1 s1
    have p2 := pick f h.bit [11,19,25,26,31] 3 s2
    let yes : List N := [0,3,6]
    let no : List N := [1,2,4,5,7,8,10,13,14,15,16,18,21,22,23,24,27,28,29,30]
    let extra : List N := [9,17] ++ [12,20] ++ [11,19,25,26,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z5,z7,z8,z10,z13,z14,z15,z16,z18,z21,z22,z23,z24,z27,z28,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket134217750
    unfold bucket134217750
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ score f [10,18] = (1 : Nat) ∧ score f [12,20] = (1 : Nat) ∧ score f [11,19,25,26,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 6 = 0 ∧ f 7 = 0 ∧ f 8 = 0 ∧ f 9 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 15 = 0 ∧ f 16 = 0 ∧ f 17 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b5,s0,s1,s2,z1,z2,z4,z6,z7,z8,z9,z13,z14,z15,z16,z17,z21,z22,z23,z24,z27,z28,z29,z30⟩ := core
    have p0 := pick f h.bit [10,18] 1 s0
    have p1 := pick f h.bit [12,20] 1 s1
    have p2 := pick f h.bit [11,19,25,26,31] 3 s2
    let yes : List N := [0,3,5]
    let no : List N := [1,2,4,6,7,8,9,13,14,15,16,17,21,22,23,24,27,28,29,30]
    let extra : List N := [10,18] ++ [12,20] ++ [11,19,25,26,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z6,z7,z8,z9,z13,z14,z15,z16,z17,z21,z22,z23,z24,z27,z28,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket134217750
    unfold bucket134217750
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
set_option maxHeartbeats 50000000 in
theorem case24585 (f : N → ℤ) (h : Wide.Shape 4 24585 f) (hExcess : score f (side false) > 4 ∨ score f (side true) > 4) :
    False := by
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
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0 hExcess
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1 hExcess
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total hExcess t0 t3 t13 t14
  omega
set_option maxHeartbeats 50000000 in
theorem case2105353 (f : N → ℤ) (h : Wide.Shape 4 2105353 f) (hExcess : score f (side false) > 4 ∨ score f (side true) > 4) :
    False := by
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
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0 hExcess
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1 hExcess
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total hExcess t0 t3 t13 t21
  omega
set_option maxHeartbeats 50000000 in
theorem case268443657 (f : N → ℤ) (h : Wide.Shape 4 268443657 f) (hExcess : score f (side false) > 4 ∨ score f (side true) > 4) :
    False := by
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
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0 hExcess
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1 hExcess
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total hExcess t0 t3 t13 t28
  omega
set_option maxHeartbeats 50000000 in
theorem case2415919113 (f : N → ℤ) (h : Wide.Shape 4 2415919113 f) (hExcess : score f (side false) > 4 ∨ score f (side true) > 4) :
    False := by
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
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0 hExcess
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1 hExcess
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total hExcess t0 t3 t28 t31
  omega
end Extra
end Q6TwoAxis.Pair26

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Extra
namespace Stabilizer26
open Stabilizer

def Row (D : Nat) (rules : List Nat) (l : List N) (n : Nat) : Bool :=
  match rules[n]? with
  | some t => labels26.contains (D, bitmap t l)
  | none => false

def Cert (D : Nat) (rules refs : List Nat) : Prop :=
  rules.all (fun t => decide (Rule D t)) = true ∧
  (family D).length = refs.length ∧
  ((family D).zip refs).all (fun a => Row D rules a.1 a.2) = true

instance (D : Nat) (rules refs : List Nat) : Decidable (Cert D rules refs) := by
  unfold Cert
  infer_instance

def rules105 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1385783832008018416201096534951902764123875563907109123,
   1529451041471011278576686140956149044131415009773801504,
   1385494737278869790273224183740644468601470305980434947,
   1530804487568174846533248043246226578850134311142214144,
   1529306494106436965612749965350519896370212380810463296,
   1291359138463186742573932033239149445504235234697724453,
   1291214591098612429609995857633520297743032605734388037,
   1241827527815876927897634577736398188593930860113740326,
   1530900852477531365737186836795318132733217603450245376,
   1530804487567815157094562719724898700892415850808019456,
   1291359138462827053135246709717821567546516774363529765,
   1387233643014898192800282554312399730683396617917747235,
   1386992730740607671193722261636351151081392236312184899,
   1526455054547175827297004661643407801213852688776102432,
   1287009705442187723337688651636330667867953612331616773,
   1529451041470651589138000817434821166173696549439606816,
   1286720610713039097409816300425072372345548354404946181,
   1529306494106077276174064641829192018412493920476268608,
   1241827527815517238458949254215070310636212399779545638,
   1378245682244470907277294086938159635803865035927241251,
   1526455054547535516735689985164735679171571149110297120,
   1526406872092677412414377926629525963251170272789184832,
   1287009705442547412776373975157658545825672072665811461,
   1282515725057333770014879741470538498385906281670559813,
   1234578472781478044901704480933913355796325590060550662,
   1378293864699329011598606145473369351724265912248353091,
   1282371177692399767612258242343581472666985192373030949,
   1526406872092317722975692603108198085293451812454990144,
   1234578472781118355463019157412585477838607129726355974,
   1286720610713398786848501623946400250303266814739140869,
   1282371177692759457050943565864909350624703652707225637,
   1234482107871761836259080363863493923955523837418328326,
   1291214591098252740171310534112192419785314145400193349,
   1282515725056974080576194417949210620428187821336365125,
   1234482107871402146820395040342166045997805377084133638,
   1385783832007658726762411211430574886166157103572914435,
   1385494737278510100834538860219316590643751845646240259,
   1241972075180451240861570753342027336355133489077076294,
   1378245682244111217838608763416831757846146575593046563,
   1239072453166691687663198714621033403236091381055801414,
   1238831540892401166056638421944984823634086999450243110,
   1387233643014538503361597230791071852725678157583552547,
   1386992730740247981755036938115023273123673775977990211,
   1378293864698969322159920821952041473766547451914158403,
   1239072453166331998224513391099705525278372920721606726,
   1238831540892041476617953098423656945676368539116048422,
   1241972075180091551422885429820699458397415028742881606]
def refs105 : List Nat :=
  [0,1,0,2,0,1,0,1,0,2,3,4,4,5,3,4,4,3,5,6,6,7,8,6,6,
   7,8,9,10,11,0,12,13,0,14,15,0,12,0,16,17,4,4,13,18,6,6,7,19,0,
   4,0,6,12,13,20,21,21,22,20,21,21,22,20,23,23,24,25,23,23,25,24,16,10,11,
   2,1,9,2,14,15,2,1,2,26,27,21,21,28,26,23,23,29,24,2,2,21,1,23,26,
   30,31,30,32,30,32,30,31,9,18,33,5,10,3,5,28,34,22,14,22,20,17,5,5,3,
   20,30,35,30,31,5,5,22,3,20,30,36,37,19,11,38,8,8,39,29,15,40,25,25,35,
   17,32,41,32,32,40,41,32,40,41,32,8,25,32,9,36,9,36,9,16,37,10,10,37,18,
   11,11,33,19,9,10,9,11,42,43,39,14,14,28,39,15,15,29,34,16,16,14,36,15,44,
   17,35,17,27,18,18,28,37,39,17,45,46,35,19,29,35,0,2,5,32,0,1,12,1,0,
   1,0,1,12,1,8,4,4,3,13,4,4,13,3,6,6,8,38,6,6,8,38,42,10,11,
   0,12,7,12,14,15,0,12,12,36,46,4,4,13,37,6,6,7,47,12,4,0,6,12,7,
   25,21,21,20,26,21,21,20,26,23,23,25,40,23,23,40,25,36,10,11,2,1,42,1,14,
   15,2,1,1,24,35,21,21,39,26,23,23,45,24,1,2,21,1,23,24,41,32,30,32,30,
   32,41,32,9,37,19,5,10,3,3,39,29,22,14,20,20,17,5,30,30,31,30,35,30,31,
   5,3,20,30,31,30,36,43,47,11,38,8,38,44,45,15,40,40,25,35,17,32,41,32,40,
   40,8,25,40,8,25,38,40,32,9,36,9,36,42,36,19,10,10,43,37,11,11,19,47,42,
   10,9,11,42,33,29,14,14,39,44,15,15,45,29,36,16,14,36,15,34,17,35,46,35,18,
   37,39,17,27,17,45,19,29,47,45,35,12,1,30,40,4,6,0,1,0,12,0,12,0,1,
   30,13,4,3,3,4,13,3,3,7,6,8,8,7,6,8,8,9,43,33,4,6,13,13,28,
   45,0,12,0,36,17,4,13,13,37,7,6,7,19,0,13,4,7,6,13,32,22,21,20,20,
   22,21,20,20,40,23,25,25,23,40,25,25,36,10,11,2,1,9,1,14,15,2,1,1,24,
   35,21,21,39,26,23,23,29,24,1,2,21,1,23,24,30,32,30,41,30,41,30,32,9,37,
   19,5,43,3,3,39,29,22,14,20,20,17,5,30,30,31,30,46,30,31,5,3,20,30,31,
   30,42,37,19,33,38,8,8,39,29,15,40,25,25,46,17,41,41,32,41,38,41,32,38,41,
   32,8,25,41,10,11,9,42,9,36,17,10,43,37,37,33,11,19,19,9,43,10,33,11,43,
   35,28,14,39,39,15,45,29,29,36,16,14,36,15,34,17,46,17,35,18,37,39,17,27,17,
   47,46,35,19,29,46,13,1,30,41,21,23,0,1,2,1,2,1,0,1,30,4,5,3,3,
   5,4,3,3,6,38,8,8,6,38,8,8,9,10,11,0,12,13,0,14,15,0,12,0,36,
   17,4,4,13,37,6,6,7,19,0,4,0,6,12,13,32,21,26,20,20,21,26,20,20,23,
   24,25,25,24,23,25,25,36,18,47,2,1,9,1,44,34,21,23,24,24,35,21,26,39,26,
   24,23,29,24,1,21,26,23,24,24,30,32,31,32,31,32,30,32,16,37,19,5,10,3,3,
   39,29,22,44,20,20,27,22,31,30,31,31,35,30,31,22,3,20,30,31,31,36,37,19,11,
   38,8,8,39,29,34,40,25,25,35,27,32,41,32,32,40,41,32,40,41,32,8,25,32,14,
   15,16,36,9,36,17,18,10,37,37,11,47,19,19,9,10,9,11,42,43,35,14,44,39,39,
   34,15,29,29,36,14,44,15,34,34,27,35,17,35,28,37,39,17,27,27,45,46,35,19,29,
   35,0,24,31,32,0,1,0,2,0,1,0,1,0,2,3,4,4,5,3,4,4,3,5,6,
   6,7,8,6,6,7,8,9,10,11,9,42,43,9,14,15,16,36,0,16,17,18,4,37,18,
   6,47,19,19,0,4,0,6,12,13,20,21,21,22,20,21,21,22,20,23,23,24,25,23,23,
   25,24,16,10,11,9,42,9,2,14,15,16,36,16,44,27,28,21,28,39,23,45,29,29,2,
   2,21,1,23,26,30,31,30,32,30,32,30,31,9,18,33,10,10,43,5,28,34,14,14,22,
   44,17,18,18,37,39,30,35,46,35,5,5,22,3,20,30,36,37,19,11,11,33,8,39,29,
   15,15,25,34,35,17,32,17,27,35,45,46,35,40,41,32,8,25,32,9,36,9,36,9,16,
   37,10,10,37,18,11,11,33,19,9,10,9,11,42,43,39,14,14,28,39,15,15,29,34,16,
   16,14,36,15,44,17,35,17,27,18,18,28,37,39,17,45,46,35,19,29,35,9,16,18,35,
   0,1,12,1,0,1,0,1,12,1,8,4,4,3,13,4,4,13,3,6,6,8,38,6,6,
   8,38,42,10,11,9,42,33,42,14,15,16,36,12,36,46,18,4,37,37,6,47,19,47,12,
   4,0,6,12,7,25,21,21,20,26,21,21,20,26,23,23,25,40,23,23,40,25,36,10,11,
   9,42,42,1,14,15,16,36,36,34,35,28,21,39,39,23,45,45,29,1,2,21,1,23,24,
   41,32,30,32,30,32,41,32,9,37,19,10,10,43,3,39,29,14,14,20,44,17,18,17,17,
   27,30,35,46,35,5,3,20,30,31,30,36,43,47,11,11,33,38,44,45,15,15,40,34,35,
   17,32,17,27,45,45,19,29,40,8,25,38,40,32,9,36,9,36,42,36,19,10,10,43,37,
   11,11,19,47,42,10,9,11,42,33,29,14,14,39,44,15,15,45,29,36,16,14,36,15,34,
   17,35,46,35,18,37,39,17,27,17,45,19,29,47,45,35,42,36,17,45,4,6,0,1,0,
   12,0,12,0,1,30,13,4,3,3,4,13,3,3,7,6,8,8,7,6,8,8,9,43,33,
   10,11,43,43,28,45,16,36,0,36,17,18,13,37,37,7,47,19,19,0,13,4,7,6,13,
   32,22,21,20,20,22,21,20,20,40,23,25,25,23,40,25,25,36,10,11,9,42,9,1,14,
   15,16,36,36,34,35,28,21,39,39,23,45,29,29,1,2,21,1,23,24,30,32,30,41,30,
   41,30,32,9,37,19,10,43,43,3,39,29,14,14,20,44,17,18,17,17,27,30,46,46,35,
   5,3,20,30,31,30,42,37,19,33,11,33,8,39,29,15,15,25,34,46,17,41,17,27,46,
   47,46,35,38,41,32,8,25,41,10,11,9,42,9,36,17,10,43,37,37,33,11,19,19,9,
   43,10,33,11,43,35,28,14,39,39,15,45,29,29,36,16,14,36,15,34,17,46,17,35,18,
   37,39,17,27,17,47,46,35,19,29,46,43,36,17,46,21,23,0,1,2,1,2,1,0,1,
   30,4,5,3,3,5,4,3,3,6,38,8,8,6,38,8,8,9,10,11,9,42,43,9,14,
   15,16,36,0,36,17,18,4,37,37,6,47,19,19,0,4,0,6,12,13,32,21,26,20,20,
   21,26,20,20,23,24,25,25,24,23,25,25,36,18,47,9,42,9,1,44,34,14,15,34,34,
   35,28,26,39,39,24,45,29,29,1,21,26,23,24,24,30,32,31,32,31,32,30,32,16,37,
   19,10,10,43,3,39,29,14,44,20,44,27,28,27,17,27,31,35,46,35,22,3,20,30,31,
   31,36,37,19,11,11,33,8,39,29,34,15,25,34,35,27,32,17,27,35,45,46,35,40,41,
   32,8,25,32,14,15,16,36,9,36,17,18,10,37,37,11,47,19,19,9,10,9,11,42,43,
   35,14,44,39,39,34,15,29,29,36,14,44,15,34,34,27,35,17,35,28,37,39,17,27,27,
   45,46,35,19,29,35,9,34,27,35,0,12,0,1,0,12,0,12,0,1,13,4,4,3,13,
   4,4,13,3,6,6,7,8,6,6,7,8,9,10,11,0,12,13,0,14,15,0,12,0,36,
   17,4,4,13,37,6,6,7,19,0,4,0,6,12,13,32,21,21,22,20,21,21,22,20,23,
   23,25,40,23,23,40,25,36,10,11,9,42,9,1,14,15,2,1,1,24,35,21,21,28,39,
   23,23,45,29,1,2,21,1,23,24,30,32,30,41,30,41,30,32,9,37,33,10,10,43,3,
   28,29,14,14,22,20,17,5,3,3,31,30,46,30,35,5,3,22,3,31,30,42,43,19,11,
   11,33,8,39,45,15,15,40,25,46,17,41,17,32,8,38,8,32,38,8,32,8,40,41,9,
   42,9,42,9,36,43,10,10,43,37,11,11,33,19,9,10,9,11,42,43,35,14,14,28,39,
   15,15,45,29,36,16,14,36,15,34,17,46,17,35,18,37,28,37,27,17,47,19,35,19,45,
   46,0,1,3,8,2,1,0,1,2,1,2,1,0,1,30,4,4,5,3,4,4,3,5,6,
   6,8,38,6,6,8,38,9,10,11,0,12,13,0,14,15,16,36,0,36,17,4,4,37,18,
   6,6,19,47,0,4,0,6,12,13,24,21,21,20,26,21,21,20,26,23,23,24,25,23,23,
   25,24,36,10,11,2,1,9,1,14,15,2,1,1,24,35,21,21,39,26,23,23,29,24,1,
   2,21,1,23,24,30,32,31,32,31,32,30,32,16,18,19,10,10,3,5,39,34,14,14,20,
   44,27,22,20,30,20,31,35,30,35,22,5,20,30,20,31,36,37,47,11,11,8,38,44,29,
   15,15,25,34,35,27,32,17,32,25,40,41,25,40,41,25,38,25,32,16,36,16,36,9,36,
   17,10,10,37,18,11,11,19,47,9,10,9,11,42,43,34,14,14,39,44,15,15,29,34,36,
   16,14,36,15,34,27,35,17,35,28,18,39,17,39,27,45,46,29,47,29,35,0,1,20,25,
   5,1,0,2,0,1,0,1,0,2,30,4,5,3,3,5,4,3,3,7,6,8,8,7,6,
   8,8,9,10,33,4,12,13,4,28,15,0,36,0,16,17,18,4,37,37,7,6,19,19,0,
   4,4,7,12,13,31,22,21,20,20,22,21,20,20,23,24,25,25,24,23,25,25,16,18,11,
   9,1,9,2,14,34,21,1,21,26,27,28,21,39,39,24,23,29,29,2,21,21,1,24,26,
   30,31,30,32,30,32,30,31,9,37,19,5,10,3,3,39,29,22,14,20,20,17,5,30,30,
   31,30,35,30,31,5,3,20,30,31,30,36,37,19,33,11,8,8,39,29,34,15,25,25,35,
   17,32,17,27,32,40,41,32,40,41,32,8,25,32,18,36,9,36,9,16,17,18,10,37,37,
   33,11,19,19,9,10,10,33,42,43,27,28,14,39,39,34,15,29,29,16,14,14,36,34,44,
   17,35,17,27,18,37,39,17,27,17,45,46,35,19,29,35,4,21,30,32,0,40,12,1,0,
   1,0,1,12,1,41,13,4,3,3,4,13,3,3,6,38,8,8,6,38,8,8,42,43,11,
   0,6,7,6,14,45,0,36,12,36,46,4,13,37,37,6,47,19,19,12,13,0,6,6,7,
   32,21,26,20,20,21,26,20,20,40,23,25,25,23,40,25,25,36,10,47,9,1,42,1,44,
   15,2,23,23,24,35,21,26,39,39,23,45,29,29,1,2,26,23,23,24,41,32,30,32,30,
   32,41,32,9,37,19,10,43,3,3,39,29,14,44,20,20,17,5,30,30,31,30,35,46,35,
   5,3,20,30,31,30,36,37,19,11,38,8,8,39,29,15,40,25,25,35,17,32,41,32,32,
   40,41,32,40,41,32,8,25,32,9,45,9,36,42,36,46,10,43,37,37,11,47,19,19,42,
   43,9,11,11,33,35,14,44,39,39,15,45,29,29,36,16,44,15,15,34,17,35,46,35,18,
   37,39,17,27,17,45,46,35,19,29,35,6,23,30,32]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem ok105 : Cert 105 rules105 refs105 := by decide +kernel

def rules278 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1529450852890514538049933899462179296013154572290267168,
   1529113575706507807800749489715711284570348438042466368,
   1530804487568174846533248043246226578850134311142214144,
   1520414568229856592810569192432252174124526785865978208,
   1520318203320140384167945075361832742283725033223752288,
   1526454771676790405945561622923781056994180492885000992,
   1526117494492783675696377213177313045551374358637200192,
   1530900663897394314649119918822676262572675626300905728,
   1529451041471011278576686140956149044131415009773801504,
   1520414709665229148205633373552729485213222113978620224,
   1526455054547535516735689985164735679171571149110297120,
   1529113434271135252405685308595233973481653109929824352,
   1526117447347659490564689152803820608521809249266319968,
   1530804204697429735743119681005271956672743654916918016,
   1520318250465264569299633135735325179313290142594632512,
   1530611569168245688721247567611417967050270368374217216,
   1520462892120087252526945432087939201133622990299732512,
   1529306494106436965612749965350519896370212380810463296,
   1526406872092677412414377926629525963251170272789184832,
   1529306164090567669690933542736072837163256615214286944,
   1526406542076808116492561504015078904044214507193008480,
   1530611474877997318457871446864433092991140149632455424,
   1520462797829838882263569311340954327074492771557970720]
def refs278 : List Nat :=
  [0,1,0,0,0,0,1,1,0,0,2,3,3,3,3,2,3,2,3,0,0,3,0,0,4,
   5,0,0,3,0,0,0,3,0,0,0,0,0,0,0,3,3,3,3,3,0,0,3,0,0,
   3,0,0,0,3,4,1,1,2,1,1,6,7,1,6,6,6,4,6,6,4,6,1,1,1,
   1,6,6,1,1,1,1,1,1,1,1,1,6,1,1,1,6,6,1,6,6,1,6,6,6,
   7,7,7,5,7,5,7,7,2,2,2,2,7,7,2,2,2,2,2,7,2,2,2,2,2,
   2,2,7,7,2,7,7,2,7,7,7,4,5,4,4,4,5,4,4,4,4,4,5,4,5,
   5,4,5,5,4,4,5,4,4,5,4,4,4,5,0,0,1,1,0,0,3,2,3,2,3,
   0,4,5,0,6,7,1,4,6,7,0,0,0,3,0,0,1,0,0,1,1,1,6,1,0,
   3,3,2,3,2,2,2,7,3,2,6,7,0,4,4,5,4,6,7,4,8,9,8,8,9,
   9,8,8,8,8,10,9,9,9,11,12,9,13,9,11,11,11,11,11,10,10,11,9,9,11,
   9,9,11,9,9,9,9,9,9,9,11,9,9,11,9,11,11,11,11,9,9,9,11,9,11,
   12,14,14,12,14,14,14,12,14,8,8,8,10,14,8,15,8,8,8,8,14,8,14,8,8,
   8,8,8,8,8,8,14,8,14,8,14,8,8,8,14,14,14,14,8,14,13,13,13,15,13,
   15,13,13,12,12,13,12,12,13,12,12,12,12,12,13,12,13,12,12,13,12,12,13,13,13,
   12,12,12,13,12,13,10,10,10,15,10,15,10,10,10,10,10,15,10,10,15,10,15,10,10,
   10,10,10,15,15,15,15,10,15,9,9,8,8,8,8,11,12,8,13,9,14,10,10,11,14,
   12,14,15,8,13,9,8,8,9,9,8,9,11,9,8,14,8,8,8,8,12,11,10,11,14,
   12,12,13,8,13,14,13,14,10,10,10,12,14,12,15,16,17,18,18,18,19,20,21,18,18,
   18,16,18,16,18,16,16,16,16,19,19,19,19,19,17,17,19,18,18,19,18,19,18,18,18,
   19,18,19,18,18,18,18,18,18,18,19,19,19,19,18,18,18,19,19,18,20,22,20,22,22,
   22,20,22,22,21,21,21,23,21,21,23,21,20,20,21,20,21,20,20,20,21,20,21,20,20,
   20,20,21,20,20,20,21,21,21,20,20,20,21,21,20,16,16,16,17,22,23,16,16,16,16,
   16,22,22,16,16,16,16,22,22,16,16,16,16,16,16,16,22,16,16,16,22,22,22,22,22,
   16,17,17,17,23,23,17,17,17,17,23,23,17,17,17,17,23,17,17,17,17,17,17,23,23,
   23,23,23,17,18,19,20,21,16,18,18,16,16,16,16,22,17,17,19,20,22,22,23,21,16,
   18,16,18,16,18,20,17,19,19,20,22,20,21,21,16,16,19,18,18,22,16,16,16,16,16,
   21,22,22,17,17,17,20,20,22,23]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem ok278 : Cert 278 rules278 refs278 := by decide +kernel

def rules32790 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1530804487568174846533248043246226578850134311142214144,
   1529451041471011278576686140956149044131415009773801504,
   1526455054547535516735689985164735679171571149110297120,
   1529306494106436965612749965350519896370212380810463296,
   1526406872092677412414377926629525963251170272789184832]
def refs32790 : List Nat :=
  [0,0,0,1,1,0,0,0,0,1,2,2,2,3,2,3,2,2,2,3,4,5,4,4,4,
   5,4,4,5,4,0,0,0,1,1,0,0,0,0,1,2,2,2,3,2,3,2,2,2,3,
   4,5,4,4,4,5,4,4,5,4,0,2,0,4,1,3,0,0,2,4,0,2,0,4,1,
   3,0,0,2,4,0,2,0,0,0,2,0,0,2,0,1,1,1,4,1,4,1,1,1,4,
   3,3,3,5,5,3,3,3,3,5,4,5,4,4,4,5,4,4,5,4,4,4,4,4,4,
   4,4,4,4,4,5,5,5,5,5,5,5,5,5,5,4,5,4,4,4,5,4,4,5,4,
   2,2,2,3,2,3,2,2,2,3,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,
   3,3,3,3,3,2,2,2,3,2,3,2,2,2,3,0,0,0,1,1,0,0,0,0,1,
   0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,0,0,0,1,1,
   0,0,0,0,1]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem ok32790 : Cert 32790 rules32790 refs32790 := by decide +kernel

def rules16777238 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1530804487568174846533248043246226578850134311142214144,
   1529451041471011278576686140956149044131415009773801504,
   1526455054547535516735689985164735679171571149110297120,
   1529306494106436965612749965350519896370212380810463296,
   1526406872092677412414377926629525963251170272789184832,
   1530900852477531365737186836795318132733217603450245376,
   1530804487567815157094562719724898700892415850808019456,
   1529451041470651589138000817434821166173696549439606816,
   1526455054547175827297004661643407801213852688776102432,
   1529306494106077276174064641829192018412493920476268608,
   1526406872092317722975692603108198085293451812454990144]
def refs16777238 : List Nat :=
  [0,0,1,0,1,0,0,1,0,0,2,2,3,2,2,3,2,2,3,2,4,5,4,4,4,
   5,4,4,5,4,0,2,4,0,1,3,0,1,3,0,6,6,7,6,7,6,6,7,6,6,
   8,8,9,8,8,9,8,8,9,8,10,11,10,10,10,11,10,10,11,10,6,8,10,6,7,
   9,6,7,9,6,0,2,0,0,0,2,6,6,8,0,1,1,4,1,1,4,7,7,10,1,
   3,3,5,3,5,3,9,11,9,3,4,5,4,4,4,5,4,4,5,4,4,11,4,4,4,
   4,11,11,11,4,10,5,10,5,5,5,10,10,10,10,10,11,10,10,10,11,10,10,11,10,
   2,2,3,2,2,3,2,2,3,2,2,2,9,2,2,2,9,9,9,2,8,8,3,3,3,
   3,8,8,8,8,8,8,9,8,8,9,8,8,9,8,0,0,1,0,1,0,0,1,0,0,
   0,0,7,0,0,0,7,7,7,0,6,6,1,1,1,1,6,6,6,6,6,6,7,6,7,
   6,6,7,6,6]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem ok16777238 : Cert 16777238 rules16777238 refs16777238 := by decide +kernel

def rules134217750 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1529451041471011278576686140956149044131415009773801504,
   1530900852477531365737186836795318132733217603450245376,
   1529451041470651589138000817434821166173696549439606816]
def refs134217750 : List Nat :=
  [0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,0,1,0,0,0,
   1,0,0,1,0,0,1,0,0,0,1,0,0,1,0,2,2,2,2,2,2,2,2,2,2,
   3,3,3,3,3,3,3,3,3,3,2,3,2,2,2,3,2,2,3,2,2,3,2,2,2,
   3,2,2,3,2,0,1,0,0,0,1,2,2,3,0,0,0,0,0,0,0,2,2,2,0,
   1,1,1,1,1,1,3,3,3,1,0,1,0,0,0,1,0,0,1,0,0,3,0,0,0,
   0,3,3,3,0,2,1,2,1,1,1,2,2,2,2,2,3,2,2,2,3,2,2,3,2,
   1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,3,3,3,3,
   3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,
   2,2,2,2,2]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem ok134217750 : Cert 134217750 rules134217750 refs134217750 := by decide +kernel

theorem certified (D : Nat) (hD : D ∈ zones) : ∃ rules refs, Cert D rules refs := by
  simp only [zones,List.mem_cons,List.not_mem_nil,or_false] at hD
  rcases hD with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,ok105⟩
  · exact ⟨_,_,ok278⟩
  · exact ⟨_,_,ok32790⟩
  · exact ⟨_,_,ok16777238⟩
  · exact ⟨_,_,ok134217750⟩

theorem takeRow (D : Nat) (hD : D ∈ zones)
    (l : List N) (hl : l ∈ family D) :
    ∃ t, Rule D t ∧ (D,bitmap t l) ∈ labels26 := by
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

end Stabilizer26

theorem reduce26 (D : Nat) (hD : D ∈ zones)
    (l : List N) (hl : l ∈ family D) :
    ∃ H, (D,H) ∈ labels26 ∧ ∃ F : N ≃ N,
      (∀ i j, near i j = near (F i) (F j)) ∧
      (∀ i, D.testBit i.val = D.testBit (F i).val) ∧
      (∀ i : N, H.testBit i.val = true ↔ F i ∈ l) := by
  obtain ⟨t,hr,lab⟩ := Stabilizer26.takeRow D hD l hl
  obtain ⟨G,lookup,iso,port⟩ := Stabilizer.sound D t hr
  refine ⟨_,lab,G.symm,?_,?_,Stabilizer.image t G lookup l⟩
  · intro i j
    simpa only [G.apply_symm_apply] using iso (G.symm i) (G.symm j)
  · intro i
    simpa only [G.apply_symm_apply] using port (G.symm i)

end Q6TwoAxis.Pair26.Extra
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

def charts (k : ℤ) : List Nat := if k=1 then [1] else if k=2 then [9,129,2147483649] else if k=3 then [22,8201,268435465] else charts4

theorem pairCover (u : Nat) (x : X) (hx : ordered u x) (k : ℤ)
    (hk : k=1 ∨ k=2 ∨ k=3 ∨ k=4) (D : Nat) (hd : D ∈ charts k) (E : N ≃ W)
    (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (db : ∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1)
    (notstar : D ≠ 278) (shape : Shape k D (fun i => hole x (E i))) :
    ∃ H, (D,H) ∈ labels26 ∧ ∃ G : N ≃ W,
      (∀ i j, near i j = true ↔ edge (G i) (G j)) ∧
      (∀ i : N, H.testBit i.val = true ↔ hole x (G i) = 1) ∧
      ∀ i, occupancy D H i = mass x (G i) := by
  have rows : ∃ l ∈ family D, ∀ i, i ∈ l ↔ hole x (E i) = 1 := by
    rcases hk with rfl|rfl|rfl|rfl
    · change D ∈ ([1] : List Nat) at hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl
      · exact case1 _ shape
    · change D ∈ ([9, 129, 2147483649] : List Nat) at hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl
      · exact case9 _ shape
      · exact case129 _ shape
      · exact case2147483649 _ shape
    · change D ∈ ([22, 8201, 268435465] : List Nat) at hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl
      · exact case22 _ shape
      · exact case8201 _ shape
      · exact case268435465 _ shape
    · change D ∈ ([278, 105, 32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] : List Nat) at hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · contradiction
      · exact case105 _ shape
      · exact case32790 _ shape
      · exact case16777238 _ shape
      · exact case134217750 _ shape
      · exact case24585 _ shape
      · exact case2105353 _ shape
      · exact case268443657 _ shape
      · exact case2415919113 _ shape
  have zone : D ∈ zones := by
    rcases hk with rfl|rfl|rfl|rfl <;> simp [charts,charts4,zones] at hd ⊢ <;> omega
  obtain ⟨l,h,inl⟩ := rows
  obtain ⟨H,hl,F,adj,fix,hit⟩ := reduce26 D zone l h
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

open Area in
set_option maxHeartbeats 5000000 in
theorem cover (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 26) (hx : ordered u x)
    (lo : 1 ≤ count u x) (hi : count u x ≤ 4)  :
    ∃ D H, (D,H) ∈ labels26 ++ Extra.labels26 ∧ ∃ G : N ≃ W,
      (∀ i j, near i j = true ↔ edge (G i) (G j)) ∧
      ∀ i, occupancy D H i = mass x (G i) := by
  obtain ⟨_,_,_,ct,ch,need,indep⟩ := bounds u x hu hx hi
  have cap : ∀ c : Bool, (∑ z, if color z = c then hole x z else 0) ≤ 5 := fun c => by have := ch c; split_ifs at * <;> omega
  have hk : count u x = 1 ∨ count u x = 2 ∨ count u x = 3 ∨ count u x = 4 := by omega
  have chart : ∃ E : N ≃ W, (∀ i j, near i j = true ↔ edge (E i) (E j)) ∧
      ∃ D ∈ charts (count u x), ∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1 := by
    by_cases sm : count u x ≤ 2
    · obtain ⟨E,e,D,d,b⟩ := smallPorts u x hx (by omega) cap need indep
      refine ⟨E,e,D,?_,b⟩
      unfold charts
      split_ifs at * <;> first | assumption | omega
    by_cases four : count u x = 4
    · rw [four]
      exact portChart4 u x hx four cap need indep
    have ht : count u x = 3 := by omega
    obtain ⟨a,b,c,ab,ac,bc,same,found⟩ := ports3 u x hx ht
    have ha := (found a).mpr (.inl rfl)
    have hb := (found b).mpr (.inr (.inl rfl))
    have hc := (found c).mpr (.inr (.inr rfl))
    obtain ⟨E,hE,D,hd,ports⟩ := portChart u x hx a b c ab ac bc same
      (indep a c ha hc) (indep b c hb hc) cap (need a ha) (need b hb) (need c hc)
    rw [ht]
    exact ⟨E,hE,D,hd,fun i => (ports i).trans (found (E i)).symm⟩
  obtain ⟨E,hE,D,hd,db⟩ := chart
  let f := fun i => hole x (E i)
  have hw : Wide.Shape (count u x) D f := Wide.ofPair u x hx _ ct cap need E hE D db
  by_cases hExcess : Area.score f (Area.side false) > 4 ∨ Area.score f (Area.side true) > 4
  · have k4 : count u x = 4 := by
      by_contra ne
      have sh := ofPair u x hx (count u x) ct (fun c => by
        have := ch c
        split_ifs at * <;> omega) need E hE D db
      have a := sh.cap false
      have b := sh.cap true
      unfold f at hExcess
      split_ifs at * <;> omega
    rw [k4] at hd hw
    have both : D ∈ Extra.zones ∧ ∃ l ∈ Extra.family D, ∀ i, i ∈ l ↔ f i = 1 := by
      simp only [show charts 4 = charts4 from rfl,charts4,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨by decide,Extra.case278 _ hw hExcess⟩
      · exact ⟨by decide,Extra.case105 _ hw hExcess⟩
      · exact ⟨by decide,Extra.case32790 _ hw hExcess⟩
      · exact ⟨by decide,Extra.case16777238 _ hw hExcess⟩
      · exact ⟨by decide,Extra.case134217750 _ hw hExcess⟩
      · exact False.elim (Extra.case24585 _ hw hExcess)
      · exact False.elim (Extra.case2105353 _ hw hExcess)
      · exact False.elim (Extra.case268443657 _ hw hExcess)
      · exact False.elim (Extra.case2415919113 _ hw hExcess)
    obtain ⟨zone,l,h,inl⟩ := both
    obtain ⟨H,hl,F,adj,fix,hit⟩ := Extra.reduce26 D zone l h
    refine ⟨D,H,List.mem_append.mpr (.inr hl),F.trans E,fun i j => ?_,fun i => ?_⟩
    · change near i j = true ↔ edge (E (F i)) (E (F j))
      rw [adj i j,hE]
    · change occupancy D H i = mass x (E (F i))
      have t := columnTypes u x hx (E (F i))
      have ind := (hit i).trans (inl (F i))
      unfold f hole at ind
      rw [occupancy,fix i]
      split
      next a => have := (db _).mp a; omega
      next a =>
        have := mt (db _).mpr a
        split
        next b => have := ind.mp b; omega
        next b => have := mt ind.mpr b; omega

  have sh : Shape (count u x) D f := by
    refine ⟨hw.bit,hw.total,?_,hw.port⟩
    intro c
    split
    next eq =>
      have b := ofPair u x hx (count u x) ct (fun c => by
        have := ch c
        split_ifs at * <;> omega) need E hE D db
      exact (b.cap c).trans (by rw [if_pos eq])
    next => cases c <;> omega
  have ns : D ≠ 278 := by
    rintro rfl
    have a := sh.cap false
    have v : Area.score f (Area.side false) ≤ 4 := a.trans (by split <;> omega)
    have r0 := sh.bit 0
    have r1 := sh.bit 1
    have r2 := sh.bit 2
    have r3 := sh.bit 3
    have r4 := sh.bit 4
    have r5 := sh.bit 5
    have r6 := sh.bit 6
    have r7 := sh.bit 7
    have r8 := sh.bit 8
    have r9 := sh.bit 9
    have r10 := sh.bit 10
    have r11 := sh.bit 11
    have r12 := sh.bit 12
    have r13 := sh.bit 13
    have r14 := sh.bit 14
    have r15 := sh.bit 15
    have r16 := sh.bit 16
    have r17 := sh.bit 17
    have r18 := sh.bit 18
    have r19 := sh.bit 19
    have r20 := sh.bit 20
    have r21 := sh.bit 21
    have r22 := sh.bit 22
    have r23 := sh.bit 23
    have r24 := sh.bit 24
    have r25 := sh.bit 25
    have r26 := sh.bit 26
    have r27 := sh.bit 27
    have r28 := sh.bit 28
    have r29 := sh.bit 29
    have r30 := sh.bit 30
    have r31 := sh.bit 31
    obtain ⟨e1,t1⟩ := sh.port 1 (by decide)
    rw [show neighbors 1 = [0,3,5,9,17] from by decide +kernel] at t1
    obtain ⟨e2,t2⟩ := sh.port 2 (by decide)
    rw [show neighbors 2 = [0,3,6,10,18] from by decide +kernel] at t2
    obtain ⟨e4,t4⟩ := sh.port 4 (by decide)
    rw [show neighbors 4 = [0,5,6,12,20] from by decide +kernel] at t4
    obtain ⟨e8,t8⟩ := sh.port 8 (by decide)
    rw [show neighbors 8 = [0,9,10,12,24] from by decide +kernel] at t8
    rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at v
    simp only [Area.score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at v t1 t2 t4 t8
    omega
  obtain ⟨H,lab,G,hG,_,hm⟩ := pairCover u x hx _ hk D hd E hE db ns sh
  exact ⟨D,H,List.mem_append.mpr (.inl lab),G,hG,hm⟩
end Q6TwoAxis.Pair26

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
def saved (m : Nat) := m = 14500009432748138129 ∨ m = 7812111211101965969
instance (m : Nat) : Decidable (saved m) := by unfold saved; infer_instance
def separated (m a : Nat) := sep m a &&
    ((bits m).filter a.testBit).length ≤ 26 &&
    ((bits m).filter fun i => !a.testBit i).length ≤ 26
def doneAt (l h k t : Nat) : Bool :=
  if k = 97 then bad l h 2 0 t
  else if k = 98 then bad l h 4 1 t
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
      if lo.testBit i && (2 < deg lo i) then t+1 else 0
    else if doneAt lo hi k t then
      (t >>> (if k = 97 then 12 else if k = 98 then 24 else if k = 96 then 0 else 64)) + 1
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
    (degree : ∀ i, v i → ((adj i).filter v).length ≤ 2)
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
          have small := Nat.le_trans (mon _ _ _ e.1) d
          have big : 2 < deg l (code%128-32) := of_decide_eq_true no
          unfold deg at big
          omega
        next => rfl
      · split
        next ok => exact False.elim (reject _ _ _ _ e ok)
        next => rfl
end Cert26

namespace Cert26
open Q6TwoAxis.Pair26
structure Graph (u : Nat) (w : Fin 28 → Nat) (v : Nat → Bool) : Prop where
  hu : u = 26
  inj : Function.Injective w
  bound : ∀ i, w i < 64
  occurs : ∀ x, v x = true ↔ ∃ i, w i = x
  link : ∀ i j, w j ∈ adj (w i) ↔ seq u i j

variable {u : Nat} {w : Fin 28 → Nat} {v : Nat → Bool}
theorem Graph.inside (g : Graph u w v) (i : Fin 28) : v (w i) :=
  (g.occurs _).mpr ⟨i,rfl⟩
theorem Graph.bd (g : Graph u w v) (x : Nat) (hx : v x) : x < 64 := by
  obtain ⟨i,rfl⟩ := (g.occurs _).mp hx
  exact g.bound i

theorem Graph.nearby (g : Graph u w v) (i j : Fin 28) :
    w j ∈ (adj (w i)).filter v ↔ seq u i j := by
  simp only [List.mem_filter,g.link,g.inside,and_true]

theorem Graph.degree (g : Graph u w v) (x : Nat) (hx : v x) :
    ((adj x).filter v).length ≤ 2 := by
  obtain ⟨i,rfl⟩ := (g.occurs _).mp hx
  have hu := g.hu
  let f := fun n : Nat => w ⟨n%28,by omega⟩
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
    (one : ((adj x).filter v).length ≤ 1) :
    x ∈ [w 0,w 26,w 27] := by
  obtain ⟨i,rfl⟩ := (g.occurs _).mp hx
  simp only [List.mem_cons,List.not_mem_nil,or_false,g.inj.eq_iff,Fin.ext_iff]
  by_contra bad
  have hu := g.hu
  have h0 : (0:Fin 28).val = 0 := rfl
  have h27 : (27:Fin 28).val = 27 := rfl
  let a : Fin 28 := ⟨i.val-1,by omega⟩
  let b : Fin 28 := ⟨i.val+1,by omega⟩
  have ne : w a ≠ w b := g.inj.ne (by simp [a,b,Fin.ext_iff])
  have sub : [w a,w b] ⊆ (adj (w i)).filter v := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact (g.nearby _ _).mpr (.inr (by dsimp [a]; omega))
    · exact (g.nearby _ _).mpr (.inl ⟨rfl,by omega⟩)
  have le := (show [w a,w b].Nodup by simp [ne]).length_le_of_subset sub
  simp at le
  omega

def root (u : Nat) (i : Fin 28) : Fin 28 :=
  if i.val ≤ u then 0 else ⟨(u+1)%28,by omega⟩

theorem Graph.fixed (g : Graph u w v) (m : Nat) (fit : Fits v m m)
    (t : Nat) (div : sep m t) (i : Fin 28) :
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

theorem Graph.noHalf (g : Graph u w v) (m : Nat) (fit : Fits v m m)
    (a : Nat) (div : sep m a)
    (l : ((bits m).filter a.testBit).length ≤ 26)
    (r : ((bits m).filter fun i => !a.testBit i).length ≤ 26) : False := by
  let f := fun i : Fin 27 => w ⟨i.val,by omega⟩
  let s := (bits m).filter fun i => a.testBit i == a.testBit (w 0)
  have n : s.length ≤ 26 := by
    have t : ∀ x : Bool, (x == true) = x := by decide
    have b : ∀ x : Bool, (x == false) = (!x) := by decide
    unfold s
    cases a.testBit (w 0)
    · simpa only [b] using r
    · simpa only [t] using l
  have nd : ((List.finRange 27).map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact (List.nodup_finRange _).imp (fun {i j} e h => e (Fin.ext (congrArg (@Fin.val 28) (g.inj h))))
  have sub : (List.finRange 27).map f ⊆ s := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    let q : Fin 28 := ⟨i.val,by omega⟩
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (g.bound q),fit.2 _ (g.inside q)⟩,?_⟩
    have eq : root u q = 0 := if_pos (by have := g.hu; dsimp [q]; omega)
    exact beq_iff_eq.mpr ((g.fixed m fit a div q).trans (by rw [eq]))
  have := (nd.length_le_of_subset sub).trans n
  simp at this

theorem Graph.isolate (g : Graph u w v) (x : Nat) (hx : v x)
    (one : ((adj x).filter v).length ≤ 0) : x = w 27 := by
  obtain ⟨i,rfl⟩ := (g.occurs _).mp hx
  have hu := g.hu
  by_contra bad
  have ne : i ≠ 27 := fun h => bad (congrArg w h)
  have pos : ∃ j, seq u i j := by
    by_cases h : i.val=0
    · exact ⟨1,.inl (by simp [h,hu])⟩
    · exact ⟨⟨i.val-1,by omega⟩,.inr (by dsimp; omega)⟩
  obtain ⟨j,hj⟩ := pos
  have := List.length_pos_of_mem ((g.nearby _ _).mpr hj)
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
  · exact few 2 0 [w 27] (by simp) (fun x a b => List.mem_singleton.mpr (g.isolate x a b)) yes
  split at yes
  · exact few 4 1 [w 0,w 26,w 27] (by simp) g.tipBound yes
  obtain ⟨e,h⟩ := Bool.and_eq_true_iff.mp yes
  have eq := beq_iff_eq.mp e
  subst r
  split at h
  · exact avoid ⟨m,of_decide_eq_true h,fit⟩
  simp only [separated,Bool.and_eq_true] at h
  exact g.noHalf m fit _ h.1.1 (of_decide_eq_true h.1.2) (of_decide_eq_true h.2)
end Cert26

namespace Cert26
abbrev Entry := Nat × Nat × Nat × Nat
def test (x : Entry) := result x.1 x.2.1 x.2.2.1 x.2.2.2
def b0 : List Entry := [(1,62,24,0x1029d3a355c9d334ab3a3c6acc9912644f99b616c4a8d2e3cb830e18f4e0d563c50b3b3eb9db2710f9f227dd587169d1a3072b14ac78b1372e698aa66291d698ab8850d7225b063c31c1c7275c1a32dc3b73e58a9b2f56ad4acf0f1cb326449913e67585b12c38b8f2e0c3860d563c53b342cdcfb67749c43e7cf916d51a566c50e5a305ad1e344dab59629958a4799629e2182dc896c18f383829c1a726ccb70edcf963a5eb56ad2a42e183a778a1b12e1c2b2c671b11a6e7cf370e18be58aa9e26e5cb1526c0a3024c0890972e4cd7274cca9ce8f1ab346851a15e66d83b13234d8f360c58a3d3855997244ced7b276d1c45ebd0af75a1c6a74a942ccc9332e4c8dcb9652a1b8a8756526e22455c915c18f147071c9d7068caf0ebcf8e1a6c7cd9b3273c3c72cd1a14685799d60ec4d0e363cd8316285599724ecd13375ea9dd47117af5e85b646999b2459a9426d4b95236ad554a45e2a1e5549788a1372457063ce0e127069c9b32bc3af3e38e8f9d3a7533bc362a0d8a169de486c4d8b12aa99c6c46979f3cbc3861f5526978978f1c345a818a05281280808),(1,302,20,0x10274e9d6eddb8d326bc3a7178d0f7ebccf143e20ed0a9d6871b172c4d589322e852a15eb98a1f1076c5da152258c56f245626c5892b166ecdbb2ac48b2342950994b069589c891ad0e116854b188c91585e48a1f14d48a247c425a15384d78d5e2c3b62c48cbf36fcebf2e7e83a30e893a366851e1f5ab58b15da157c7de1d32723d7af6ebcb553489c4c48892abc6bf3a6570a26fcdaf167c7ccc243e20ef0e18b172bd531c3e2aa6487c554c98f8a5b912449af1abc58f0e75f1f746ccba30e853e3868f12bb71f1e3f46851a133099d8af3ec267629984cac4bc5af0e3de8d3e29c896c7991a24e4d99304ec6b3308e231728362479c983244eb42ad0e16a3428d0bdb30a2588f5abd63e91d8ac9d22b12f163df48e3712f1e35b873e29e1e7874e5cd6a50ec475d1e7429c1c34d8b18666c992334a95ca1aa385c993075a1c34d8f16d73491c4d8b12a176ed2acf8f1a6e58f8dd58c3ab0a238b299847116f35611c478d3c38766eb6526e21ae44b93a64c3324ccd932372e50bbb3cc258a6bf1e7cced6309621ae8d126a44f186871a9d6858a971c906240c12cd9b33e7c49f5abbcd923e2a9b247c552648f889ae1469a1c2a7a8bada84e2d6c6c9c47327542716b9584e238689b52a5d3160e1968c1c3665b5ba4e26854e5a4e118b468fb54e8b52a5dd9334ac52b1e2eb5cb145d9334d0a8c6870b3f3cfcbbf1e7c49d376ad5a9f3e9d26c58bbb26355891712355feeacac475a156c5cb0cade286c4d8b06562c7cfa6fcbbb2635f8f762df9d3f1170c5c1970f1c28d9ea7c658a7889d39f3e7dfaa964dc572a5d41f1718d43e22ab830c12e853e387a5de747853912f4e1dbbc6b95389c893ad0e342a5838d1d5a3445c3071ee275c6c49c386b97ae71954d625c297063a3863438d8f161eec5bb3e5dd933668cb030c09302280210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p0 : b0.all test = true := by decide +kernel
def b1 : List Entry := [(1,65834,30,0x40850a3469d71828713118d0a1c4c4707d8b955244a1f15ba5e287c42f730a1f13d1a7c9b912e4d91d1e287c4f4f953a67a60a1f118aba2a50f88abc3af8fbc30706362e1db142d1a6a45123e21362450f886cd9b7eddb79d487c58d890f88e3930dcab32264997bd21c4c490f86f5121f16f7a43e22a4ca3e38fcb9f3aacd89bec487c434587b91e6607131076c5df1f30f8e36285970f5c3073a344855c9972a4f9cf3185d1a141e77981b14ab9e60ac42978b0f3bcc0d893872eb448f7a7de992a74698852a54eafc6d38d88bd7bf5ecf1a5a4e212f4c953abc6934e5c3be3ee8d8f16e8c1a254a9569fc5d38d887cf9fc58e1b8aca4d2f159e35b11c4444bd32dca9d1a2d38f0ef8fba365c9ba306a248a1b14fb2248ac4366c4f2456289c48ac512451389e993a7d59b136449158868bba248ac43c3f512456230e8d121472152b932e579ec278584d12b1117a645bf36fc79fd1e60ac4f4f953a34c4fd2e9cac43df1f384ee3a30f8e1a6c5d30714d8916852ae54b93ebb05e16122c9c425e9926fcdbf2e7ec7984b13d3e34e95315f6b274b1177c7ce0bb8e8c3e386970f4c1c92e1498b0e485120c0c122448d1a75a60c1c2c46323070b11a1f62d53511307c576978c1f10ddcc287c4ec59f2ae44b93a47278c1f13b3e4cd99f18307c4629e49983e226e8dbe3ee8c1a14d8b876c48b46972d43091f15fbb75e6d41f1635283e234e4c3726d48992a5ef5070b15ea243e2bd4247c4ecc9324f8d3f2e7d69d1a6c4d4a183e2bea507c434587b51e66070b1076c5df1f30f8d36245970f5c2873c385065a956a94f9cf3185e1c181e77981b14cb9e60cc43178d0f3bcc0d893872eac48f767dd99266c598893264eafc6d38d88bd7bf5ecf19564e212ecc9336bc5954e5c3be3ef0e8f1af0c1c2952a569fc5d38d887cf9fc54d178aaa4d2f159e33a91c4444bb32dc99b163538f0ef8fbc3a5cabc3072450c1b14f97234a198a479433148a183e27e5cf9b1236a9143310bba450cc43c3f922866230f0e14186a25aa92ad579ec2b8585513311176646bf3afc79fc9e60cc4ecf93362cabc3862a4fcae9ccc43df1f2af8e1a6c5d30718d8a16896a652b53ebb06e1614349c425d992afcebf2e7ea7985313b3e2cd931af0e18995f6aa7531177c7c6be386970f4c1ca2e1898b0e444910a0c80202),(1,316,20,0x40a1428d16154d2c4c289a589e1c3b7ba6144b11ebcc2a9038af56b18552c4f06061cec5893ef0f3c3a70dd9bcc289838af56a98513c4e85061cf46893ee8f3c3875d1b3565a9d666cb95274e8dbb74b290389489167da9d2a5eab0a269627870eb0a26962c554d2c4f0e9c2b7b66144b11ebd7ad58fa8962b27512c43db87783050e3ef0f3c3a72f3cc289627870f373ed4e952e4d85120715ea37bdb120713c1839d8b2aec99f7878e393ae449bbd7ae54fa8962a353ea258aa9d44b10f6e1ca97a9f513c5dd4a198bba9f5312f1e35b952e4c651eea501c4e44937a54eba1438fba3ce0e3a3668cdebd4e8ccc28962998552c455c9d326ed4cfb09e2998513c5bccc2788a9d99f613c5330a2789e953a64551de6615c51d81f0877e3cebb1655d99364cf8eaaf0eb42a729ba36c899a6c19b1e6c5cb182576cddb37674aad834ac42978b1f61b8578f1d62889b8beb1137116764dd12762cd3c3c7cdbc1834c1cb1abac298b56143716aeb0a62bd7b561447164c289e264489af16fcd9a7e5cb1ff35614c4787eb630a621de6ac298860d3162cd09d9d95238873c18e85332649e1e3669e183876cd9bb765b6c1a5627468552a5848dc449d9a177af4e9d3b060d897870c31d0a7448d165e39f9e5e2c78d3f5e967830962746893c3c7da16386d8936a5cc353a56bd7af4ed613243e23133ea0f8be99f1f11cd66507c4f4e1d34d83363c4a858ce6487c4d83363c71d9a24e4c3b16e4e9b0e7cb52d73512c44a852bb775a543716b4a8662d69994c439b876c1860d3ed8f393ae0e393668c362458bb126c4a9942248818346cd1b166b56c93246c4f2648d8b2a932710e0e19d0a762dd9f3cd4b9d34d0e342c54d93b54ad5aade50ac58d6f1588ad5e2b289c5c5959589e0c1a5da153829d8b7275d9f3c4cdd3ad5b8c994f157e32c53c454ef7c649e23fc2784e063dc64a278b8c994f171ae49e23a738cb14f1152e4e9d1b976e4f9fc5530f883ae0c3968f18e850d762dd9f3cd4eb43854bbb266cd51ab6b24f09a726cedae32693c4ecd9a6c78b936855a1c2c6581860484b02280090)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p1 : b1.all test = true := by decide +kernel
def b2 : List Entry := [(1,65836,30,0x409d3a3498326e5c7260ee9614262395ebe499a5626c49f1a26fcdbd3a7db176855a1c286488dacf289c572bd5851289c571c983244fb62ed0a94b2b284c4d0a1c5a74689832664dd0f284c4f4f9d7c69a143866bd7d15344c5a3c5098acba3069e9c3ac4cb428549dbca7444c595338988c9aca7284c571d187c70d372a4db126c50baf3e3559b22ac48b2d260c9b76f24ca1f156e35c8ac451b962ec4aba244dd18355bc6958acacd2b11c7261c9d7468d9922bcf8d995944898ab3ca271565123e27e5cfb42af0eb42c50e5cbb5bc5138ae3c5617469c913065a162a52caca131595943e2b2b289c5c5959589e18325da156858a1c5a7579f1a2664d9307844a1315ae0a1c4c4ccb922759d127c58d3d2a45e18566ccbc28bcf9d38bc6ab122c38f151ab56a9068bcaa4662795487c4b478db5e48cc4b469d3227379233166f248e2b8f2585d1a7224c191ad4e916e7db932b7674d48a247c491448f8b848a1f119162453e34fc79f9f778d154b171a669622265b931edcf95787560d7860e122e1e7c79f56eda96c22697885b91261f1a7e6ccb624dc9916e55f9d3e5c6c98326edda7a2a91989f1a24c49bb36dcb9f2b6ba7998b4b4f331157261c9b7e7ce99222ed3cc2715ab4f307998ad60c27155b5854cc454cbf3a7db17304ada8f3313e3e6959b5628589b906edd92bc59f2b76fdba67798c555339789d0a342d8932e56adb7c698932afcbaf167dc9b3244c2d3ab448d1f3a630a1f14f287c2f8d372e7c6c193367cc6163e2726db977a54f9d3356bdf99d447c4e4c9b277cc88f89e993e76eeb3223e26e4ceb73e5e654d1f1693163e299e287c4e8d1b7a65e9f3adcb951a467cc6143e27c69b973f76f99f1f1372e7d69d52646ab362458a93764c1b6674cc5a5b31988ab930e4d91327579f176cc6138aedb3183e2fed98cc45d59b3abcfab142c4ddd26547c4dcb955e7d69d5e2d6891a3c3cfbb760c9b76b8d334b1125628db1262c8f1a5aae2e34b61c4444992a3df1f787560d7c69e183859214195ab54b971e6121313a3461a917e7ce959f3ea48e1315891a262b6a4cab362450b1b64e909887d93242620ef8fbe3470b928f3e7c1b1750dc4d4a91bb63aba989a953aa4c8916366dcb1850dc567db18371196a44abf36f8d181afce9f2f26bcb9307fb27371393a44c9b2ebcf8daf5eedaa6c2a993889b92261f1a7e6cc957e74fddb673c9c475f9f2f5ec9d75315db964ef318acaa75f1636553e22669c9b3065a912a5d79f5a74689af767757531352a74baf3ebc68b5c287cd9b3e67541f157bf33a48f89c99364da912b33aa0f89a952e2eb4c9123e2be6487c42df9b7c6893f2e7ce89b26347c564c70f8ab4c9143e2746895931a3e2b26507c4d4a9dbec987c47cb8abec987c42c48dbb26d9891f17f6cc4e22e2578b5c28eaf3ebc68f0f5eedd83c6b61b888dba36b8b2b2b10a66489b9226d48b12646977c7de1d6855f1a7860e14b972d4cdb0262aa6604c42f9998131097264dd79981c4c41f4998131156c5c94f9981c4c41ec9981310d5c3c51d3176bd7ca64c7c5ae530f888930e75a156c5db1228f8fbe34f8e16ad52b4fb9367d4c244e2a9848bc4e4d991624c3e34fce9fbb3e0db54c3e212d488b3adcf872e5495d9f3ea98b1f15b54c3e2122c39d7c7df1a2cb87ac1ab852428b0e0c1d7265ca906bd7acf3185d1a244c3b52e467cf9cf3185d1a142c3ad1e25e9f7a64a9d1a627cf9d61a50d8ac34a1b13e342c53d3a7c6c99b5ff9cf1b1177e7ce8b9cf246c56ad30912362ab3aa90d88ab92265e1d304aa9cf1b13e3e6959b56285898326c9cd1b13d3a66bd93ae362d2c9c6c454baf3e2c8d7b275c6c5a5938d88a97ab64ea8d88abf2e7d69d12347ce9f3cd2b0d86943e2b6dc9bf36dca9712f8d3d3a7c6cd8356bbd3e76ed949a5e2a5744dc4cc99b337d889b89b933fad889b89e997a7ce97b15347c5a586978b4cec3711b6e4db9f2ef4e9522367cda289448f888b05123e230f4cbd2afcb9d7c68fdbbec34ac4f4e9fe2c70dc57e8eb6428e222f4a977a7ceba30694991aacd89162ab57af06ee98aa9e2ad53c9c4ac59b33a5aa9389e993ba58aa78b4b2b5711b5e2d69d1a26fc9d2d849c4258997a34eb33644a93ab3745522713e34bc5892afceaf1a7c9272e3c39cb932e579d3e9e4c2656226fcd8b14f8d3f1e7e7c1d27611c5a653b1889917a656891ef4f953a34c4faf5f29d54f16994e9e2d329d5c5fe994f88e9b6264895263df1f7c68e3624d8ba60e5ae54b93eb4d9f53091389c99162493e34fcb9faf3e0d954ec6252644b5222cbbd3e34e95315e7cfaa734bc56553978acaa73717f6553e23a6d49912345977c7df1a38b852e1e983a62c3921448303048912346a74eb983e150d307c435f9d7c69f8f3f76eee6983e25e3c69f6a758992a6d0892392660f8b250c1f1312a449b624d8b872d1a5cb9ea0f85550c1f1157e75f1a7e5cfddbb7aaa0f89b972a7d69d526469b42444d4a163e2a94307c4a4689161ed47f26607c41db177c7cc3624f8d165c3d70a1cf0e14193224cb3c5268d88cd9424549912f0e8d7861b162872a54b2a98303898913367154c1b11942444d9f78a46c466ca122a4c891af0e957860e48a183627870a54a6aa660d889d7a73ec30a9836230c4c8d7e75f8f36f8d1f624c8d3c554ccc44e9d86d854cc5bb0a9988ff9cb06623a62ccbcae6ccc43ea30b1f1657546621e2dd0a7c7ceba3068db132844b12644395b56aae972a5622af0e9b7c7c53c30f8d1c6c5db126c50b0c89325a8696362173e5d7b0c2868d88c293255f9d7e5cdbe347d48b132e950d2f10b9761b6143715ec286e23fe72c2988e98b3536a0f8b6a9b53117a944c7c5b6552988b937449f1f3ae8c1a36a4ca122a45890e36d5a9bb5891b886bc3a6df1f24f0c3e347170f6c58a2e14b860e0c80201)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p2 : b2.all test = true := by decide +kernel
def b3 : List Entry := [(1,4126,24,0x409766d5bb766d78c225e29ad42bd1a55f8f7870f1d3eccb9324445cb932acddbb7e966de124cc997af43fe9b4b1122ef8b3c2878e15237abd1ff96d1c444bbd2a73ff1b6313c38796853abc3af3e3868fa1468d9a179e6144b1362c79e1c28ecf9d665ca93254a95aa175d614471352a75e1c28ecf9e665cb13cd244bc59b69238aedecd8491c59b892389a14385978e7e78aaf1afcebf2e7c7b3264888b372ecd9a952889788a50a96ea7d12f147a912c6c41978e5e1c7b50af469f6a5d9137478b126a50a913a2e850a559997272e4ddbb2ac89b8a544d1b1066a157875e39d936a5ca9fe5d511c4d4abf3e7468fbbe7352388ebb3eec98b2c508ba24e8f1b7070d4bb56aa52a245e22942a5ba5f48bc51e948b171055e357871ed833e1c7db17624dc9d2a45b142c48f0ba1428d5665c9cb957af4d992385c4d83055e1d78d764db172c7fa7944b1362cfcf9e1c3ef79d529623cecfbb262ca9424e48b93a6dc1c7068ca814a0488ab56ad4acf0f1ca36f275317138386b27581715ad32285c53e4ccb1c2e2d329c5c4186ab122f4ca71710f1c28e64eb02e27870f48e72745c425d0a7071d1e346db876e7c9d3b5e658a788f13726dc1a7070c960a74bd6ad5a95bc5e4c6c4e0e19c5e606c5674c491b14f952aa68d8b4c671b1051cac50bd319c6c43c689398bcc0d89e1c3b23ac5e1b10a7225c1c7274c9b6e1db9f274ecf99629e23a4dd1b7065c1c3418f17a7a658a7889d3bb66edfadc6c9c4ac58f9f2aea1b2b10a1ef87360c78689397ad4f936d0d938848f7a3451cf346d8c4f0e1e6a14edc917b9d323b17fce99621ed428e12e851d7071d1e357245deb4c4dc5ff5a63887b60c345391279c1c7275c1a32dc3b73e6db932e58ab028c09302280410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p3 : b3.all test = true := by decide +kernel
def b4 : List Entry := [(1,69646,26,0x102cd9b36e5dad224e2b5a449c511a946a14abf2e4df9e5a3479fbf3ea7512f15fa9dc2d4a9726f8e0e3d16a44b1710588d4a350a54fdbb6a751c511a946a15a972a4e75b5343625e1c32f1cfcf1f1ea468b22744d9b3265c48916bbaa22462af93489189912267130e6c78b272e1da9528196857e7c78da912c8c553a8918a23528d42b52e56aa512310d1eec9bb3e2c89d9f3e7dfbaf8e1e8912f715287627a54e7953aa62f2a954c455d127870f144c5832d0a7438e1b66ed5af56ef0fb88e27c78e140e146cd9f3df44e2713e3c383858f2a268f883c79f53e89d89f1e1c192870a34a919d3ea3891f15b51c4e20a1e2df51c3e20eb42bd2af4e0d1cfcf1d9d738a9c3b11c1cfcf3f3a5dd933f76ec4bb66fd78975728d8970e0c1da163cd4b913850aad0a36dacf2715b5d44e21dfdb59388f2d1a76e59e2b711c445d937e5ce3f3cfce9f1f767cfbf5df163d162352856a74e171352a16a7953aa6228f8b3e3878bbb261c71d5235d9f563c589372eaa4b2310b977eeddbf1b8b8f1b1067c58b957c38e1eb93b871a1b17dc38d622c1b8a9c6b10e3972ec6e2e506c419f977c58a947c71f0e3c7edc5e31b45c4178c6d4f1456e1da852ef4e1527169e36a62e226fcb857a54fb9227548d1ea4589975ebd7bf7225d4a342b60c51f1c7c38f53b911b066a14a3d38e8f127245e8d3a58a87bb3673c8171270e14adde29708c5ff149188f1ce29348c5c53391892870a546c5e2d205c417fe292310dff8c48c455c913a5c7cfbb778c6b731537448f718d6e62ff8c6bc478b957244e0f5235c9d12ec9bb3eec59b332ecd9a952889788a446a15a942a44e8b9726ede9d72ed3c91346c4d4291764d7876c5ca940c5978e3f7af448916be58d49e26a449b52e54a260e196852c39f9f3a347ddbd7b2a8e2f157ff2a9dc45d7875e347bb2638b1d767c5ba24e8f1b70714097064c4b9f664cebd727d1511347c5948a23882b62445d930ed8bbd2a50b067a7069d7664fba3c6ecc9b37a25e8916bd5e2ead1c4449876c5c31628f4aad0a71f9f3a35d1e377ef45e2d3c5c415e957a34e1db93787191717bc38ce22a178a5c6710d39722f16a82e20af4a947a71e8d3a7edc6e32b86c41b8cae4f1466e1db062ef8e16271a9e572636226fcb867c58fba247af5ee32adcc54dc913bc655b98bfe32af11d2eec9ba2458e3b3ee8f1b323d50e542d409506050891225db956eeddd1f709c4d0a1539163d648513160c56d270853b75b957e74b935e1d78d7c7871f1f7efdfb7e64c1789d12265de1c3c76cdd9b1d2064a1da970a56ece7d138bc439f1e392be6978a544d2f13726dc3974a14a8d233aa38b2710ef182c9c4f0e3e1c7a754c1c5e21d1e560b1f1077e5df0e3cf4e3d2ab428d3a7eddfbf6bac1389e1c3cb469dbb76cdfbb1ae9e51b1066e59a1438bc71e22bc3a50a546c59dfdae9388f2f1c9c3079dd245c49c385b5d609c5a6369388e7f8da4e23cdcb3528d48b70ed42955a34e972776745d1c549c5a3848d8bed1c271162290a15481433e3c72745b58246c5a5ac13892142cf4e3f2e552050cfcf1d5e1d78e5e34f8f172afcf9fcca713883ad0a34ed6ad592140c5fec8e27116764cfd6ac90a06ae6389c498316bb5be270967e5dd9338bc6bf3a7c78e9d7efd6ac90a06e72a8ec458bbb267472b1eecf8b7449d1e372e55fbb71f54e27162d1c4e2c52389c449b935e1cba40cd0b240a50aaf1a7eeddbf6f2c654f13a244df165c197872e942951af8f9e1c3eedd9bde2f978a7240cf871e48502ceb890a06a7de3849bf2e797875e3879f2aa468b7245c1c7275c9b3224c48b166cdb449c33e7fcfa24e26e5c38eb6b449c43c9bd1af4abe3c7efce8ae2248f89c691271389224e224dc9974c592140e902867a55e8d3f3eacfb72a23898b2ba54710666489872ef8b3c28b42bd2a35f1f3ca872b1e2c89dad5920629956e1389a142ce893a3cac59b397e7df9f7e7cd28e2629a5507c451f164c183977a556857a7071e1a766cf9f33e71389f1e1c903252a1c2dcf787dcc472e4694d287c41d2054819f1628f8e3e1c786cfb91663891f10748192057a54a3d38f8f0e7a34e9fb77efd67944e25c38f2d1a76fe5756562744970e3d8db59389c915a34e9727738adc2711cbab289c4b871eb9c56e1588e55bab94ac455f977c70f2f1cbc3ad0a36e557245f974815e9528f4e3f3cb469d3e3e7cf9b3ae2428f8e1e48182ceb890a06ab552140afcb9e7245e957a70e873ea87291aac78bb97eff15b84e2aab428de31adcc455d127245d932e3ce3a3cecfb93aac59b3226b56485035fb77eddf937aae4b22262cae9d1c4188b4287150e5e1d6851aac48f16dca9d265e9d9ca87d3c42726164f1799309e229a64b2789a1438749dba73aac561134bc5950c23884bd3834ea42890286b2ac4bf3a3db876e548aa1c2db932e7ee53c93c3572c564f1240c15b9f2f96384a937245c893b76ad38f17244d2b12f16e44af1c347916e4db872e7e9f99629e226e48b91275205685520628e0e192ce893a3ce8d981480404)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p4 : b4.all test = true := by decide +kernel
def b5 : List Entry := [(1,69658,26,0x40850a55e9d79a2c81b13b36bc6af0e7c79cb349640d88cba367a74fb33eca48963627512c6c5dee58d88aeca16362284c8bf2e1df1c3a7dd1b3d66cda922362afddad0d89f9e3f6ba88d8ad95a1b15d6ca3623cd4a270a5579f0eccb93227559b1ea4ca91a245dcb97a5a891c362aea2470f89a852a1df97764cdb4a1c5e2766c5d7694206c56b4a0d884af16fcdb50a55f975e357871e7ce94adc3890d8b871a1b133364e5cbcdc48ec4cc99b13c54e1d885a70a9c7872f5ebc7fb8706c4f4eaf1abc58f3e578d921b171b34362666c997972e7fdc24762764cff12a4762e25387c4ccb93526469b1351c5918a6f1528762e2a94ec454ea932a4689175efdfaf26dae5271097665991266ce955e7d3975e3578b1e1f850617157e31706c44da916a75a972b7e5fdc24762764cdf17d4762167d3974e3c3852872fdf97b5458d8a6ed53a5e252644df54a5e21a9c2871674bba36f8fae1ef8e1e1d7254ee34706c5c68e358b8d1c2312b126d79f0e3c5fdc68e621cd8bb22671b146c78b4bb366f5b9cea258d8b444b1b1352889630b882956c5d7875e3479f644cb5ba9138bc4bc79fbd5bba942f114665cfb22c4c73a3c75c1c222dd1b706540930189428d1a75ba726e5ce14447c56a888b882947a54ef0fb8ce27a74e1922bc6b72e7dd1b644c7ba3c583929f3e5cfb37ae59511347c40158000b58a04bc38c2b62eec9917a54a167a70ebb327dd1e7448d871b664d9b375678d89f9f5a14eba244469be2e3c6c5c5d48d886f174e3620bc5d58d88d999336ad5a7c5d1238895ca26362e32b93c45ae8941b1322c48994726c8f174a7e27a7ca9d336efd9ba9953c465d123c4eeae51b15ee2eae5c471d122ce8f1b5e7c6a72e9c2871e1950e542d4095060508912255b976da3890b13e3cbc3af1a7c793ad31c48588b3a3c6e5cfad3eb30a1c4e25d4389c5f7a71388ae689c4e22270a3f3a35d932e7dd1e375ab4ec284e2bbf4ed1389f9b3f3aea138a795a271573ca4e236d48ad0a5579f1af0e9c285d71e1e98b260e18753a76e74e6112c9c575844d2f1350ad4a151afcebe3819f163cd2271789f1e1d75a4490b14ed224e20cbc73f3cd42957e7578d5e1c79f2e46ce4c264e2c9a4c9c4f0f1c8f1e7f79265e23f954997887170d94a997883ad0ab478d3b76ecdef24c9c4dcbaf0e3cf95e72449c5ce499389a972a763c79fde489789b953f9548978b2aa52f1154c587170d2963858a74a9963e2ca544bc4dcab73e5cf262c987060f76fdfbb1ae9e51b1066e59a943878b955e7d69d5e397871e37244917164c264e2d324c9c471a946a5da9d2b7e7779305e27c70f657d45e21c7d69d5a3c685224efdf9dcd47138a3f352e7624c5835f54a7620eb428d1c74bba3cecfab1eec99b174e54bcb14c9c5962d278b2c530b12e0c7979f1a3c7779629e216e4eb8384dc91726ccd69d5addb96ba87138b150e2713522a1c48b88295727578d5e1c79f7070cdea9438bc4bc79fb7673a913b1117874fb832705941c5dd1e746d916644d1062424c4893265deb91a9d3c9444dc53a888b882916e54be4fac9e26e5c99628bc3bd3a7dd1e70707ba36646989f3e74fad6e9d6511347c4624002038d044d4b8c2b93af8e146e548996e4cbbe2c7dd1b7460f0d0f5a356ad75679389f9f4e14bba305039ecab3c9c5957313883e56d64e20b95d59388f168d1ead5cab511c5956e238b2ae847118397d99b6e7c9916c78a655ca7e26e7ca972d6eb9531f155cab954c451b966e54b93bd5ab9a5731167460e3a3c6d79f0eb4ead0a34789542d50e44191121480402),(1,32798,24,0x1029d3a355c9d334ab3a3c6acc991264692b6c62746850b18f4e0d6a14ee95b64e2916a57fa4cde25c1871ebd739d32ab11d1ce8f38386862b142c4dcb97647fd698e21435c896c18f0c7071c9d7068cb70edcf962a6cbd5ab564c8c6d9c5c430cdb3922e272644c85a316891b593866e5839d2e16b56ad2b2c671b11ac6e9c6c42a42e18b850e3cdcfb70e18be99629e26e5cb1526c0a3024c089097266b93a6654e7478d51a1428d9b256cdc4f4fb50a74a947468913a565489d89d1e3563692389d1a254295ab266cec4f8fb60c78b59528762caca8ec459d9f7479c1c34ccb946648991b965271b8a8756526e224e489e28e0e393ae0d191c34dcd9b3273c3c728d06a50ad48962e26a548daaa938bc543caa92f1147244f127069c9b7070c8e3a1674ea541b142d4a458d89b162566aa4d2f150f2aa4bc451d123a45c19746dc1c34783595525e21c345a818a05281280808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p5 : b5.all test = true := by decide +kernel
def b6 : List Entry := [(1,98318,12,0x102cd9b3122c48b62f5ca223623d92888f89b126c5cb1a58703ac1c18694936a258b885ad1a1623528d42b52e5489d376ad5a891a246bb6a890b88ee2a243e26a45a972ab0e07583428e292a948b1b10b5c383446c51b066c5cb12367a5f15525e2175ebd7bf772c696715ce32a47c4d831422e890d7c71f0e3d4ef5ce31a87c4d42941ce8f127245e8d7a70e872c56245e2950dc5ff14a988eac3834a54bbff168b88eac1a7237152ea621dc48ba98834ecaa68ec439b066c49b1e2c502dcbb73fe29371350a5160e1a7a6c49d9185c49c3ac1c19a916a502ac1a7223528d42bd1af4e1d2a5dd9f764dd8b3668ca830a05281222ad5ab224c89352f5cc225623d93089789d12746cd1658705ac1c286988b6a248f883ad1a2643930e44b9366489d2f5ab56912a44abb6b091388ee2c245e27245c9b32b0e0b583448e311a548a1f1075c385487461d0a746cd122e7a3e934a3e20f6eddbbf772c655715cd3294bc4e851822d890d7c71f0e3d4ef5cd3198bc4e44981cd8f126a45e8d7a70e8b3466449d2560dc5fe92b188eac3834c58bbfe969388eac1a72569336c621da50db18854eca658ec439d0a7449d1e34604dcbb73fd2537139126160e1a7a6c8ad5289c4ac5ac1c29c9172604ac1a7243930e44bd1af4e1d326db9f6e4db872e58aa428903240a80404),(1,33050,30,0x102850a177c6144711dbb7695296a17845be1ce851a274bec2989f1a6c5db062ce448d3ee4db93a66ecd7224cdda54a3b03e10ef87360c589cafb0a627c59d1b7428d1fa6e4db126e44991ad42b53ad4b957870c14220a142a54acd9ad52cffc5c3627c7de0c1270bb02875895238dc98d89891324dd1b7460d55ab56cc9b9d285c5a5c50b88e3a342cddd6922e2134dc9b624ccdcd2eb0ac4f8d3d327168c5a246b0304429da7a63727889d2a6e8d9a624c8956c5db142cb870a0c801108152b50a9426e764a6e2664c6b50a45e0c7874e182e56c58a15f6cd447117af72bcafa83e23e31a850ed4eb52e5591322e8d993539e6143310cbb76ebec289628efb0a0b882937d8507c41fa6144b13b26e489bd98512c4dc9973e64ad7998507c41fcd98531178f2b0a0f883b50ad48b52e54ed8c28762af330a0f883f9b30a622fe4ac298abd7b38d2c2988c936a456893e943b52e17c630bd3274a8c1a39d1a3142758b536ca4e3710d7225f1f3665f1a1c45e187831e1d3852850b7d66c2388ddbb74bec1789f1c7c39c9d3ee448b726cc9822d8a3226d8bb2345910a4418155ab56a46851addbb3ff18d988c8b279d8ba589993361c53e343a75c6171270e19f9f7830e362c14e97b366cd895fe96138877fd684e214f4fbc18f469c746849d3772146d31b1cc4b860e15c6988d8b4c6c7312e18b853e3438371a62ae26c5cb1cb90a3698dc6622c2ae78c1b1362c1a12e14b830e18f46bd38f4f9d325581860518114008812),(1,98330,28,0x409122455ab56d4491712d1ae4c910a5eb56ac889062f7e74cfac7621d2a56993eb62342d3074c391120c7efdd953a795b2716994f2e244485865a14d2c1c35c996e1db9336dcf972c55e147879e1d3030482850ad4ab52abd7b122c8c567fc6c4b11d12eccb322549ffb589622e2df1f3638f4eaff7161d88ff1624762e2c68ec4ccd932fc58e1d8b8b1a3b157e31b0ec4cc89337a58e1d89a942ef4fbd1af4c9d2a3a557af7f82c81b162996362e342c6c4d4a1152344bd3274a93e362c6c45df1f16e8dbe1c78d4a9536c48e2f13c3c76ca522f10d16a04b83239c1a312a559e122c6c4ec99be292c6c46560d16a049a58394181956ad59da5889d8874ab32b8d112f11a362d4095839418197dc9b7a7de8d7224c910a76fceb1f70ec43a568fb85e216a04ac1ca0c0c3f7e4cdd1c2c8c52b4b0e2f10e7068c352216559d3344bc44591334b072830305daaf3930e0ec899a506140c12f469b7a65e9f3a55b176c51b1e2c483200422056ad5a43c30f063c3a50f17b56a4c8937ace8c2c8e2764c89f1af0ebc283150e175b05138ab9982710e562c4c8aba2d86f698ccb621cdcfb7265cab922f0a0c7225c9d326cc4e9125c19319566138b4cab5b155ab956d238b3cab4711bbedcfb3364c8977860a655cab626850aad0ab4e8d12a858c5438d5bb522de992c9e2d32c53c4e48b72a5dc9d3225e147830c139121e18195b65138a469756562785063930e4e99132243c3031589166df1f7c39f1a3c591124418159b366bd79b267222e1a512488b88907546832a1c2c2bd1a59f9e3f4bfe334711acd1c249f9f2f0a9567478d5ae32ad1c4a859aabfe972389f1f5c382ba34d8a1e2c19992665c9cd6a15e8d7a7ca913a6e6f16526e21b36bd7af7edf14962e216f8d3e1c7b8c6b1713922ec5bb346c3932d1b8b271710e9c5c21a170ba42e2e34705c4d8a363c5a3716242e2546873336dcb13249c3072ef4f857a55e8d3a65409506140c400840a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p6 : b6.all test = true := by decide +kernel
def b7 : List Entry := [(1,98584,27,0x1020c98326bd7ab5e64470b1573223e2159cc88f8893b3498316281cfe73a22e2bb9d889b8a54eff8cd1c478d719d68e214b070c396a9222429f9e7669b963e9c3072f5ebdcf74c270b35287da974a1cadaaf5f2ae61f1074418b332eecf8a766989566489b930e4e9922342d18346cddad84c9c4dcbbb347cc5b5a64e26a5cecaad5aedd7c70fb53a50f322c39106442991a665c959ad84c9c565699388e56c264e27668fd73b04e2b2b9c9c471b9f2f5e35959c4e2442871f6459106665c9185a312875a746950a4eb6d1271458b5f2ad127116ceb449c45ca8d4491c2c55a248f8b3ad1271174c5930e0c1eb85127105e6b449c460d675a24e2255b68938a756cab449c45863a3ca873a30691064448556ad5a556a224e2ade509c5c6559389d1838d4e95767cd57b5cd6c1388c3b347d3071c78a22141a3e55c24e20b5cc48f883cacab449c5174cab2715d6871a9d2836b9e1271052aecf9a4c3910a4c1c316665d99226460dde2b245c472e5b5984e219c695938a9d7f78ac9c47c9718d64e226d4bb42c50e15b9568d5b5c595b98bfe2caf11e14ecd33245dd9f2653de2caf11538b460d72742b930e4899120a14a852abd7ad5e5487071572a43e2139ca90f888bb3294295281cfe73a4362bd9d891d8a4cdff8cd2c474cf19d696212b068c39668a12225f9d7665b953e9c2872f5ebdcfb4c270ab6287db174c1cb59af5f1ae51f1074214ab32eecf89766591666449ba30e8f1a2438352854ad5ead84cac4dcbbb327cc5d5a65626c5cf49ab56f5e7a70fb63c50eb12a350854225899665c8daad84cac565699588e56c265627664fd73b0562b2b9cac471b9f2f5e2d959a562422469f6255085665c8985c313075c787160c4eb6d22b1569140e28d1abe35a45622b5ce91588b961d3c491588356ca4562adb48ac556b5122b1569143e26c18b143e773ad22b1174a5528d0e17aad22b118339d6915888d6da45629b571ad22b11518e4ea91ae4c1942150911356ad5935a89158ab7542b1718d65627260e363c59d9f335ecf55b056230ecc9f4a1c69d28844858f8d7115883572943e20f271ad22b146d31acac575a1c6a74a0eae788ac418b3b3e6528d42252870a559976644992857b8aca1b11cb975661588671a56562a75fee2b2b11f23c65595889b62ed0a94385ae56a55acf1656e62ff8b2bc4744bb32cc897767c994fb8b2bc458e2e1839d1e0ce8c3a246852004060418326cdd611c2c226978ad66c225e224b073c3c30e3b347cc4e9d5f5cd12f1177e7cf22241aca912f10e5a30ed7af6746112f13b3460b35287da974a1da9d2a36d5acd12c5c55f348b1f1673163e22c1da972b3a978c2f1719d25e238333aa92f10e1ae4e9e767d10624ecd393066d49b55f26112f116bb63069789e0c38d4e95665cf3b3e34c3b34eccb3244c885a3068dab5779b582711dbb3b4b2763106d2ca98c439287785168c38b4e8d3c62bd6bad4e944a343b22c883332e49d9f7668a85276a95ae58442c55d8470f3a308e26c50abf3af8e1f6c5d3074c3831e2c62bd79911c2c4983072d779cea4711dcea449c5774cea4711c6a506b50ad4e952eecf9a9d3ac668984e2ab1a3b62e5b39511f1072ab428d7875e1439ce6c2388c3a3478667522762b19d492389f16387b3a9847118cea44ec4e8f1a1c88312b56ab57acf30a238b97981f1350a54a261c1c373930162afce993188ab628983a61c18b332e79d9f30ecd33244c8da8346eda9dc6969989e14195f8cea4b1177c5871e38ecfb93a5510652342927669c98764dc9132260c1a526d58b3a58da389e9f6a55e145a30e9c3d3af68c2c8e27850e0ce9b611c4c238746164713528943957c71f9d7e5cf9e3036d4dbbc6971989e143832ed7e33a51c45ce574a1da976a50a8d7275d9f3ce4c192d26f56af674c985b1186a75a942b94c88f892950e599973cecf8d766499154391060a8892b12a8d0a050a14ab57984b0b091c5e2b39b0917888ac1af0e8c38ecc9f31366d7db348bc45df9f3a84885b2948bc43570c3d5ebdad1848bc4ecc982ad8a1f6c5d3076c78b0eb3666e6e985e2e3330bc472a74c2f1719d45e23838652916362ce92c6c54ca58f883b62e5b3aa92f10e1ae8f1d767d08522eccba306accab35eba60e5b160b071633b05e24a1c295665cebb3e38c3b34eccb3224c906a50a959b37bab982b11ebd374b2763105d2ca58c435307785170c38b8f0e3a62bd5bcd8f144c383b12a842b32e45d9f7664b0627668d9e98481c55d84b0f5a309626a50b3f3cf4e1f6a5d2874a3429d2a62bd79521c1c4942872b7bace94b11ece948ac57b4ce94b11c6c507360cd8f162eecf999b36c66918562ad163b52e5739921f1072cb830e7879e1439ce6c2588c3932746674a46e2b19d292389e9538773a584b118ce948dc4e4e991a84291b366ad7aaeb0a258ba7581f1360c58a251a1c2f58b00e2afd698b188b3528943a51a14ab32e75d9f30eccb3224c959854af599bc6971989e14195f8ce9471177a5469d38ecfba3c5950e0c842917665d18764dd12342a142a32acd8b5a58da589e9f6c59e145c30f1c3b36ee8c2a9627850e0ce5b612c4c258746154b13628983967a71f9e7e5cf9d303accebdc6969989e143832f57e33a92c45ce574c1db176c50b0e7479d9f3ae8c1a2b2aed5af6b4c58571186c79b142d8ca90f893160e559973aecf8e76689920ca46a10a848ab14a4c89400808b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p7 : b7.all test = true := by decide +kernel
def b8 : List Entry := [(1,536870942,24,0x102b56ad3e7cfa752ace98c2e20ae0d383271b9526345bf367e47f74e36219fdd38d8853f3e3ead2a6e8d9a6e4caa70a9c78790b862e14b878e0c78bd3a72ad489523ce666313932245ae1e31f1c6c18f0e93224def3a30ac47a66d62b14cb1a562996285c415b956e1cfae3cb832e1e386b83830cd6d944e272644c8bd268de6e7ca8d7064e79d185627871b063d1e4cf767ccdebe6585c4dca9f5870685a379b9f7070cb72a1d7065c7870c562558f162a8dcbd234c8c2716994aae25a1568f1a25d0a1cdc3b73e31c1c2ae0cba3c68b9bab962aa788ad59f3e7dfb796298b88cbe347a44856284c8bcb8f0a5a2561c18eccbb346c68b1d232b671710ccad9c5c42642d18b448d1edcf856e1db952e4cb3028c0930224274e9d5ebd797326ce58c2e20ae0d38327178d16549bf367e87fb4e36229fed38d8893f3e5e6ca96e8d9a5e2c6a70a9cb87a0d8a3624d8b960c787cb974ad50a543ce666313932449b62e51f1c5c18f16a3428def3a512c47a66d23b14caa4762992385c41578d5e1cfb63cd83362e58ab83850ce6da48e272648d0bd26f2f3e35c1939e74a2589e1c5c18f479331e70b89d9f7070cd931c2e2bcd0e155e7c685937979f7070caf1a1db066c78b146645997264a4dcbd42ca944715954a6e26a15a972a45d122cbc3af3e51c1c1ae0cba3c6879b9b552697886cdaf5ebdfb755258b88cbe347a85066488d4c262e2bcd8f126a45a1c28eccbb346ca932d435aa717114d6a9c5c44683528d48952ebcf855e1d78d1e2c72818a05281280808),(1,536871194,24,0x102850a54abd3e66442c4e4c9b0f3aa9910b10e6c78bd3e58442c4e4c9b6871a972b6e75b974f5511331352adc3971e7c63912e0e19542dd1b747950e155e7578f4f96113313932ec59b1e7c6350ad0e154c1db176c7930e442831a2cc2986b78c288e23dab0a2388b9a8ec2888b882ccc288e20f5ef64c288e2349871f6c793070dab0a2388b96ad4ab6ad288e244283333668bdab5cb0b2389106146efe4fa68e23f3b2b2a4710e7429d9f366a76b64c8e21cd83172cf0f3c1872d52b5e30a2789b177870f220c5854baa950bc42ef4ef3250cc4311062ca873a3ca858a7070d3912e4d99ad4ab78c289e2746de1c3c8851a0d1e69581f107bd3bcc983310c4428d261cd8f260e19a1c2cd42b52ec4c9526508ce9d2a778f30662a152bdb8f6b060b8968d0a65f9b3fe4cc19883b62e5591322d8a161e2de1c187ab5ebd5ad67624762664cd973ef061c2952854ad6facec4b11b7c7d9932e548bc1873c6143b14df18509c427c61417105f2c614c437ca985310b1fe4cc29883c7f36614c45fc998531075c3c63c3850f5aa3428de99f60ec51e660e1714cc182e218bc6855e1c79f6c5da1c2a51c8933336c2389c992346851aa9998c4d0e1528e4499aa6611c4e4c91166e854b7d6733188dbe3ed8b9522f8e3628799132c3a756ad7aa7d43b14ba94389c42578d5e2c7d53287620f53ea1d8bca943312f1abc58ff2a994c41c61fa365489d888b832f061c746cbb2265073a3cc8b1a4429106240a142a559d1e354aad5bd39430b8b49d31714f9fa5338b886ab12e0c8b36b878e38dcfb63c15b872fa62aa789b972a4e9d9b979f593331372e7d70e18249ba36e8f3838e0c9a2cc0a3022283302480110)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p8 : b8.all test = true := by decide +kernel
def b9 : List Entry := [(1,536871196,20,0x40a142f5ebd63e91d8ac7d21b13e961b1f512c4faa90f892852a6ec7d34b158fb09627664d930e1a8cdb12c235b876a14ad8fa89626e5599b265ebd7acfa690d8ac6121b13b326d70a0c549db8b3a890b882b72a4df9b2ebc5af0ebc68f3ef060e39e30a2589e1c3d46f53a37aa7d44b132a240e2a9448ec55289198864ea243620ca46895e2c7b70ed429f2a5c7383866cd1bf59f5531b154faa9e21c18fdbbd7afe521987080006501e3b2a9c6c419e0c52357871e38e0b6e7cba10a544debd53ea278bba9f5314b8aa46a10a2578b1edc3b72a5cf8e7070c937429d1b7478d51bd4e8de99f612c4c2a9038a66123b14cc2466219330915885251a157871eec5b9127cc9b1cd0e15ab46fda7d94cac533eca78870a3f5ef5ebf89467c02000181478ecae62b10a783128d5e2c78e381dd9f36844990b7af4cfb09e2de67d8c51e4a51a844855e1c7bb16ecc9b3e39a1c2a4e9ba36c899a6c19b1e6c5cb1825362cdaf26baf3e2d899273a630a1f15f566d79f162a650c1f13c387a878c28662bd27c7d433139366578b3e69e1c30d89363c18b28661bd4b3512331126e4df9b5e2cf9c50cc2f0e1ed6650cc541e186c48e373ed8f164e18bc99742bffae73622ebcf92726189336b852e0c6578b1c3038fb162cd0cd4491c55e5d75e1c7bb167db172ce853a3ccc9923668e4ef1850dc47af5ebd39850d1b1065e1cf9a2de30a1b88f0fb1850dc43bc61433178c286e2afe6ac2988baf3ebc5af0eb8f0f1c3274e9d62868d8ac60d2b153cac4cdc44dd1b34d89362e585061f61b86bdbe75b0dc46cbaf3ebc5af0e3c73c3cf061c315ebd7a65347c4bc79f0e5a9674a89622542947d695d4c52f5a542b10a5e2d78e3e3e99a5531076c19c1c6c79c9b3461b122c5d8933236957af6ece12be9627478c1ace5487c52578d5e2c79b3e1c958a54e4cbe656d8c51f99581b1065e1d78e3e3c6dee6a60bc55d7871e39d9f16e853a3c6cd479a5607c41db066c789186870b3126d4bb13255089421488183068d1af5abdac9f653c469d9b3e9c7860f6ad5aff5acac429d8b767cf1bd72653c4ecd9a2f6ad57b55cc995885360cec587767cf1bc93c2ecd9ab5934ca789d9b34d8f176870b13334eb56b16b17931b14f4a35d8b4e3c3bb3e6ccd7b38b298d88cbb367e7ef9263623f7e7bb166df1f1c9c7a51a1cd063cd0e136a5da162ac0c3024242b02280090)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p9 : b9.all test = true := by decide +kernel
def b10 : List Entry := [(1,536936728,30,0x10234ead3ab78f286629f2e7f8a183e25a146896e4dd1b3ea859a7870a0c2e8890aad3ab78f28662af2ed50c2712d1a2578b746cfb22669e1c283110a25060c5ad3bfced3310c442893528dc9959d5bfd6b531352a5111214b462f16348894e15f9f2e3c3ce9d2ad41fed302c4b46855625f9f376e3982e1d2d305c45568d0af8e2f0e7ebc1fed98cc41578d56243bf3e6db14644db17242e39e60a1625a342e53181620ffe460588bbe3ef8e32246860f9d1e7cf8f3e0ea8962e26a548ad12342b7262df9b3e5efcf9f06bc1ca6447c4ecc912694a851aac48b3733e60f8a630a1f1418332260f89d992215589764c59b7c70fcf9f6e0c1d73991c494a910aac49b6e4c68b6e7cb87191ebd7c933cac506db13245589179567958958b36549d3b59309958b26131712f1aac48b30f8e137e6cf85b76e0ff94e2e26e542ab124c5ff59e562562cdb628fcf97b74e0c19394c98b89895324578d0aac49317fd73158958b374f29932b1135e2df9b3f6eb99b2b12b166db934e15b9f2e1c7cfb76f8c933f17194c9e20fff191f89b872ef8e3a306498f7c7d50b746cd222428b5a954ad4f9f39e630bc383068783ff2f31888ab123cc3b32ecf93166e74f9f3ea30b1b13e38ecd9f1a2eb78f28662f1f50cc52e7f8a183e25a14689764dd8b367de1c29060cf8b3db9f2a2e7cb7e6cfdbbea44bc47f2a912f1372adcf93e73a91c4cc99b526458d22253852e1c657a75eb64a263627c70a1526fcd9ffe73c6c5fd538d885ff39e362fea9c6c42dd1836fcf978306b45aebcf8da75df9f379267938b7c932711fe72ac9c46d899275f2953271655ca4e236c4c935e7c6d3caa4c9c4c4c93566d79f5e3459528444a70a9cb871e6ad4ab53e3d7a7ce8c2389c9922542be38ec99faf07fe7263111766558926fcf8f302cdcfaf5f4c954f16994e9e20bfe991f89d8b365498f7c7df1c34d8a260ed8b96444910a0d5a95a8306b7faa81626a54a090acc8bf3e6c9978f1e7cfa9748bc506da93225991279d4ba58999336345cbb55309178aa60b171372acc89330f8e0b7e6cf852f5afd7af067c1aa6247c4ecc8916946852acc8933733ea0f8a5cca243e2994247c4eccb3224c4d53283e2166df1c3e525d53245e283068d53162e25234c896e542b3224c5ff9cc962664cdcbbea98bc42df9b3e5c3d7af1e4d7b76a648b8989132544af1a149af16fcd9fb76e2ff54e2e20abc69317fe6ba58999336fcf97936ffae62711b5e7c4af1abc5875c30792ad5a3aea0a1626a542d53281620ffd4a05887942f5eddbe2a5cbc5c55317883ffc54be25e1c7997460597644dd1b24f8fbe386ab52ad6e3cf97ad8a0b89a9512342be38dc39f9f3e0eb64ca624a542b322343bf3e6ca2e184cbaa16b87a224a8d0ab56a7cb6d8242c4e4c890f54cc05885ff3301621e60ddbaf5e61f0cfd2a987c42d28d0bfe93378978b1e55b140e6d9136c5c95b9f3e61f0d93363e2cac987c44d2950bfd933789b932e3570c0e6d50b5c3d11214f8fbe38f8d16b54ad578f3e5f36304e2726448d0af8e3b167e7cf83fd954f882b322345bf3e5cc13375e7cfb2a34bc5655397882ff654be2764cd8d165df1f7c70d2e18983ae1e889221498b061c0a342851a73c6143e27cc287c5d1850f88d9fbfd6850f88dbe3e7065bb76e96532b131226578d562498bffaacac4ac59bb730c2b08c5e35f1c26bc5bf367c7b6281db17746890a2d2a14a9cf1858d89f30b1b16c6163622e7eff1b163622ef8f9c195ebd79554c6c4c48955e35385261ffda71b1270e5ebcc306c23178d7c709af0efcb9f1ee8c0b746c91aa512450d88952acf2898d89f5131b15ca263621e7eff17263621ef8f9c293e7cf94d2c6c4a448d4e14587fee9c6c49c38f9f3fba4b1b1291235f1c16dc3bf1e7cbba304dd1b7448d0a854ad3cc265627d84cac57309958879fbfa5c995887be3e70c4f9f3e534a1f1250a35589161ffbab2b12b163e7cfde5287c49428d7c703bb16fc79f364e9dfb995c9998863a303c9ba36f8fbe3869b146c5c5362458342851ab3ca243e27d4487c5d2890f88d9fbfd5890f88dbe3e70a5bb76e96522f1291265b95664498bffacd2c4cc99bb75144b0946e55f1c16dc9bf367cb878f7ee753303e230d8a1b0ed8bbe3ef8e165c31d1a24b878a852ad3cc245e27d848bc5b3091788b9fbfb5891788bbe3e70c57af5e55521f1250a55991261ffdb34b133265ebd7be5487c4942957c703bb26fcb9f362e5dfb9b54a1788a3a305c5ba36f8fbe386970c6c5892e1eb85061c80101)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p10 : b10.all test = true := by decide +kernel
def b11 : List Entry := [(1,8421398,24,0x1029d39322948935ac5078baaca0f11e72746b83830b383428cd19522556a921e2e6b243c475d1e1ce0e0c34d9448789d1a1455c99132158a562459b0756ac9918da98b89c9b1866648996a648b8b9b491711b78787383428e3a6122e27870639322642d18b448d3a16b5695232c6e1b10c358dc50d89d1a152170c5c2871e0da658a78b4cb1571699633e2cb1996c49c3070a0cb1526c0a3024c0890972e4cd7274cca9ce8f1aa3433b290f112339d888789c992341992664498e1a6c1cd9b3273c3c728d0d6aa45c450ceb5222e272648d06a51a912a38e859d3a950daaa46c450d6d4a436274689506c51b122c783595525e2b2aa4dc56554cf8aaa663b1270c1c2831c345a818a05281280808),(1,8421638,20,0x40b366cc48b122d8309c35346138970a5c7871a68703b42c18a8cd6d245c4d4a8588b462d0a36d53764cd2b14ac18b1274ddab56a2468918c2b0d2c985625a2569d1ad0e07685429619b5c50d89b160d1170c5c18753560dd93562458a367a9f19629e2274e245e31303c4d0e151932ef1a8a1e23ad0a9cbbc5a60788edd7875a157878e0c0b72e5dff8c43c45461eab1232c1c3270f0a70e19a160ad0a9cff8a43c4e44bd2af4e1d1aecf83762dd933668cb030c093022426cd9939e1e39428d0a2c247138b66122711ea98389c4e853a3669a1c26d0b122a622cc8923e20ed4a911d41c987245c9b3224ece9d42950a4c226958b56112b11da5834ac4e44b93665a1c26d0a912c6234a9143e20ed8b12a0e8c3a24e8d9a147a3d0a342c9580f14ac2a6e2b2560dc564ac258ac9583b13a3c69e9f127599b68589926870a98b76edbe89c1e27c78f8b359d888788dd0a564cc2389a156870b56b2658ec45aca983b13c38f8b3a1478d18664999b2646e5ca564cc1b88b58c246e26c5895951c6e27429d1b3478c55ad41e183c9226878999324d0b116854e5eb94cc71b89c89305bfb29371507261c91726d48b1279e9f7a55e9c3a641d934a3e20e386a418903240a80804),(1,8487170,6,0x1026cd8b32ac29d2b8d912713a3068f1244a247c55a2513881c2491247c51a248f889ab36495831629c994c5889c4c383ccb90a15cda7612c4e8d18240d70a3c98b260e3addbb7a62a938a142e34709c4e8f322c4950e15c6939389187070a13a242b9d27271230e0de1e3044d13170f49491f107ff4ac9c40e12b14ac18b36f4fbd3270a9d1356ad4b90a15cba760ac4e8d18140db123c987260e5addbb765289b8a142e2c711c4e8f322c4950e15c593a389187070a13a242b9b27471230e0de1e3024d0b270ec9511f107ff3b11c40e13324cc19336f4fbd3270e91b972e7f2bcc62ff4958c45bfb256310e3cf4fbd3260ed92aa6e27a74e151a90a241890284972e1caa71274ce36449c4e8c1c3c5113091f15a8984e20b1144491f14a8923e22ab4e945a1468c7265316226930e0f2ad44896b69d85313c3860a055c30f262c9838ebb76ee58a64e289138c9a2713c3cd0b14583867194e4e24a1c2c488f0a0ce729c9c4943857478c1138546c5ca3247c41ffcad2710588b462d0a34ebb3eecc9a266c4d3a74ad44896ae9d83313c38606056c50f261c98396bb76ed54a25e289138a9a4713c3cd0b14583867154e8e24a1c2c488f0a0ce6a9d1c4943857478c093834ac5aa3447c41ffd6a4710588d4a350a54ebb3eecc9a3646d5ab5fc6f318bfca363116fea8d8c438f3b3eecc983754699789d9b344c5a224885220680202),(9,246,11,0x53a7029d05d4491c4d8b352a52dd9b73aa3b0af1e39d1e3e75c1c356ed4da4dc2bc78d3c7dc9d7071c1a32a062814a04982e218102446450a142c58b33aa3b0ac1839d1e767ce9c3562d4da4dc2b060d3cecfb93a71d9a32509119b3aaa4e3710e1aa0618563d01010ac52b126d193),(9,2166,17,0x40874e9d0b162a6d247154a248e2b35389238940c12d4e953f5ecfd5388e250304fdad48e23a7da152ce853a3c70d57a54491c54a89238ad52e248e250305363c58e3b347ec57b5ed2e258940c15eed4a588f1f6858e5f7479d9f3455c9d7224c946d8491c535b4913710de5b491c474e2818a052812e8d393260d92a1435512471362cd4a94253675549c6e21ca050d502540c309c7970f423d0b5675a94471352a75c1c7064d2814a04b336507a8188c3b32e619922622448914e1d3b162b6992c4e22ce8f1c34e4c9b4e3c397b162cd6c89c259997625568d3accd9c34c4c93142581460486303080410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p11 : b11.all test = true := by decide +kernel
def b12 : List Entry := [(9,2406,27,0x10e053a712a51a9567d54b6762e296cac429c891cf46b63cdcf9d38c8d192d52cde9f678b5b271091c69e1e7a34ef18b8ae2e36c55c479e9d32dcf9c6e58ab0309c78c2ec0a12a712a54bbab6b2389e1e3b76ff14b66e2722560e7c68f0d7274cb73e70b52a95aef14b66e2e2a6c9c4e8509583869e6e7da9d38698996e58ab0309c78c2ec0a302444850a1469d1a17b64b09e6a75a1c7468c196858b95284a852a74a85dd51c275a1c7264c1a6854b962941b6124713a34e4c98af5ee58d70611c461c993a7db1e6870b6b9a48e26c58bd7b9636c184b1187468f1f6a75a1c6859a972a906142445010081e3d0af5f2c56571342858ad5b35b2c56571166050c157e75d9a7664fa0084199266447b32e8c393),(9,524646,24,0x1021cb972db60a2713a34e4c8a126c3c79f3e6dca8f8b1e485161c1838fcf9d3acd26e132ac48a7e6cf1fb9736b183716d62e6e27c7dd1b34d8b1e297efb0e3711fa16246898893c28f8d1e383aa5ca941b122cb071e2a90a2c38306d0a8d4a91a3aa3848b52a90614a14275889c2621c49e1e22f0a3c18728509bb5291b886bc38d8b124830a3922e44b93664e97461c5c3ab56edd5e34fcb7225c9b32906112942830aa48e296e44b936665ba14e8dba3c68892b94984b0cbd9848ac428cf5b30962364a5ba14e8dba2469a163c906343850ac9a942d611271112d32d7582712f3e3920c28265de60ac2e8d1e5e3852d12b462f3e36850acb248898a5ba14e8d9a2c49e1e22f0a3c18725b912e4d993a9cb87b366a54a132a6111310eb5844cc56d4c238870ca58444c4b460d24d4b962babac238a62f1abc71fd51c25da954830a50612444c53aa44e1310e3449e1e7851e0c38748dab552a52c2a962a58552c4e4e916c5ca96da9612c4d8b24185296521314da52344c4348bc28f063c3a70f12a942a5ca0e891e2ce4e912b36650eeaa4ec4e8f12724579f1c76750eeaa4dc4e4e91744979f3cbc70d4830a383868cab14ac4ab368c38b1e12254a955e1d385aa567878e658acae2873e7d9cb1aa9c4ac51bc69c266ead3aa4c89587070db39634cf88cab36ac52b123db9f16dc3972c55812604462008c0a10),(9,694,23,0x4381428505d4491c4d4ab62c509119d4e9ceb6fcfba3478911566c7d2b56efa922f12f1ef8e1f6c58f54ba4762bd65491d88e16eaa5d2c4d8b1ebea48ec4fcf1f563cd92a34eddca9138bc4bc79d3ee8f12b9cd584ebb3ee8f1b22e0cb8386872818a051811229d360488ab362a9b024c0898402080b972e85ab769f9e3e62cc8cb164ac4b870c336ecbf3a7dc19306900820cc933223c533368c593),(9,2614,24,0x40873a7270c3e9d3a753692389c997468d92234aa9923b112a354c89d888b72adcf964e1938f2e383ce9d3a652a0d8a16786c2f2468d89f9d3eccbb62c486d0a0cc8927850e50a0f2878d8941b0f7528362666d8996a74a9f6c58a332e45d127070d1e0c3e3c7af5a857b5dd4a0d89c1c34ccd9528cc8923f6ad33364a850bfde553588fb336e0c9128e0e322468b2e3c187d066499912e3918726a052818229d6ad5ad143615c38554cb1546c523ccb11b10c7428eb832dcf957070d333678317aba658ab88ad5b772f5fca6756c4b830f1c3267993a66218f87360c79c1c356a3daff2c4ac4287b60c79c1c7068cb336dcf9d6e54b96605118726c09302280410),(9,524854,15,0x10ed5ab502a54b7423243610cfcb915e3578e3ee0c957874e47d94486c419e5d44b13f3e5de1c29423b60cd8b916c50b2818218102478c409122cd6cad68cc5e6569988f17cadc25968d6050eb832c088c70718123042850a15289238abc7eea486c419a9d3ed4b958ed83362ed8f162444a5cbb7578d3e5274e99428735223622251d121a18f50b6a751c446a770dff2da9dc479a972a5178d5e7c71d706540c7070c202020d2b36ac50bad5ab40b12e5753289621c6d40a316284b9564c9118871b79948ac4a248958b76522b1155e34ff55a456236b870a2265e1d7861e0c392dd1b7429d1834218102450f40a14284e9ca060abf7f5b66471352abc69d36bcf8e6c789142222448ab5729962b1302444eefa4c5622b94c615898126870a2e1c30520104204b9d76eef64cde27064e15e6d99bc4e4c9d5e3579f1c6d40a5030455c66595c455811604981440208182c9c3272e8c587)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p12 : b12.all test = true := by decide +kernel
def b13 : List Entry := [(9,590374,7,0x4b970274f9f3ac50c143e230b0e3f2ee8d1e3e34648993666d82b1393274e36c1a562c6634ac4e48b93a646ba34627d6de6587c4dcb96485161c5c78fac1a3074c9f3a64834ac2f0e983890a3a34793164e5cf8d483130e0c12244993e74c50d286c5b9a50d88abc3a35d1a6c58f1f3972f569a0001703200008b938d2470917a65e953b7d891b886923e7171e54693161ca0c272e503281880208362a044892e34a9d95a7998aeddcb1c2000098b2000163138c8992ab4e8d6c49f1f7870f1a2d5ad5caa6754c5bdb54d88a9d5834d165c7979f587071b5060a28143044a912e5569172d9b09d30b0e24285971e346d79f583460e993a648b7d56d9588dba3460e1e5e7c6d6ab56d9912b1113ba5b31588ad5d2654ac45569d58706964850656bf32b996131342870d965c7979f5e3570c1c29008089cba70c3d18b),(9,1206,23,0x4381428505d4491c4d4ab62c509111122453a6c0911566d58f123100821026cda74edbf3ee4c9222acd8f3b3a752a52346c449b160c7afb293710ea74eddb7068c9222acdaf3e3c6a818a0488a6c093022c0a201040c0b972e84c916dc1a70658143072d3cc27156cad989c4597065c7870c9166e3028e0e1930b462d3a3500820cc933223c4a316ccd93),(9,3126,23,0x10e052a1435512471352a508ce9b32471b886a8123940c304a8d0a13b59913b10e6c78c14a152fce991c239c193ad8f1c30d8a1222dcab73e58453acc0a11ad229d8b15716d54b1157874c9c7469f9f3630f3028c08b0304a9d1ab4e439126ce996061814254e44899b449c4e4c89186d818605181222dcab73e59008209c3271e1e859b5de58b588d19ad5add97e74fd4c5e546c523cc5e1b10c7224eb73e55c1c33532c551b159cb1246c425b9f3a55c1c7064d1e0cc0a18ab66dd9c9d689c532874c2710c7c39b063c25c1c3462d658b4862356a3c8ffccb1c431c891ed831e7069c1c3064ed9b5de58b588d196060a372adcf96666d00820cc933228c393),(9,525366,24,0x40872e5c99d49b4b09299e6d8c5d5933788e167468f2f1cbcf8d9b3a979b37138347978e5e7c6b93ae0e194e18da72e3c3cd8f1e7ce346c2fceb62c78fd949a362b2938dc4d8f161c18b8db36665bb8ea385a952953c754471147c597063c6979f1d6ea47a001620113620112138c9062cfcbbd2abc73c3c7dc1a7850e5bbd429754471352a51d123ce0e1a5e3979f1a748cd997a3d0a5e5d4c4d8b147244bae0c7979f1c76f5ca5e50dc57de5d4371362c5ca94a1e52f2989e9528e489d5e38f2f3e35c1a7070cab363d18716a062812221c78f5aa4fc57546c53243cc2e362cb15c6c46959b12f4c8d3ab860eb972a60d8970e18fce9f2b574c551b1157875c197068e1eb9727cfbd6748ca0e24340420271e90941c486808404e32a6dc1934b448d1d6acf7950d6212e0c9a7e6db953e7465ab321e0c3aac49b7065c1a38d8f160c5e459b58dcf198b2c6e331165c38f3834e0e19566c62b123c5cb975ab564e18b9ec9b609c5a64d9388e16ad72e739504e21874b3a3ce0e1a7264d89ad574cb1571152c9cb8f462c3b024c08b02880410),(9,590886,4,0x12244399326cc7122627851c993b76fb93666dd73364e236e4c9d5e7d3971e7074e96db07138b298e2713a24e8f1a7264d8e993ab55d26544c454b272ef0a2f3e7969d38bc70f1b3264e9f577d15371157874fa72e793164850e0d4e3d30e0c1e3c799327cdacba47138893d2ae4c9d7c78f9c4c5874c9f3acb089a36222f8d362c79e9d3e72e54b96f2c585f13a24d489a3cf4f953b7df70e3713e3c7efbc3cf4f9d3898b0e52646ab365d2140cac7a30e2cc09871e3c8931aedd6e54fdebad3ccc479f9f3b7eae992c8e2ef4491c4488b834dca9f7879e1d385aed6bdde36cd89c91345971e3abcfac3838cc6bd66ee995d4e26c48a995a74f2f3eb0e1658386ab3660bab123c5c997224cbb973cdb189d1a3cbcf9b5a74c98587160e1e367cb9f76e393066c513304e230e4c9d3e6d61c1d5aad5b66449c444ee96cc4e22b6ccb138971e58707164e5c7dc9d3e5d0db04e27469c99367cf185a7561c583968f1a2518b0e90a240c31008),(9,4278,11,0x14e9c0a766ddbb3ad489789f8f6a54e9f5028d18a0ba892389b166a54a5bb5530a544b1146c58f3838e4e9f5029c1a3066c5bb3adb52389a953aa46ab1e7d40a34a0c293224b88604091191368d8a13ea44e2313a3c39d9f246a972da48e29d52489d8873f3cfcb9f253f9a913b13a3c39d9f7448d182341c987244c9d9d3a95291a3622555268d88d1e0d7d549b8870d404158f10ac52b126d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p13 : b13.all test = true := by decide +kernel
def b14 : List Entry := [(9,6198,18,0x40874e9d7af42b74da48e23ce8d393262c58acfb89238938f0c71d1e3583692389d1a3163da5c4b14d48dc235f8f3ce449c7669c9832d4e942a7e84cda48e2b133892389c9d6854e199d54d8473a1469b1e6c18a5fe5b491c476ae0da48e229bb692388af2da48e23a7fa6d24711e50294097469c993058d91a1435512471352a508ceaa648ec43940a5024c4ea142a4c9227627068e372a44c362839b1e6e7cb270c9c7970f423d08f5ebd9ef1a46c4654092a7db160cccd941e8c3b32e619912622448a70e9d8b15717152b1157274e197468da71e1cbd8ab5ac698aa5623878ab32ec8b33366591a26284b028c08a010c0c10),(9,528438,10,0x43812e5d8b1938d938a7cfbf336713893867a54b8d1c76cd6c9cc259814233fecad2710e7a34e9f38e8f3a246ac62e365629f3f16cd2b10d1c7ad55c5cc255814253fdc4d2b10d7c38f1f397dd1e767cd393ae4899a1b289c4e8d393260d89ad5ab302450f48b194c51389912356267162b16974c5623cd0a1cca658ac595d31588f322468c89ca658ac4c09302860b56bf7e4db36112bc69d365971e5e7c7270c9cb8f212e84ba142c58acf369158970e7e7cf4ce248e26c79a152ce4e9c32e8d12229c31b4e5ca0f502541840404078f1e048b36ae78a1b12e1cd8b1e6049c1c7068cb022c0a18213ecdaeeea46c47951a32a0c20207d50e101959b2eac4ab1e8c38b),(9,4518,27,0x43a156ad9b195ae9388d567879a16392ec5a7878e5f7479d9f342968f1a26d57976bccb12b11e1ee44b43859d9f14ecd193ac0c14895b7cb1571160d5ab5ac64286c42b2c641b11a3cd0e303019a162855997401083324cc8939b3e73f3c7e8d3b2c0c124010857bea44ec4fcf1fa9d5d1c4fcf97a702854c248e27468c35281181024d4b95234e9d0b5552ba589b164010f107261d9a245dc91767cc8e3b3a740a54db172d4a468d89b16604495549a3623442850a52346c4d8b122290a202010f06beaa4dc4386ab1eac52b128c98b),(9,69798,27,0x10e04b9766d6371e5625c38f3b3eecd19506078a976ace569e4e25a34ebb3eecc9a50607a8142444991225c9ab8aa69588ab93a347bb3e61d9a1466548972ab4cb1c4e24c18b3a3c387bb3e60d58a18289c462cd8ad938b1389a142ce8f1c3aecfba3068548ab7f1ad52b10f2ae4ebb3e29d9a7260c8940202332ecc933224e44d9f128d36a5cad4ea27626a54894a34ecd3a97486c4d8b1230d4a172b5ea75747117af7e9b62478b3528d4b952218753a73aa4913b10e7e7893b3445f973f3e9d549c462feaa48c479d9a7260b8e7245d9f327674ea5e346c54db172d4a468d8895f49a3623f55268d88d1e0d7d549b8870d563d00410ac52b128c98b),(9,6438,20,0x40871e3d06649991666cb8f27428d3a34efdda149b85c893035a1c3c6db9f4e3da9d2a5cc92a54e95fa743cd66471186870d9d6e7d38f6c78d176854b579db6a92388f6b3248e21c9c797af4ec613308e23161c987668cb4386cfb63cd8b96af5a9d8c18487c461d1a7e3cdb43878fb53ad4bb42c54911464c3a40c129d9b31e3d9af5da152cfcf891e199973676d5a8f5db160cccbbb3e78df7c658e2766cd19461c9b030c09302280210),(9,528678,15,0x10eb56ad02c58af425da9224e25e344bf364578e3ed0abc3a64e4be9848ac42bce984b11b7870c5096e853a3645d1834118102478a408956c5ab5e658958851e3366ce4eb64e27e7cd89e32c56c5e7196388f1934d0e1d685581160618122842850a0c248898a65911313a3c6a5b912e4db93a649113176eaf1a7e858b12dc89726cd19234759984711196e44b936e48993075a156870a202010b272e9c307b366cc0a95285a8fad488988bd7fbba91c47d30e6c5c31a24f0f16391f5470974818a508f5ae4911b11eb57fbdea4711f34d8f16acb8f262c383352e49a942a118102260edab56a054a94b2aa58a3c6aa9484c438bdd4a43625c383112af0e9c8f1b6aa94b10e2e903148ed8bb60cd8a1608c0818247a8408f4286b5528e26a549112e9030429df155388840a942a5ca0e489d2ae8f122d1eaa5753165552d626c49b1e2d1bbaa95f12f3e39a9d6858a974818a047071c103068cab14ac4ab368c38b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p14 : b14.all test = true := by decide +kernel
def b15 : List Entry := [(9,71718,30,0x10e9d3a6da5852470d8b165b4911f1369223620ca05097c390043823a6d2471182afcebf1e7e23692226208d8a360c5a457af3523708d7e3cf9588d8a360c5900410e4c3912e4e997468911361e3c7af5f1b951b159b302e5491b124281140812608e372a3626244c957e75f9b3f5eabf3a7f1b953f15bcae54fc575ae9f8acf995c7e230b448d7c70e9a666d89923be572b89f9d3e55b146c48b2e1c3c3230e4e1d3b76efc889c6d52588a200821d0a3ae8c19344a9448d01b5d44b136961db16d2c465a916a74a881c52474da456214da58647496114e44b93a64c201010956a722a5d4471352a8020822e853a3051d12346e9d3a892386744491284c41053e1c65f1a39b6a92388a1222fcdb72afce9fa74e24cda2262bb322689886b93a650080844db624dcab628dcf964e3d3860f66cd9816fcc982711a7e7de1c08a040930763478d5a45aef2c6ac468c2e145070f402024f9fde268d886bf3a7f1ba71b10fb5de58d588d2e1eb850e0d563c4ff2c44c4107b60c75b956c51b9f2c65992664599b461c997),(9,593958,27,0x43972e0586d8289c462c64e364e29f336713893061c76ce4e224e2233fecad2710e7a34e9f7448e3a3ce8c1ab18b8d958a7e33365624c1871eb58b89158894ff7134ac435f0e3c7ce5f7479d9f34e48b93ae4c1908a040a135ab57ad29e6d22b10a952db4b0bcda8962e2d6d2c471c9d32bc6a8302500410b850e7468915287afde9d7b26d62b171936b6211238cb0887224cba24e8c1c146a4db3364e213265dee2d99bc47141854685087224caf1a38eca8174cd9588244cae6cac4d89144011418502440a952e25dffcc9bc4778cad3f1291ae4e996c48a2008f8e28302443a146a54bb17548d7274cbe38a0c0910b853e3438f16ad3af49adb289c4264f1bb8562506046f6d65621264e49dedac9c425d9934bc6bf3a28b3f3cbc71f4e5d3861e1e3c88f3e7d2b9a362aa938dc4d8f161a3accd9d55271b8873f3c34c3f3aecd3b327cba0082158a56243230eac78b),(9,16777398,27,0x10e849912e4c8c593cac4b4eae1c3068f767dd9a146654b95232b4f2712d1a3070f767cd55ab5eb3f3c7f9c8a271163a51540a27156eb1289c479a162856b5fbfce559388e8f2ce8f3b3e6854aab7f1ad52b10f2ae4ebb3e29d9a3225997402083324cc89391366d19f39f9e3fcd4ea38b9bea4711f58707119f428d3a0d4a172aecd121cecfb92264e8c9d5526918874e9d4baa521b112a541b142ce891a3cb0e06583860d563d01010ac52b128c98b),(9,16779318,17,0x10e053a75ebd6a95ba5521b1067c39f8f38fceba347ab60fa48e24e3c360da48e27468f614a8962f70a52c473ac294b11e7225d9a32d4e942a7ebdfe9b552c4e8d1ebf336b23893861fcb692389d1a3ce4c9dbed8f353a50ace9d3940c141af9921f1260c3a775324562149c32f1c3e74e4e187fd7d48e25e3c73a14ecc9aea6487c4d833e1cfc7ba3478f96364a74e5028652ad32892389a95293665d2471352a76fb264b10dbb5309944b1143ab0e2c1a32f992471372a7cf12bf7e6470b9326ced06c51b123cdcab73e587270c9c797114e9d69d3a7ceea66cac4e8d0a1a30f5f99b591c4e4c9dbbfeb33788ebe38f8d1e1cdcab73e5938636c0a271e5d81240208078f1e050af5eb52ed43c6c566a6941b12814a06091af8e1a5c38f3132d4e953f7ed77934362fbbc9ac438d1f6c78b14115ebd5b5de4d2d88d3f3cc4c9d6050f966255008201999b66487b32e8c393),(9,16777638,27,0x10e856ad5a6557875a1539e4860d89e1c192d70a5c3d70c1c783148912ae58aa8622a18655991265f97be5793884bb34ecc9fbd2d70a5a25d9934bcf8f1ad8f061d2f2b4c27109f32b4cc43e5ad12b478d18d0e1d6854a1640108332ecc933224e74e9d02a549b4aa68d8a954d1b152aa9346c4698992ec09111a55e1d394d8116048a536c5db126c50b10481030c3d366c0a912a53a6d8b92a6d4bb02444aae3c18b5360498112912b56a8dae90d8b096a88643014202719a7a7de996044a922f4e9d4eae8e27265a957e7cb91a6d8bb022c8d122c19e147878e10a942854e6a991c4e4cb52e549112c90a20209032c381061dbeaa4dc502a44a97d549b8afaa96f15faa9690c4c8935225cd3d3ef4c9d2ab8f062d4d8126044a2c3841604183472b14ac4ab1e8c98b),(9,16779558,16,0x112243ad52a56c55406c4f0eae1c78e152f572c5543115a956d5fca7690c43cd3336dcfb63c74e372a5cb54a95a3e372a3621eb871e38559976458954a956bdaef2696c469e1e3eccdb13274e332e598956048893a74d812229cba3269c787181a9c68f12347bb6ba7998968d3adcf8f6c787343831a152e5abc7af5a64899836218d0e3f36b871e3e3cad9b3aae48d8ad64d1236234fcf3f1e7c49db56b6c4a1b10a3dde588d88d19b37f19d91b10f32d4eb73e5599b2f1ebd5b5de4d2788d363cd0e3f3674f8f6855b172c1918726c09302251004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p15 : b15.all test = true := by decide +kernel
def b16 : List Entry := [(9,17301798,11,0x468f1a3cea0d8936287958a2eac4ab36808161e1204c8932bd2b9a362b2acd89657346c4a44995c6c2f4f9d2ed0ab42c718126044a0d9f3e3d4a966cceb4c093e347958a2227d1b099f69346c4ac49b3856cd321a3625624de3232362766ccb024c0894bcfcf3d38fcdbd2a76a4e7dc346c4f4eab12acd8a38dcab624d8f362858b8d3f66cdacaa686c469812605089db56aea591b1302248f77552362346558a562559b1e30850a13e7479f3a948d1b1362cac48a7e6df9d3e5cf0d9d52a4d712346c436bbd3ed4b9d2a71b163cac52b12acd8f244520c4041214081a3c7815224fa95aa7151b13d3ac08922a7d60d5c2971e1872d5a9b55268d886ab126d70c3d954d0d8b2a971b13b3e6cd5a5c7951a566c53024c08942152850b17491c536c7123710d6a74a912471214404120c090225acaac26970a18d893628413046c78b062f7eedf9ab861e385ebdf8eb831e2d6adff552be2327aa75a5f1554b4be23352f85f163c6a84488b8606401083522d4a152e75589566d78d5e7d58a1e39187),(9,536871094,19,0x12e5c0973244cb6e0d3832718126044c0e3cc289c4b870c916ee3a3ce0e1a996971e1ce0e383465814604981130b460d1e4140814268559122458b159d1e6858e1ab169e1e38ecd1918284b030524c8918ab8581414e0d1833632c552711ae71549c46245ab18ab85a143879d9f14ecd393064495665d00820cc933226d18b),(9,536873014,24,0x40a75ab56b450d8570e15532c551b1157071c1934ccd9e0c5eae9962ae22b6adc7b5fe58958850f6c19c1c327acdcbd7f29962712e0c3c70c99e646138863e1cd831e12e0e383269b9f666db952e59814461c9b024c0890873a7270c3e9d3a753692389c997468d922336caa93710d4e3cb8e0f3a74ea541b142cf2478d8acd2ca436232cc8b3367d9976c5894caa9346c435c1c7448d1e0c3e3c7ad5e857a9f546c4ccd9528cc8af1a7c95ab4ccd92a142fe553ed623eccdb83244a3838c891a2cb8f061f419926644b8e461c9a814a04a81880808),(9,536873254,27,0x4381428506d8491c4e4cba34609119d4e9ceaefcfb62c789114e5c7d2ad5ef9921f12f1e7dd1a3d33691d8af59324762386bfda64b11ebe648ec4fcf1f4e3cb92a34ebbe89c3e25e3cfb63c4b59b09722d0ab43858724189031409129d360488a72e1a9b024c089440108078f1e856af59f9e3e52ac4cb1546c4b870c2b5ed3030d8f3b347da15285900420cc933223c3332e8c393),(9,537395494,20,0x40b3661dab16a2576ca246c4b87271e7d3970cf061e6859a15382a5c4b49c2b468c4e187dccad309c59185138ab4cb123e2d72989c45da152cb830e5a3c68cad593970cd0b1c747851a0eac59b136ad43b53222e0c3bcc4c2b12e1c32257e31286c4b87271e7d3970cf06342ad0b1c3c1d58b362b8cb167143972e7cfbf5b8cb19b1164e18bba3c3868a135a2658da662cb1a59c4b448d18d0e342a593974e187bb3e1dd8b3668cb030c093022423c38f3a8d54b2be233ad4ba3888d0b34b2ba588c926a45a162aacdaf3ebc68e56295891e2cbce9d3ab24561746894ca14359912b1116854c3624bcf8d6870b1e4e5c78a972e5cfad32448f8896f3123e22dacc71389f9e6e59b952e7ec98d271507261c913234d89152e5c9ad7266d82b13a3461a1c2cb8f19146eb5b3244e225426270dff2d989c479c9b3262d991271116871a152c2579f4e5d78d1e3918b0e906240c80804),(9,1073742006,19,0x4b97025c83cc289c4b872d1a32dd9996938462d1a75c1c3556dbeaa65626e5cf957275c1c7068cb028c093022607905020509a122448b162ccfb49c23dd9f5a34e9c3562ab8aa05626850ab93a71d9a3230509ab5b2c56571162ac0a18665d00820cc933226d18b),(9,1073743926,17,0x1021d3a742c58a94491c55ecd53388e250304eb54c8e23ad831f2d5369238acd4e248e2503049f6859a9d2ae851c354a89238abd2a248e2a66491c4d831c7668f96af63da5c4b14d05c944499a329189c6a05270cb070f583461c7668fd8b976fd8c48004800058c4e35029386583878d18ecf9a6870b157275c893253a6d24713a34e4c98364a850d54491c4d4ab62c5094e9b4cc71b886a812a050e5030c270c9c7970f423d08f6acd4d288e26a54eb838e0c9a50294090cccd941ea06230eccb9866489889122453874ec58ad94cb1388b270c70d39326d38f0e5ec58c9c689c595ad138968d3a7199b34c4c93142581460486303080410),(9,1073744166,4,0x50a10e8536d8491c4e8d39326ea54bf9b692389c9936dcfb53a70ad4bb7dc9b336f399b4711b7264eb73e71b952c9c7a70c5cc07664c911871e83324cc897274e9d3af5ee60c248e27264c1f6a75a1c2b5eedc7260cd8c26611c461c993a7da1c6854b1b2446752da648ec44a86b32276268548b624587271e5d1930e906240c51010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p16 : b16.all test = true := by decide +kernel
def b17 : List Entry := [(9,1074266406,20,0x40b56a1d9b166257289c200017033702289938d38f1cf469f4e5da160cf061d6854e0997123658dc5622cb870c4e187d5893f130a271718944e2383a34f6e7cb5dc6f50ac4dcb1f587070d4e3c6270c5ee46acd985138ad512216402c402271a71e35b9f2e3b19152b1272e19a1618d0e1572744990eac59b1566cc3b332654d1c4e288eb6a138b2bd42711f4e5d3160c2872d1e36d74c2712d1a3225799534713880002e066f045132718a1c9c7bd1a7d397685833c1872b4bcb16c9c5be589388f8a4e3c3342cd4bb43854e87562cd89e32c5ac50e5cb9f3efc4bb628910b2016201138da162ab0e0c4e18b8e727468a135b8cb15b1164e5d3861eecf87762cd9934c0c3024c08908f0e3ce9bad4b9d89a953abcfaf1a3958a562478b2f3a75648ac3425cc491289c4d0a9cbeb4eaf3e344ba3645d18344a65d9733ad958bfa662b119d6644ac444dad127579f1ad0e342a593971e2a5cb973e6cc7123e27e5ce9fb2638ac541d187448d0d362454b9b265d07261c911464e9bad5eedb3244e23ad0e152576d99d2711d6871a152c2579f4e5d78d1e3918b0e906240c80804),(9,37014,11,0x14e9c0a751751247114a152db834e0c9c502940930d8a16a166a5a6c78b3838e0d196a7540a5024c352854b8860409119142850b162cd7a97448c45dd9f7479a953a70d58a5c488c55e95d223117767db163ce4e9c7668c9424468d2bb76ed29226e21a7ce54491c35eaa22e10af469fe73491c45de1e2c739c12471143b52e74c248e23c5ab66e248e22f5eb243610cf871feb3491c45cf68e248e2eb4491c478b1cc25491c4d42b52e539952471350ad4bb52874a92a5429ddd6a511c475a952ee0e147478b3a24688d0a3429deda9512c479b162ee0e147274a927245c1a326101010ac52b126d193),(9,38934,20,0x1021d3a74ec60da48e23162a512471553368e2faa991c47db062d54ae2389a856a74a9c7479d187428d52a248e2af4caa258bda654b11c7668fb50a56e533388e26854e363cd83167275c897260c9b24443c78f5e857a16aa7da1711a502940930ccd9f6c788b6245a850af6697d91b1193ed8b33364940a5024c353ad48950c15187270e851a34299594b1532b69626e7dc1c36a04b83461a9d3254952a542a99a471553288e27070da814e0c986c78d16baa2489b886eaa248e23b4a89238aeaea248e2b552892388d1f726d40a38a46b93a2705124711832d8b126a548a70c9c287a0cc93322ccda30e4cb8891229d8b366bd76854b332eecf9d366ad58aaccbb42a71c9d37de58b38bbcb14f147ef2c46c41b5cb117105ef2c5ac4d8f162fde58a789a972a75d9b346518726284b024c08a010c0c10),(9,561174,8,0x50a142c589755259189d9b172dd1b542c54b726d48b502849a335ebd5714491c49238652892256214f87197c68f270c152470d692a24893884bd1a9c28634f0f3d3274fa3161d75124712892246296923866a46e11ae4e997468d8a96923867227611ce8f1a7264da8142518b4e193850e5e3dab12e6712471393a6cca8122a74c7611d2dd1b502550e146918b0ed83363cd8b968f66c4b95c491c4e8f1b34a05099b29b846cb726d40a5234499462c3b50ad4eb52ed0b1538509119766850a3663b52ed42bc3874a94746891bb36adda61244bc4f0e1e3e4a2c76a5cad48962e20b552897886b83868ed0a56a3b62ed833c3878b148f1d2470b09223629a91b846b53a71a942ad8b170c88b858491171369222e28e92230b8b4491171160c7da9738d4a353a569491171529226e26a74a8d0a4a85ebbce552388e96767dd1e7070a3a2468d91b56a3476c5cb529163620d5529178871e254285dbdd634a588f15767dc9d2849c9136e0e38346518716a05281261010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p17 : b17.all test = true := by decide +kernel
def b18 : List Entry := [(9,626694,20,0x4087162478b8d268d89a9152246b53ad8b170c563478d95470b89b1254287363c5cb48a0c2e2af6ad28302b2aa41712a1469b123ed8f362e58347af66ca830271a641b1291264fdfdf191fc47db1e6870b3522d4e866a5ca851712ac5ab5d4470bd38f4c9f9795c89b8854ac91c26940a52644b624987363c5888d3b2e5d9b2d489d9b4caa1b8b8a653711c1b7bc79b5313d3e79e9c3b59d127478d1936a0c0a976ac4abb2b6a9b8a56d1371111af8f8e7874e1eb372eeea224e295444dc434f9ee1c6d1c5bbee2388ff0da24e295b44dc435f1f3c708dec6d509c4f469ff316d4c4fcf9ec6d6c9c4f46bd3ef0f1c6a44e9ab52ad629612438f5fe31554c5c6384e1e767cd3922a46b93a64da830a0509bd7b7cb0b62468fa61cd0e363c58aa72e1ab578d5944b0927c69f1c1c7cf4b97664d9d5b511c4da385e9f7878e648e1744950e7478d111a76adcbbba888b8a95113710d3e7b871b4716efb88e23fc3688b8a96d13710d7c7cf1c237b1b541713d1a7fcc5b5313f3e7b1b5b1713d1af4fbc3c71c913b7ef718da2e27245e8d38a871d767dd1e3464da8302a5dab4d891ebb778ddf7311f7c78e3aa122e2e2d245c47168d3a6aab922e4e9936a0c281424b568d5a4cbc52c2a8d0a338da91d8940a124871ebb777c709f32d0e166a4528d6a74aa72e9c305462c3888f56bd6972eaf8a223e222284bf36f0e1e3e7644993225e329a5627245c9d7468d98323454a95225e531c4e27449d1e7264d98343aeddbb55c44a2715c8944e27c38f77c224e234e4db93044f9c336baa138ac56757489c5651270913ee8d927878d1c758509c4f0e18c6d289c58daa138b8c6d2711c34e48b936e4c193b56544d2714a89a56295444dc5c4a89b88e1a726dc983246c58b72b6b9388dbd3ef0f1a392b0a1389e1c3162f792aea623cf4fb93669e9c7260c9d1a28497ab564cc8923e21321c987224c913b76f5eca6c2d891a1c75b9f6c78bb4385ab56952a450f885487461d0a3448f5ebb771970b5226469e6e7da9d2ed0e342c5518b0e903240a80404),(9,1052822,19,0x12e5cb816683ca27118c4f289c464a270e47944e26048d3030c4c91b569818255b29b0966448d2e3cb830eb36581823571970956244cad3ab428d203d408142684991225c9ab7bac552b11e7070ab93a347bb3e29c1a3066c48b36327102713a3c70ebb3e28d4aabcd051388ee34144e22a2a5caad779c962711d7070b3a3c387bb3ee851a3122ae2aa05622ae4ebb3e29d9a7260c89665d00820cc933226d18b),(9,1054742,23,0x10e859b3662c75a3c6922e15a342dbf32c49c4e0e1a6e7ca9d3026448b5de58a188d0a136ad468eb878edb1286c41bccb12b1163ce0e0a7068c19666d00820cc933224e6cd81469b936669f3aa24e236c0c3932c0911213a8d5322762228080e502844fa734ad9389c9936d488e6e7ca9d133a740a54dd1b35b4a91589d1a6044910a54ca91b8892020a0488a734ad9589d1a36d89373e58f0abe694dc502f9a53b153a77cd29589d1a36c0c12a77cd29389c9936c0c302444510aa694ec4a050812386a71e9c3270a8c987),(9,1053062,27,0x10e855ab265e36a02e27260799245c2e4c8996b47ad1234e85ad5a54bcb1b86c43cd63714362152d70f5c2871e0dbe58ab8b7cb15b16f9632620c14b15665d00420cc933224e6cd813a7ce7e78f86a34f5aa91711733ad488b89c99234da976a44a8e213aa98e171536a5cacc89c2e26a548a0203920608742ce9d02953daaa46c45cd6d4a436274689536c5db122c42851a34cb84c95254ca68d8a9b62e5a548d1b1362c488a020902843c1a05f5526e2beaa4ec57d54c9883052155329b8aaa663b1240c1501008386ab1eac52b128c98b),(9,1054982,23,0x43a166cd989163ad1e343122e16a5568d0a24c1db56ad448b1e2f98aa5627a7468f6e7ca868d1d70f1de632158830514e0e1e31c658a189c18346500420ccdb324cc89389366d1449c2d4a91a0e4c39226449d9d3a94a9142622541d187448d0a3d7cd2898870d40402271e9c3270a8c987),(9,1577222,15,0x10ecd981662c76a5caeb6a22e26a542c7b7552ba389a95345d79f5a1469d08c0818236ad40b51a3b62e5aea521b1362c1a3d54ae9626c58baf3eb830e3c11810304a850811e3ed5529626c58b868fad54a389a952e9030508488f7c554e2210284eaa9486c57a3a40ad8b9f2c1afd54ae962eeaa59c5e7755388e962ebcf8e747894daa9445c5763a40cd4b9f2a16fd54ae8e2bfe7755388f152ebcf8d72748b83811c103068cab36ac52b122e255ab265b93666d44913109af34a88988b2f3e34e91ad5a54b746cd4a9142621534a9098871e25bcd28988b154e5d010089c3270a8c587)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p18 : b18.all test = true := by decide +kernel
def b19 : List Entry := [(9,8392854,8,0x142843a162c59b3ad4d2389e1e6a54e89cea448c4ac49b38a851ab562d6d4b29627875b163c705554a2462aa9648c4d4e955428d674a44625629d9a36a4499282d99324465d1b74ecdba9f44bc57a754ea2362aa5446c4d42956c503165e387d2fa25e25e3c69f7479c1c3a48d529bce692388ee74a48e21a4a75fe6a44ec47473a3cecfba246958f3646953b56e97d22f15d9b4bc90b8a9992171360c59a940a5578e1efa46978978f1a7cf393a46851bde754a588f3b3e54a393ae489b7070938346519316a05281261010),(9,8394774,10,0x409162c59a7667e569e4e21f1d6855a3c6a30ee8f3b3e749ba246e9d6c9c589c459d1e37662c75a3c6eb9122e20a8c39d625599b26c0a302444e1aa74e1d8ab8b8a9588ab93a718140ee8d1b256ac5a9f89e513887cf8eb830ec6e3cac4b870f1a79d9f7274e1bef2c53c4ecd9ab16a3475c3c76d8943620c78e322cc0a3336c8d12461c9d3726d812624c899134ead5a993050b8b2c4a171192d5b258a171167879c1938742c78f72a50d8970e1e1ab56286c2b871e0da6589588b052b672a13271097065d1b34c0a230e4d8126044c10a1421d0b165d1b3562d5bda9652c4f0e9f6c58f674a48e2ce9952c4d42957274d9cbd7bbe294b11f393a6eb4cc8e26a54edee299a5c47179f1a9c28f6c18b3a3ca873a3668c940ecc99222a0c2020a0488),(9,8917014,20,0x1021cb972d40a126c3c78f3755061711da54185c436850b595488b88d1822d89363c5a850b38d290d88cb62c48c3522d4e959f6285aba9486c47959b246541854686aa1c2a7d8a166da911711d566c89a50614991ca46a81424305461c5c3a162c50972dd1b152e7553227621c6d40a136dd1b7c7cf1238688cb5029409314284b97626d32a46e21a71d1a7274d8a96e4da814e4ea91a2489296a052812e0e18329c3270a1ecd9b3e6aa2389e1c6a54e91316ad5ada9512c4d8b1e7070c12eeaa48c4e0c1a32acdab14ac4a30e2c78891221d8b366c569f3c0c8aa4a6f045132719f1d94ad9389e9f1a9c2a71e19a166855d1e3874d9ab562d55c4a245c53c1513252768448aa719fc666cac4f8f8e1a9c3271e15a163cd0a9c7274dcbcb1289c5963313887658cace25a746a70c9c28fbf571ae5571154e193851eecfba3ce4e9b346581260443ab16284a010c0c10),(9,8395014,20,0x1023d1a146853958552c4d0e393ae8d1b3065a162456952a14e66164713438e8f39326cc1a2d7655124715d491347c4bc79f383754911f13aa248e2491c2ea489f8aca24e112fcd9f34f0c1cdb5491c47b59924710e1faca9238869d9b76ecd712449c5b2489388f3936e4c095e38f9c1e92268f8af6d2a48e23cbcfaf1c3c6eb4a48e27225c9b7260e99b133092388c58b9ad332389c89726ce99c2a991c4e853a3660d3438d8f16254ac4ac248e23162e6d54a9627429d1b3c6b0a654b13912e4d9832d0e353a49a162a451930e903240a129d9b366c5a7878e45d72245c4162c75a3c6b50a55d9f3424e9bb56ad46db1286c41a3475c3c7360c5853b3e78df19629e2766cd19606118726c09302280210),(9,8917254,17,0x1021cb972e8308944e27468c225123e2991247c43a54491f10d48192052829c99126e850a952accb222627879c993a70b54ad2aa90989e1d7468f1c9a5444c534aa8989c9d3258a9231766ddbb2e8248944e2242978e3ee4db42c71c9812664a24e1132dc9b7224c9dbb76f50da5491c449e183cd0b1c332ffd654711b5a24eaf3ebc70dbb36e5db12ee94a2710a34e4daf1c7cf393024cdebb2bd8686d2bc962246a995e3713912e4d9832bcf9e5e386b438d4eb42c54a270c9c28f0f1e3a40c16cd9b769f9e3f163d0a92446c4eb089f8bba984711fd2a44fc4f4f9c2d5309238b29448aa4000321671af3e713161ce8f120cd4a15b6a445c4d4a858f4294911b1554b08e2003100a93544a859c6f4a9c2ce8f12485178e0cbcfad0a34d1d314285aa58491c55185521315dee9612c47d28d0ad83162b36949117146d2948fc458014403254c8b20e71be2c392062a1694913714aaa46e22b1ab0c513240002a0e719648192950abc70d9b19f16481978e0abc69f387ae3a3ce0e1a24e4e988e903240a50cab14ac4ab363d18716122448752a64e222e2d72445c4778c9c17171ae42e23a66d7194e2e234acd8f385ae59b2ac49b38d4eb1325581260605a70e182b02880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p19 : b19.all test = true := by decide +kernel
def b20 : List Entry := [(9,8460294,25,0x4087122c78b8d384a8f1a1a347891b1a59171636d22e23b8d2c8b89a9d2b8d2c8b8b1a70955e7d69d1a58a0f1d3e6cfc69645c4ecdbd2a7ce8ec699c5c43e7e34b2362766cfe3552462b56999236b8f2a34287634cece25a7478d0c16d77c654e234cc93336449d3a76a26d4a44626c5834ea52388c43938f4e1829e89362529616c58a0d4e3c3449bad290b89a953b1a7363c5a94b0df4cc9622c392951a5138f4e1828ae2aa48c4e851a246e24d8949b875a513711da4dc2d4e95283538f0d135a511716b4a26e2d69c2746b52a5138f4e18291464c3c4a912a43cb1a53c59634ab89c9d3769b1e666c931224cb270e18a85b56b6a544b1362c48f538756951217152a246e24e3d3861a171a554b14d4e3d28d0a54392bb6aee34e11a78abb3ecc9137245c9d3651c1c706940a311624da6e4db922751934e3c307871a3e36d42e21e3a7ce78c2e21f3fbc6a1713b367edaa71710f1c1ad77c542e234ccdb93ac4a91273a253a752870b8b8a8e1711cc6a48ec5c6351d88d1524e4e9ba91385c4d4a91288c98e4e3d3860e1548d50294181222448871e3d5c6e54ac4552145c387868f1b13ca1716989e5622a5ab6332c2e2d31996c454b2e3c3aaad3a94a8d48507a40c16d458f552140c36b47cae58ac4b870f2c90a240c14f5dbbde54bf89d1e3e35c1c34e4eb12acc93336449d3a736548d2b10d9a9c7a51a15c9d24e8d1ba76e6ca91a5621b3538f4a342b93a7dd1a24e4d91464c38a31221c78f571b952b115485170e1e1a3da7944e2ad6ccb1388b2e3c392145a347a40c16d458f552140c36b5cd32716c470b242890305727589534cc93336449d3a762acaaa45622ae24513892144a5528d0ae4e9c746891ba762dbee2456248ac2f8b3e1c78f9cb97fbe1f7311f38e8f1a727493936451930e2a9d58f8ab852140c563e36922e2c6d549c4552145a347a40c15c9d461c9b936e48981280404),(9,536875158,19,0x4b97025dab16ed637325625c38f1f6044c92b36eb3ed2c4e27c78b3028c4ab32e7c8e58b2562cb1699c4b8f0e6244cb2246addbb58dd4158970e3c7ccdbacfac99389b972ce8f1f7064d3028c093022607905020509a15a448ad62bd86870abb3e65d1a3c284b03052448b16ac62e205626850e3b3e78cdfb1956e1388e0f767dd1e7664d0a13574cb1571156050c16665d00820cc933226d18b),(9,536877078,24,0x40871e3c7b4f185c55ebdebce0e1aa575290d8895d55236234fcd9e3e56850d69185c4d4a94236999b6c7991a24586d6af6d430b8978d3e4ad5a666c950bf954fb588fb336e0c916448d165c787060a3e83324cc897274e9d3e5b491c4e4cba346c9119b3a694e3710e4e186a70a9c797464c3a814a0488a75ab56b450d8570e1553ccb11b1157071c1934ccd9e0c5eae9962ae22b56d5bf32c45c4e0e193d66f922e15a347f99122e23ce0e097064d373eccd856e54b96605118726c09302280410),(9,537399318,15,0x10e45ab56aa50b6923863da9222e25e342957e5d78e3e45c1939e2585e1c29423b60cd8b916c50b1e2462850a166aa59231192444a59a942a5e9ddd488d8831fbf54c89d89b062ebcf8e2ae8f122de54a238a3b50ad4b9528e0e117064c1a404042b36ac52b122eb56ad02c58a12e5f57245625c38d8a96e4da81424899392d4095028c4b746dd0a7460d0860409143d56ac0a16ad4cda48e2994491c533892388e28126451b6c7894b502540a31425cb9d54c89d8871b132dd1b502550e144a5a814a04b83263c9944713e38f871e3421810284779a557140b142c50972dd1b152dc9b502849132d8f1235e6f34b88c343821a102854b270c9c2a72e8c587),(9,536940678,27,0x10ead5815a450617106972ece58b22e232a0c0f152ed170ad1a3d40a137ed90f1714b90f185c4b870a5a2468fdf2905c47db1e0c5842408502d6ad02b798a8362b36b8cb11b11a50284dae31646c4a048a7668cbc3070f084810a06df2c55c5037cb15714bb3be58b388ca8302ad4bb4f245c4b468f767dd9934a0c2814277cb1931060a21a1c6810a162accbb324cc893913674f9d4e9a488c2e22445f973cecd3b327c344a355270b88cd489c2e2234da976a44a94a74ea486171362c5c9222e1a692230b8aa44e171363c589352ed4a15aa9205c4e4c1922187059d3abd36c48b7f49a3622f7d268d88f9e0d7d549b8870d563d00410ac52b128c98b),(9,537464838,15,0x10e45ab56a3243616c5834688d8a165c187123c622c4aa9346c4bc7061b1a3c6b6a385c4f8f162ebcf8eb6a185c57edaa7171175e7d71e1c1a35ebf55338d88b96baaa46c47979f0cbc70d0a6959b401042b14ac48b895ab569491585d1a152a43a306970a1c48f149322694d2b12f1c286ca972ad98e2713e3c68daf3e3ad98a2715fb6b989c46d79f5c7870a957afd734a562366ae9a52b11e5e7c52f1c344964e5d008089c3270a8c587)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p20 : b20.all test = true := by decide +kernel
def b21 : List Entry := [(9,1610612886,16,0x48910e44b3cc289c4b872d1a3ec589f6d6793887cf583968f1aecf9c35627d67944e21f3d60e5a3c6bb3e71d9a32ccbb324cc89b184d58b14269cb972eddb993178e1be654138861f7070d5b993178e1be634158861f7071c1a323c509ab5b2c56571162accb9b605118b26c09302261008),(9,1610614806,17,0x40874e9d0af5e66d2471553288e2aa6711c554cfa3880ea488a6715246271a8129c2ac1a3d60e1871d0a354cc92389c897668c9f6c18b5795b491c554a92389d0a354caa258a995c4b1532be96205c944499a329189c6a05270cb070f583461c7225d9a327ec58aa99a5c4e85391268cb438d83166a14a94e5b491c4e8d393260d92a1435512471362c5094d9d2a271b8870d5030c50a1526cae246e21aa061c3049b966a50aa70c9c2a71e5c3d08f423d7af1ed54fb42e234a05281218f966a542b336507a81861992665d1872622448910e9d3b162b4ce2c4e22c9c3270a70d39326d38f2e1ec58c9c689c47199b34c4c93142581460486303080410),(129,126,8,0x50a142bd7b171b1e6a74cb43858ae6a248e26c59a952f1ebda6c7991a2d65a9d6264ab3363d9972650911972e4cd7274cca9ce8f1a5e3869b4e5c7cd9d49c6978870d993673c3c75c1938bc72f1a3c5a818a05281261010),(129,366,4,0x47a142854a97ede68e136e4c9d6e7db1e385aa5fb79a584dba3479b9f6a74e372c54c3326488cf9f3ee5dbf768676246e224dc9b52264db42c54f6b628762bf7a86762276222dc9b62468d96db5b14c4d8b1e6a54e8b1c368d2cd4491c4488b726dcb372a7e6df9f7686dad86e22265e181c7a8eb6226e222dc99f1b3a850db5b0ec4488bc3039e1e3ad0b342a7120c285e850a15ebd7b76ee3838e8f1a7274cb0aa48e27469f9d7264daf1cbc6af167cb15b76d78b3f59d1e6458d55727589532ccd9330488d7aed0b1598bc72f1a7ebb42cd0a9c4830a272e3d010),(129,65898,2,0x479f3e7c4a4e34bc551c6978b5a8e2f1352a76eddb2a38dc470ad4ea8762d6ca8ec471a953a6d4991252fdda9b5522988a372c54f5549c5e2a951b962b55321788a1e5a24eac383150a1c345d4a54da5110b14f543950b15b6aa2388f119f5287058950a1cec5bf3c6cd5197b289178b6a942f11a17b66a2589d9a762cd99d73511c44510a2451b966e55b933e5ebd7af1315954f164b2a9e2cad593c4b469dbb774c965711c1b6bab198b4cad5b11c5a34e9b626488cbf7666574866218bc70d3d962b278a64c5e386e58c89e21879a913ad0e146448b15273254b68c242c55d916644c95d6984e23c26be4b181626448b3b26fcf1b35269dc998562cae4ccc4689dd5985627669d933666dacc27109444850c5e3978d5e2cfa72e3d004),(129,33070,4,0x11e850a152a56b79a584dba3479b9f6a74e15a96db61247139326edb832e8d9a6e7db1e38dca9630cc992231a950ad4a85dffcd54c474c3e38ccd9a6e7cf352a449d1a146e6cf309627469b9f3cd4e9930d0e15d73491c4d4a91a146f3cc289627870f5e7071d1e34dcfb33664c372acc893243a850a53b59913b10e6c78d186871a1522dc9b6245920c285e857a152a56a15df6154b13c3ac4cb3367dd1a3078e261c90615224c9272e98b242819010),(129,98350,4,0x489122b60a2715bb71ef4cb9f60ac4f0e9c3c98b261c19b973e4c5d6c144e2562cdccad94cc1d88b260c3a75648513160d5beca63b1164c1871c7449d1e746cd4cad834ac4a458db76eb7d32b1372e7c9cc8f7df70e13152c049a1528dc9b72c7eddd6e549be2cf8f9e2e9830e523459cb8e8f383869c917275c9b32605098f1ab549122edaeb04e27264eac1a25b9f305570a3cb0e0eb76edddbab069cb922f2a1c29c89314ffd72471116c49f0e3d224656b4b62c049c91523550e1425c187878e1d1668cddbd7ae7f33ac627264c1a1d63c75b63139326243a30e853e1c69b123c76ede9da656ad89d12746051a7878eac1ab071c36dcfb726dca964850ba40c31008),(129,98602,2,0x11a3c4891af5a7860e6551c1625428d373e39b1e6c48a372adc98c2e5abd6ad5ebda992289998863e386a53b16ecd3f3a6cf954c38f1444489a2149cba62c19004),(129,33084,1,0x11e8508d428d1b77dd1e357badb34b11e7468db73ed4e992b46f3cc289627870f5e7071d1e34dcfb33665b9526607362c50952a14295bbbceb9a388e9bbee4eb93665b9f6c78d186a54a168d52854ad6734b09b7469b9f3cd4e9c30c4c95d73512c4d4a941d42a5db7ceb9a388d9dbee4db93a65b9f6c78e186e55b142c4a850a5675530bc3875b9f666cd18626589528dcb33244d089225e850af5e857b2c289838ad6144f13d1a25e1c3ac2a9038a4bd1a76b6154b1735b09623a25d8b7468de2faa9e27a75d9b327cc1526d8b14255ebd7a14e9509d25f60d3310d18ec5ba14d0e1834d8f353a6ca50b77b4cd84b11c37665d4fb05e216e853d3875d1b3461b1e6c5091f4c398992c56bd7a142d5eb55bec1589d8b14f0e9c37675c9f4f11d766cd186c78a55a152d5b7d82cac42c51c30c8d363c7599b6c5091f4c398992cc4a9342248a72e19010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p21 : b21.all test = true := by decide +kernel
def b22 : List Entry := [(129,98364,1,0x11e448915ebe370c0e26244a939326e60b2b15cc18562b9834ac4f0e9ceae60ac478ddfb9f34bc4fb061789e1c3a7dd1e746cd0d177306158af6973e5627850fbc3a72e60c2b13c387af6573e6627448fba36e0e3a3c68c9630b870c155ebd7c5f553c5671b584f13d1af4e183b2ac635b05623029d9a762cde2faa9e27a75d9b327ca93952244aa76a6617889d37449d9336a468b1860d58bd7accc7a35e0c3b5958558b367ce18b362459acc289c4b469d187158b374efe49e16448f93746cc1a154eae58aa9e22ad8a136c48f4a996d6615886291a2948b329871642444869122446bd6ef383865d1b356ffeae2b11b7468f373edcab7265ab5eacf0a1c746895bbd7560d7874e1bb6a85ba3669b956e4db9f2cb8f0e3030546ad5a8d9bd65d18346db9f6a74adbb37acbc3070e9a6e7d99b6e54994252244abb6b184ea91a2ecdbffc758c4dca933af8fba3669e1c303244cb75b184da91636cddffa6d8c4dc99536f8fbc3a71d1a30b860a3d2244abb75b9f2ae4eb838e4d9a303244cb76db9f26e4eb83471c9b315ab5b5a4562b6b50cc5c5b5b389e1d38e8c3a3668a125c7860a523548b323a8dbbaa46b93a6d48b6e7ccb72adc99642444a70c5d008),(129,98604,1,0x478d12344bb7a9e4ea88e2d72694c4e4c1923feb92988d9a3b7560d7874e3624dc9b73e307363cdca942c5ebd7af5aa44c6e546c4b870c7a74e1ec5f553c58a89838b1b544f13d1a25e9c3b8beaa789e9d3366ce35b0ae23026f3d38fcf1d762dd9a7664d943ec48952732257af3a664fa66e27cdc393e69589d9a36844b13245e9d1a29b12267da152872f5eb952e5afb0662b5858cc4e893b266de9930f46953b948f998a9e5228662ca47ccc4d4e9522ec99b6c48a1a3f56bd5af664bb166de1826f46a112f4c913e76fbeae1d1f541c5a3ee2b8b47d85717da3eae2346049bd317d5c466ce8fb8ae2d1f615c5f68fab88d18624cda112c4c913f7ef71a5a6627860d1b7a65e8d7a7ce95af56bd9786108962649913ef0eb42a50e0c8952e5cc2a662315f2b9e33113a795c999889bf367ced7b954ccc4c48937c7cd15ab7ebe995cae2266cabc3af8fbe3471b1218d8a1e4c38b272e19004),(129,8487178,2,0x44891a246b56ad5ecdf60ec5e66c1d88ee6fb07627274c9f644cd982552c70589912356ad5eadf616c5e56c2d88ed6fb0b627274c9f542cd98444951a156ad7fe301627c7cd986c49f1a5c28f5dbbf70f8b89e18327da15787560d7878e1628386058916245b573ca1989e1c3d7af7bc3ed623ef0c3c3a736b943313c3878d152898b2224346261c885270a19004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p22 : b22.all test = true := by decide +kernel
def b23 : List Entry := [(129,8487192,1,0x11e6c59b26cd960c2c1c4c198570e14c1858389d0a34f0e18376ecdb7d830bc5e3061788f1a30f4e1f859a46178ae3a3ce8c1a259dc6158ae3a30e8f1a5c3857fa66de2ff8d33c469e1e7a7de18386da94624c88bbd793161dfe260388f7f8980e236f4fbd38c48991854ed9b366ed5bb63ec1b8a13a24e851a7878fbc1850e672b06e284e853a24698932a60d91b3668d56144c1c4c2985b1624c2898389d1234f0e1427fcac0389e9f7a70a983766dd2c225e2b74bec178982f0d2c165625c3851e7a70f93177af262c3a5d2fb05e21779f6112b13ec26562274bec1788596b1f60dc4b862a1698b0e744851f84e893a147add949a5e278305bd3ef0f1c346254a8492271b8aa66a6128338cd24711c746131674799932438d5ebcf4e1fbab6cac4fcf9ea55c4915889262cb8f0eb97566158970e19ff15958b8b2b3712c1898b0e7a7ce3a3ce8c3a2468542ce944bc4cc992bd79e9c3ffdd49589f9f3d4a98924713326493165c7875ebdc674a389d932ce893a3071d9f747950e342859bb77bfd3397116a5b672a58897fa672e22c78dbd3ec49b528f4e152276acaa9a0e22b56ed2fa86e23f4a952d326e27061b1e345a9512371362c48e674a86e2e33a4dc471c98365189362548d5bd7930e2dfd2a0388f7f4a80e23652ddbbd793161dff149788f1a72605b126e4d917a7de9c7a54e991b16cddbb36ce8fb0ae284e893a1469e147878c0c387cdd9b76ede2fb09e2c584cbc57309958970e1479e9c3e4c5debc98b0e857a54c7d830bc4305967d8489c4fb0993889d4fb05e21698b0e254f17d84f113744851f84e893a147addbd31553c4f0a1378305bd3ef0f1c346254a8572dacc2710cff8ac9c4f4f9c7461316747890e35595869449144e22498b2e3c3ae5b5984e219ff159389e9f38e8f3a30e891a150a55ebcf4e1fd9e752c5fed62588e2e18fcf9e4c5875eff3a9dc43b8cd21b14ee33b4cc430b7fc675621c71d1e767dd18764cd12562859b3a56cdbb76ecd57d8513c5e30a2788f145a31e9c3069e953e4ced5b35cac2b8a13a24e851a30568d5952a1595a8762747891a1d59586e3a30e8f1aad4c298b2e3c3857f656de2ff8b2bc469e1e7a7de1838509defecae5c43a55d5ca56215fd95cb8871e7a7de9c2ab461d36a458d8b36ee2faa6623f2a562d32ae2706171e343ab54c2b12e1c28e635aa662e31ad5c471c983632ddbbd793161dff18a788f3d38e4c1a26f4fb9367548b2aa46994244486851a146b326cd1b3ff4eb189d9f304cdaa342cecdbb56efdc3ece23ef0c145c78e0cb579f6122b13ec26562274bec178859fd2c58ec4f0a3c1870c5cb9adaa1988a0cff8acac5c674a589d9316f4f9c7260ddcffa758c4f8fb93661b145c31f1c3d6fee1f6713a30f4e1f644d50b746dd1e3474c962494aa122385251a844a70c15002),(2147483649,142639126,24,0x102adfbb72ec8eb1655c42a5512aa56214a45ad0a2468c7068cd9bb23ad152b13e1c286bc1825c1a7065f163878ad6bd72f48e72696c4264d132c4e212a85ae0c2870c7064d5abd239d162713d1a2473c1829c1a7065e953859f9e3ac0a3024c08909b7eedcbb2a7286963626c5830bb2950dc4f8b0e2a51c1a3366ed0eac48dc4f8b122af0a117069c197c38e1e1b3af5cbd266a87162e26a5428bb2a50ec4f4a8d2c51c19356af50e6c44ec4f4a912cf0a127069c197a34e0e7e78ea818a05281280808),(2147483649,142639378,2,0x142850bb76fd2a4f8d16624cf192bab0a2389c996a54edf7879e1d3860a119d3aeddbb42879b2866230d8b14a943acd8331323460b6d9a86626c58a312644c951b41e187851f163831f9d3d7ef5ead534a1d89e957860a1c357ad5061644ec4e4c917a55e14307191a2c76a58eb6614c460a3e38f8d3e2c7872214883220649010),(2147483649,142704912,28,0x5f811a0c1832a75a6163e25a3460ba55b55131f1352a509a224288890b2918b44281879506941b5cb099789c99304498916881a22488506051a552b92286c44850640080be34f8b3e1c7a2c9a36a248b888890b1614285266dc6163e25c3860ba35765131f1362c509a1222490a0d2518b4224187930a8c2b3d3099789d1a304898a16841a1228448540080bd32f4abd1afcf1d),(22,2537,16,0x4499320d152644d2624d81222386b438d0b342a520c2ab5ae68b2a862385a9dcaa68622772a81589d1a36b871e2b5a9dab26862276ac81389c99365aeb503313c38b871e5a34e8a9551916587073234885121326a312ab0e2c1c35899624d0892290a0c),(22,66025,26,0x10a0d1954624c6870a54587121418547291aa45991312a49a8c4a995834e0c9326cd7cd744bc45da953b3aa38d2f12f1e39d1e36345d7db5cd7c45d895329061442248b22cc899283264d28931a1c295161c485061662546b126648c499328b42aa4c8d38528d1b33eb4cf2710f5a34ed6ad6553c4dcb967478d95273eeb6b3f10f5234ca4283109112a872a168890a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p23 : b23.all test = true := by decide +kernel
def b24 : List Entry := [(22,524777,28,0x1128d2af265ca5e3878d9b3178e1f85e6978978f1a2cfedae0be22e88512685908922d0ab420520c993518956240c8b230a55194c8d105264592a13edad03f10fa366cbc3a6159b2aa4cab1e2c822242909112b072c1a90a0c),(22,33554921,26,0x10a24ca4d0b342070a419352a312a4161c1a46854a9729e2b2686226e8d98a78dc9a1889ba36e8c1e2c578430b83070821222521418a872a162a8d49932e4ba5838bc42dd1b312f0aa92f10b746dd183c386d7cf05d1c45da153890614645908922c89b22088512),(22,2147484137,28,0x44a34abc9b365e1d30ccd8b62649edae0be22e88512685908922d0ab420520c9a8c4ab120648caa30a8b22648829322e84fa366cbc3a6159b26a4c8bbad40fc43c822242909112b072c1a90a0c),(22,10473,8,0x1068d185128b42a5140c14c891320a4c89854a952624c816546950e15125546440d2c1cb0e0c9d7ed6151c462347f3c0e23133266f3c0e23133265c759db0a48c4676d70231352a776cf023133266db163cc0824185110a2484491),(22,526569,16,0x11264c830a62a1c2981222a448d10d0e342cd0a9483264ac1a21899230a54a5820732344aad6a16550c45aea154312e1c78ad6b68590c45aeb684312e1c7968d3aa042224290911290a0c),(22,2099433,16,0x4499320d2624d81222a448d10d0e342c520c992b06886265893230a54a5820732344ab53a164d0c44ee6942c862396d0b218968d3a6cb53ba84d0c44eea102b13a346d70e3ca042224290911290a0c),(22,33556713,20,0x13264c8506c6155246235852c118b0aa92311a30c081124a850e5224688a34a45a9536ca4d2310d787471ee30448c4c899a9536938d2310d787473c3ce0d1810844a21449a1622d0ab4207120c),(22,268437737,25,0x41990a551644d910344a852b54aae342a8622ae4e96364f8a103312a1c6a952ab42a9a188ab93a59c9b26e0d18208890a48506291aa4409a55245a9536ca4d2310d727471be30508c4c8b1a9536ca4d2310d727473936e0d181090614625510a24c49b12084491),(22,2147485929,16,0x11264c834989360488a9123443438d0b342a520c992b06886265893230a54a5820732344aad6a16550c45aea154312e1c78ad6b68590c45aeb684312e1c7968d3aa042224290911290a0c),(22,100663529,27,0x449932641859e0d918b0aa92310b664d810244550a1ca448d11469678248e2664c9342c844916855a103852a548352157436862c6ba10c44d58b502053224584b12254849955d05138958b14b070958356083890a0c),(22,2181038313,26,0x10a8d4915ee5c7478c3438d4e95cf05c8c45c424185191642248b226c8812933284fb971d1e30b0e2d3a36ba103f10f2090a21223150e12a85aa108890a),(22,10601,18,0x12ad5aa345913219e0db18999360408c17225c91326cc5488b061cb1468d183830aa78b6c1e631373e5dc9d726c49526670630ed852c62328449131628b42ac899960458182162d51afb6b85988b916855e1d7c7cd997861a103890614a8c883e38d8a163c3a8d4af62e353ae8f1868718992bb6b9e189a952e844a4185191622c89b2206910a),(22,67945,13,0x1062429d2a74cafc6dae788bb42ae8c1c3cc8b3226687d7d7338dc45ebde71a3e20ed8b96af79c68f883b52ed0b15af79c68f883b32ec8b312a4ebeb9cebe26a54bd7625599726bcfaf0e3c712994a959b2e8d98bcf4fbc3c74d31324da166854e52a576c5ae75616c4ccb9bf35758c4f8fb62e78c1d68718992cc4a9354687222428a54a90a95cb2e8c1ea771d187478db52e74d0a94c8d221448b3126b0731325561c4850611a34624c854951a157ac59eb6615c4ccb9bf36798c4f4fb52e74c1e646910a24d0b0e6870a59b376e54616553c4c89163cb072d1edcb9f366161c5a7521418549a93284889),(22,526697,28,0x1128d299364eb824762d70a8ec469e1e7260c9d1d3a56d8226e2db0a4dc465e1d7460d1ec2c38dc55f0b275f1175e1c78e1a88512685908922d0ab420520c9a8c4ab120648c295519166440d12a13e7d5a8dcb17dd5407c4dcb953e1ea55b50c2f0c1d2d5ae430bc307b4bad431162a3c822242909112b072c1a90a0c),(22,2099561,14,0x112141a3328dab4e4d98b536bd060180828086048630eccb8f767dc9d36f0c1e645991a267148d33626291a65818687191a20264d8c18c3858c1d89e1e38630a913b16d8548e23cc8b3226686d8b56b6cf04b11b6858f1cb5830a2589b167870f3936630a943b1718547627060e6d854a627c70f322c6989332844b02044952a4d0b1054691121452a54856af5cb525d616271097264d9d3eb8798546971e14c891620b06ac3890a0c),(22,33556841,28,0x44852aa322cc881a2506950a54aa312a4cb3a3c60d52a5c2d87871643171aac8623a5df1e2cc4ab830698932046852a4b205138ae40a2711e2c4f8430b83068821222511214b072c1a328d2af2ad5a7860f33363991a27ae7823899932e88512685908922d0ab42090614)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p24 : b24.all test = true := by decide +kernel
def b25 : List Entry := [(22,268437865,16,0x44830a7cfa745b952e9a060f89b97267c3dd6a06621f4a95ab4c2c81389c99366171e2c4d51a5c3c751a366cb0aa05627468d985a74a93526568f583868aa34655ab4f36aa18bde154311f5c3cf393a6ed53b7eed3ab89b875c3cf973ce4eb9366073234a46996458ab226885121326a42a566cbadac862fb8590c47d68f7478e9bb34edfdaceb626e1d68f3e5dd1e3ae8d9834299122cc49ac1c35899625508922320d199461525468532244c7291a644d2624d81222d0b342a90614),(22,2147486057,12,0x152a41a90aedcb8aa06158970e3ce0d18336ba8138ae5d6a06625c38f393064ed9b8c2a81589d1a3cb0718526569d1a299122c258912a420c9a8c4ab120648c295459136440d12a13e8d3a4dcb172b56a372c5d54d01f1372e54987bad40fc43c822242909112b072c1a71214),(22,33620329,26,0x10a2549552756bdef73978bdeed9f1095e1de9d766cf971f3ebf1b5c5e2e36badc425d182e3df1f7875d1b3c5560d16b071c19068cc9572f3d3e76dbe3ee8d9e1ca458d6870a89af32e5c7460f353a35a1c2bb6b9a389a952e844914830a322cc899289326529d5af7bdce6e2f7bae7c4257877a75d9b3e5c7cfafc6d71b8b8daeaf1097460b8f7c7de1d746cf342a4c6b42c70a49835295cbcf4f9db6f8fba3678b3126548ac38367d4b971d183cb4e9558706dd6d64e25a347a1222521418a872a168890a),(22,2147549545,28,0x1120d1a33214a64689525469112143948b5234c93130a949a4a8d0b626498aafb6b3af88bd79366cbc3a6199b16c4c93db5cd7c4cc9970e8851242248b42cd0a9483264d4852991a254951a4448516624d895322c8c29546532344d499164a7dd6ce7e21f3e8d9b2f0e98566c9a9322eeb6b3f12b163c3a2242909112b072c1a90a0c),(22,2621801,14,0x10a241a32a64b71a64ec5c5ad1d88e8f9bc56e1d887b93a6df1e7060e322c6948d522cc89932e4cb95738c2c3b11c74799167260d1b323c6cd933665ae30a8ec469e1e6859c983874c8fc0e34bc4bc78d1684491832a63438a468b64684b22cc08902952a322c4161c4850612a54a25ab57a4b0b204e2726509112b069f5c3cd98587171e18d0a1620a85aa348890a),(22,34079081,28,0x11214aa8c8b322068949a50695a9b6959b1ef0e98baf8fbc3a78b312a4482a342e84fa56ad3c307959b2ca8d0bb6b409c4ac58f2084889444852c1cb068ca34a54ac1244ec5b6092388f0e173b8c113b14db1138dc435e1d303b8db04713a30f871e3488512685908922d0ab42090614),(22,268960105,11,0x106144a9265546458d2c1c358992a3264d9b2709dd2f1312abc3b93664eaf3e3c74eb0e34bc43a74ac2778bc4c8b2f0ee8d9a3cbcfaf1c3c6a418524c494b073234306b132c0a10254a944936ecd9b5730b1789f973c74c1fbb56ccec2c6e26e1df9e305cfcf75b587c4f3ad8f88f07b489698129500078298d61f08730fcf3f2e7ce9bb2b4eab363c6b13231a14625481654391125468511a346242956ecd9b5838bc56b0a9789f973c74c1fbb65f6153b11169504964002d0963547c21cf4ec2a7626e1df9e2e60fcfb5d6c7c41eb3f3cfcb9f3a6ed2e3cacd8f6458732344a7d2b3a3081988c16546959b3e8892b1ea870a18d0a1520a46a122a4c89),(22,2148008297,12,0x152a41a90b75954314fae740fc43e7ac1cb478d9ea872b1ea468b6e1cb8a6448b096244a9093064d4625589032445caa30a5323448829322e84fb6b40fc43ecd97874c2b36a4cab1e2c822242909112b072c1a71214),(22,100663657,16,0x44a9520c2a6b2a9a1889d3ae76d0c4dc3ab166db9f6e4cb8a12c89166244acf9f3e6d5547c2dcb9542444ceacb0f85b972c8890a7878e87167e0cab6b289c42a151a77b6bad7b11ef7bb55c4f4e9f2eacdb22c5591324ac50b1326a42a7775bad7711dfbbb96c4f8f3f3a7cbab36299122cc498b4225895223d60e5834e0c99320d18556bd6ae98f843bf3678f9dbb73bd933713f3678fdedb579dc47bbd533b13f36fcf1f3a5ee2e3cb4e8f14c8913522c4d2624d81222d0b342a386a418d0e14),(22,2181038441,26,0x4289329342cd081c2952a5483729e2b2686226e8d98a78dc9a1889ba36e8c1e12c48952c427c9b6b3c9c4247ac1a7121418a872a162a8d49932e4ba5838bc42dd1b312f0aa92f10b746dd183c386d7cf05d1c45da1538844a4185191622c89b22088512),(22,26729,8,0x41a346144a2d0a945030532244c8293226152a549893205951a1512a546240aac3832fd9af85240f883b12ac49993f6b5c2a2311ad70508c4d8b3c3879a953b733c2c2311ccf0488c4d8b3a347b3c11231352ae4c9d664cdeb9e04626a559932ec0824185110a2484491),(22,534633,8,0x112a54830aa322c4940a12c489520b0e2c1c320d1a2d0a9052644c29949a1038a872a342a75fb985871188e1fd70388c4d4a9dd70388c4d4a971d3b6c0e2310eb3b6149188ced8244627468c6b82e4626a55f9f2e3f6d70231352a75b163cc082214490892290614)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p25 : b25.all test = true := by decide +kernel
def b26 : List Entry := [(22,4204649,8,0x106144953a659e30a48c465d1b6854e3a3079913355ebde3e15e3cf87d73c08c45ecd96d8488c4e8d1b6870c353ac4cb52e56cd9758508c4f0e1d6468c3336c4cb32ec4a931cc0814955161c6440d2428b070c254a931264151a4448511a346144a2d0a945030532244c8293284889),(22,33564777,16,0x10a54a8945a156044a2c183843234c8b32264a24c98a87086871a1529069d09a04e2275a859027116ba8409c4b871e2ea0409a5529579d7590c5c2c80f8ae5903f10f0e5fee164311f7061f1e5420b1c625550e34c49a11245214188890a),(22,67119209,20,0x13264283630aa923119c2a608c585549188c9860408d1a2c89905265091124950a1c228d2916675951c4621cf0f1de30a48c46675951c4621cf0f3c3ae0c981088512685908922d0ab4207120c),(22,2147493993,8,0x41a346144a2d0a945030532244c8293226152a549893205951a5438544955191034b072c383275ac2a388c46ad6151c46235836711899937264d981d676c2923119db3c08c4cc99b95b60f1189e1c1ce8d186c58f6b9e04626a559932ec0824185110a2484491),(22,34080873,28,0x11295191326eb8224623a3b0a512310d108449144289342cd0ab42052549a13e7d08123e20e7eda102710f2084889444852c1cb06ac1090a0c),(22,268961897,13,0x418922649a4a8d3120651121c2a14e953aced85246232e8dba3079916343ec38d2316164e4625e1c78e6040952a4d0b10546911254385082926a312ac4819485160818468d18966cca61540ac4e8d22242960e366169d18d0a1520a44293284889),(22,2148010089,16,0x11264c830a62a1c2981222a448d10d0e342cd0a9483264ac1a21899230a54a5820732344aad6a16550c45aea154312e1c78ad6b68590c45aeb684312e1c7968d3aa042224290911290a0c),(22,35653737,10,0x52a54a241b1a6342188e63430862d31a10c470c28102463428598912642654a972f5ca1d58cc5069f744eb626e1cbb126456895a3c69d746cf98b973a8198ae756431419dd5d0c573a80f883b12644bad12b478d3ae8dbe3ee8c1e2c424d0e28409c4e0c1042444ac1a7121418a872a1069112),(22,69208169,28,0x44a522548a33148d32610911c260cc9385491189893323a76d81a4627874f616544621c348d15265091122110a24d0b3420524caa13e7d08143e20e7eda102b10f208890a42444ac1cb06ac1090a0c),(22,2149582953,26,0x42a3524579985440f8875e6903e29db6040f88f2f1c3c687cf05c8c45c424185191642248b226c881299260c9a4c49b1206488da13e950b203e2a742c80f89d1e365cb509a03e2ad75080f88f372c5c987b6840fc43ecd9746cc2932b4ead1e34821222521418a872a108890a),(22,100665449,12,0x152a41a90ae5b4204e25a34ed0c204e2a18550c4b4e8d30a040a6448b096244a90932a8508144e22088921222960e12b06ac1071214),(22,301992041,18,0x12a544836ad60da4462664cdb62c7a6cdc1d608c4d4a9d1f652c118869860408d1a36ad6cf36462f76548c4fce9f665cd9eb5836c1d8b06153b122605a4a541e000a63387c21df8f3a7d99737b60c278badb06311bdb0798c4dcfb3365cf186458a93a2d0ab226c0c10424548d125160c1c228d491338c2a2310ee30a48c4378cf02311b9d8547118873a3ce8d981090614645908922c89b2206910a),(22,2181040233,28,0x1128d291375c1d2311dc29348c5ae149188e8d956b06ce2311b1cf0f3834604221449a1642248b42ad0814932a84fa10247c41e840f2710f2088921222960e12b06ac1090a0c),(22,2415921257,9,0x10a551644d91035468b22641499104a64c89468b42a4149928386d09f42060f883d081e6621f4bea16431165c7951a5c3c751f68550c45569d526568f5838690485064c543948d50304222429091),(22,369098857,20,0x4c99224aa162a551a349a162a4e8d7ab5aba63e10efcd9e3a7e7dfd5d4c7c476b6cd1f156eb63e23a6c3f73a66e2ef59d3c477dae73713f3a6db873e5da1626d0a90bf7eb9f0af0e5cdae3cb4eaf3e3d1124244529162470d830a4cb952f0b1b2311b5e7c70f1b3664dc2a748c47579f1c3e934b2314ec29788c47979f5e3878d16c0812933e5ce9e68f843bf2efce9e367e952af7f57531f11dadb347c55bad8f88e9b0fdce99b8bbd674f11df6b9cdc4fce9b5e1cfdfd67c2dc39d6c7999b6e7cb9662549d26859893203d11254386aa16288cc853e5cd9e70f843bf2efcf1d367e8d1af7ed7531f11dadb547c55bad8f88e9b0fdceaa78bbb674f11df6b9d5c4fce9b5e1cfdfda7c2dc39e6a7599b6e7cbb22c549d16855913203c92122a850e522d48d122120c),(22,2248147049,12,0x54a906a42b96d0ea18968d3b430aa18a87584312d1a74c2810299122c258912a424caa1578a1543115e2da10c476afb42a8622af0e982088921222960e12b06ac1071214),(8201,4790,27,0x43a13e6cbb15581430ecd0a7665e953a7eadd958d6a958853b3466ccaae854ac429d9a30ecc9f2ab4e8f665d00820cc933224e6c0914d8126045c9930427d1a2f4a99e6a448c5cd4da38b9ab09a30e4c911d4e9d8e51c261d9a24e4cbd2a45f973e808085628ea326ac78b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p26 : b26.all test = true := by decide +kernel
def b27 : List Entry := [(8201,6710,28,0x1361c0911ecc6cb164ac45999232cc897b373250d88cdd6255899221a3df666d71e5e7cbae0c38555b376b68ae12c7d99736558146049c196044c10a1419922376ec7b3419923769992666c8866e5cab834bc728147dc193080808275e9dda7028576858a0872618903664895464d3975e7c38f9f3ebd1b7accda388d917a653862ef4a8e464c3bd3eb479d),(8201,528950,29,0x13e7a3161ec584020854a3ceaa2388894ab521cf8f6aa68e2f12a1469812402030e7e6c5b70efcf162ec08b02840c3d38f4cbd2a7d68f),(8201,70310,27,0x439b3e73f3c7e9d7af7e9f2da48e224f4e3e3479a942c548d1e755d1c4469d491cb0ba588c201012e36c247627468c363cd83167a7093528d48952f6ad737a47622461d9a7e78fdaa74d74b0b62c5de9c2479d9a7261c917a55d9f323958a3aac78bad5ab409f74878d89f9f5a747cb5c3d70a1c212040c50f4f9b3e5dae77c98c4f4e187665e9514ecd0e7e78e9fabbe58ab88aad3a3cb3324cc8b32e8c593),(8201,594470,31,0x1361c78f3ef5a6c48b7751c5e25428d0e7e7833f365c5cb973ef567448d6f31c3e24c18b0e7e7853f2e6d18b0ef4e3d32f4a9d86bc5af0eb4e8f),(8201,536871606,12,0x1025cf9f2e1d8ad95131588b302461d9a266cfae3cb0e2e0c38548a6c093022629d360488ab362919316425cea1627795283626c58f1a288082830b0e0616a052c1c2168f),(8201,536873526,12,0x4f9f4e9d38162c3b326961c5060430204889b9d4e9c09ca050860408927e6cf372c9c3173e8c9878122c5ca71d706461c9b022c09145c78d0aa71e7d46e55b963e5d18726c093022c0a18587082c103968f),(8201,537395766,7,0x12e6cf973e056de67c7c45ab566048a372c5c82c38b8f1f36a042e0c3860a993a74ca142c5badb48ac46ccba34488a020a0c1c3cbcfa72e2842f1cb46270c3d18b),(8201,537461286,12,0x4f9e8c58780b042c083968f),(8201,37046,24,0x1029c9ab774c552711c978d0a9589c1a14e4db83864aad3ac0a09462c9b024c089097368d17a54cd2a743ce6a471147070d9aa96f96d24713d3e6dc1a39ae0a2389e1c29529b6c248e27469e9f3659a976a51e9c2a49c99227519316a052020a0488),(8201,38966,18,0x1026c3a345e953366c58a1ad489189a952871d0a346edf2da48e2376e9d4c2a511c451a952e7dc1c746cd28146286b4a88e27a70a3d2ae4c19221e847a15ebbd3e55b1628a050630ccbb3228c3933b421dda1629d7b0fb892389d1e347cdb42cd4b9c28543b3264569d52654181222448b356e698b8ae2385581432c088a5a744b03080410),(8201,561206,31,0x136043972255d7070d393260dd5aac0a11df1549c5be2fab8b7c6b5711b3366b6ca2716f9564e26048d1b60618992256eddab59812235ad3f36f8d1e604981128e0c1c6e5938632dca97141e4596044c2932acdab142c84bbb62850a175f712471352ed0b1528488be3c6901038a0c29326d40a522c4099326c51a9e6aa2388a11308083d38f4aa30e2c43d32b449d),(8201,39206,23,0x10e044a6c093022c0c1421428d0a342eb73ed4e986870a94324a950a5429de98ec2e850e6e7cdb43861b1e3450b5d9b7685d7dc491c5b6a92388f71aa48e234d0b1f726ca393070499a9acc88988b6a8e1d69491c465b1628b449da95aed0a52344c4e449832dcf9e38dcb3528d4e952445010089c307a166cad1276d5a8951b160cc0a383878c77c658e27060d19401083336cc933228c393),(8201,561446,7,0x1364cba1525daf316cac47b8cb153171962562cb198ec49830e2ce8f1a60485147a7100420e4c3922f4abd3e6cc9d814285dbb777551271372e7ce157264898bb75a1c2b76ed6a141f4911f1127c69c9b22f0c1ead435712471119691585f48e2b10e14e48b936e0d18254286daa48e22445f1a7e6de183c5cf9cbb5ab58ddf487c4e8d9af37487c46091e6e5cfb43854cdd6871a152c903140912ad4ad5b171527162ae132c08b03048f1cbbbe8a9388e62ae16244ca61c58aa72e1acddab5aec67c38f9e4e18bb42c72e5dadbe322b883372e7cf342cd0e156048cb022c0c14401082d3a2518b),(8201,626726,21,0x4d810e54a912eb4c7612ce893a3c6cc1a1d5ab5dbb5b448a1313a3448c9c6e7cf179951c4c4dcb96bb76b56dd2287c4e8d123cdcb9f32d0e342c50556955ae5522b112149871e4c593974850307bb76cd9d1f711c529f0e7c68f11685158a461cc2b367ce29322c259bb0eed9ddf711c529f0e7c68f116e5cfa8141d004386d499506148b10264c9bd7af54761caac372fba3661b176c50906542871a2d123b52e52a792283622962d79936c6236632baa1b13e1c6ac2830a8d0a6c49b176c50b063c8c3a008f4fbd382c42d12f4c9d),(8201,536875190,11,0x53a7026dbb7552c9189c18326979f5e3958a1ea448860409119aac7ab126d193),(8201,536877110,7,0x136053a7229d8b15ba7122b11ed2670ac458e197468db028293866060b92a722b4fa733689389c993639b9f6e54b3028293866060bb02444850a162c50b74f5470b52a5cff35388e27478d9438a051a24a4c91506101010269d7a75e9c0a1336aa389c993179a1c6c78a086040895245978e4e18daf3e9cbad123d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p27 : b27.all test = true := by decide +kernel
def b28 : List Entry := [(8201,537399350,7,0x4b97027cb9f62c5ac5c48ac5a62e1588b302849f1e38e4899b1f64e1388e3a24eccba3c6a86ca2713932e8d183e6c7105020509932e4cba14285eb9b48ac479d1a24508a70c9cbaf3e6ccaf1ca0c0a404042d123d18b),(8201,536875430,10,0x10e5cb5a247d0ad572c552b1152d6ab143615c38358f32c4ac465a1c6854b1e6060a499eecfad1e25d997460d2008ccb906649991364e6ab12ac78b),(8201,536940710,9,0x10e5cf9762860a27118502053b34cc8bb32ccb9f364edc8b74e9d39d53e89d8873a3c488973e60d2932acda326ac529102d68f),(8201,536877350,27,0x10e6c0894d8126044a53a6c09114e5c3109f3a9f28923e272648bf2e78fd1a0e4c19e66449c4e4c911d3e9d3e52449c498b1272648a72e7d30e0c80804135e9d7a702836aa22627264c342811810245978e4e188954e5d79f5a247878f1e859ad572c5b57164ae135be58ab88f952cc0a18af5f2c69571152cecf99401083324cc8865a247b32e8c393),(8201,537399590,6,0x439f363cfb5dd4f9d88d5ab5b54c25898102461f1a3d6bba9f3b11a6c78b2932acd9f2eac5091d6addab54bc90d89b166040918327af5fcaa9dac4d89172d5ea9d71b117a195d50d8900420d8a3624d8b963c6979f566d58a562578e1e2e7cb9702b566048a272eb8f262c405094c10723169c787),(8201,536942630,23,0x439b0274e9f4e9ea9225622445f9b6e55b963e78548b162670a13152d6648ac449a156858a1c322adccdb04e2374dc91726cc98ad3247098b59923b15e6871b9f2a5095f99b389c531d869ba24e488a7260cb72a6db9f2d5a648e1313a14e8c12d665d4c54e9ba246da912a51f1c7c7df163c68704893ad5ab1b5491d89b167c7ce1e2551d87ca943b1362cf8e3e3e78d0e526540a5060a2008204a70c9c787b56ad409f271b992b1195a247c75c3d7061c114081460f4f8f367d6ef5c9fc451f1e6e547096e5831fb3de58b388cad123cd3324cc8b3368c393),(8201,537464870,11,0x1360479f1e7c8b56984b0927c70f7753e7627c78d18526559b3e5d316485072b14182291026446af7ebe572a3626c48ab62878b59b766a9d11b111346276481b15aba99c6c479c1a3064baf3eacd865e3900410ac52b123d187),(8201,536907926,27,0x10e6c8a14286a8902e26a54a12234a8f29222e2add7292388f72c248e2d1c491c473ae524711e2cd4bb528548d1a14da972855c91324a852a1ad488b89a9528e8f1622e0cba2468c20202158a0aac48ba126ae32aa4e2915caa958853b34e4c192accbad0a2500820cc933228c593),(8201,536909846,7,0x4d814e9c8ab4db5522b13a346db9f6e58ab028293866060b92a722b5399b449c4e4c9b6e7db952cc0a0a4e198182ec09112142858b1429d4a248e26c58bf35388e27478dd3e6a951c46da972a50e28146892932454184040409a75e9c0af4e84cda48e27469c9931accfa389b1e286cf8860409164e188a52a9cbad1215193),(8201,537432086,24,0x1024c99b22d798b22e2ad5b19d91b1062fa658b388b153cacdb834291870ae0e0b33561c7b51f2c551b169962ae22c19c1c34acd9756285e32aa4e2462c3c39544aa958853834e4db8381d48b325568512c0a3024c08909b2e8d0b31e857486c2fa470d88775b243623c7dd1a6c5890636d4b942b528248e18ee2488b89b1e0daa488b88b9624e0d1cd54445c5aa258b8b9d511711b7879c1a38523d0a8e2488d8aba43617c38f9e7068e5ae52446c552489d8871bbf53e89788fba36e0e1a6c78b120cd4bb528548dab5e5291788f12a142f79d529623cecf9424e489b7071c1a328c38b50282a020a0488),(8201,537497606,24,0x409b0e3c58f6a55bb4c258493e387c71ead7b47121b11ca9848ec553891d88e0e2595cc0d8b4cae1b11cf32a98c4f8e0e7448f1a957b4cb0b62471b9f6c78d261c58b95485159b526558a0c2e54b95ccc71388739326cd50c144e2b78d0f958b1ba82b16344c5621c79c913ee4d99ad9513138b2c689b13922e0e192ce893a3ce8d9a1556b4aa2554ac42930e3c5539748513160c8c587130e4498f1ab54acba58493e3e70f2a343ad5ed1c48ac47266123b14ce247623838965730562d32b8ac473cca66313e3839b123d7bbcb0ba247dc1c5439d1e3458ba52a90a2b36645240c2d6894a1c2849b2e346891ed3624d8f17285875ab766d248963626c589113e7af5ebd69f7121b1362ed8a123e70b5cf30362a973cd8d8ab24361247de6d71b13f3e5ca9c798506c4f0e14cae185c595cc0d8b4cae1b11c2ad89362ed8a163d6aa48e1b15491c2e2a9848ec553891d88e156c5db142c4aa54fea6c6c4f8f9539230a0d89e1c2953ca9b6313e3ed8b957c71b142c7871bb56bca522f1123d7bff31a71392279d9f36e0e190d663547611d52258d8aa44e2f10e0de5489788f11bd7b2ab0ba245873b3ee8f1b7071c19348c38b50282a008a0488),(268435465,17830038,11,0x14e9c0a76f0a912312a146b0a5223161552462356f0a594b13d3a7d51a1466ddbc2a691c4f8f1f34a05293224b88604091191366cea8e205c439e1e0a7674ea4d206c419e1d3d7d54918870d563d01010ac52b126d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p28 : b28.all test = true := by decide +kernel
def b29 : List Entry := [(268435465,17831958,23,0x43a166cdac9a409c469e1e3a26d5ac5940ac4f0e9e15de58a188d19666d00820cc933224e6cd9d028d3726cceb31c4e22334a71388a90a354c89d888d534a7622a80828142073c3c24ece9d02addbe534ac47c8df79b34ac4e8d1b6e7db962a42edf4ca6e23f29b84aa020a048814f0e9ebe694dc57cd29d89e1e7a7de953a386a71e9c3270a8c987),(268435465,537923734,8,0x5ca162843b1552c9189d1b5428d29122d993246489e974695ae70491c46c938344519316a053832a04bc3c61010),(268435465,537925654,24,0x17af5e8f1e1dab4ccd925c289861f33eb1d893065e3c3c36e4db872e7cb0e80e08381069e1e),(268435465,537923974,4,0x162e50b1421d3daa5d2c4e853e3e5c5b32644cba36f8b123c6af5ebd4ad506644d93877cc91d8978f17bccfad89997666c9923e983161d0edcb972e856c9f589c45999722e890a123cf93a34edd3c2a491c585532389b062ce85173e488a3262e843a54ef4cb227624c1872b1eecf972c2d99322e891b7064d3c3c61010),(268435465,537925894,23,0x10e859b5962ca188d19b4f0f3834e0c98666d00420cc933224e250a162c5c9ce853e1cd8b1e34649119d4a648e13112a3322709888b72adcf961cf0f184e3d010089c3270a8c987),(268435465,538448134,15,0x10ed5c816675eeea446c51e2b72a5cb2f1a9029f0d7ef553227624c18b175e7c71108e0cb82060d5ab3dd54b388cbe1c69e183cac52b12acd8b8972c5096e853a3649f1f7c59f0e347ab5ede6584c47ef5f996384c4e851b34bcf8e2cf0f184e5d010089c3270a8c587),(268435465,1610616982,8,0x142858a10ec52d324625429d9b34a448b664c91922528549742df5ca48e236e0d12464c5a814548b832a04bc2861010),(268435465,1610618902,16,0x172c48a7632c5a6713b3669a1626c090932d0ab022529d9b56df4ca271546e59b952e7c509ab5b2c56571162accb9b461dc1a26c093832c08b02861008),(268435465,1611141142,8,0x142c50b1425cb746c552d32462766d50a172dc9b502948b1248d1132528549742a47b7bbe92388fab363e3b60cd4297461cb1270685a814548b832a04bc2861010),(268435465,1610682502,27,0x10ead5815a450617106b3625ff9342e21eecfa814684dacb1645c4a048a7668c9610902057860a56cb1595c45ab40b3632c5a1b12814684da97fe2c8d887bb3ea048a7668cbc302033408d0b142acc93322ccb939172a44a9129d3eb9491c4488d36c49a912e18b052ae0d383262c59af52e89188bd76859a972aecf91356abd2ba44622f5da156c5cb3b3e49d9a32f0c14563d00410ac52b128c98b),(268435465,1611206662,15,0x439172dc48975a30b8832f1c1578d3ee0d383262cdaa5a648c468cbc305159b401042b14ac48b8956b4ab2a2622c56bc89175a5138852f1c2578d3ef0c342cd0a944e5d008089c3270a8c587),(105,38550,17,0x1021d2a14db17285a2d4aad8b96aeba892388bb62c506d6a14fae524713a34e4c9b3059a976a50a9217428568b56df39288e27070d393274696665da9528ccda316619922622b53b5734c9c6b11c34d8f352a5eab32ec4a934c38b3028c09303080410),(105,136854,15,0x10e2c6a10285ebae0c9a6c79a9d6870c0829be991f89a144020840a17adb83271b1e666d91a3021b1464409372e5ab566648bae3c98b0e2b56ac6acb8f0e6c58a33245d69d4a54693a74e345beb8f353abcf955e347362c5c92b368c98b),(105,8394390,15,0x438b1a8699627e268508506c519102541a946241992225ab56bf66840c5f652c4e0d083064fb53accdb0205199124b8f262c38ad5ab0285bbae0e1aa569b1e2ce0d19302181028cc933364569d4a54693a74e045a16eeb8386aa5c6c78b3838e0d196a74c3528563555a75b142c94aaf1c3443020488ab368c98b),(105,16782998,15,0x438b1a8506c5096f9627e264488506a5199262408b72e5ab566648bae3c98b0e2b56ab32e4569d4a54693a74e0535d2448c4d8b352a5c43020488ab368c98b),(105,134223510,23,0x458d0e8deba25e2234eab0284ab3028c0911402082f1e2ead0ab5bff175313c38fcf9e2841992462d68f3acc8931d3aab628b4e8f6c7930e2c366d08d5971e1d4db126e4cb201041a946a447b53a94695),(105,394902,29,0x116b40a13273c3c7140c3022643a73e73f3c7d58f362e7e969e6621e8c59318804104c38b352ed4a159d02454acf0f1c6050c10a90e5d7bec50ec4fcf1f665cd93af7d8ba988ba3262ca2020213161cb47ad1894a8d),(105,1181334,14,0x56ad0e045b1748ec4bc7ac18366cd5c3c6353a9469511222cd6a74adc5a7561c1ab878c6061008202d9932e4a6c0915a953746cd4b666d18b265d81230421cbacccbb3246c9d2af7d8ba588b92464c5a020212951ab87ae1879316),(105,16909974,14,0x15ab56c17512c4d4ab3265d810284a6d5ab76fc3bec5cdc42d99336725dea1a5e216fcdbe387cb94af53cd5753114a95a1df62e9627c685b3264883c2870bd4af2d18b7e6c9947a71f973e752951ab87ae1879316),(105,537003670,30,0x469b0245660498143042a4397599976648d93bec50dc42ca2020212951ab87ae183a853abbe992b88a936c5d00820d8a362498716),(105,1073874582,29,0x116b40a1326d0eb9d0fc4e0d383249e9f1e7140c3022653874e7d87665e9c3eac79b16c0c12d3258cc4c891318804104c38b352ed4a159d0245660498143042a4397599976648d93bec50ec42ca2020213161cb47ad1894a8d)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p29 : b29.all test = true := by decide +kernel
def b30 : List Entry := [(105,9438870,12,0x1022c69f369ce6c789352275193170f2c4f3313224c4893a74d81222acda3262c7969b5ac5e7a7ccd8874f01028180c08141831bb3e6c5b22669e9938c0c125c79a913a98b2e1e38ad5872d99b274ec5d767cd52b13a808301814100c1831bb3e78e261c59d9a326d19316c0c30244569d5a3d2951a42850871634e6c78b2d1eb070d9b1acdab9c38d3388e1a6c78cab365970e1ed4ea51a545b326488a83080808),(105,17827478,11,0x14e9c0a782e92389b166a54b8860409119b166d36a5da913a5464eab5634e6c78b1722b4e8caf7eed5a59deba58893b3444c9ebd638b9d88e7fe5ebe2fefb17c470f2d18768f37ae8e222eccbf3cfce9f2e98b0e4a546ab1e6d193),(105,135267990,15,0x116343813684e6c78935227685066488a8303046f8d67e262448372e4e9cda702e5fddf711c5bbee3388c9f38d8f2830218102431a9d2336ed36c49a913831b1e6e7da9d2e8c98b2d36b352e7570c5c793161c56ad5871a7363c5978e16cc99722b462d3a94a8d),(105,537921174,11,0x14e9d3d57491c4d4ab62c5d8102446746a6d8bb62458f56ad7af50717491c4468c8c040a06010a05060c69468c4020ab02240e3b32e8c1abd62c201043ae6f4b11838eccbb347cb929b5ffbd73713f3e5d2951ab861e4c5872b1e6d193),(105,150996630,13,0x156ad5a4ba89238893326d8b176040a119d5ab565d448ec4cc9b02048b94a95fff1753117af56b3324449bf2e7ca55a956b3024448177a7de1438793161cb47ad1875295),(105,553649814,14,0x56ad02b515d4491c4459936a54b886040a129b02a55acc0911394eacb666d18b2e4d8126044a10a962869188a2020212951ab87ae1879316),(105,1610614422,17,0x1021d0a15d7512471176c59a95284a9d3a8ba892388a362cd4a97253675889c6e21c3558f7264da818605d097422d6b7ce4d2388d5bf377d4c47dc1c7068ca61c599971ad4a941ea062316ccd986648988915a9c5874ec739348e23563fd1c5f13b3e71d9a326c5ad1e35a952f5599762549a61c59814604862010c0c10),(105,151126678,14,0x56ad5b05d44b13326d4a976040a1291365d9516462163570f10b862e1479316),(105,1090650774,27,0x10eb45ab3968c5a3ce8d9f4204d95be4d1f88d2814304353a5325903f13428407a51a5530e2cccbb3244e7459b59a946a5ce95af22055a57d4d2f88d30245082d3a32a5ce2312c1820ba52a353161cac7ab148c98b),(105,151257750,13,0x156ad5c17511c4cc9b62c5d8102846756ad7af737b4a6234f4c9fbdcd8d2f88d3d32f4f9c2e5244bb2a2c8c42c42e14793161cb47ad1875295),(105,553910934,30,0x11aac3a73958a563cd8b9f4204b99be8e1f88e281828433364715503f13122407a3164d28d2ad8bb6285a44b9b6546918868b5c3d01010b862e1498b0e),(105,1610875542,24,0x102ac3a722753eb960cc5ce8daf8bae74bf11f39e7351989c1c35e7589989c1c7068c974c5872b1e3158a362eb46972d70f14ccd8e2fa62b2b89b972c8c5934a34ab028c08909d0e5cba157ae58531736367e2eb9decc47ce79cd4a627070d79d62a627071c1a3294695665ca33223cd939b169d36a5c8ab36547d951c6e25e3c6a3262d3161ca06281480808),(105,687866518,14,0x15ab56a2ba8923888b52acc9976040a12912e6d46964621a2d70f10b862e1479316),(105,1224737430,13,0x156ad5a4ba8923889362ccc9976040a119d52a55acc09112072058a1c46287e756298951a26a858a114eac8ffc5d4c5e737a989e993e8c58a4020b936049811215ffe6c5f13d325de9f38513161cb47ad1875295),(105,1761607830,8,0x4b9b2e1c6a141b142543ae512b1739348e235d52c958b2a5a6711a32ccb9466488964a549ae1c3c6a8182a6cd8b1a8506c50950eb9491c5cd4d2388d754b2962aa9699c468cb52e49a942258aae1c3c6519d5528918874e5a3d60e18452951b3958f503150e148c98b9d2e1c5a143ae52271735344e235d62ca58b1a9a6711a32ccb942541a94664889526b468f9aac7a91a2d3161ca06281425010),(32790,10729,10,0x13e74ca4f8b3e3470f41a551895274a954fb8590c4e0c1c7c78d313259895624c811a1469d26e58b95ab51b962fbaa9a189b972a4c8212225214187e944a4d08142cbcfae3ca8d2e1839112),(32790,2147486185,12,0x152a54833e12e143968d12c89166244a909eb072c1a71214),(32790,26857,17,0x42912644aa8c4aa42868c312064644af9e0b9188bd7b59e179188db234d8f1f6c5cb57b39e179188db132d4e9f6a5da162b5eceb85e4623ac4cb3367d997645989526c0814a95189520b0e24283041293498936240cd2a4c499054684222429089),(32790,76009,10,0x13e6449d4a6343858f2a3450441934a953a9f7bdad88e3f3af8f17766cd16625589332468d3a4dcb172b56a372c5f7a154f1372e549a122260d2a8b0e312a4d51a22a0488485061f894a634385951a28a842e1839112),(32790,534761,28,0x44a34a44eaf858b9188baf3e384221449a1642248b42ad0814953e0c9a8c4ab120648d0ab55f973bed0aa189e9d2a41091127d11214b042428b070c),(32790,4204777,8,0x10614e895efb53a573c1723117beccdb32e4d79f6040a0e955161c6440d2428b070c254a931264151a444950e14468d185128b42a5150e5030532244c8293284889),(32790,33564905,18,0x4a9512f5e6858e58a2d0ab226c0890db0798c4c0818b5b58d9188db420f0c1c6c58f14583042f3e3a8d49d5f6cf05f1175e7c724185191622c89b2206910a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p30 : b30.all test = true := by decide +kernel
def b31 : List Entry := [(32790,67119337,28,0x44a34a44ec2ca88c4384221449a1642248b42ad0814953eb4193498936240c91fa858ac424b567e5df163c7d11214b042428b070c),(32790,2147494121,26,0x10a64193498936240c91a14207938a840f331714207e23866840f271383260821222521418a842a1c2a8d49d230bea231081c90614645908922c89b22088512),(32790,2147551465,12,0x4f85525546458d2c105561c24b850e83524d46254cac105961c22b072d1235214),(32790,2148010217,12,0x54a9067c2a8c8b125c296081cb46896244a909eb072c1a71214),(32790,2149583081,12,0x54a90a7c192c4c915a256081ab870a6448b109eb072c1a71214),(32790,2181040361,12,0x152a54853e0ad123570e14c89166244a909eb072c1a71214),(32790,2415921385,12,0x4f852aa3220c8b2e3c6960824b850e8326a3120c4aad3a6560822b072d1235214),(32790,26985,22,0x10a250a55189526460d1a73db9f6e1cb95ab3db9f6e1cbacaa68626e5ca93134aa7dc2c8627c79c183869895624c890194a951b1675c1d6311d746cc31328449168549b4389061a6840a0aa352c5bcf06d8c46cc313256bd75e7c3b62ed0a9442248b226c88323488512),(32790,2147494249,7,0x13a14a9d5191048519163c6890c89329342cd081c290695462549d2a553ee164313e3ce0c1c34c4c9662558932046851a749b962e56ad46e58baa9a03e26e5ca9320848894850622242978e),(32790,92265,8,0x418512bedae64622f5ebaf3e1db172d5ebaf3e1da976858ad7aebcf87665d9166254994a952c5bb9d66db188f739b6c623a6cc3234c4c96624caac3890a0c254a944b176d79abac623dceaeb188d9d30d0e14a8b0e2428318992cc4a93546911214468d18512c5eb3e6cf3188ef5b3cc623678c343852a2c3890a0c6469916251292a34d0b14444940c14549a93284889),(32790,551017,28,0x44a34a457c2c207c41f5c2c231171088512685908922d0ab420520c9a8c4ab120648c295519166440d12a152ad5a37dc9b7a7de1e32f0c1d2e5ab56a57dd1b7c7de1d34f0c1e2f42caa18b4a27431370e5cb15208890a42444ac1090a0c),(32790,33581161,26,0x4289329342cd081c2906854a5518952670c54a5f70b2189f1e2ce0c1c625589320468508184e2e28409c472840c271383860821222521418a840aa3524615524621090614645908922c89b22088512),(32790,2147510377,8,0x418512be782e4622f5f0bc81f1076c5cb57c2f207c41da976858ad7c2f207c41d997645989526c0814a95189520b0e242830952a4c4990546911214468d185662516854a1b54694185030532244c8293284889),(32790,2147559529,7,0x13a542955161c6458d24284840c991294c6870b2a3450441934a954fb8587c5df0d2d8bee335b11b2ef8f383070d16625589332468d3a4dcb172b56a372c5e85531f1372e549a122260d2a8b0e312a4d51a22a04884850622242978e),(32790,2148018281,28,0x44a34a748af64eb9188baf0e207221449a1642248b42ad08149f2a0c9a8c4ab120648d0a10289c56686d02711b356aea102b11ead950b2188b717508623c68cd08144e27069c193041091128890a58203a428b070c),(32790,2151688297,8,0x41853a257b39e0d9188db132d4e95c275c8c45eceb83a4623ac4cb336ccbb12a4d81028bc38e9f3a5545871214644d91034783ac1c3094fa54989320a8d22241d50e14468d185128b42a5150e5030532244c8293284889),(32790,2181048425,10,0x52a54a24f593407c4dcb875c386342859891264264fa952a2a8183e26e5d8912a58850adf70b2188b56a551b95265df163c42950a5518952644b3a3ce0818381d21418a842a1c69112),(32790,2214602857,28,0x1127ca832693126c48192342840a271714205623342051389c193041091128890a58203ac1c328d29d230b2a231081c88512685908922d0ab42090614),(16777238,33620457,26,0x5cb890a0c84e893a1479c1c),(16777238,100663785,12,0x152a41b95215cbad40cc4b871e14c89165a34e896244a90a1424d49b52fdfe000660600e60006c66cbfbbacae26e5cfbc3c598931ef0e9558385ac1a8852112488b82071214),(16777238,369098985,9,0x58910a54aa35e9d600da0012c8005a12c6fce9e367efdaeae5e23bddea978bbbed2f11d3f9b6bab8ad75b5f11df73bd5c4fce9f365e9dfc85a00120000da12c67571e5e7cbab363d9162ac898e52345a4284864499328d7ab580398001b8001981b1bf3678e9fbfababa788ef77a66e2ef5bd3c474fd6dae6e2add6d7c477dbeb3713f3a7cd97ab7f819800180003981b19b5c7979f2eb4e8f68589b42a3869440c289c53fea102711f5c7970f1d3fda102b11f5a7568f58386a428329ccee84ccc4a870c52349ab362d112144214495468cb9f340002f052a0f000531bf3c74fb32e6efdaea67e23bdeeaa78bbded4f11d3f5b6a9f8ab75b3f11df77ad5c4fce9f377ea000f05002f0005319e6a7599b6e7cb8f2ac8b135234729165093820a06281421091),(16777238,33622377,26,0x5cb890a0c84e853a2479c1c),(16777238,268503401,27,0x5884e893a146a0b922e4499),(16777238,100665705,12,0x50a152a4da97fef565711f9cfc2dc3b73e5de1e2c3de1d624caa214b072112b069c2446a54b9720c240c289c4b870a644968d12c489e3a58ab83841214),(16777238,301992297,10,0x142852994a94eee9593c5deb4cf89b872e3dd1e2cc4aba364c6aa1c906211268a11b54a0d28969030a27155b9540ac45569d5a3c6ae1c7863428584b1224cdb83441112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p31 : b31.all test = true := by decide +kernel
def b32 : List Entry := [(16777238,100729193,28,0x112ad6af5e5f7c163e2161d99b442908926488ccbb366fdc4e4e25e1d0915e2c48f3e3af4e9def139589787444978b143cff161c6e2e2c9d7c4bc3af3e3c70d2ef0f3c3ad0b342a526ce9f3e9f7c263e2261d59b444909116284d4bb56afdc4e8e26e1d0896e4c8973e5af56adef13a589b874429b93245cff1a2cae2e349cfc4dc3b73e5cb151ef0f3c3ab072c1a90a0c),(16777238,2181103977,30,0x5888f0a3c187213a24e851a),(16777238,101187945,16,0x44a906e54cb1b50c4c89165a34e896244a8c830a64cb972beaf3abe22f5c0398001b8001981b1bf361df973e79a165a3ceb42a3948b1a284b024c08a41851c1c),(16777238,302514537,18,0x162a4ebf7efbaba87626a54e8f2f2fb3b08b97f767138978d12bc58f3e3920c28e8f3a36c8b1a950625a9552d4fc5e6c7c41c834a824b2001684b1aa3e10efcebf2e7cd95645970f1c786291a245b022c8d30284110a),(16777238,369099113,16,0x10614440c289c53f84091f1075c3c74fe10287c41d68f58386cfe10307c41d58f543948d16328d7ab5eb77c263e27e6cf1f3a1e64fef84c9c47f8ad32710f1d7efed5bc9e23c3fdef84f11fe35753c5df1aa788fad1e746cc9f3db873fc56d9389f9f1e3b8adb371715b6562e2cadbc4387fbc566e27e3cfeb5bade27e7ce8d373150e523559b165da1626d0aa41850544a35e9d7adef0a8f89f9d3c7cd87953e7b73e1eddb5b64e237f7169388fae3c3d60d1d7efed6bcae23c3fdef85711fe2d74bc5c5ae998b8b6a7710e1fdf169789f8f3e767cf6e1cff19d4de2e33a95c4fce9f1cac79b52345976458ab2263110a60509098512957a75eafdc2c3e27e78e9f361e4cf9edcf87b7756d9588dfbc5c5623eb4e8f58386dfbfadcead88e8ffbbe16c47f8b9e2f17173c662e2ea5ec4347f7c5c5e27e3cf9e9f3db873fc674b78b8ce93713f3a7c6ab1e6d50e165cb312ac498c14844b028c0911),(16777238,2248147305,12,0x152a5ca9720c279d40cc4b870a5a3449e6448b1d6244a90a142a549b27ef565717b9ce7e26e1cba2142c7ac1cf0f2112b06bc3a598932a488b82071214),(16777238,369100905,12,0x1620c240c289c55a8590271165c7970f1c2a551af5abdea923e20eb879e3f3efdae923e23b9b648f88d879d73c9c57f2168004882834a4b19dced6c9c46c3ae3c3fd9d52715b39c4e27e78edb3aa4e27e747b70e7cbb22c559131c88512ab2bda152b10a2ab4ead1eb070d130a4d2af56bdeb143e20eb479d3f3efeae943e23b9b650f88d879d73cac57ea0f000510302d25319ecee6cac46c3ad3a3fd9cd2b16b3ac5627e78efb74e5625a747b70e7cbb12a59893583868a42258122242850a9527cd9d3c0003981b8198001b1bf36d4b873c74fd7bf6ba78f88ee6d9e3e2361fef565717bddcae27e6cf7dddab627e6df9e3a7e73f0b70edcf971e598932ab072c1a8852112488b82021214),(16777238,2516582505,8,0x4185125cda4d2c8c4345cbef02c8c42f3c1b23133266f3c11231352acc9971e524d4a93fb9cf2f1673b67e237ee739f89a9d2e3e6eee963e23bdee58f8b7cdb1f11b1edcb872cc499558385ac1a90a0c25124d2a53fb9d33f1573b67e237deb39f8999b2e3e5eed9a3e237dee98f8b7adb1f11b1edcb872cc4a9354386aa165111250305118512551a33fb9d33f1573b67e237ded39f8999b2e3e5eed9c3e237dee98f8b7adb1f11b1edcb876458a931ca46a9165092122a06281425c10),(134217750,34081001,30,0x5b950aa4cdaf38dc43520c28f8e3e2c4875299537b9657115485063e38f8716444853f3afcbbf1e7e13a24e851a),(134217750,2148010217,24,0x5b84e893a146a0b922e4499),(134217750,100665577,12,0x152a54a6b2a9a189b9726c89166244a90932a8508144e22088921222960e12b06ac1071214),(134217750,2181040361,12,0x152a54a6b2a9a189b9726c89166244a90932a853a10289c4ecd1320848a2242960e12b06ac1071214),(134217750,2248147177,12,0x152a41a94d6553431372e4d9122c258912a424ca9f41e513887ab162960e12b06ac1071214),(134217750,34081129,10,0x5aa54a25ab7730b1589e1c5c39f973e786342858818bf7af44e2e58fc4b068c6850e161eecfba3ca873a3069112),(134217750,2148010345,24,0x5b84e893a146a0b922e4499),(134217750,100665705,12,0x54a9529acaa68626e5c9b224598912a427cfa74e6d4a8c8b107a54ea112488d46e59b957e74b87764cfdbbf7eedcf2a7e26e598912a5cf5fbd6bab1f89b956448b177878e93ab5bef56571162afcbbf3cfce9f1eb072c1a71214),(134217750,2181040489,10,0x14a95aa56a23cc205625c39e1c1879a142c61891204e9d2a573ee164311c6850b3a3ca873a30408bb2669112),(134217750,101187945,20,0x4c997efdba4e34bc4a8529122cf1d972e8d26858adcaafcb9eacfcbbf3c75a166854822248488a12ec59fb6bc5af3e3c70da34a5d7c17491c45dd9f16885211249a1622d0ab4207120c),(134217750,2181562729,10,0x16e0d2b512a5a7878e312aac7aa1c3181430408ab122e644a4d0b342050e5ca15b8c9643116207121418e8c3a3ca872a1669112),(134217750,2248147305,12,0x152a54a6b2a9a189b9726c89166244a909f3e0cd9d4a97ceac3e22cc4a90444853c3c748d185469ced9e547c4f0e9e6458b9524410915628487764c5c99559e51388509830aa54fbd595c5ef172b89e183df716ad89e187878efb9ce7e26e1db1e6a74b962b519166254812764c8ab14ac48b1eb072c1a71214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p32 : b32.all test = true := by decide +kernel
def b33 : List Entry := [(134217750,34089065,12,0x152a5485071a1027128102453224598912a4255ab4f0c1ead438c96431107460b3a3c6911214b072c1071214),(134217750,67643497,29,0x5b8326ccebea388c4b060e9ca062a1c28c082346cd1a992caa1899122cd0a1030f4e1542444bf3cfcbbf1e7e0b922e4499),(134217750,2148018281,24,0x5b84e893a146a0b922e4499),(134217750,100673641,12,0x152a41a94d6553431372e4d9122c258912a42541a14aa312a4cc52a76fef562b13f3af8f1f2e59895624c811a142051388821222511214b072c1071214),(134217750,2181048425,12,0x54a9529acaa68626e5c9b224598912a4255ab4f0f18a15bee1643116747883a306911214b072c1071214),(134217750,2214602857,9,0x1468d9a36623ac204e25021e1c1875a142a61912204e9d1912aa322cb0e0e485062214a4439304093b2665091),(134217750,101189737,12,0x54a9520c2cb1a10c4a040a12c89166244a90932a8508144e22088921222960e12b06ac1071214),(134217750,302516329,10,0x16a952b56e25d430562502063e1c7cf342858818997ef50cae590c4412142c3dd9f747862a1ca843a3069112),(134217750,2181564521,10,0x52a512d5aba86cac4b87281078c0c6850b109942b7792c8622c41d1e746121418a872a1069112),(134217750,2416445545,24,0x5b84e893a146a0b922e4499),(134217750,102762601,12,0x152a42a7072c684312810249d3b771f9d7e78f97624c88a6448b10932a8508144e2208890a583909112b06ac1071214),(134217750,2183137385,10,0x14a95aa56a2634308625021e1c1879a142c61891204e9d29126e3a3c90a2c383462112a843a30408bb2669112),(134217750,2216691817,9,0x14e8ca9946a322c41214587060e523510a5220c92a366cc28931a1c2943a8138968d485062810299123a6083b324d091),(134217750,369100905,9,0x14e8d1a76e77b3aa7621cfc7b70efcf3f3a7cbb22cd0a1544288128532644bf7efedabcee26c59a952e78edf5c7969d1e5070da1c508138afad1eb4e8da18409c57d68f5a746982090a0c98a87291aa06081546fd4bf5efdaf3a3e25a347873c519163a55997644093b3e4d091),(134217750,2248149097,12,0x54a9529f796286226c89166244a90932a8508144e22088921222960e12b06ac1071214),(134217750,2449475689,30,0x16e152a56a23cc205625c394081861a146244816152aa4ab5b60f3188c084830a322cc8833223910a244e13a14e891a),(134217750,2248155241,12,0x152a54a6b2a9a189b9726c89166244a90952686ca27150a10289c4410912626941a54fee164317bc5c8627874f7ded0b627875e1e30ac7972cc4a9120ec9ab122d11214b072c1071214),(134217750,2516582505,11,0x4185224ca583868c89338c2a2310ee30a48c4366615304621d852c11886986040a4f9b39e74b1f11e3a1ea54e273c8c584ec1f88c71b903e2df0607c4603fb9ce7e26a75b872e58ad46459895606080f485160e5834608254a4cca54f89d7431513b0be231c5e80f8afa181f1180e5cb312a90a0c543958f1a415084448511854664aa34f89d7431513b0be231c5e80f8afa181f1180e5d9162aac78e48506291a4148824848ab1425d93),(24585,37110,24,0x1029c99572ae3438ae22a718145c7969d142518b26c093022425cd9d468bd2a669527c58d78c248e274689393245e1c3c7519340405a814a0488),(24585,39030,16,0x12245cb166ed6c9c589c4598932ac0a302444d5aab8b8a9588ab028c0892a74dd1b25c658b989912274dc9b60498932268c9c5c7969d14269d5ad962b2b88b15936569d132ad2e3c29c1a32ccd97461d81426c09302261008),(24585,561270,29,0x1264ceb161f1c356ebbe2cf4abf2e7fff1b6313f3e6ecf95225e222f8fba3669e1c308c39e404150a1622f489752bd33aea622e8c39440405885c28f3d3ef4e3d2a65689),(24585,39270,28,0x4d9d7eedebf4dd12664dc913668c97814285086e2248989c990e619932446edeef87dcc4e0c3b3669a1632d0a940952ac36e1db932e5ab3ee2cae22d0db876e4cb95ab4e791f731230eccd932ed0b3024d0ab022c0c14401081f1576ed080d0214e31715c4e0c342880210b6e4db126c48113255f1f7c5970a7c68f09af5d187270e8dbff56d1c46c887b2ccdb3224cbbd3ef4aad12f4c9d),(24585,561510,28,0x136edd9d0f77c91f1372e1d58b14f8f1f2b0e75ebdbbe50f89b972c7eff7c3ee623fc56e0f8aede6e58a97767cdb8306854a7c6970a7c7cf07522cc89935ef4ebca8d0a2d52a200841f167850f17461de9f7a545ad12f4c9d),(24585,626790,29,0x49933acd8a8f8b3d2af0a3d3e70ddbaef8b3d2afcb9fffc6d8c4fcf9b7870c54f2a914c451f167c7df1c348c3a0087950a1622f489753ca645311440105885c28f3d3ef4e3d2a65689),(24585,39990,18,0x1021d3a75ebcda161f5124713ee248e238e8f1a28a0c293225e9d3e567753243e27468f260c58d919d4286aa248e26a54a119b53ad944b1147870ea812e8d186c58f270c5c3d08f3685e7871b1628b8f1d0c8c3b32ea049866449889166adcd31715c470ab028658115a744a010c0c10),(24585,562230,8,0x4d87265d07245c9836643ce8d1e83628d893e3e5cb1ebd7ac5eb35355112f1147a548bb3668c3d3258fdeaf41b126c50bbd2af4c967a7ce2e3c1918716761d0bb42c59bb5bee2389f1e3e6da973850a915a7549950603a91625010),(24585,627750,22,0x13aec681125ffe363e236d8b94462c407931e47fe3026230d8a17461c5a010116893af8fbe38f8d1e810e6d4bcf4f95af79c697231383069b127a64bbd3ef4a9caf79f6942f13b3669e9c3f79e9f6870ab624d8b943aa448b10b8f260e98206)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p33 : b33.all test = true := by decide +kernel
def b34 : List Entry := [(24585,1074303030,24,0x13a05687364f9962b627070c9d56245c9ca8996c42518b0e59814604981120a040a8722059566d499604569d20266d0a1b2890d89b16284a8788e16a54a78c248e2f2a44bc4e8d9a24e4c91a142a577a7db172c49c197a548bc2870ea020a0488172a5a8122118b0eb8506),(24585,1074303270,20,0x408d3a35d932fff32c713d3e6ccad1275a156870b2316283da87955235885cbca4689c596323588ca62cb4e89462c39a5c2833030c093022427439b1a3d0a1e6b84c116c48bb42ad0e163aac48b9b265d07261c9136f4abd3864eddbb5b77d21f1126e5cfb42c56eddab42875b245627068c122f41f712471393649c982264fb42cd0a9c5a744a3161d0101490304),(24585,1074368550,25,0x1365408762dda7dc48ac448fe35b85627244d9cb976ef7bbe3e26e5cfb42c54a55bbc3ee0988f97e34704c456ef7c3ee623ed0b342a50e5dbba56e0989a142a71d9f366ade343e5623f76ef78d0fe23e55c1c34e48b936603845c1852916a440991264408fff8c2f88ba30e11706546959b302c5549d0e5ffe36a625468da8301d50b152fca645310b5c28314401043d3ef4e3d2ab449d),(24585,1611239430,4,0x4d8f3aad5ad51c4911311c25fcc88989b9f2c44bcaa8e262adfca90989b9f245f49a5131162b56b577d2447c47c911b162ceae224e223956e1389d123670d58b5b38915889635b85627244d9ccb1699c5b62ca58896b9348e2db5491c4488e58d6be2767dd127244d9a334305138b2a172716543e4e23ee893a366b1a172b16343e5623f96342989c1c7448d3922e4d99305eaf93223e223ff994d89b9f6c48bb4385ab792a43e225ff98cb89b9f6a44bb438d0b15288c58a0f0e2c7912b2c5a5716d8aa96225ce4d238b9d924711222acd9a5264c174c58aa4282d70a4c1c309910e34791272c595b1758b296225ae4b238bad524711222acdaa3464c172c94aa4282c52d12943a40c15008),(2105353,537002678,8,0x50a15e5cbaf31f7122b15800e07040d030a000c6c8d843193d382c042024103014271b23613219d1e347178e3e3d40c148c5b3364ec5c9cd832814b07322631b1e34d0e166a5c9149b3274aa9427360c48b3c282cf3834725c3a15ed7336104050c090b080109c6657063d54cb1d8b4280c00001c381031867065d1e34d0e165e7d99728cc91336bc58e1ea05281861010),(2105353,537004598,22,0x5581366575e7d7871c3e3d09cd83363cb0712464c3ad1ea0c0c687043420521b726dc397),(2105353,537004838,20,0x57ae8c98780d08340859a97),(2105353,537527078,14,0x1361af16bc38f8152b565c783352ed0b3030c0914587082d1eb020c),(2105353,537922102,17,0x11e1c0af42bceb4f8d1e5e38fb336a053132619922cb4608624098fa74ebd79b0274e6c18f2814a0c2c1c2181018bc79f2c6c923261da97),(2105353,538444342,14,0x4d86bc5af0e3e055871e44fbde6550d8981234dcb2e3c7cc2e14185cf6e7d18b0e5ec3132c0c11587082d1eb040c),(2105353,537985702,11,0x53a6d48979b3e74aaf4e7360c48b3f2e20f3b347e02c08b040e562862b1e6d193),(2105353,537922342,7,0x136053a71a8d3bdff9b3388f373e6d61c6060c8e6e589270c5e9b024d4b91213a74fafe4c50f88b372e7cf2c382960e481820caebcfa72e3d193),(2105353,538444582,7,0x13e6cb9f5a67d61f1166e5cfae3cb830a581060e893abce996e66ca1311b7c68e0a2c7822d189c32f1cbcfa72e3d18b),(2105353,537987622,12,0x4f9f4e9d7a73a04e5028424081a7749143e214d833a3478916226db973e8c98780b022c103968f),(2105353,538509862,12,0x4f9e8c58780b022c103968f),(2105353,537925926,7,0x4da34e9d19f4ef7fb369623d51d85d0a7478d372c487373ee4c1936802270c5c857a75e9c04491c4c4e4ca60c11810365891f6a5c889aebcfa72e3d193),(2105353,538448166,9,0x438f1e8cf9f66d6554836234c09186e58fab363958a401083522a4c862e2e7cb9f2eaf2d944e2a1ce4f9389d1e20e8c3a2469c9922dcb8a3e6c723161d68f),(2105353,545788198,16,0x156254a96ad5acae70ac429f0e3c6f2730be3c698992cc091c6060311b16ad43b5e62f158bcc4a1f12e0cb878e3c1d58b3628cd68d1a7be3ebc78e462c39eb3661cf973f291f2711f5c7850e0eac59b5a3c4f19632623218d3438c093030d0b302251004),(2105353,545331238,25,0x1361d5811a35ee31a59c4e0c1affcc69c47979f6870b0ec699e4c4184469122f2f3eb8f34386050e6859008481821462449d3a75635e6871b1e2d7b679b4b13a3479a16085091b892245ba6e891a726cc0a402023528451935e393865e7c38f811e7d586c49914850706ab4e9d890e851a6871c983649a164818a48a762dbee245623e72e5f7dcc27ce3a3c6890a726dc986a508a3261d68f08a4409),(268443657,537923766,26,0x5c9f2284bb155291189193322dd0a24808085a247be3ef8b3e1c7a03820e0418),(268443657,537925686,26,0x1727c8a162aa592313a3665d0a24808085a247be3ef8b3e1c7a03820e0418),(268443657,538447926,24,0x5ebd7a6c0b52e86ca27138326d58b14c091050204af1e7cb0e80e08381069e1e),(268443657,537924006,9,0x4b9f3ee4b87cbe51389d1a7265997266cc3e3c7c70aa76edd3b1ce152388c302048d1f228c9ab36a4cab142d68f),(268443657,537989286,9,0x43973ec72fb04e25021e1e30ecd3322eccb32e7cd93916e75bbea7cec47c73c3c6949930ac52b368c9a9102d68f)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p34 : b34.all test = true := by decide +kernel
def b35 : List Entry := [(268443657,537925926,24,0x17af5e9b1df58e1f1260c1e1b726dc39712bc79f2c3a051a17ab47b2b448f461c31f665d916666c913874e9d2996444c4983162e6e9dbc1f491c4dcb271e7cbba36483d6bfde4fad88f96665d99b664899108e0cb82069e1e),(268443657,538448166,7,0x4b9f2e5cfb9cb651389c997468c3e3c7cd8a1c265de97fdcd9589d1a367979f4e5c52f1c9c32d123d18b),(268443657,537991206,26,0x5c9f2235d21e3624e1c32008216891ef8fbe2cf871e81267547122629f1e1d4f9c4e2666c9973e98b260e1875fa7950f93889ba247dd1b14b4789706423c3ce0418),(268443657,538513446,7,0x12e5cf973ee36c144e27265d1a30f8f1f363940814264cbb9265ff7365625e7dd1a3664f28309c32f1c2842d123d18b),(268443657,553654326,7,0x13605ca94e9b024467d6a7336aa588dbe34c08924e187373e5cacf7c7df0e2c7a9b022c09342cf0f142146e549ef8fbe1c58f4ee6a44ec439e1e2845499502901010269d7a77bfea66f13a34d8a1e5e393862458daf3eb44a72e3d193),(268443657,554176566,11,0x4d9f1e7daa9f68ec469f1e3eacda9321872b14a4409917aa508ed8bb60c49f1a2cf0a1e5e7d59b404178e10ac52b123d187),(268443657,553652646,11,0x53a74e054b8d8f16c17491c4d0ab42c5021760409119aac4ab1e6d193),(268443657,553717926,9,0x10e5cf973f9a1f2713e3c3940814cc8bb32ccb9f364eddb9d53ed1d8873e3c7cd2932acda326ac529102d68f),(268443657,554176806,20,0x5ebd7a6cb970eb564e5c33a241c51ba9f68ec4a852b362c4af1e7cd0e80d02342059e1e),(268443657,553719846,22,0x1727c48152e54f1b1156c5d387101a449b8f284c574c509883dc5610c6452010116891ef8fbe34f871e81361c68f7aa6b0aa14ccd9a5e7d9922e3abde91f686c4ecd9a5e38fb62ed8906277979f5e393860e3e747a289d848a3261e3b62e983861cb47a932a0509685443c3cd0214),(268443657,554242086,7,0x4b9312f2f3ebc73c3c510044e1840f972e7cfb902f5131c4e24819a157664d342c1140828f8f1f1c6c52d1e2518b),(268443657,1611141174,7,0x4b973e04b9f62c3b346686ca2713834e0c983e6c80e5020509932e849b12e83a246cd192880828302842d123d18b),(268443657,1610682534,19,0x12e5ad1e264c9972ee57ff1655c457fcb1671164010a3b3e3c53b34e0c08333ec72fb04e25020c3b34ecc9f5a3c4b324cc8b32e6d18b),(268443657,1611141414,4,0x50a9428548732ca8989b974c183c79e987068ec248898bfa911311afe9484c4e0d192ec2a9238aea954711aba9552c4e0d196c5c32f1cac52f3eacdab123d18716548922c62858b1423c38cbc70b1f2e5b93626baf3e9cbad123d18b0ed0a9132689342c9033c3051010),(268443657,1610684454,23,0x439b02e56a93e648e1310e6e7ca929f31c4898a9b922e4d991cdcfb72a58c58b1229d3db5491c4488d37449c913628d342a65e186858a0489627547611ca051a288022932a0c08129c3271e1e7c79f5247d41b1240851b951c19b963f66448ff164ac429c1a31fe34b388454ef5c59c451b956e58f995a247b324cc8b3368c393),(268443657,1611206694,7,0x12e5c09f2e7cce1c262a26384c462c587668cbc3050f9b4c18704502050993125c6932ffb9b2b17195cb627448d342abcf9b329cb965e3853c3051386401042d123d18b),(268443657,538022022,26,0x5c9122c438195c5098b2b8a1b1065a1423a244ccba36ac589151a6cb87fe570d8999226a4c9b522d40a1374840d8ae1b08a5a24286401043e2cf8fbe1c7a049872ede543e4e23ee890a95ce471389992664473a146c9d3a76e9f3abe8e2e657d1c454b9f2445193566d58a16b4289706423c3ce0418),(268443657,538023942,24,0x17af5ea74e1beb247624c18392371e3c0aa47cec4a05084810286461c9c36e1db932e7c71693023c38f16f373edcb15664599b2e4c353b74df489131126e593863e5e9d6996244c4593862ee893a146d1930e1168512e0cb81069e1e),(268443657,538546182,4,0x1361c7916a2c7bd79b963f7bba9f3b11f4c587172a69e1e566d49930ac5061722c58b995c5098abdd2aa5622a9cb867c59d127c7df0e746cf1a322a55ebd44c50988b1a152a638913138326a898e1310a1d793164c3833c3c6118b0e261c89126f5ebddccf9d88b1f1cf0f3834acd99149031816b44a50e15008),(268443657,1611239430,6,0x4db9021caab44aa9588a8a4c393970f1e2dac6e695c595cd23888e55347621c6b6b921b162aa4762d9244ec4447362c494992aac52b365d1871611408311604b8b631b951b173722362238d4a9d8b9a913b1111c694996858a9b5029397108c5874811e182826043b952a5bfee6c6c5fd4d9d8871bdee7c6c5bd4f9d887372e7d40a7064b157068c58b54c89118895aa64652c44959b1466cd32324623322240b89a9522a851ad67905c4d4a977860a0b4e1c42408b4485),(2415919113,1610649750,8,0x142858a1621b4c96462542948916ecd9a664c9192252854976e875ca48e2248c99b70685a814548b832a04bc2861010),(2415919113,1610651670,7,0x53a75e9d7a1cb692389d1a7264c342859810245489ba76e9d4d54491c4d8b3c3051810249c2996e548bf365d193),(2415919113,1611173910,8,0x50a142df5ca48e236e0d125025c192262850b162feaa248e26c59a952eecd9a32488bc3051010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p35 : b35.all test = true := by decide +kernel
def b36 : List Entry := [(2415919113,1611239430,25,0x5c812e5c38b11954a1b14ae200004d19000063b92c24888000151c800022e4e3c52c24a5710000268c8000318000151c800022e4e324447342c18ad7bad285c56cc70b88716ad8a5849342cd48954e182c4b8dc35e56553714ae200004d1900006348dc2488954c58706af7526958a998e3710e2c9c3252a146bf2e1dd9a146efc5a4dc2375a59171352a14ba30eecd8b972ad636a476224e488e7668da814a46a916244488f22bd8bad289c56cc7138875d29a5629a538dc43869a7e6cbb42c2918b0e903342a902894020214816efc88b1d954a1b14e2a000049d1000063b92c2488800011d48000262ce3c52c24a715000024e8800031800011d48000262ce324447372c18ad4bad285c56cc70b88716ad8a5849372cd489548182c7b8dc35256553714e2a000049d100006348dc2488954c58706a97526958a998e3710e2c903252a1468a956b1b523b11272447291aac5092e8c38b9127ac4d2b139223453912ec59b7069e1408e0418),(2415919113,1619007510,8,0x142858a10ec5fa5a648c5752ca38aea6567115156d4d238adaa56b11550284af1c9c32f1a9c28f766cd07664c9192252854a16f36d247138346d993245540970648bc2861010),(2415919113,1619529750,7,0x12e7cb9f2e058b0ecd19a1b289c4e0d38326082810287091a6e5db9775a5138940814bc7270c644af1a9c2bf363d18b),(2415919113,1619529990,4,0x50a152854877e3c7481829b8ec2a9238aea954711aba9552c4e0d190cc2c9238ada964711ab69592c4e0d1948182af1cac52f1aac4ab363c5cab2a2624c19285462c3962454898a1436d52471342c4920568548bc3051010),(2415919113,1619073030,18,0x10efd8b17226c9616c5834648ec3d6c91d8850ed69652c5ada90b8948d13ae6923888b42a593860a5100432222444e182f490e26294915845261c98b069fd4c91d887251a90305402023c2862c5c89b5490d8b6ab08e6c5834ea8ec2393860a51004742843b32e8c1a376e25b9122eb4a2710a12e0c19402178e089c32f1a9c29a7e6c787bf66dd981523ed8aa4e20d6938528d48182956459e1408e85097020d18b962d45a59c236da5917152ce11a154091480208ef6c59c4c8b1a2902ae2ae12b52462cac562156ac48b8968d125b1b59571636e1129469548182bc2811c087068c1966447a30eccd93),(105,6038,15,0x438b1a8506c509506a5199223be301f8989120dcb96ad599922eb8f262c38ad5aaccb915a752951a4e9d3a6ba488189b166a54bb020488ab368c98b),(105,7830,29,0x45a14eb6fa631e22c4da97402083528d48958d3aab62ed8a1e2d02ad660488d3ab5bcbe35313c38798182e4d8126044a10a946855665c913bd4443c559997664899128808084c5872d1e94a8d),(105,71318,15,0x10e2c6df2c4fc5be989f89b1425be991f89a9466488b72e5ab566648bae3c98b0e2b56ab32e4569d4a54693a74e9c55d2446c4d8b2f1c35a952e488ab368c98b),(105,530070,23,0x458d02ad660488d5ad63cc57531197e7de1c3cb479d60618126044a10a941751223151abe2ea2589c1c3a64c125d4448c54ab78ba88e27070f1a30ba89238891128808081d567363cb479d6c5130e2c366d08d5971e1d734c5c3f11c6c79b9f4c38b201041a941ed48b53a94695),(105,33560214,15,0x10e2c68142835225283322d8a1211be991f89a1464488372e5ab566648bae3c98b0e2b56ab3225d69d4a54693a74e345a6d48955e3571e5e7c7362c5c92b368c98b),(105,2147489430,15,0x438b1b73f0b72e5ab566648bae3c98b0e2b56ab3225d69d4a54693a74e2c6a6d89165e386b52a44bab368c98b),(105,133014,14,0x15ab565d4480c4d4ab3265d810284a6c39759992665cd93af7d8b978afb173717f7d8be23a6efb172f13f367cba3262d2951ab87ae1879316),(105,140950,30,0x468122b3028c0918210e5d6665d992364e95f6242e2bec952c454923262d01010b87ae183a853abbe994b88a936c5d00820d8a362498716),(105,149142,29,0x45ad028509b734b263f13d3e71b1e1ea061824229c39162c3d327191a18c0c0b25be994d8991226804102cd4bb52856048ad56e73a593627065c1a7a7ce363c5cb3024c0a18210e5d0ad439b265313932f0e182cccb946648d93a5429b62e50b5f624362aad8bb62858923262d01010b47ad1894a8d),(105,198294,15,0x11ab568716b35285578d16cc9922eb8f2e183a1d3a6d8917566c5c59d55b143cb462d3a3666e7980621933780f3310cdf480fc4d0a1c10dcba51a5518b2698716),(105,2229910,30,0x11a6c091598146048c10872eb332ecc91b274afb254b112464c5a020206ae1eb860ea14f7d321716fa652e21a8c5936c5d00820d8a362498716),(105,4327062,12,0x1160439b3e9ce7e78db52e7ced3a772ce8ce13271a9d2ec0a30304959b1e2e7d868f306c4c891ad0f306c4d0a1cacf306c46e83cc1b1181e8c59321426d048f183c54d59b177eceece1327d99b462c9b52e487b53a51418404044dbf737a26331281061e9c3ed4bb528b8f1d5c3c715ab5673cba8362977a858d885bf367de1c3d7605c5c7981820b041f587071728b47ad3a94a8d),(105,33687190,30,0x11a853ab337d323310c4a3518b2a4db17402083628d89169b0245660498143042a4397599976648d93a57d8a2588923262ca2020212951ab87ae1898b0e)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p36 : b36.all test = true := by decide +kernel
def b37 : List Entry := [(105,67241622,30,0x11a853ab337d323310c4a3518b2a4db17402083628d89169b0245660498143042a4397599976648d93a57d8a2588923262ca2020212951ab87ae1898b0e),(105,268568214,22,0x13a74581a1985a142142836245141840404155a3478ca14eaccd0cc23128d462ca936c5d00820d8936287930e),(105,1050518,15,0x10e2c6993684e6c789352274e6e79806219be301f8989120dcb969b5971e6a5ceae1898b0e2b56ab32e4569d5a312951a4e9d3a6ba488189b166a54bb020488ab368c98b),(105,1052310,12,0x458d029d36c5c9536a5d81223963199899126244990a142e5f9bbb87878879f38d8f352ecc9926a748a830808082d5a6ae1ed4e975c793161c56ad58d39b1e2cba21818ab2e3cc091058213161cb47b3265c8ad3a94a8d),(105,1058454,11,0x14e9d35d2445c4d8b352a5d8102446746a6d89362e58f57ad7af5fbdd5c5c4d4a9d38eccba3068952a521008746081adaf5d2c4e8d125c30f174c58758b0804109d4af4b0b020493161d4fae6f471302045f973c61d9a7664fab1e6d193),(105,1115798,15,0x10e9d38b1a9b6245978e1ad4a912eacd8b8b56ab3225d69d5a306c69b59a973ab862e3c3a66e798062196f7ae03f11bdf280fc4c891adf180fc4c489910dcba61c5928d2a8c593),(105,1574550,29,0x116050a13634e6c78b565c793161c3c92818604568d22b2e3c318181c4a66f962662b189985e9c32c8d3030486261c5900820d4bb522567409156b4bffc5c3c46fcbe35f10b7e7de1c3c5d8126044c10975ec5ce0f17f62e1e23c5efb0e0f13f3cfcb9f3742fb234b112bec8d1c4445a020213161cb47ad1894a8d),(105,3147414,27,0x10e6cd9f39f9e3f5ab5ebcba4281880c280424301420271b022eccb030416083869f9f2e4971e4c5871d191a74ea6d8bb62430f16a502fb254b12c1820948a6c08b02462b5c5a7561c606092e3c310082098b0e1aac78ba15b7cb11716f9632e21a98716665d00820cc8b3248c593),(105,34604694,15,0x458d0e04ea135a9d22d891ea14199124a0c0c11be589f8989164488372e4e9d36a44bab368c98b2d5a6b53a5d70c5c793161c56ad5871a7363c5978e16cc9912eb462d3a94a8d),(105,269485718,23,0x11634381229b024c08982146fb17471114040455815971e60488115a7560818bc78ba1565b336b47ad187500820cc933228c5931d3a72d1e31b1e4c38b0d9b36343beacd8b6e4db1e6e7cb2e1c3c6353a94695),(105,2148533910,15,0x10e2c6dcfc2dcb969b5971e4c59a973ab860e2b56ab3225d69d4a54693a74e2c6a6d89165e386b52a44bab368c98b),(105,16779158,13,0x156ad55d4440c4d8b33265d81028467439755991665cd93af7d8b978afb173b17f7d8be23c6efb172f13f367cba3262d3161cb47ad1875295),(105,16780950,21,0x4d9b1a06941e6626850850a173470f0f11c6c79a97664c911bb41b126a45a973ed8f343851010105970e183e853adbe98c788b136a5d00820d4a35227528d),(105,16787094,30,0x46872eb332ecc91b27029d2a74eb302844bbb3e68dd3abd5f2a588ab028e8d1b6044910a57d891188920202119316b87ae183a853abbe994b88a936c5d00820d8a362498716),(105,16844438,23,0x1166cd8d0e9b522acd8b6e4cb2e1c3c6353a5634e9cb478c6c78b43a97aea0188a5f62e0625830e5902e462583042f1e2e5d5664569d1eccda3164d3161c94a8d),(105,17303190,17,0x458152358a2246258307149d41b126c50f55aad8b945a746261c584559d598124c5872d1eb4620107581420366cd8d0285fb9a387878b7d237310b387db1e24237d28331201041a976a50b2e1c3c6353a94695),(105,18876054,30,0x469b0e5d6665d992364e053a54eb5f2aea6228f8e17767cd1ba7d5f2a589d1a36c0892217d929188423262c6ae1eb860ea14f7d321716fa652e21a8c5936c5d00820d8a362498716),(105,50333334,15,0x10e2c699bd079988650a0d8a12a0d4a33244501010dcb969b59a944c59a976a44eae1838ad5aaccb915a752951a4e9d3814ea2ea248e228d8b352a5c43020488ab368c98b),(105,285214358,13,0x156ac0ab497512471126c599932e218102252740ab59812234eacb666d18b2e4d8126044a10a962984a2020213161cb47ad1875295),(105,2164262550,29,0x459d0e5d56645997364ebdebe12e8c98b4c5872d1eb460da14eb699628626448b136a5d00820d4a352294695),(105,536872854,14,0x15ab565d4480c4cc9b52a5d810284a6c39755991665cd93af7d8b9b88ba3262d2951ab87ae1879316),(105,536880790,30,0x468122b3028c0918210e5d06645992364e95f6242e2bec952c454923262d01010b87ae183a853abbe994b88a936c5d00820d8a362498716),(105,536888982,17,0x4087428289223626a55b16284a9d35d2446c4d4ab62c5c94dbec44dc43558f7264da818605d0a15ad65334a627070d363c599976a54a2316ccd986648988ad229c5a70ed657ccd6234d8f2b1e2cd8d6a54bd5665d8952630b3028c092010c0c10),(105,536938134,30,0x11a6d7ab5e5d56644d9f288c593877ae6818ac81737108172d99b462c9974a546ae1eb860ea7567efa647e21e946956c5118b26d89362e98716),(105,538969750,22,0x4e9d02d3cc17153a6c0892566d19316428506c48a2830808085a3478ca14f7d32c7158b0f8e1a6265818228c5a0104c83624d8bb6287930e)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p37 : b37.all test = true := by decide +kernel
def b38 : List Entry := [(105,541066902,17,0x1021c59d4e77eba23623c5d79f566c7d09de2888d88f1458714185a3c6593226e25e3d60c1c3684da6d4bab363d40c30d4a251a545d097422cef1e506c5e64a0d88d3c387afae3cbcf8e665c6b52a507a81861992666d18b2622443a74e2cefde5c6c5fe4b8d88d3f3e7ae2e3cb0e0e1ad4a97563cd8baaccbb12a4d81460486303080410),(105,570427030,30,0x11a6c091558116050c10a90e5d06645992364efb143710b28808084a546ae1eb860ea14eae9962ae26244a936c5d00820d8a362498716),(105,603981462,30,0x11a6c091558116050c10a90e5d06649991364efb143710b28808084a546ae1eb860eab429e9962ae262449906c4928d2ad8bb62898716),(105,805308054,14,0x15ab40ad45751247111664da952e2181024526c881558116050818a962984a2020212951ab87ae1879316),(105,16909206,14,0x56ad597512031352acc9976040a129736bdf654be22e94a8d5c3119316b852e1e79316),(105,16910998,14,0x15ab565d4483c4d4ab3265d810284a44dbeca88c43570f10b852e1879316),(105,16925334,27,0x10eb45ab56fcbdef98ac429e9c7668fb63cb47943a36840bb75d993ed0e086a74a6994c86268508251a54b332ecc9138b369d6bf377be63310c7a71d9a3ed8f166a509352e74ac091569d2bea5c6c469b162ec09145a74610a57d490d88950a6d8b94aad8bb62848b2020212951aac7ab148c98b),(105,50463382,14,0x56ad5b05d44b1352acc9976040a12912e6df6544621a2d70f10b862e1479316),(105,84017814,14,0x56ad16b60ba896260419932435a952e526cb917d95118840b5c292951ab87ae1879316),(105,2164392598,14,0x15ab40ad82ea2589a95664cb886040a12912e6df6544621a2d70f10b862e1479316),(105,1073873814,10,0x438d3e2ee794062de03cac441b972a3e5cfab3968c3a7d9973756ab6285d69d1e94a8d2d2eb332ecc91b5c3d3161c4e9d38d6e6df62e9624a546ae187d51a1cd8b1724ac7ab368c98b),(105,1073889942,27,0x43ad0285097166b53a56aad3a94a8d1ea06281450c08ab16ac85a30eb03034a6994cb626850aa01040b332ecc9138122b5391166b53a56aad3a94a8d185cb3028c091821166d09aa06186a50e95a57d490d88950a6d8b94aad8bb62848b252a3501010ac7ab148c98b),(105,1107427990,24,0x102b43a74e72b1eac51b2e2e5558b2eaad3a3d99b1a5f4c962b1372e54523164d30e2cc0a302442743972eb332ecc91b1e4e94d8b4e6b53a5d59b2a3eca923b12f1e34923262d3161ca06281480808),(105,1140982422,8,0x50a11a1d496154285cb96b878a666d18b665c98e6c58a129d2e1cbacccbb3246c98fa552584923262d3161ca06281461010),(105,17040278,29,0x45a14eb698c08622c4da9720d4a352256743972eab322ccb9b144ebdf62e062bec817c440ba3262d3161cb47ad1894a8d),(105,17042070,13,0x55ab5575110f1362ccc9976040a119d5ab5ebf7d8b87899933672f34ba81e2be3694c44cd3d32fcdbd387cb94917d95118842e14793161cb47ad1875295),(105,17048214,30,0x11aac3a73958f5628d8ba1025cbb7bca79589f1a3ec4c8f5030508666c8e98ca8626244823164cab62ed8a16912efb2a2310b5c3d01010b862e1498b0e),(105,17056406,29,0x1161cbaaccbb3226c9c0914e9d4bec5c6c472fdc7a70fb63c58bb0284559b14428df622362bec991c4588a0202119316b47ad1836853ada6332188b136a5d00820d4a352294695),(105,50594454,29,0x116743975ab4b666cb945c78513af22ca9723108ad029ab36c089028b8f2a1028ba3262d3161cb47ad18369d69f434c503f1101e98716462c9b522d4bb52894695),(105,285475478,29,0x116853adbe98a188b136a5d00820d48b52856748815aac396ccd93bec5d4c48c98b2ec08945c7880aa962984a2020213161cb47ad1894a8d),(105,2164523670,13,0x55ab02ae0ba88e26c599932e21810284674bad5a1cb666c99728b8f0aaf7af84ba3262d3161cb47ad1875295),(105,537133974,30,0x46ab3e6cfa73958a367c623262e1d0a1cee7818989930477d203f110274d59b464c58f4a34ab62ed8a169736fb2a3710d464c5ae18b852e1e98b0e),(105,537141910,30,0x11aac0a13940c5028c08a70e453566c530302c8e98caae262449a01040ab62ed8a16912efb2a1715f6552e22a8c98b5c3d01010b862e1498b0e),(105,537150102,24,0x102ac3a74e456e9e306c4f0e3a347af693366627064e6954c66234d8f373e5958f18ac517362eb4bb789f84c8f6e7d99b2fa6332b89b972c8c5934a34ab028c0890872e8559759e50f1b13c38e8d1ebdbccc1f89d993fbd531f88d363cd0e161e94695665ca33226c9c59b4e9b52e4559b1e568d9522362b2a991c4588a52a3519316a06281480808),(105,537199254,30,0x11634d5c3d70c1d0e9d39cac52b1e6c88b9fbe87818b7d203f1081e8c5936c5db144c38b158d225d95406e2162170a5c3d70c1d55b176c5130e2c94a8d),(105,539230870,30,0x11a44d9765529b8858d5c3d01010b862e143a0509ca0628146045387229ab3629818164656fa62562b161f1c34c4cb03044523164d00820d8bb62898716),(105,541328022,24,0x102ac3a722753d265ccc5a5f31988fe9336be2e74be6c47dc1939a5531989c1c34b8f171cac78c5628d8b95a6250d8854896b878c9ab87ae1828723164d28d2ac0a302242743972e855de650fc5bccc2989d993fcef64d89c1939bd532989c1c3494695665ca2e3ccc88f364e6c5a74da9722acd951f65531b8978f1a8c98b1ca06281480808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p38 : b38.all test = true := by decide +kernel
def b39 : List Entry := [(105,570688150,30,0x46ab0284e502940c302265387229ab362981816474c5533131224c620104128d2ad8bb6285a44b9b7d951b8868b5c3d01010b862e1498b0e),(105,604242582,30,0x11aac0a14272814a0618222265387229ab362981816474c5533131224c620104128d2ad8bb6285a6c8977d951b885885c292951ab87ae1898b0e),(105,805569174,30,0x46ab028509ca0528186088899a1984620104128d2ad8a362e5a5c89b7d951b886885c3119316b87ae1498b0e),(105,150995862,14,0x15ab565d4480c4d4ab3265d810284a5cdbeca8bc4345ae1eb862e1479316),(105,151003798,14,0x56ad5975121713326d4a976040a12912eca8b2310b5c3d01010b862e1479316),(105,151011990,18,0x4087468536a5ca15a8a2488d88a566a5da942a445d0ab36b78a183627870f0c4a35a9d2accb946644988ab5ab4d873573cc1b13f3e3c58c4020f251ad4eb3265cab022c0a10ab42e5fd267dcc47ce353acc991a6c08b22641b1e4a34ab62ed8a16),(105,151061142,22,0x13a74eae8280c4ac58f502060aa7567efa647e21e946a316549b62ed8a36247930e),(105,153092758,22,0x4e9d38f30a1712b16b468f502060aa14e56fa64562148c5936c5d00820d8a36247930e),(105,155189910,21,0x1366ddbb71f64c1b1352ed4894dd9306c4fcb9e327e71e614362562d4081577464f1b119952a850df4486c449193228080b11be970d8853e34fcb9f7850f1c5c3878ca14e56fa633621da6250d8b7d319b10e148c5936a5d00820d4a35227528d),(105,184550038,14,0x15ab56a2ba8923888b326d4a976040a1291365d9516462163570f10b862e1479316),(105,218104470,14,0x56ad02b515d4491c445a95664cb886040a12912e6d95164621a2d70f10b862e1479316),(105,419431062,14,0x15ab40ad457512471116a559932e21810245244bb2a2c8c42d70f10b852e1879316),(105,1090519958,27,0x43a15aaef9630622a5999720cc933224e7459b369b522d4b9d1856bdf52e062bea817c440ba52a353161cac7ab148c98b),(105,1090521750,13,0x156ad55d4443c4d8b33265d8102846754a956b30244481c81e5f62988453f2f8d4c44d8126044857bec5c3c57d91af889bd325de9f38513161cb47ad1875295),(105,1090536086,11,0x53a74d74911b1362cd4a9760409118b369b52ed489d2b56ad55d4446c4d8b302050b91917d95118842d18752951aac7ab146d193),(105,1090585238,27,0x439d166d36a45a973a56bc8ab7ae881888ad3a32faa05f1082e94a8d4c5872b1eac50bab5a7ef9627e21e98716664928d2acc8b32e8c593),(105,1091043990,20,0x116ac0aaba888d8ac5d44712c1839b162e21810233a5cbafe2ea0788bf97a81e23e6c5797c6a62175e5d8dae1e2377d91af885bd325de9f3898b0e5a3d68c3a366cd8d760506c49a9150284352e7da106870b2e1c3c6251ad4e95),(105,1094714006,27,0x439d166cda6d4bb52230e959102ad560508ad3a4065531c46258304252a3472b1eac50ba1577cb11b16f9633621c94695665d00820cc933228c593),(105,1124074134,27,0x439d166cda6d48b52e74615af22055aac08945a7480ca97388c4b06082e94a8d4c5872b1eac50bad568658ac8626850815664530e2cccbb3248c593),(105,1157628566,11,0x53a7029d45d4491c451a956c58b8860408929d22053acc0a11ab4e6b53a5d28d2ac0a30224880ca55258492020213161cac7ab146d193),(105,3238003350,11,0x53a7029d45d4491c451b166a54b8860409119d362cda6d48b52e74a8caf7af84ba52a353161cac7ab146d193),(105,687866262,14,0x56ad597512031352acc9976040a129736bdf654be22e94a8d5c3119316b852e1e79316),(105,687882390,17,0x1021c5a54a488d889734cc8e2a66651c464b2912368569b379aa6471554ccce2323d40a19cd53238940a52644b63c59a9724d4a251a545d08b5a5cbe6c991c565333388c8f503054b5a3d40a52644b63c599971ad4a94664918b2622b43a716448e6f991c57d333388cab1e305485a3158a52644b63c35a952e2eab32ec4a932cc0a302480410),(105,721420438,14,0x15ab40ad457512471116a559932e21810284a44b9b49a591894891a2d70f10b862e1479316),(105,754974870,14,0x15ab40ad457512471116a559932e21810284a44b9b49a591894891a2d70f10b862e1479316),(278,15529,6,0x14ab5291528d9ad46c800000003e5400006340fc23d30e3a54bbb3e6c99c526509112e0c1a3c413164851112),(278,72873,19,0x10a3322c4ab56a9067dc7e11ea46896245b9f2a5cf262c90a261c88906),(278,531625,22,0x11215191264df8dde071b8871f7275c9b3234c2112459106855b1e2451306),(278,2104489,22,0x10a25191264df8dee071b8871f7275c9b3234c211245910644db1e2849306),(278,4201641,9,0x146cd189628d8d32b50c4689a224703342854ea91a414185265091),(278,268442793,6,0x52a9069569f4103f0901edcf9734a4ca91aa0c096244a934c5930e4851112),(278,2147490985,6,0x14a941a35a959a966b000000003e5400006340fc23d30e5234f1d386cd172aa4ca8302589126413164851112),(278,87209,9,0x59b3468d89f59f847bb3e68a933a6d4995061091523548b),(278,545961,9,0x51b362cd18962dadb4313d3e703342854da9166948d3a414994245418),(278,4215977,9,0x51b3668c2b195b5a188d06644899d36414185265091523548b),(278,33576105,6,0x14aa41ad5a9549f4103f0901e70d373e5d48d522cf2830258912a4d3164851112),(278,2147505321,6,0x14a941a35a959a966b000000003e5400006340fc23d48d522cf1d386cd172aa4ca8302589126413164851112),(278,595113,9,0x59b1668d89f6d7847bd3e70a9b522cd291a750915061499),(278,4265129,9,0x166cd1a362c4fb6bc23ce3b3e68a935234ea9166d4184245499),(278,33625257,6,0x56a55244fbadacfc43d48d522c4b83070d1e4c59214444930e)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p39 : b39.all test = true := by decide +kernel
def b40 : List Entry := [(278,67179689,9,0x59a3668d89f6d7847bd3e70a9b522c9a91a754184245499),(278,2147554473,6,0x15ab52a9067dc7e11ea46a916258912a4cb9e4c59214444930e),(278,2626729,9,0x146cd8853eb4308f4c392140cc891a3641499523548b5061091),(278,4723881,9,0x146cd8b346c4fb6bc23de9f3854da9166948d3a414994245418),(278,34084009,6,0x52ad4a454a9c637218930e2a7109112e0c1a3c413164449214),(278,67638441,9,0x51b3668db5b68626850a9b522d48d3a414184245499),(278,268965033,9,0x146cd8853eb4308f4c392140cc891a3641499523548b5061091),(278,2148013225,11,0x498326454ef034bc4518957275890726cc192235489),(278,37754025,9,0x11a144a36191a2745a15644c814243a7dd6d67e21e987065061091523548b),(278,71308457,9,0x51b3668e56d6862644899d36410915265418523548b),(278,2151683241,11,0x498326452c1234bc4e0d220c498937275c9b6240c192235489),(278,100668585,6,0x52a552b56a98dcf2189891389871e6e7cb9526413164449214),(278,2181043369,6,0x52ad4a0d49e81f847a91aa459550604b1224cb904c5930e4851112),(278,335549609,6,0x14a954ad5a0bc86150604b1229871e6e7cb9526412144449316),(278,2214597801,9,0x59a3668db5b6862644899d206d0915265418523548b),(278,2692137,6,0x15ab52a93e75f08f7c7ce1a2e983a61c792144449316),(278,4789289,9,0x59b1668d89f6d7847bd3e70a9b522cd291a750915061499),(278,269030441,7,0x10a2468d064499270f8578f1a2cc11a2a4ca1222591a6c79a156c5cb0e2849306),(278,2148078633,7,0x10a2468d620c9387c2bc78b22a0498687191a6c79a156c5cb0e2849306),(278,37819433,6,0x13e7c98320d2f0d47a71e953b49d9a764cd982235489167e0c89326bd762549debce0e1aba7c278baf3e34598236d739f8948d522c48f48511124c39307),(278,2151748649,17,0x4991269469291a58f8978f1a1d10624e0d3126e4d8b3065089),(278,6820905,9,0x51b366c656d68626448d1d36414185265091523548b),(278,36181033,6,0x52ad5a95d3ae8627060d1e4c38ba60e413164851112),(278,69735465,6,0x52a95ab5d3ae8627060f261c5d30738411124851316),(278,2150110249,9,0x166cdb5bade23a6d499523548b5061091),(278,38278185,6,0x499306454a551c1c3456a3838c4a90304468b9f6d739f887a91aa458948511124c39307),(278,273159209,9,0x51b3668e96d68626850a9d36414995061091523548b),(278,2152207401,9,0x51b3632adb431322468da916414185265091),(278,2416448553,6,0x15ab5d3bcbe23c5d3164c393074851112),(278,2185237545,6,0x106449934a938206aa3120c4a931a2cc119f6d739f887a91aa45a830848894c393074851112),(32790,10985,12,0x54a95214f595401c4dcb9f5c3853224598912a427caad6a95aa4b2050389891266c818a1f50b2188850fa8856c445c103068b527c59f1a3c8890a5820fac1c71214),(32790,19177,18,0x12ad5a9f11e230ed63c46238d8b1458306bf3e78dc4997b6c1e231362c7979f1b7a6af1af0e9f7879a1638c0814a9519162090a2c3830c08a352461542462117e64c7020e2f1a7dd1e746cc24185191622c89b2206910a),(32790,2147486441,20,0x4c98bc68ea34a74dd7084ec4f0f1d5e347221449a1622d0ab4207120c),(32790,2147500777,26,0x10a8d4953178d173e5e784246236370aa12310b109061464588b226c88129f126526859a103852a5cb8e8f182090a2c38b4e8c1aa842224a858a),(32790,27241,22,0x10a2509eb203838a8b72adc9970f4d64d007113a2dcab7265d7873e42950a9f510ad894087478e18354aa7d0ac8627c79c1838c4a9a624c811194a62a1069a10687120c282a8ca895161c195ebaf0e7da156c5d20c28208b226c88323488512),(32790,2147494505,8,0x10a744af5ef6cf100e23cd0e3234c489527b4eb918b69c807133224cbd768559136c5cb516855913604591620517871d2a75464412146458f1a58386129f4a952dd31c1c4dcb96624499054691120ea870a),(32790,2147502697,20,0x13e64c9b4696b84246224d0b3c3c45a107861a153a704079946beb3c2be22ed0b116855a10390abd7a2a9a40389e9d32c489527b4eb918b69c807133224cbd768559136c5cb5ad9e201c47991a60618116458812a549a1620a8d22242842f0e3520c),(32790,141545,26,0x42a93abed9e0be22ebcf8e4830a322cc89b2204a7cc9343b65007110a8e0e382061d9b335a88563317d442b62385ab3f2ef8b1e1290a0c5420fa224a870a),(32790,149737,28,0x1129489922eaf3eb4ea932606899b858403886cdd70848c4f0c1d523448844289342cd0ab420524cf852aa322cc881a254a852a5442993889ba36e0c9a305ab567e5cf510ac8627c78b10444851f12b042428b068c),(32790,2147617001,28,0x44a53a6cdd7084ec425e1e3abc68e44289342cd0ab420527ac1cb068c),(32790,2147631337,11,0x4d930aa546440b2c384950a1090a0c853255464419163490a0c522092b142578d),(32790,157801,22,0x10a24fa55375954f115275e9d2f96550c4e8f1a3656ad4f964d0c4f0f1c3ab2a9a188a93214a97d3ac8627c78d3f36dca906e4cb9fbf7e952593407c4409ba346cf52a553e6964317d9ac86236e0c3e3c7150834dca906e4cbaf3e1c65298d0e2a106920c6840a0a9512a2c3832d5eb571f9d367da1c30d8f24185043226c88323488512),(32790,2147625065,26,0x429f32956b9e40cc54ae4d01f1546e54b9338e8c1e212682c80e0e22142c38388c19a21587c426954f96401c5442b21884be3ce0c1c6e54837265cb2428303aa10a870aa93abe784ebe22ebc38e4830a3226c88322c88512),(32790,2147633257,28,0x1127c9852aa3220c8b1a254288502b156a21407c5528855431157874b9ea21590c4f8f163442b7d442b622cf0f3c3a6111214256080eb068ca53664dd70848c4f0c1d1026beb84ebe22ebc38d685510a24d08342c90614)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p40 : b40.all test = true := by decide +kernel
def b41 : List Entry := [(32790,8399081,26,0x10a8d491b6781188424185108922c88322cc8992993e0c9a4c49b120648d0a34a8595431162bdd09a189d9b26410911290a1f18a842224a870a),(32790,2155874537,28,0x1128d29b3910a5e386a112488b420d0b342a527ac1cb068c),(32790,8415337,8,0x106144d73c08c5b6781189a162bb6b8118991662549b02052a54625482c3890a0c254a931204d51a4448511a3468c2553404c4d0a28182991220549a93284889),(32790,2155882601,26,0x10a8d491b6781188424185108922c88322cc89929f320c9a4c49b120648d0a342a80f88ad09a03e226410911290a0c54203a224a870a),(32790,16787689,26,0x10a8d49181184424185191642248b226c8812993e4c1a4c49b12044cd0a10c241091127d21418a842224a870a),(32790,2164263145,12,0x4f8552a32205961c24b850e8352a31205561c22b072d1235214),(32790,16803945,8,0x4185130230b02052a54625482c3890a0c254a931204d51a4448511a3468c288a060a685191220549a93284889),(32790,2164271209,26,0x10a8d49181184424185191642248b226c88129f324c1a4c49b12044cd0a10c2410911290a0c54203a224a870a),(32790,134228201,26,0x42a35244ecf0a88c438424185191642248b220c8992993e4c1a4c49b12044cd0a34e9372c5cad5a8dcb17a154d0c4dcb9526410911290a1f18a842224a870a),(32790,2281703657,12,0x54a9067c2a8c8b125c296081cb46896244a909eb072c1a71214),(32790,134242537,25,0x41a52ea48c292c8c42120c28c4a8b442893120c4991953e24ca2d0ab42070a50a35d0aa18a9372c5cad74268622641214188891f14a442122a4589),(32790,2281709801,26,0x42a93a5d1644d09112bc58e4830a322cc88129ea85aa1c8890a),(32790,134244457,8,0x106144a8b0e0caf5d7873fb6b81188bd7aebc39f6c5d9132d5ebaf0e7da97624da162a906148951895587063030c0a10254a952624c816546911214468d1a30a23428a0628302991226548293284889),(32790,2281711721,26,0x42a35244ecf0a88c438424185191642248b220c89929f324c1a4c49b12044cd0a342a80f8a9372c5cad09a03e2a8dcb17553407c4dcb9526410911290a0c54203a224a870a),(32790,2281726057,25,0x10694baf9ceb9788bb12abc38b442893120c49919f2a24ca2d0ab42070a50a342a80f8a9372c5cad74268622641214188890a52203a122a4589),(32790,15529,6,0x13eb567e5cf1f4c59214444930e),(32790,23721,6,0x52a906954a15a7d95a754991adcf97706081c34258912a4d3164851112),(32790,2147490985,6,0x13e956a552941b2b4ea9322589126e0c1c347880d4c59214444930e),(32790,2147505321,6,0x52a906954a15ab4fb2b4ea93236cab36a4ca91a2cf17706081c34258912a4d3164851112),(32790,31785,6,0x13eb567e78b9f4c592144449307),(32790,2147499049,6,0x4f4c39307),(32790,2147507241,7,0x10a246a3266eb8103e23ad0a8842248b226d8bb22058a125e35306),(32790,1060009,18,0x46891af2f3eb0e3234b8f161839106),(32790,1068201,6,0x14a9528366ccf5a34ebb3e6e62910a469998e0e3810e0c9812c4890344d3164831112),(32790,2148535465,6,0x4c9906952624c8262c45489108890d483130e),(32790,1074345,6,0x52a54a0d999c349a188e2910667ab16ecf9b98e0e3810e0c9812c4890344d3164831112),(32790,2148541609,6,0x4f9906952624c8262c454891088924182d30e),(32790,2148549801,6,0x14a95283327a91622cd998a4438386cc2d3aa4c8d12c4890344d20c4c59112),(32790,1076265,6,0x4fa54a941eda4d0c531c087070c3b362589120689a62c7d3074831112),(32790,2148543529,6,0x4f4c1d30e),(32790,2148551721,6,0x13e952a506ccc5221c1c30b4ea9322589120689a62c3520c4449307),(32790,2148557865,6,0x4fa54a941a332cab36e0c1c5220aa9322589120689a62c2d3074831112),(32790,1321129,6,0x13920c442930e),(32790,1329321,6,0x13664d9f4663d3854f9d52650911026441af5d89527b66b918b6d57231312a4cb91117e65f9522fba3660d1e385d69d52204af3e35316483110a),(32790,2148796585,6,0x13910a483130e),(32790,2148810921,11,0x10a4aa10ac48a9b314881290622141978d),(32790,1337385,6,0x13ebd7832254ced54c9c4e0c9c766cd18a2aa68118af3caa68623ce0e38346082932204b122549dab9b4ee3588e3f3a69f9b7e78ba62c90622147d307),(32790,2148804649,6,0x4f4c1d30e),(32790,2148812841,6,0x4f912a45198e0e10424549930684c1af5d895279ceb918b59d7231312a4cb91522440d48313164429307),(16777238,33620841,26,0x5cb890a0c84e893a1479c1c),(16777238,67175273,29,0x5889328dc997de50d071362c5e16cf280e2645892e143c71e26f4fbd2a34a54b9529daaa60e2274db936c48bbd1a58f3d3e5521418e4db9226623c28f061c),(16777238,100664169,12,0x50a152554a93ad856571676cf0e26e1cb8f7878b3126f0e9516b072c1a8851c2446a5ca90ae5a8180e2b9e401c4f4f8d5c38f0a6448b1d6244ab83841214),(16777238,335545193,16,0x146159a312caa9a00e2adfbc80388f372cdcf973a31a142a6c532244e144a54ebd5fb9856c4fcf1d3e6edd9fb5856c4fcf1d3f77385d6f11dfb3856c4fcf3f3a7cddbae16d6c46d50b5c3d71e1c5cb312ac498c14c0a302445c19),(16777238,100729449,20,0x13265cb90a66c71a462da7788c4bc3af3e3db161a4950a3c74708914a64cad7fef4e3711fae75cdc4bc3af3e3d50b2ef0f0e78746934449a166854538107120c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p41 : b41.all test = true := by decide +kernel
def b42 : List Entry := [(16777238,335610473,19,0x10ac4c991194cd0715fd53341c45de9f7a54ed73a60e25e1c7cfacd1c1c41eb9cd0712f0e3dd9f7274d94542c70da942c9838b2a27071370e5cb56ba8781c47b2c68071162b3e7fd40e0e23eb8f075c3d60d542c72428318913332259a366b56f260e23cd0b352e74a9bb36e7eb09a3e20fad70a789f971e7ced6ae1794c47b2ae13716b9570e23a5999736c4a917064a0d543950b503040a912a554b1de258389d9b32c4895583470b4850659a365520407156b5e541c47960e583464ed9e201c47ab9c40e0e27881c1c4783fc7100e27e78f8e4830a1d665ca9bb35ea6b0a84624830a1f3accbb12accd9170644322c88512),(16777238,369099369,8,0x10a24a993a76d3bc4626c5979f3cbc38f1a2e8d1aff1c4038b64c80716ca900e27e74d9e3e7103838932070713640e0e236bcfaf1abc58f0fb4e40389b872e55916278428918b0852231342c570854231322cc4a932238a509552a4f9fbc258f88fb72e1ed9e13f15b3c25e2ced9e1c46cfdb0963e2b616c7c46d79f0f9db3c389b872e3cb3126545ac1cb06914850612a112652a53e7ef09a3e23edcb87ae784fc55cf0a78ab9e13713f3a6cfd70a63e2ae16c7c46d79f0fad73c389b872e3cb312a4c6aa1ca859422889281829c10),(16777238,33653097,26,0x5cb890a0c84e893a1479c1c),(16777238,100696425,12,0x152a41b95215cbadc2b871e14c89165a34e896244a90a142a54937df5952f11fbf9cf85b8736dcf9716b073c3cb06bc3a598932a8852112488b82071214),(16777238,100761705,8,0x449906e4cd4e348c4a850e6a54e9152246949306154b952e5af3a5e2eeeb4bc4fcd9f6a5cf16624ce95244560e16b06a428a05281231c1c),(16777238,369131625,8,0x4185124e139a4621b84e591885c9c0d207c43702c81f10b0e524d4a95e77d52f1776ce5e23b9cea978b3b672f11d367e72f0e73e136dcfb63cd4e972c7c39aa58f8b3b4b1f11d36dcb872cc499558385ac1a90a0c25124d2a55fb9d33717b5ce6e2d6b9cdc474d9f9cdc3acf84eb73ed8f33365cd1f0ea99a3e23a68f875acd1f11d36dcb872cc4a9354386aa165111250305118512551a35fb9d33b1573aa762b6b9cec474d9f9cec3b4f84f373ed4eb3365d54ce1f15a99c3e23b5aa70f8adace1f11d36dcb876458a931ca46a9165092122a06281425c10),(16777238,167838057,26,0x5cb890a0c84e893a1479c1c),(16777238,402719081,9,0x58a3668c2993968f1b5a66138968d18e8f2a1ca858a644899d2a6a552a56a64d5c3c7569985625c3861e2c4d11214a45b93aa46b83465091),(16777238,234881385,12,0x14285493526d4cd654bc59cf85b872ef0f161ef0eb126545a214b072112b069c2446a54b9720c2bad40cc4b870a644968d12c489e3a58ab83841214),(16777238,436207977,10,0x52a506944b55a68158ae4d0331291a2d70e3c31a142c258912642850a52694eae7593c5ad739f89b9f2f5ac98f89b970e3dd1e2cc4aaa1c349aa169061442248b82069112),(16777238,503316585,12,0x5891064d2935ebdeb163e23e1e7e739a5e2d739cbc474fe66963e2cdd2c7c475b9f0e5ebe774ebe25e7cbaf0e3d8951a5989354385a224445429546557af7aa58f88f879f9cea978b3b672f11d3f9aa58f8ad74b1f11d6e7c397af9db3af8979f2ebc38f6458715644d48d164a8d2d2ba10c458ad7426862273e840c1f107563d50e52345a2242909112420c29352a4f2c7c2dcb87ce73cbc59cea978b3b672f11d3f9aa58f8ad74b1f11d5e7c3e73e16e1cb8f2cc499558385ac1a488b820a05281221214),(16777238,33625385,6,0x14aa3838693164851112),(16777238,67179817,6,0x152b59b2848897874f38328891c4c59214),(16777238,100668713,6,0x54a8e0e104c59214),(16777238,335549737,6,0x56ad4295d3bc86262449902e7931648511124c39307),(16777238,100733993,6,0x152b56a94a7dd3e11edcf932af0e9e4c393072e8891c4851316),(16777238,335615017,6,0x15ab52a93e77b08f6e7ca933c987260e5d2144449316),(16777238,369103913,6,0x52ad5a95d3bc86262449973c90a104c591124c39307),(16777238,34669865,6,0x4ca498b38347130e444920c),(16777238,68224297,29,0x1620b922e44998932f3d3e98b3c3c3530e0cf061c),(16777238,101713193,6,0x4ca498b38207130e444920c),(16777238,303039785,6,0x52a4e081a4c59112),(16777238,336594217,6,0x52994a0cfb2b4e8f522c4b1224c6b832413164c39307444920c),(16777238,370148393,6,0x4ca498b38202130e444920c),(134217750,34081385,10,0x14ad52b56e25d430562502063e1cf8e1f3cd0a16304265ebf75b41f8960d1e71d9f747862a1ce8c2a1069112),(134217750,67635817,12,0x54a9521654200e2b396280388ca8302053224598912a4254f9f66b50b143e22cf0f18b68287c475d990e7eeb682b10f444852c1cb06ac1071214),(134217750,2148010601,10,0x5bb54a654c68401c45521418e0e381041c913066cd8b112b510ac8622ce8f2a1c31a14384150822e8c3b3269112),(134217750,100665961,12,0x152a54a7962803889b224598912a4254fa74a7b70e58bbb267eeb682b10f583511214b042c1c71214),(134217750,2181040745,12,0x152a54a6aa680389b9726c89166244a90956ad3c3c62856e28590c459d1e20e8c1a583511214b042c1c71214),(134217750,2214595177,16,0x44a9529aa9a00e26e5c9b22458acaa10281c48890a582160e38328d176649b42a52db132c4991),(134217750,101188201,12,0x54a9532c500713224598912a4254f9eecf8bb6ba0ac4ac58f444960d14b042c1c71214),(134217750,2181562985,10,0x16e650ad950b2188b104851d1e18a873a30a841ab54ad4ca5750f3189e1c2c90a0c3ca871030a842a342d112),(134217750,2215117417,20,0x13264c852eddcb9b4ef1189b163c7709c80713922c081832bc38f38d2c8c4bc78b24a850e1a228d2910b092389c9931842911884221449a1622d0ab4207120c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p42 : b42.all test = true := by decide +kernel
def b43 : List Entry := [(134217750,2248147561,12,0x54a9529e58a00e226c89166244a90953e953a54e89e15f1510a03e2a21587c4f0f3c3a603972cc4a9120ec98bae83cac4ac58f583511214b042c1c71214),(134217750,34084969,26,0x10afdebd5369173b1342a50e0e2ee8f322cc8812bf7af5ce2c2626850e1654387ba3ce8c222429d9f),(134217750,2148014185,24,0x5b84e893a146a0b922e4499),(134217750,100669545,16,0x1069c2a995080988b634202622b5eeeb448ee23ad0e176859a15293eeb503f10f543948d506043b3e289d1a76ea7ae2a2627e78e3f3a7cbb22cd0a1544299132426dd3854aa7ce2c2627e74e3f3cd0a16145ea322cc0a123ec4aa112c4991),(134217750,2181044329,22,0x42a56a95a834308098a840a1313e1c714081261891685081e274e953a8e2c80989d1e38e8c176255a142045d93342adb226c8d12),(134217750,101191785,15,0x5b830aa54a97efc9bad204c421f0e7a34f1dbed8f353a5ce162b5191662548612248e2bed8f362e5afb53ad4bb42c5581028488ab14ac48b97260d69374eb1b89787105911222bc70d1556b6eb2a2622d5a548aa47621cd0e3420885126858a1542444bf3cfcebf2eec59f),(134217750,2181566569,26,0x12e4aa102a14a952e851b64388c4e8f322c54a3a30c880f1ca46882542b50b202622d79a1c6858a3a3c41d18543950844485212225d8b),(134217750,2248151145,8,0x10614ba952a7aa90262f96204c5c164098aeb481310f7c39e183cf469df73204c4d4e972c54e61222462c24488c4d0b15295191662558186050833262c95b974aa49ba4348c5748e9188ee1748c623035a1c665ca16624189554387a2244d50b1446dcb9ea870a8575b59f8950e1546a4ab64548c56c8e9188ee16c8c623039a1c665ca156441916442890f52349a122a4589),(134217750,34113641,12,0x152a548506c634308623196342188d28102453224598912a424cabada09c42960e12b06ac1071214),(134217750,2148042857,24,0x5b84e893a146a0b922e4499),(134217750,100698217,12,0x152a54a6b2a9a189b9726c89166244a90932ada0a2710a583909112b06ac1071214),(134217750,2181073001,12,0x152a54a6b2a9a189b9726c89166244a90932aeb682710a583909112b06ac1071214),(134217750,101220457,12,0x54a906a42cb1a10c4a040a6448b096244a90932aba0a2712b162960e12b06ac1071214),(134217750,2181595241,12,0x152a41a90b1ae84312b16a040a6448b096244a90932adae82712b162960e12b06ac1071214),(134217750,2248179817,12,0x54a906a535954d0c4dcb936448b096244a90932aba0a2712b16284ac10b072c1a71214),(134217750,50858089,12,0x54a952141a10c2a040914c48b22440b15952685086120848a2242452c10b072c1a71214),(134217750,2164787305,9,0x5ba30a650861485062a1ca840a644881a954a65086148506291a4111214a443b3465091),(134217750,117442665,12,0x54a9529acaa68626e5c9b224c48902c564caa742843090268892122284ac10b072c1a71214),(134217750,2197817449,12,0x54a906a535954d0c4dcb936448b096244a90932a8508612088921222960e12b06ac1071214),(134217750,2264924265,12,0x54a9529acaa68626e5c9b224c48902c564ca9f41e513887ab16284ac10b072c1a71214),(134217750,570951785,12,0x54a90aa41c68550c4a04096244a8a6448b10952685b4204e22084889583511214b072c1071214),(134217750,604506217,12,0x54a90aa41ca8550c4a04096244a8a6448b10952685b4205622088921222560d14b072c1071214),(134217750,2684881001,24,0x5b82e48b9126613a24e851a),(134217750,637536361,12,0x54a906a53cb1550c44d9122c2589120564cab68289c42960e12b042c1a71214),(134217750,2717911145,12,0x54a906a535954d0c4dcb936448b096244815932a85b4204e22088921222960e12b042c1a71214),(134217750,2751465577,12,0x54a90aa535954d0c4dcb936244a8a6448b10952685b4205622084889583511214b072c1071214),(134217750,2785017961,12,0x152a41a94f2c55431136448b096244815932ada0a2712b162960e12b042c1a71214),(134217750,34085929,6,0x14a7d6ba75cfc45c7bb3e693164c393074851112),(134217750,67640361,14,0x428d1235ffb7387c47db170ed0e363cc88142c49306),(134217750,2148015145,6,0x52a55acd942248ba307883b32693164449214),(134217750,100670505,6,0x14a956ad531ba7431156244f172090a134c591124c39307),(134217750,2181045289,6,0x52a4ecd134c59112),(134217750,2214599721,6,0x52ad5a95d3bc862624481e2e90a134c591124c39307),(134217750,101192745,6,0x52ad5aa6374e8626244a9e2e412144c591124c39307),(134217750,2181567529,6,0x14a7d6ba75cfc45c7bb16693164c393074851112),(134217750,2215121961,6,0x15ab5d3bcbe23c5d3164c393074851112),(134217750,2248152105,6,0x52ad5a95d3bc862624481e2e90a134c591124c39307),(134217750,35130409,7,0x44851a35bbd6387c4dcbaf1ef8f1f6468b0e2431306),(134217750,68684841,6,0x13264c834acb830c4c9022a44884c1ce0d4c591124c3920c),(134217750,2149059625,24,0x16e0b922e4499854af38389873a3c413160ce891a),(134217750,101714985,6,0x132641a5498902698b2224454891a2120c4c39307),(134217750,2182089769,18,0x46b6c8d322659106),(134217750,2215644201,6,0x1326528349890224d31644494891a2120c4c39307),(134217750,102237225,6,0x13264ca5c1185c1820a44884c1ce222498b0d4c3920c),(134217750,2182612009,18,0x11a35b8d12c5f4303e230b042f1e30732202d91a2c1d106),(134217750,2216166441,6,0x13264c834acb830c4c9022a44884c1ce0d4c591124c3920c),(134217750,2249196585,6,0x132641a5498902698b2224454891a2120c4c39307),(134217750,34082401,7,0x10a0d4a96e254b5be0b0f88c3e3c7061f6469b972c5664cbce347c4bc78e1b5f04911f13b347f6d70471176859a153890614a8c8b312ac0a102249183),(134217750,2148011617,3,0x5bb346cd189532a164313810e8f1618d0a153ae0e10306ad52b54a254c68550c4e041518d0a163ce4eb83840c3b34651874449091),(134217750,100666977,3,0x14d1124245193),(134217750,2181041761,3,0x14d0914449193),(134217750,101189217,3,0x16e7cf89469342c56bceb9c6e22ed0b342a40a2c18386d5ad5ceb2b88b3f3c55f9d7e5c7a30e7d112424518b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p43 : b43.all test = true := by decide +kernel
def b44 : List Entry := [(134217750,2181564001,16,0x10e0c2a8c8b312ac0a32344888bb7127cf58386d73a07e2ae740fc4b070d1e32bcc5c8c2e0c08687120c2ed0b342a511873488921228c583),(134217750,2248148577,3,0x5b462d193),(134217750,34343521,22,0x112a54838acaa18b19db431633ac8629f74e81f887be1c78d373e5d18744281b12240aca87067ac3e16e5cfdd6d0b621f750d9589f1f7468f1158343a206296085838e0c9932151684109106a850868547343890614),(134217750,2148272737,3,0x5bb34654ca9f50b2188b242831c1c74787381040c1ab52a544b54667b81a4621ae4e953ce0e1458307382020c3b3465187424510a),(134217750,100928097,3,0x14edd1a353d9d54311c6e59a147e74a907e3d10a3e5d1874245193),(134217750,2181302881,3,0x5ba7468c49553e9d64313e3c5961c1dc4e81189c181031a142054ba30e6910a4245193),(134217750,2214857313,7,0x43830aa58b1675c081f11d38230a181f14c9868f85ab8140786468145b18f7879a161af0e9c54384184830a312ac480a6265997224d183),(134217750,2248409697,3,0x5b464d18b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p44 : b44.all test = true := by decide +kernel
def data := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39 ++ b40 ++ b41 ++ b42 ++ b43 ++ b44
theorem combine {a b : List Entry} (x : a.all test = true) (y : b.all test = true) :
    (a ++ b).all test = true := by rw [List.all_append,x,y]; rfl
set_option maxHeartbeats 20000000 in
theorem ok : data.all test = true := (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine p0 p1) p2) p3) p4) p5) p6) p7) p8) p9) p10) p11) p12) p13) p14) p15) p16) p17) p18) p19) p20) p21) p22) p23) p24) p25) p26) p27) p28) p29) p30) p31) p32) p33) p34) p35) p36) p37) p38) p39) p40) p41) p42) p43) p44)
end Cert26

namespace Cert26
open Q6TwoAxis.Pair26
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem tables : data.map (fun e => (e.1,e.2.1)) = (labels26 ++ Extra.labels26) ∧
    (labels26 ++ Extra.labels26).all (fun a => decide (a.1 < 2^32 ∧ a.2 < 2^32 ∧ a.1 &&& a.2 = 0)) := by decide +kernel
theorem get (d h : Nat) (lab : (d,h) ∈ (labels26 ++ Extra.labels26)) :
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
def site (i : N) (a : Bool) : Nat := if a then i.val+32 else i.val
set_option maxHeartbeats 6000000 in
theorem nearby : ∀ i j : N, ∀ a b : Bool,
    site j b ∈ Cert26.adj (site i a) ↔
    (a = b ∧ near i j = true) ∨ (a ≠ b ∧ i = j) := by decide +kernel

theorem siteInj {i j : N} {a b : Bool} (e : site i a = site j b) : i = j ∧ a = b := by
  exact (by decide +kernel : ∀ i j : N, ∀ a b : Bool, site i a = site j b → i = j ∧ a = b) i j a b e

def physical (x : X) (G : N ≃ W) (r : Bool) (i : Fin 28) :=
  site (G.symm (q x i)) (x i 0 ^^ r)
def present (w : Fin 28 → Nat) (z : Nat) : Bool := decide (∃ i, w i = z)

theorem graph (u : Nat) (x : X) (hu : u = 26) (hx : ordered u x)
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

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
theorem reject (u : Nat) (x : X) (hu : u = 26) (hx : ordered u x)
    (D H : Nat) (lab : (D,H) ∈ labels26 ++ Extra.labels26) (G : N ≃ W)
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
        have t : occupancy D H a = (if v a.val then 1 else 0) + (if v (a.val+32) then 1 else 0) :=
          (hm a).trans (both a)
        rw [occupancy,if_pos da] at t
        split_ifs at t <;> first | exact ⟨by assumption,by assumption⟩ | omega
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
def host : Nat := 14494073920542782603
def mapTo (m : Nat) (i : Nat) :=
  if m = 14500009432748138129 then
    ((i &&& 57) ||| ((i &&& 2) <<< 1) ||| ((i &&& 4) >>> 1)) ^^^ 50
  else ((i &&& 32) ||| ((i &&& 3) <<< 1) ||| ((i &&& 4) >>> 2) |||
        ((i &&& 8) <<< 1) ||| ((i &&& 16) >>> 1)) ^^^ 21
set_option maxHeartbeats 30000000 in
theorem toHost (m : Nat) (s : saved m) :
    (∀ i : Fin 64, mapTo m i.val < 64 ∧ host.testBit (mapTo m i.val) = m.testBit i.val) ∧
    (∀ i j : Fin 64, (mapTo m i.val = mapTo m j.val ↔ i.val = j.val) ∧
      (mapTo m j.val ∈ Cert26.adj (mapTo m i.val) ↔ j.val ∈ Cert26.adj i.val)) := by
  rcases s with rfl|rfl <;> decide +kernel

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

def Cap := ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False

theorem classify26 (cap : Cap) (z : X) (hz : ordered 26 z) :
    ∃ f, Iso f ∧ ∀ a, host.testBit (f a) = true ↔ ∃ i, z i = a := by
  obtain ⟨p,hx,lo,hi,_⟩ := rotateMin 26 z (by decide) hz cap
  let x : X := fun i j => z i (p j)
  obtain ⟨D,H,lab,G,hG,hm⟩ := cover 26 x (by decide) hx lo hi
  obtain ⟨r,m,s,e⟩ := reject 26 x rfl hx D H lab G hG hm
  let t := embed p G r
  have ht : Iso t := fullIso p G hG r
  have h := toHost m s
  let v := fun a => (⟨t a,ht.bd a⟩ : Fin 64)
  refine ⟨fun a => mapTo m (t a),⟨fun a => (h.1 (v a)).1,?_,?_⟩,?_⟩
  · exact fun {i j} a => ht.inj ((h.2 (v i) (v j)).1.mp a)
  · exact fun i j => (h.2 (v i) (v j)).2.trans (ht.link i j)
  · intro a
    rw [(show host.testBit (mapTo m (t a)) = _ from (h.1 (v a)).2)]
    have u : m.testBit (t a) = true ↔ present (physical x G r) (t a) := ⟨e.1 _,e.2 _⟩
    rw [u,present,decide_eq_true_eq]
    change (∃ i, t (z i) = t a) ↔ _
    simp only [ht.inj.eq_iff]
end Q6TwoAxis.Pair26
end

namespace Cert26.L
def budget (m i : Nat) : Nat := if m.testBit i then 1 else 2
def low (m l h i : Nat) := l.testBit i && deg h i < budget m i
def out (m l h k t : Nat) : Bool :=
  let i := t % 64
  let j := (t >>> 6) % 64
  if k = 64 then (bits h).length < 24
  else if k = 65 then 24 < (bits l).length
  else if k = 66 then l.testBit i && budget m i < deg l i
  else if k = 67 then l.testBit i && deg h i + 1 < budget m i
  else i != j && low m l h i && low m l h j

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
      (t >>> (if k ≤ 65 then 0 else if k ≤ 67 then 6 else 12)) + 1
    else 0

structure Valid (m : Nat) (v : Nat → Bool) (b : Nat) : Prop where
  bd : ∀ i, v i → i < 64
  size : ((List.range 64).filter v).length = 24
  upper : ∀ i, v i → ((adj i).filter v).length ≤ budget m i
  lower : ∀ i, v i → budget m i ≤ ((adj i).filter v).length + if i = b then 1 else 0

theorem noOut {m b : Nat} {v : Nat → Bool} (good : Valid m v b)
    (l h k t : Nat) (fit : Fits v l h) (e : out m l h k t) : False := by
  have ge (i : Nat) (hi : l.testBit i) : budget m i ≤ deg h i + if i = b then 1 else 0 :=
    (good.lower i (fit.1 _ hi)).trans (Nat.add_le_add_right (mon _ _ _ fit.2) _)
  have eq (i : Nat) (hit : low m l h i) : i = b := by
    obtain ⟨a,d⟩ := Bool.and_eq_true_iff.mp hit
    have z := ge i a
    have y := of_decide_eq_true d
    split at z <;> first | assumption | omega
  unfold out at e
  dsimp only at e
  split at e
  · have z : 24 ≤ (bits h).length := good.size ▸ mon _ _ _ fit.2
    exact Nat.not_lt_of_ge z (of_decide_eq_true e)
  split at e
  · have z : (bits l).length ≤ 24 := (mon _ _ _ fit.1).trans good.size.le
    exact Nat.not_lt_of_ge z (of_decide_eq_true e)
  split at e
  · obtain ⟨a,d⟩ := Bool.and_eq_true_iff.mp e
    exact Nat.not_lt_of_ge ((mon _ _ _ fit.1).trans (good.upper _ (fit.1 _ a))) (of_decide_eq_true d)
  split at e
  · obtain ⟨a,d⟩ := Bool.and_eq_true_iff.mp e
    have z := ge _ a
    have y := of_decide_eq_true d
    split at z <;> omega
  · simp only [Bool.and_eq_true,bne_iff_ne] at e
    exact e.1.1 ((eq _ e.1.2).trans (eq _ e.2).symm)

theorem impossible {m b : Nat} {v : Nat → Bool} (good : Valid m v b)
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

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
open Cert26 Cert26.L

def along (b : Nat) (i j : Fin 24) :=
  (i.val + 1 = j.val ∧ i.val ≠ b) ∨ (j.val + 1 = i.val ∧ j.val ≠ b)
instance (b : Nat) (i j : Fin 24) : Decidable (along b i j) := by unfold along; infer_instance
def mark (b : Nat) (i : Fin 24) := i.val = 0 ∨ i.val = b ∨ i.val = b+1
instance (b : Nat) (i : Fin 24) : Decidable (mark b i) := by unfold mark; infer_instance
def deg24 (b : Nat) (i : Fin 24) :=
  ((List.finRange 24).filter fun j => decide (along b i j)).length

set_option maxHeartbeats 9000000 in
theorem ranges : ∀ b : Fin 24, 2 ≤ b.val → ∀ i : Fin 24,
    let y := if mark b.val i then 1 else 2
    deg24 b.val i ≤ y ∧ y ≤ deg24 b.val i + if i = 23 then 1 else 0 := by decide +kernel

theorem lengths {α : Type} {s t : List α} (a : s.Nodup) (b : t.Nodup) (h : ∀ z, z ∈ s ↔ z ∈ t) :
    s.length = t.length :=
  Nat.le_antisymm (a.length_le_of_subset (fun z e => (h z).mp e))
    (b.length_le_of_subset (fun z e => (h z).mpr e))

def light (t : Fin 24 → Nat) (z : Nat) := decide (∃ i, t i = z)
theorem good (t : Fin 24 → Nat) (b m : Nat) (bb : 2 ≤ b ∧ b ≤ 23)
    (inj : Function.Injective t) (bd : ∀ i, t i < 64)
    (link : ∀ i j, t j ∈ Cert26.adj (t i) ↔ along b i j)
    (pins : ∀ i, m.testBit (t i) = true ↔ mark b i) :
    Valid m (light t) (t 23) := by
  have nd : ((List.finRange 24).map t).Nodup := (List.nodup_finRange _).map inj
  have inside (z) (hz : light t z) : z < 64 := by
    obtain ⟨i,rfl⟩ := of_decide_eq_true hz
    exact bd i
  have both (i : Fin 24) :
      ((Cert26.adj (t i)).filter (light t)).length ≤ budget m (t i) ∧
      budget m (t i) ≤ ((Cert26.adj (t i)).filter (light t)).length + if t i = t 23 then 1 else 0 := by
    have n : ∀ x : Fin 64, (Cert26.adj x.val).Nodup := by decide +kernel
    let l := (List.finRange 24).filter fun j => decide (along b i j)
    have eq : ((Cert26.adj (t i)).filter (light t)).length = (l.map t).length := by
      refine lengths ((n ⟨_,bd i⟩).filter _) (((List.nodup_finRange _).filter _).map inj) ?_
      intro z
      simp only [List.mem_filter,light,decide_eq_true_eq,List.mem_map,l,List.mem_finRange,true_and]
      constructor
      · rintro ⟨a,j,rfl⟩
        exact ⟨j,(link i j).mp a,rfl⟩
      · rintro ⟨j,h,rfl⟩
        exact ⟨(link _ _).mpr h,j,rfl⟩
    rw [eq,List.length_map,budget]
    simp only [pins,inj.eq_iff]
    exact ranges ⟨b,by omega⟩ bb.1 i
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

end Q6TwoAxis.Pair26
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
open Cert26 Cert26.L
theorem pinTable : ∀ i : Fin 64, host.testBit i.val →
    (deg host i.val = 0 → i.val = 25) ∧
    (deg host i.val = 1 → i.val = 0 ∨ i.val = 10) := by decide +kernel

theorem pinsHeavy (z : X) (hz : ordered 26 z) (f : Word → Nat) (hf : Iso f)
    (hm : ∀ a, host.testBit (f a) = true ↔ ∃ i, z i = a) :
    f (z 27) = 25 ∧ ((f (z 0) = 0 ∧ f (z 26) = 10) ∨ (f (z 0) = 10 ∧ f (z 26) = 0)) := by
  let w := f ∘ z
  have hit (i) : host.testBit (w i) := (hm _).mpr ⟨i,rfl⟩
  have cover (a) (ha : host.testBit a) : ∃ i, w i = a := by
    have nd := (List.nodup_finRange 28).map (hf.inj.comp hz.1)
    have sub : (List.finRange 28).map w ⊆ Cert26.bits host := by
      intro x h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (hf.bd _),hit i⟩
    have eq : ((List.finRange 28).map w).length = (Cert26.bits host).length := by rw [List.length_map]; decide +kernel
    have bd : a < 64 := by
      by_contra! l
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : host < 2^64) (Nat.pow_le_pow_right (by decide) l))
      simp [this] at ha
    have h : a ∈ Cert26.bits host := List.mem_filter.mpr ⟨List.mem_range.mpr bd,ha⟩
    by_contra no
    have no' : a ∉ (List.finRange 28).map w := fun e => no (by simpa using e)
    have n : (a :: (List.finRange 28).map w).Nodup := List.nodup_cons.mpr ⟨no',nd⟩
    have big := n.length_le_of_subset (show a :: (List.finRange 28).map w ⊆ Cert26.bits host by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hh
      · exact h
      · exact sub hh)
    simp only [List.length_cons] at big; omega
  have iff (i : Fin 28) (a : Nat) :
      a ∈ (Cert26.adj (w i)).filter host.testBit ↔ ∃ j, seq 26 i j ∧ w j = a := by
    rw [List.mem_filter]
    constructor
    · rintro ⟨e,t⟩
      obtain ⟨j,rfl⟩ := cover _ t
      exact ⟨j,(hz.2 _ _).mp ((hf.link _ _).mp e),rfl⟩
    · rintro ⟨j,e,rfl⟩
      exact ⟨(hf.link _ _).mpr ((hz.2 _ _).mpr e),hit j⟩
  have n : ∀ i : Fin 64, (Cert26.adj i.val).Nodup := by decide +kernel
  have one (i j : Fin 28) (e : ∀ k, seq 26 i k ↔ k = j) : w i = 0 ∨ w i = 10 := by
    apply (pinTable ⟨_,hf.bd _⟩ (hit i)).2
    exact lengths ((n ⟨_,hf.bd _⟩).filter host.testBit) (List.nodup_singleton (w j)) (by
      intro x; exact (iff i x).trans (by simp [e,eq_comm]))
  have iso : w 27 = 25 := by
    apply (pinTable ⟨_,hf.bd _⟩ (hit 27)).1
    have empty : (Cert26.adj (w 27)).filter host.testBit = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨j,step,_⟩ := (iff _ _).mp hx
      unfold seq at step; omega
    change ((Cert26.adj (w 27)).filter host.testBit).length = 0
    rw [empty]; rfl
  have a := one 0 1 (by intro k; unfold seq; omega)
  have b := one 26 25 (by intro k; unfold seq; omega)
  have ne : w 0 ≠ w 26 := (hf.inj.comp hz.1).ne (by decide)
  exact ⟨iso,show (w 0 = 0 ∧ w 26 = 10) ∨ (w 0 = 10 ∧ w 26 = 0) by omega⟩
end Q6TwoAxis.Pair26
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
open Cert26 Cert26.L

def touch (b : Nat) (i : Fin 28) (j : Fin 24) :=
  (i.val = 27 ∧ j.val = 0) ∨ (i.val = 0 ∧ j.val = b) ∨ (i.val = 26 ∧ j.val = b+1)

def hiMask (m : Nat) := ((2^64-1) ^^^ host) ||| m
def Reject (m : Nat) := ∀ {v : Nat → Bool} {a : Nat}, Valid m v a → Fits v m (hiMask m) → False

theorem sceneFit (b : Nat) (bb : 2 ≤ b ∧ b ≤ 23)
    (z : X)  (y : Fin 24 → Word) (hy : Function.Injective y)
    (ey : ∀ i j, edge6 (y i) (y j) ↔ along b i j)
    (meet : ∀ i j, z i = y j ↔ touch b i j)
    (f : Word → Nat) (hf : Iso f) (hm : ∀ a, host.testBit (f a) = true ↔ ∃ i, z i = a)
    (x0 : f (z 27) = 25) (m : Nat)
    (pin : ∀ i, m.testBit i = true ↔ i=25 ∨ i=f (z 0) ∨ (b<23 ∧ i=f (z 26))) :
    Fits (light (f ∘ y)) m (hiMask m) := by
  let t := f ∘ y
  have eq (i j) : t j = f (z i) ↔ touch b i j := by
    rw [←meet,←hf.inj.eq_iff,eq_comm]
    rfl
  have p (j) : m.testBit (t j) = true ↔ mark b j := by
    rw [pin,←x0,eq,eq,eq]
    unfold touch mark
    omega
  constructor
  · intro i h
    apply decide_eq_true
    rw [pin,←x0] at h
    rcases h with h|h|⟨l,h⟩
    · exact ⟨0,(eq 27 0).mpr (by unfold touch; omega) |>.trans h.symm⟩
    · exact ⟨⟨b,by omega⟩,((eq 0 _).mpr (by unfold touch; dsimp; omega)).trans h.symm⟩
    · exact ⟨⟨b+1,by omega⟩,((eq 26 _).mpr (by unfold touch; dsimp; omega)).trans h.symm⟩
  · intro i h
    obtain ⟨j,rfl⟩ := of_decide_eq_true h
    change (((2^64-1) ^^^ host) ||| m).testBit (f (y j)) = true
    rw [Nat.testBit_or,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true (hf.bd _)]
    cases he : host.testBit (f (y j))
    · rfl
    obtain ⟨i,hi⟩ := (hm _).mp he
    have a := (meet i j).mp hi
    exact Bool.or_eq_true_iff.mpr (.inr ((p j).mpr (by unfold touch at a; unfold mark; omega)))

theorem scene (cap : Cap) (b : Nat) (bb : 2 ≤ b ∧ b ≤ 23)
    (z : X) (hz : ordered 26 z) (y : Fin 24 → Word) (hy : Function.Injective y)
    (ey : ∀ i j, edge6 (y i) (y j) ↔ along b i j)
    (meet : ∀ i j, z i = y j ↔ touch b i j)
    (cuts : ∀ e d : Nat, ((e=0 ∧ d=10) ∨ (e=10 ∧ d=0)) →
      ∃ m, Reject m ∧ ∀ i, m.testBit i = true ↔ i=25 ∨ i=e ∨ (b<23 ∧ i=d)) : False := by
  obtain ⟨f,hf,hm⟩ := classify26 cap z hz
  obtain ⟨x0,ends⟩ := pinsHeavy z hz f hf hm
  obtain ⟨m,cut,pin⟩ := cuts _ _ ends
  let t := f ∘ y
  have eq (i j) : t j = f (z i) ↔ touch b i j := by
    rw [←meet,←hf.inj.eq_iff,eq_comm]
    rfl
  have p (j) : m.testBit (t j) = true ↔ mark b j := by
    rw [pin,←x0,eq,eq,eq]
    unfold touch mark
    omega
  have valid := good t b m bb (hf.inj.comp hy) (fun i => hf.bd _) (fun i j => (hf.link _ _).trans (ey _ _)) p
  exact cut valid (sceneFit b bb z y hy ey meet f hf hm x0 m pin)

theorem upper (m : Nat) (hm : m < 2^64) (i : Nat) (hi : 64 ≤ i) : m.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hi))

end Q6TwoAxis.Pair26
end

open Q6TwoAxis
theorem Q6TwoAxis.Pair26.from_cap (h : SnakeInBox.LongestSnakeInTheBox 5 ≤ 13) :
    ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False := by
  intro z inj rel
  have := FiveWordBridge.from_graph h 14 z ⟨inj,rel⟩
  omega
namespace Cert26.L
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem noL3 {v : Nat → Bool} {b : Nat} (g : Valid 33555457 v b) (f : Fits v 33555457 3952670153200324469) : False := by
  let c := 0x50110b022408102040b612f7af162d810206f09b276702026044267e06f09b6f093b32ede040c4088c50c0810204404444856af8103784d8bcf097b74f0204088088890b1810203c0443c7cbe70989381021022214f9c2639c226dd9a3580883011036c044d00890060220680f8110f8c0440c79e34810204f097a34f02026044268f7849d9ed09a376cb8111f022405a1361808818f1f4c0890204204442c604084088853e7098a366bc23e4e040de1334f01684786022066cbc23ebc226dcb9666139600886048ba8089d0111d440448c089081131022314302040816c27ab16af8103784d8bcf097b78e1214f02062044624e062044639c226de3849e384859a3aa13a45c8113d02240e8088ea04081081110a7475427489e40e8088ea04081081110a747542748bd84f16bdc408908112040e8088e93c0aa13a8e127448d0c0819c2268e067091e7089b7c612167cc27ac58022182408825c95085aa40a888171204081b2111b3479020409d0889deafb10890204e8444ebe07909a5b097bd78b16c08102040810205b09eac78d1b2d5e9e040810207909eac78d1b40810205b09eac5abf784d93b3809a1109c079088793422133f0202f08f93de136de127665dbc6844850898a1118a19d0897a112044844450314223189088890ad5f02040810224222242f1a3681013422133fbc26c5e784bdba7cd0898a112047093c484444858a68445d088fa111e4221e3e5f384c49c081bc26c5e044844450a1110a7ce131ce1136ecd1ac844406881b6422688445908880d1033c8447d0887d01a2063cf1a6e84481020404068818f2d5f020203440c7a784bd1a7810101a2063d03384c534221347bc24ecf684d1bb65d088fa112040810204484444cd8a146b426c80d1031e3e9a11334226284485088858c08080d103368112111142844429f384c51b35e11f2702040ce13146ce0409e12f47bc2669e06d09a2d08f203440cd97847d7844db972ccc272245b2844409882794227a844a9089d2111d4484481021422216702384ce1422214e8ea84e913ca9089d2111d4484481021422216702384ce1422214e8ea84e917b09e2d7b8a112142246844a9089d2111d2781020404068819b172d542751c24e891a181020405e11f2c5c9c0811c24e8b3844d1c081bc24e5f3848f3844dbe3090b3e613d62813104b92a10b55020408102d84bdebc58b604081bc26c9d9c0809951099f81bc26dbc24eccbb7810312a231430204081115111215abe040de1362f3c25edd3c0810222a22242c604080f1510f1f2f9c2624e04084a88853e7098e7089b7668d62a2143440db151342a240286881a03e5443e50d1031e78d2040813c25e8d3c080995109a3de12767b4268ddb2e5447ca8901684d8a1a2063c7d32a24081095110b1810212a2214f9c2628d9af08f938103784cd3c05a11e2868819b2f08faf089b72e5a04081b1711b3479020409cb889deafb0b890204e5c44ebe07909a5b097bd78b16c08102040810205b09eac78d1b2d5e9e040810207909eac78d1b40810205b09eac5abf784d93b380997109c078b887932e2133f0202f08f93de136de127665dbc65c484b89897118a19cb89797120445c4450312e23188b88890ad5f02040810222e22242f1a36810132e2133fbc26c5e784bdba7ccb8989712047093c45c444858a65c45cb88f9711e2e21e3e5f384c49c081bc26c5e0445c445097110a7ce131ce1136ecd1ac5c42c6881b62e2685c458b8858d1033c5c47cb887cb1a2063cf1a6e5c481020402c68818f2d5f020163440c7a784bd1a78100b1a2063d03384c532e21347bc24ecf684d1bb65cb88f971204081020445c444cd8a146b426c58d1031e3e9971332e2625c484b88858c08058d1033681117111425c4429f384c51b35e11f2702040ce13146ce0409e12f47bc2669e06d09a2d08f163440cd97847d7844db972c2e0408103784d93b72f02040ce131268e040a93884d1c0de136de1272edd9c0a86881a040810168418f3c690206f093b3da1346eda04080b420c78fc08103384c51b35e11f270202d083365e11f5e1136e5cb4081020758c462851a781d27109c081020405e1133ef1a3681017844cfef09b276e5e0408103a7a21e3e5c9c081023849d0b18102074f443c7cbe709893470206f09b27819c2639c2268e0405e11f27bc26dbc24e5dbb3e9689d0d10375b44eb48903a1a20681d3f10fad0831e78d204080b420c793c080b420c7b7849d9ed09a376dd2f13a7e2405a1365a1063c7fa4e24081d43110b18102384853e7098a366bc23e4e040de1334f016847968419b2f08faf089b72e59d408102040b612f7af162d810206f09b27670202f0899f81bc26dbc24eccbb78110d10340810202d0831e78d2040de12767b4268ddb40810168418f1f81020450c442c59af08f93810168419b2f08faf089b72e5a040810168419b172d0204080b420cd8b968102062f443c7cbc0810168418f36810168418f405a11e5a1066c5cb314302040816c27ab16af8103784d8bcf097b78e1214f0206709893819c2639c226de3849e384859a3aa13a4454216a9984e598424c108198903110c404c48102040de1364edcbc08102040f443c7cb938103784d93c0de136de1272edd9c0806881a040810168418f3c690206f093b3da1346eda04080b420c78fc0810318223146cd7847c9c080b420cd97847d7844db972c542542d984604f3044c608902040810204081020405a1062e59b3478b16af4e8e04080bc23e58be70919381037849cbe7091e7089b766c7d8224080b882e0750447454216a9e4080b882e0750447454216abd84f16f3098bd6611866109731151232a24e544bca890204081020402868818b966cd1e3d81020408100a1a2062e59b34796c27ab2040b612c7ac1510c144c412e56afdca890204080513104b978d20402898825ced09a166d020144c412e602f08fa6544265b784d8bcf097b74f0312a231810202f08f962f8951189381033844d8b054430513104b9810206d09a166d0202f08f96de1362f9c2639c226de3849d9a388b891971272e25e5c464b88c1710c40810312e23178b20625c4636c258f582e21872b57ee5c4810204060b8861cbc69020305c430e7684d0b36810182e21873017847d32e2132dbc26c5e784bdba764b88c1710c4081020405e11f2cf4b9381cc27b9c226c582e2187302040da1342cda0405e11f2dbc26c5f384c73844dbc7093b347020408102d84bdebc58b604081bc26c9d9c080bc2267e06f09b6f093b32ede0443440d0204080b420c79e3481037849d9ed09a376d020405a1063c7e040c6288c59af08f93810168419b2f08faf089b72e5a040811bd10f1f2f020405a1063cda0405a1063d016847968419b172d0204080b420c78b9681020405a1063c5cb408102040810168418b966cd1e3d8102040810168418b966cd1e5b09eac5abe04081b426859b4080bc2265b784d8bcf097b74f02040810202d0831e3e5cb31810202f08f962f9c2624e040de1362f9c2639c226de3849d9a36613966118122e04081017844db972d0204081bc24eccbb7810206d09a376d0202f08f9380bc23ebc226dcb96310204081bc24eccbb7810206d09a376d0202f08f9380bc23ebc226dcb9660988604c08102067089b766c6040f613c5bcc262f59846198425cd509d4509195085aa450951212e20baa189d4311d15085aa849890204080bc23e4cbb7810206d09a376d0202f08f9380bc23ebc226dcb962a12a16cc272cc23027166262c44318931204081017844cfb72f020405a1063cda0405a1063d016847968419b172c542542d984604e6cc4cd8886332624081020405a1063c7cb962a12a16cc2302594e2309c4309931204080fa710f9e2c542542d84e218130185e2188100a84a85b0bc4302603ec4431020150950b6611812f3311e6221878989020408102d84bdebc58b4a84a85b308c093c7e0402a10b550182e20b81d3111d15085aa31020744c474aa0405a1066c542542d984604af08f962e4e04066118130203308c098101984604c08100a842d5188100a84a85b308c095abd3c0810203308c0978d20406611813b42685b7849db40810203308c093c7e0406611812bc23e5b784db7849cbe7089b767020408100b1a2066c5cb0b810204080b420cd8b967454216ab984f7184cd9846198425cb18ca89197105d51c4ea388e8a842d5464c481020405a1066c5cb150950b6613966118130332e20b81d6711d15085aa8100a84a85b309cb308c0980997105c0e9388e8a842d54080542542d984e584e2181302015085aa80cc272c2f10c098100a842d54066139661181301e2e20b81d3d11d15085aa8100a84a85b309cb308c093c7e0408058d1033617020405a1066ce8a842d54080542542d984e5984604af08f962e4e0402a10b5501984e5984604c080cc230260406611813020408101984604af5ab20406610973e4258f5e34810168418f40661396611813b426859b4080c2f10c098101984604c08054216aa03309cb308c093c7e0402a10b5501984e5984604af08f96de1362f9c226dd9c09cb882e0753c47454216aa0402a12a16cc272cc2302605e5c41703abe23a2a10b55020150950b66139661181302015085aa80cc272cc230260402a10b5501984e5984604c08054216aa03309cb308c098100a842d54066139661181302015085aa80cc272cc230260405a1063d01984e5984604c080cc230256847968418b966cd1e2c8101984604c080cc2302604066118130203308c098101984604c05a11e5a1062e59b347903d84f19846198425cdb0963d5abe0402a10b5501984e5984604c080cc2302604066118130204080cc230256ac810198425cf90963d78d20405a1063d01984e5984604ed09a166d0202f0899f80cc272cc230260406611812bc23ebc2265b784d8bcf097b78e1334f0c2628e084890810882074088ea110840ec474a88e97105c0aa13a8a1232a10b548a176262ec481020408054216a8b17270206f08bb6ce1136ecd8c081033844dbb38102784bdbc7099a786131470424484084410140442c0882fd02240e8088ea040811c242cd1d509d227903a0223a8102047090b347542748bd84f1695085aa40a88817105fa844a9089d2111d448448102384853c08e1278e121668ea84e913ca9089d2111d448448102384853c08e1278e121668ea84e917b09e2d2a10b5443d8224080b882e0750447454216a9e4080b882e0750447454216abd84f16c4544810207b09e2d4f0207b09e2d8e127668e22e2465c4810204f097b7790204f09baff613c5a9e040819c226dde40819c226dfd84f16c7093b3462e040f613c5b542751424654216a91408100a842d53c8100a842d57b09e2d8102015085aa7902015085aaf613c5b0207b09e2d8103d84f16c081ec278b60408054216a9e408054216abd84f16962e4e04081bc22ed9e4081bc22edbd84f16e7089b766c6040f613c5b02040ce1136ef2040ce1136fec278b59c08102784bdbbc8102784dd7fb09e2d8e1334f0c2628e08489081088207af8111f4221081f8901f2e20b811424654216a9140810203e9c426dd9b18102384cd3c3098a382122420422081e0223c8442103d1203c5c417022848ca842d5228102040793884dbb36302047099a786131470424484084410140442c0882e00c0440d0206d09a371808819b15085aa40a88817105ac844406881a04081020408102047090a2469d7ad58f1a4081bc24ecf684d1ba03440cd8a842d5108100d1034081b4268dd68419b4081023849d9a388b89020402c68819b278100b1a2066d1c24ecd18b81542751424654216a914080b420cda0405a1066d020402a10b541a040ce1136eb420cd99b1810202d08336670202d083368e1334f0c2628e08489081088202c7a02e844210204109121021104101342210810208489081088208100084410408054216aa0428442102084880844102163020402a10b544204082121440422083384c51b32702015085aa80817105c0815427488a842d5108102015085aa4502043098a3821224204220817844cb4081bc2669e0402a10b5503784db784cd3908102015085aa4502043098a382122420422081784597844dbbf08f177613d3ecc272cc230cc21274e022207448102040816c25ef5e2c5b0204088e88890a7810223a222430223a2228e1214ecd1c08101f3a21f6c5933a2408109d110b181017847cb67098a3664e0408099d109966d0204f097a3de1364f0202c7442c4f784db7849d9b72ecc272713104982101d1223a2467449ce8979d12040b613d590183a2183898825cad5f020403898825cb68100e2620973bc26c5e784bdba7810313a231270183a2183898825cc081bc26c5f384c73844dbc7093b3468a13a26274481020405e11f2c5c9c081bc24e5f3844dbb3818c266c1d10c1c4c412e58c674481020405e11f2c5c9c081bc26c5f3844dbb38102040b612c7ab57c081bc26c5e784bdbc7099a7861314704244840844100c04440689020408102d84bdebc58b604081bc26c9d9c081bc26c9e06f09b6f093b32ede040c4688c50c0810204434444856af8103784d8bcf097b74f0204088688890b18101f1a21f2f9c2624e04084688853e7098e7089b7668d984e491a209304201a2443448c68938d12f1a240816c27ab20303443048d104b95abe040810201234412e5e346d0201234412e7784d8bcf097b74f02062344624e0303443048d104b98103784d8be7098e7089b78e127668d142344c4689020407c6887cb9381037849cbe7089b76703184cd81a2182468825cb18c689020407c6887cb938103784d8be7089b76702040816c258f56af8103784d8bcf097b78e1334f0c2628e084890810882058088b2112040810205b097bd78b16c0810225a222429e04089688890c0896888a384853b346cc272b13104982102d1225a246b448102784dd7c06168861626209729e02c4c4130185a2185898825cc7093b3468a15a240810164e2136ece030b4430b13104b963020405898825cb38102784dd7c7099a7861314704244840844106c044d00890204081020408e121668d3af5af604081020408e121668d3af5be427ab2040e61317ac0110c1204412e5e34dc0890204080481104b95abe0402408825ccf097a34f0202604426c6067098a6044268f7849d9ed09a37d9089a21119422204c413020408102040811c242cd1a75eb563181e4259cc262f502620972f1a6e84481020404098825cad5f020204c412e6784bd1a781013422136303384c534221347bc24ecf684d1bc0810204709121668e0408102384890b3470204081020408e121668d3af5af604081020408e121668d3af5be427ab1e34810204f097a34f02067089a3de12767b4268dd984e598424c10da089a4112040f213d59019846198425cbc690204066109729e0406610973bc24ecf684d1bed144d22890207909eac80cc230cc212e5e34810204080cc212e56af4f02033084b9de12767b4268de040da13769019846198425cc08102033084b978d2040810198425cbc6902033084b9810198425cc0810198425cac81ec2736c258f5e345abe0406610973b42693c25edd3c080cc212e604066109730207909eac80cc230cc212e5e3481b42699c2639c226de3849d9a3450204081e4258f5e348103784cd3ed09a378103684dda408102040f213d58f1a1381b42699c226dd9c0c6133661186610972c6040da13769020408103c84b1ebc684e06d09a67089b76702040810205b0963d78d16af81b42693c25ede384cd3c3098a382122420422081b407c0887e040819c2628d9af08f938103984f58b004430481104b98102067098a3670204f097a3de1334ebc23ebc226dd9422204c41302040f613c5af6040c612167cc27ac50262097302040ce13146ce0409e12f47bc2669d7847d7844dbc081020408113f11133628519f8102067098a366bc23e4e040de1334ebc23ebc226dd984e598424c1081017847c9c06611866109730206f099a75e11f5e1136f0202f08f9380cc230cc212e60406610972bc23ebc226de0464c413019846198425cc080cc212e604066109730205b09eac80cc230cc212e56af813c25ebc23ebc226dd3c08102033084b9627e067098af08fb7819c262bc26ebc23e4e3849d9a3450202f08f9380bc23ebc226de0405e1136f0202f08f9380bc23ebc226dd9c0c6133661186610972c604066109730202f08fb780bc26ebc23e4d9c0810205b0963d5abe02f08faf089b78e1334f0c2628e08489081088205a1362e5833c0447908902040819c2624d9b7810204f097b74f0206709893819c2639c226dd9a36613966109304207a244f448de890204080cc212e56af810198425ccf097b74f02033084b9819c2639c226de3849d9a3450bd12040819c226dd9c0661186610972c6040819c226dd9c0813c25ede384cd3c3098a382122420422081f0223e8448102040816c25ef5e2c5b0204089f88890a7810227e222430227e2228e1214ecd1b309cb3084982103f1227e246fc48102784dd7c06611866109729e0407d3884dbc06611866109731c24ecd1a285f89020407d3884dbb380cc230cc212e58c08101f4e2136ece0409e1375f1c2669e184c51c1091210211040b8111742240810204089788899b1428d984e5726209304205e244bc48102384cd3c06178861726209728d140810172620972c60408e1334f0c2628e08489081088204c0889a112040818a7118a146cc27299310498210271224e2469c49d3897a712040b613d590184e2184c98825cad5e9d1a28102184c51c0613886132620973042448408441066044cd08901984e598424c1081993104c06611866109720422082040c62888904080cc212600848084204485089020408102d84bdebc58b598424c108101826218130424404220810c0e613dc6121661186610972c60402408825cc0880888a1022214f020204c412e6044844450a1110a78102384853b309cb30849821020408102d84b1ead5e9e04066109731c24e8a04066109731c24f042448408441067098a3664e040810201204412e5e346d02067098a3de136670204f097a3de136de1334f02040810102620972f1a368103384c51ef09b338102784bd1ef09b6f099a78103784d99c0de136de1334ecc272cc2126084081bc26cce06f09b6f099a78103784cd3c066118661097302040810198425cbc68da06f09b67098b381bc26d3c25f1c2669d1a281033862334f0206f093b380cc230cc212e58c081bc26cce04f097c7099a7861314704244840844102f089b72e7d60222c84481020408e1214ecd1b309cac4c41260840b4489689020405898825ca78101626209731c24ecd1a2810202c4c412e58c0811c2669e184c51c1091210211041b011340224081e427ab203004430481104b978d2040813c25e8d3c080981109a3de12767b4268df64226884480813104c081cc262f502620972f1a408102784bd1a7810134221347bc24ecf684d1bc0810207909eac78d2040de12767b4268dd984e598424c1081020406610972f1a4081bc24ecf684d1bc08102033084b978d2040de12767b4268de040661097302040810205b0963d78d16af81b42693c25edd3c08102033084b978d2067098e7089b78e127668d14081b4268de040819c226dd9c0661186610972c6040819c226dd9c0813c25ede384cd3c3098a382122420422081b2e0444c089020402408825cb181021022214f9c2628d9938102067098a3670204f097a3de1334ebc226dd74222684481020204c412e58c0810a1110a7ce13146cc9c08103384c51b38102784bd1ef099a75e1136f02040819c2628d9938103784cd3af089b766139661093042040810198425cb3270206f099a75e1136f02040810198425cb1664e0406610972bc226de040661097302040810132620972b5793813c25ebc226dd3c0819c262de067098af09b938e127668d14080bc226de04080bc226dd9c0661186610972c604080bc26e4d9c080bc226de384cd3c3098a382122420422081684d8bbd08f963a1063c7011103a21080e8911d12040813c25edd3c0819c226de3849d9a34502040819c226dd9b18102384cd3c3098a3821224204220806022203442100d1221a2408102784bdba781033844dbc7093b3468a04081033844dbb36302047099a7861314704244840844102c044590884204081023849d9a34502043098a3821224204220820408101d847debc690206f093b3da1346fb21134422407d0887e0790963b08fbd78d2040813c25e8d3c0809a1109a3de12767b4268dc84081b4268de040da1346f020409e12f6e9e040ce1136f1c24ecd1a28102040ce1136ecd8c0811c2669e184c51c1091210211040da03a84421020410912102110410207b09e2d810202f089b7790202f089b7f613c5a4204081023849d9a34502043098a382122420422081ec0800422081d84f5784dd7844cfad09b172c19e7623ab4480ea1108408104244840844103680ea1108408104244840844102d09b172cf0111e4221081020408e127668d140810c2628e084890810882080b21108408104244840844104081ec278b604081b426ed1e4081a2111a37f613c5a4204081023849d9a34502043098a382122420422081b4081ec278b604080bc226dde4080bc226dfd84f169081020408e127668d140810c2628e08489081088205a1362e59ec081020408e1214ecd190810208489081088207e1177a1167613d3e7420c79984e59846198424e95095150858e64488c0910c122448102040816c25ef5e2c5b0204088488890a7810221222243022122228e1214ecd1c0810203c2443c7d993810202d09b1e3f02040ce13146cd7847c9968103784d93c05e11f4c4884cb4080bc22c4f784db7849d9b72e5421c2d81221813c8913d122402c4882e04080f423e58f150858e7900b1220b810203d08f963c542163bd84f16bdc448908912044244450204f097b788488893a34302067089a3819c2479c226df184859f309eb1604886198425cd4244e8488ea21224081889118a18102784bdbc7090a781033844dbc7093c7090b347542748b9122408102a84e913c8102a84e917b09e2d7b02040811c24e891a181033844dbe3090b3e613d62c0910c1224412e4a8438a842d53a244f448900b1220b81020405a1362e58f150858e7900b1220b81020405a1362e58f150858ef613c5b02040aa13a44f2040aa13a45ec278b4a8438a842d53d7c488f09116122402c4882e040da1346e54216a9b1680f422c542545421638f4080bc22c4e01508715085aa8103784cd3af08b2f089b77e11e2eec27a7d984e5812218661093ac8b11816218245890204081bc24ed9bb381020408102040da1166cd1e374ef57d82c48102040810368459b346e9d7c0f2134b612f7af162d810311623143022162228188b118c42c444853c0885888a0404c5884d8c42c444860409e12f6f10b11147090a7668d7162262c45c588f8b11e1621e3ecc9ae2c47c58902040810221622266c50a35a1363c7d3162408108b110b181021162214f9c2628d9af08f932d0204081013162133ef1a368102784bd1ef09b27810168479b2f08fa62c4265a040ce13147017847d784589ef09b6f093b36e5ca84385b02c4302791627a2c42858858b1059c2c481020405e1136e5cfc080b426c5de847cb1e2a10b1cf0a162162c41670b1204081017844db973f0202d09b177a11f2c78a842c77b09e2d7b88b121162462c4885888a0408102040810202d08f172cd9a3c58b57c081bc26c5e784bdbc42c4449d1a181020405e11f2c5c9c080542163b3844d1c081bc24e5f3848f3844dbe3090b3e613d62c0b10c33084b9a8589d0b11d442c48c58908b131162314302040816c27ab16af8103784d8bcf097b78e1214f020622c4624e0622c4639c226de3849e384859a3aa13a45c8b13d16240e8588ea0408108b110a7475427489e40e8588ea0408108b110a747542748bd84f16bdc458908b12040e8588e93c0aa13a8e127448d0c0819c2268e067091e7089b7c612167cc27ac58162182458825c9508715085aa74589e8b10a162162c41670b11e162408103684dda3681017844dbad09b172c78a842c73c2858858b1059c2c47858902040d0588d1bb681017844dbad09b172c78a842c77b09e2df458903a1623a8102047090b3475427489e40e8588ea040811c242cd1d509d22f613c5a5421c54216a9ebe2c478588b0b10a162162c4170204081020408102384851234ebd6ac78d2040de12767b4268dca842d5362d02040811c2429d9a37a1162a12a2a10b1c7a040810204081020408110b11121469d7ad58f1a362d02040ce13146cd784589c080bc22c4ca8438a842d5408054216aa06f09b6f099a75e1165e1136efc23c5dd84f4fb309cb02c430cc212742943442c689020408102d84bdebc58b604081bc26c9d9c08098d1099f81bc26dbc24eccbb7810311a23143020408110d111215abe040de1362f3c25edd3c0810221a22242c604080f0d10f1f2f9c2624e04084688853e7098e7089b7668d984e581a218122ea1a2743447510d12040c4688c50c0813c25ede384853c0819c226de3849e384859a3aa13a45c8d12040815427489e4081542748bd84f16bd81020408e127448d0c0819c226df184859f309eb1606886091a2097254216a9d1a2143442c6882e040815427489e4081542748bd84f1695085aa7af8d11e1a21e8102040ce13146cc9c081bc2669d7844dbbc3443c5dd84f4fb309cb034430cc2127562a23c5447ca887cf6c544d0a890207909eac80c1510c144c412e5e34810204f097a34f02026544268f7849d9ed09a375a11e6cb1711e2e23e5c43e7b62e2685c480c1710c4081cc262f582e21872f1a408102784bd1a7810132e21347bc24ecf684d1bad08f3681020408e1214ecd1c08102047090a7668e040810205b097bd78b16c0810227e222429e04089f88890c089f888a384853b3467cf40810207909eac78d2040de12767b4268dd68479b3309cb308c091703a5a23a8102047090b347542748a040e613d62c2d10c2c4c412e6074f4475020408e121668ea84e914081cc27ac59846198425cd4fc4e9f88ea27e240811c2429e047093c7090b347542748a04081ec278b5ec0818c242cf984f58b308c33084b93e7a040aa13a45019846198425cc081542748a03308c33084b9810207909eac75020408e121668ea84e914081cc262f59846198425cbc6902033084b981020406610972b57c0811c2428a784bd1a781033844d8c0ce131ce11347bc24ecf684d1bad08f362a10b55020407613d3e7a040da1346eb423cd962e23c5c481020408e1214ecd1bb09e9f3d0204080ec23ef5e3481037849d9ed09a375a11e6c2e0407611f7b02040f613c5af6040aa13a44ec27a7cf40810203b08fbd78d2040de12767b4268dd68479b15085aa6613966118661093b0202f08f9380c1510c144c412e6040de1334ebc23ebc226de0305c4310207309eb160b8861cc081bc2669d7847d7844dbc080bc23e4e02f08faf089b76613966118122e040815427488fc08103384c51b35e11f270207309eb166118661097302040ce13146ce0409e12f47bc2669d7847d7844db95085aa8100a842d5408103d84f168b8103d84f1695085aa7b01d84f5784dd7844cfb309cb308c330849d5a1365a11e2e5a04081033844dbb3470204081bc24eccbb7810204f097b74f0206709893819c2639c226dd9a3310204081bc24eccbb7810204f097b74f0206709893819c2639c226dd9a360988604c08103d84f16bd8103184859f309eb16611866109730204080bc226dcb9f8103d84f16bb08fbd6613966118661093a7423c54254542163422c384841430109001088046ca88f9511e2a21404440a88420408102384cd3a34502043098a382122420422080b1e5ca890102a210810208489081088202d0102a210810208489081088205e1166efc23c5cfa65445ca890102a210810208489081088206f0102a210810208489081088205e1372c5e0205442102067098b702110410200108820ce137ce131469c22ecdb847c9b60446d0884206e254dc4e9b88e90c0aa13a8a12382121440422081f0223e8442102074fc47486045091c1090a20211040f0111e422108103a7a23a43022848e0848510108820803011034081b4268dc6022066cb211101a2068102040aa13a44f1a4081bc2669f684d1ba03440cd8840ea088ea040861314702040810168419b3766c60408e1334f0c2628dd218154275142470424288084410163d01742210810208485101088208102a84e9140e9088ea040811c24e851d509d222102040810c2628dd2181142470424288084410168103784cd3c081bc26cce06f09b6f099a72102040810c2628dd21811424704242880844102f08b377e11e2e7d30222684421020749c47486045091c1090a2021104101742210810208485101088208103784d93c08102040aa13a44f1a368102784bd1ef09b27210204081bc26c9dd2181142470424288084410378102a84e9140e9088ea040811c24e851d509d222102040810c2628dd21811424704242880844102f09b962f02067098b78102142221630206f093b6ce1316e42040819c26ec50c0aa13a82121440422082040800422081d408e1218a120459c26f9c2628d3845d9b708f9354d8111b4221081b8913712040818b7118b7670204f097b78e1334e8d1408102040de1176cdd9b18102384cd3c3098a382122420422081f3a22e74458e89b1d1343a24040e884204082122420422081e346c5a0207442102041091210211040bc22cdcbbe3445c6883011101a21081020408e1334e8d140810c2628e08489081088206e5df5a23e0447d088420408102384cd3a34502043098a382122420422081b40810204081121111336285190810208489081088205e1375a1362e5834081020408e121669d190810208489081088207e1177a1163a1063c7d30222684421020408100e8478327468a0403a11e0d0424484084410405d0884204082122420422082040de1364f020408103c84f563c68da0409e12f47bc26c9c840810204f097a7468a040de1364f0424484084410378102040800422081e346d02001088205a1363d02001088205a1363a11e0cbc26e58bc0819c262de04085088858c081bc24edb384c5b90810204109121630206f093b6ce1316e0422082040807423c188408104244840844106709be7098a34e11766dc23e4ca84a87362447c489020408103684d1bb62caa03d08b150950e3d0204081020150872a78d1b168103784cd3af08b377e11e2e7d3122408103784d93b78100a843952f09b962f020150872a819c26f9c2628d3845d9b708f936c588f8b10a1623c2c45858902040815427489e348103784cd3ed09a376c595408102047090b34e8de8458a84a871e5c588b0b136162682c48070b10740815427488a843953c68d8b40805421caa06f09b6f099a75e1166efc23c5cfa62c45c589020408100a843953c68da0409e12f47bc26c9dbc08101684d8f0e8102a84e91150872a5e1372c5e0408102040ce1316ed8b1e1d02067098b72a10e55020150872ace137ce131469c22ecdb847c98528688d8d1203c3443d02040de1334edde1a21e2e7e0408103784d93b72f02067098a34e11766dc23e4d5408101b844cf9e8103684d1bad08f368101384cc9ad09b2d08f178101b847c9c08102067098a3664e040aa13a44dc2267cf40810203708f9378d2040de12767b4268dd68479b4080bc26e7e02f08fa7099935a1365a11e2ea8b408102040de1334edcb9f81013845d9b708f933a11e2a12a1a1161c2420a180848008440240810204f097b74e8e0408103784cd3b72f0204081e427ab1e3481006022062fb4268ddb1681020408102d84f562d5e9dbc08103384c5bb3810204089088890ad5f02047090b39e12f6e9d1c040688197422408103384c51b38102784bd1ef099a76e5f6422688448102040810204484444851a75eb5ec081020408112111121469d7adf213d58f1a4081bc2669e02d08f203440c5f684d1bb62c420408103684d1bb62d0204081b4268ddb168102067098b7670204f097b78e1334e8d1408102040de1176cdd9b18102384cd3c3098a3821224204220820408102784bdba7470204081b426859b378102067098b767020408110b111215abe0408e121673c25edd3a30b02040813c25edd3a3810168478bc05a11e5a1176c584841430109001088046e11f6e1132a12a2a10e16cc272cc23acc230cc2126d1022140442c0882f1022420448103a0223a4f02a84ea3849d12343020408e127448e040de1272f9c246df18485995085aa62981133022402c0882e040de1276c54216a9bc02c0882e0408408885115085aace13746ce016044170202f08fb72a10b5502015085aa5e1375e11f2c9c2665d184c49a20443808830112040818c242cdb40818c242cd684d8b960d020408103184859b72e7e040c612166f423e58e8418f314c089020403a1063cde0403a1063d9c26e8d9c080bc23ede02f09baf08f964e1332e8c2624ca84a8a842c7408c4851891a3133462408103684d0b3681017847cb6f09b176ece0408100a842d52d5f0206f09b179e12f6f1c2669d1a144a88897105c0aa13a8a1232a10b55042428b1822670448e0893c112f8224080b882e0750447454216a96af4e8e040de1276d03784db7849cbe7091b7678951312e20b81542751424654216aa22a2445c41702040de1272edea84e8a842d54081020408058d1031e3e5cb0bce1378e1278a12a46cd14081020402c68819b172c2e040810202d083362e59d15085aac6133861238212242c604e2429c48d3890132e20b81d2711d15085aa4e8d0c04cb882e04509195085aa82121450332e20b810208485115085aa81037849db408102040b613d58b57a78103684d0b6f093b617020750c4748605509d41090a22a10b54de0408102015085aa5abd3c08054216aa3849d0c08e1278a12a82121459c26e8d9c080bc23ede0405e11f6f0202f09b9f81020408100a842d52d5e78fc09e12f5e11f6e9d1a1810204080bc23edd3a317022848ca842d541090a281020408102015085aa5abd3a34302015085aa8212144bc26ebc23e59384ccba30989344e8888d1204081b4268ddb4080bc23edd684d8b960d020408103784cd3b72e7e0405a1176cf423e58e8418f6304481020408100e8418f2d5e9d1c081bc24e5f3848dbb3c62899c5120403a1063d03784db7849cbb7678c7120408101684d8b960d0203d08f963a1063c9e0403a1063d9c26f1c24ecd1a28100e8418f63099c3091c10912163020408102084890b62c1a0407a11f2c7420c7a0403a1063d0204081b4268d8b0681037849db1d0831e6f02047093a2811c24f0424487384dd1b3810201d0831e3f0206f09b275e11f6f0201d08f065e1375e11f2c9c2665d184c4995095150858e40889131122422448110911140813c25ede2122224e8d0c08100a842c72381037849cbe7091b7c61216702040811c24e891a181033848dbe3090b32a10e2a10b54c531226624481037849db402a10e2a10b54de0402a10b1d00a8438a842d56709ba3670202f08fb7805421c54216aa0402a10b54bc26ebc23e59384ccba3098934458988b121162462c4885888a0408100a842c72d5f0206f09b179e12f6f10b1112746873162402c5882e04080f423e58f150858e470206f093b681bc26dbc24e5f3848dbe3090b3c458908b12040e8588e93c0aa13a8e127448d0c081023849d12381037849cbe7091b7c6121665421c54216a98a62c4cc589020408100a842c72d5e9e0402a10b1dbc24eda040de1276c5421c54216a9bc02c5882e04080f423e58f150858e8102116221445421c54216ab384dd1b381020402a10b1c78fc081bc26c9d7847dbc080bc23edca8438a842d54080542163a01508715085aa5e1375e11f2c9c2665d184c49854468850d10b1a20b81020408e127448d0c0819c246df18485995085aa6298d120408054216a9bc08054216ab384dd1b38058d105c080bc23edca842d52709997461312702040819c26e8d9938103184859a3089b144b889971204080b423cd9bc080b426c7b384dd1b3270204081117111274686040ce137478c242cd1844d88b810168479b4080b423cda04080b423cd9bc0811c2428b384dd1b32702040811c24e891a18103384dd1e3090b3461136254216aa0402a10b5502040c6121662e040c61216654216a98c05e11f4e1334613126b426cb423c5cb408103184859b18101384ccba3098933a11e2a12a2a10b1a1161c2420a1808480240810204f097b74e8e04081b4268ddb408100a1a2063c7e0402868819b2f08fb72e5a0408101e2e21e3e5dbc0810206f09b176ece0408102d84f562d5f020425c442ce784bdba74700b1a20681020402c68818f3c690206f099a7da1346ed972e23e5c480b426c58d1031e3f0206f099a780b423c58d103365e11f6e5cb0b81020405e11f6e5cb40810204f097a34ede04081b4268ddb40810168418f1f810168419b2f08fb72e59d40810202f08fb72e5a0408e1216702384ce384853a3aa13a4454216aa0408102784bdba74702040813c25edd3a3810206d09a376d0202f08fb75a1362e583408102040de1334edcb9f81016845db3d08f963a1063c542545421639184c51844c084800841083309cb308eb308db308c33084918102040de127665dbc08102784bdba78103384c49c0ce131ce1136ecd1c0646881a040810168418f3c690206f093b3da1346eda04080b420c78fc08103384c51b35e11f270202d083365e11f5e1136e5cb40810204f097b74e8e04081b4268ddb4080bc23e4e02f08faf089b72e5a04081017844db972d0204081017844db972cb204081b426e59b7909634790204081017844db972cb2040813c26e8d3db0962ff613c5af6040810168419b172d0204080b420cd8b96810204080b420cd8b96450204f097b78e1224e8d0c0819c2268e067091e7089b7c612167cc27ac5cc08102067089b7668e04081b4268ddb408102067098a3664e0405a1066cbc226dcb9681020405e1136e5cb4081020405e1136e5cb2c810206d09b966de4258d1e4081020405e1136e5cb2c810204f09ba34f6c258bfd84f16bd81020408e1214ecd1c08102047090a7668e0408102047090a7668c34081b4268dd68419b163d0202f0899680bc22cbc226ddf8478bbb09e9f661393b02040813c25edd3a38102040de1334edcbc0810207909eac78d20405a1062fb4268ddb1681020408e121669d1c08102047090b34e8e0408102047090b34e8c34081b4268dd68419b163d020405a1066c5a040de1334ebc22cddf8478b9f8102040da13768d8b408103784d93b7810168419b2f09b962f02067098b7819c26f9c2628d3845d9b708f93661396611d3702040813c25edd3a3810206d09a376d020404468818f1f810111a2066cbc23edcb9681020405a1066c5cb40810202d083362e5a040810202d083362e59140813c25ede384893a343020408e1224e8e040de1272f9c246df184859b181020404c68818f362d02040de1276cde0408e1214f9c26e8d9c080bc23ede02f09baf08f964e1332e8c2624d984e5984759846c89509515087150859108c11084810900108801082088102040de12766dcbc08102047090a746ce04080bc23e4cb4080bc2265a06f09b6f093b36e5cc408102047090a746ce04080bc23e4cb40809931099681bc26dbc24ecdb9760988604c08103d84f16bd8103184859f309eb166118661097302040f613c5af60407e11e2eec27a7d984e59846198424ec08101f8478b9f81013845d9b708f93661396611d66118661093702040c612166c60404e1332e8c2624d984e5984759846d9846198424895095150871508585091050830109001088010840108202
  have hit : verify 39 33555457 33555457 3952670153200324469 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
end Cert26.L
namespace Q6TwoAxis.Pair26
open Cert26.L

theorem singleton3 (cap : Cap) (s : Fin 52 → Bool) (q : Fin 52 → Word)
    (inj : ∀ i j, s i = s j → q i = q j → i = j)
    (rel : ∀ i j, ((s i = s j ∧ edge6 (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val)
    (b d : Nat) (sum : b+d = 22) (lo : 2 ≤ b)
    (shape : List.ofFn s = List.replicate 1 false ++ List.replicate (b+1) true ++
      List.replicate 27 false ++ List.replicate (d+1) true) : False := by
  have col (i : Fin 52) : s i = true ↔ (1 ≤ i.val ∧ i.val ≤ b+1) ∨ b+29 ≤ i.val := by
    have h := congrArg (fun l : List Bool => l[i.val]?) shape
    simp only [List.getElem?_ofFn,Fin.isLt,↓reduceDIte,List.getElem?_append,List.length_append,
      List.length_replicate,List.getElem?_replicate] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> first | omega | (rw [h]; simp <;> omega)
  let p (i : Fin 28) : Fin 52 := if i.val < 27 then ⟨b+2+i.val,by omega⟩ else 0
  let t (i : Fin 24) : Fin 52 := if i.val ≤ b then ⟨i.val+1,by omega⟩ else ⟨i.val+28,by omega⟩
  have a (i) : s (p i) = false := by
    apply Bool.eq_false_iff.mpr
    rw [Ne,col]; unfold p; split <;> simp <;> omega
  have c (i) : s (t i) = true := by
    rw [col]; unfold t; split <;> simp <;> omega
  have heavy : ordered 26 (q ∘ p) := by
    constructor
    · intro i j h
      have e := inj (p i) (p j) (by rw [a,a]) h
      unfold p at e
      split_ifs at e <;> (have he := congrArg Fin.val e; dsimp at he <;> omega)
    · intro i j
      have e := rel (p i) (p j)
      simp only [a,ne_eq,not_true_eq_false,false_and,true_and,or_false] at e
      simp only [Function.comp_apply,e,seq]
      unfold p; split_ifs <;> simp <;> omega
  refine scene cap b (by omega) _ heavy (q ∘ t) ?_ ?_ ?_ ?_
  · intro i j h
    have e := inj (t i) (t j) (by rw [c,c]) h
    unfold t at e; split_ifs at e <;> (have he := congrArg Fin.val e; dsimp at he <;> omega)
  · intro i j
    have e := rel (t i) (t j)
    simp only [c,ne_eq,not_true_eq_false,false_and,true_and,or_false] at e
    simp only [Function.comp_apply,e,along]
    unfold t; split_ifs <;> simp <;> omega
  · intro i j
    have e := rel (p i) (t j)
    simp [a,c] at e
    simp only [Function.comp_apply,e,touch]
    unfold p t; split_ifs <;> simp <;> omega
  · intro e d' ends
    refine ⟨33555457,fun g f => noL3 g f,?_⟩
    intro i
    have hit : Nat.testBit 33555457 i = true ↔ i=25 ∨ i=0 ∨ i=10 := by
      by_cases hi : i < 64
      · exact (by decide +kernel : ∀ z : Fin 64, Nat.testBit 33555457 z.val = true ↔
          z.val = 25 ∨ z.val = 0 ∨ z.val = 10) ⟨i,hi⟩
      rw [upper _ (by decide) i (by omega)]; simp; omega
    rw [hit]; omega
end Q6TwoAxis.Pair26

open private OMA.R_SnakeInBox_snake_small_dimensions_R1.hi5 from OMAReductions.R_SnakeInBox_snake_small_dimensions_R1

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1.H2 := by
  intro s q inj rel _ a b c d sum lo _ shape ha hc
  subst a c
  exact Pair26.singleton3 (Pair26.from_cap OMA.R_SnakeInBox_snake_small_dimensions_R1.hi5) s q inj rel b d (by omega) lo shape
