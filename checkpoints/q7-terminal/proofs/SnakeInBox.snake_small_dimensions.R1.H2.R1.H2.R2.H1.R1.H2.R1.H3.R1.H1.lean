import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1
import Mathlib

/- Project a separated pair along a balanced least-used coordinate.
  Incidence and parity give 15 double sets. Certified isometries send
  the hole choices to 332 classes. The binary certificates branch on
  single-column occupancy. Degree, endpoints and component sizes suffice. -/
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

theorem degree (u : Nat) (hu : 14 ≤ u ∧ u ≤ 25) (i : Fin 28) :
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

theorem allFlips (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25) (hx : ordered u x) :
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

theorem positive (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25) (hx : ordered u x)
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

theorem minimum (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25) (hx : ordered u x)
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

theorem endSignThrough5 (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25)
    (h : count u x = 1 ∨ count u x = 2 ∨ count u x = 3 ∨ count u x = 4 ∨ count u x = 5) :
    wt x 0 * wt x ⟨u,by omega⟩ * wt x ⟨u+1,by omega⟩ * wt x 27 =
        if count u x = 2 ∨ count u x = 4 then 1 else -1 := by
  let t : Fin 27 := ⟨u,by omega⟩
  let r (i : Fin 27) := if i.val ≠ u ∧ x i.castSucc 0 = true ∧ x i.succ 0 = false
    then (1:ℤ) else 0
  have step (i : Fin 27) :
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
  have s := Finset.sum_congr (s₁ := Finset.univ) rfl (fun (i : Fin 27) _ => step i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← sumL,← sumL,Fintype.sum_ite_eq'] at s
  change _ = 2 * count u x - 4 * ∑ i, r i + _ at s
  have e := (finE (wt x)).symm.trans (finS (wt x))
  rw [show Fin.last 27 = 27 from rfl] at e
  have a : wt x 0 - wt x t.castSucc + wt x t.succ - wt x 27 =
      2 * count u x - 4 * ∑ i, r i := by omega
  have b (i : Fin 28) : wt x i = 1 ∨ wt x i = -1 := by unfold wt; split <;> simp
  change wt x 0 * wt x t.castSucc * wt x t.succ * wt x 27 = _
  rcases b 0 with w|w <;> rcases b t.castSucc with l|l <;>
    rcases b t.succ with j|j <;> rcases b 27 with d|d <;>
      rw [w,l,j,d] <;> split <;> omega

theorem endSign (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25)
    (h : count u x = 1 ∨ count u x = 2 ∨ count u x = 3 ∨ count u x = 4) :
    wt x 0 * wt x ⟨u,by omega⟩ * wt x ⟨u+1,by omega⟩ * wt x 27 =
        if count u x = 2 ∨ count u x = 4 then 1 else -1 := by
  exact endSignThrough5 u x hu (by omega)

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

theorem charge (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25) (hx : ordered u x) :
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

theorem massNear (n : Nat) (x : X) (hn : 14 ≤ n ∧ n ≤ 25) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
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

theorem need3 (n : Nat) (x : X) (hn : 14 ≤ n ∧ n ≤ 25) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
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

theorem stepOfDouble (n : Nat) (x : X) (_hn : 14 ≤ n ∧ n ≤ 25) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
    ∃ a : Fin 27, q x a.castSucc = u ∧ q x a.succ = u := by
  by_contra h
  have no (a : Fin 27) : ¬(q x a.castSucc = u ∧ q x a.succ = u) :=
    fun w => h ⟨a,w⟩
  rw [dblSteps n x hx u] at hu; simp [no] at hu

theorem independent (n : Nat) (x : X) (hn : 14 ≤ n ∧ n ≤ 25) (hx : ordered n x) (u v : W)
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

theorem toneBound (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25) (hx : ordered u x) :
    -2 ≤ (∑ v, hole x v * tone v) ∧ (∑ v, hole x v * tone v) ≤ 2 := by
  have l (y : W) : -1 ≤ tone y ∧ tone y ≤ 1 := by unfold tone; split <;> omega
  have q0 := l (q x 0)
  have q1 := l (q x ⟨u,by omega⟩)
  have q2 := l (q x ⟨u+1,by omega⟩)
  have q3 := l (q x 27)
  have h := charge u x hu hx
  omega

theorem capBound (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25) (hx : ordered u x)
    (hi : count u x ≤ 4) (c : Bool) :
    (∑ y, if color y = c then hole x y else 0) ≤ (if count u x ≤ 1 then 3 else if count u x ≤ 3 then 4 else 5) := by
  have b := toneBound u x hu hx
  have h := colorEq u x hx c
  cases c <;> simp only [Bool.false_eq_true,if_true,if_false,Int.neg_mul,Int.one_mul] at h <;>
    split <;> omega

theorem bounds (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25) (hx : ordered u x)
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

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

def rotateAxis (x : X) (a : Fin 6) : X := fun i j => x i (Equiv.swap (0:Fin 6) a j)

private theorem rotate_ok (u : Nat) (x : X) (hx : ordered u x) (a : Fin 6) :
    ordered u (rotateAxis x a) := by
  let p := Equiv.swap (0:Fin 6) a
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

private theorem rotate_count (u : Nat) (x : X) (a : Fin 6) :
    count u (rotateAxis x a) = flips u x a := by
  simp only [count,flips,rotateAxis,Equiv.swap_apply_left]

private theorem rotate_tone (x : X) (a : Fin 6) (i : Fin 28) :
    tone (q (rotateAxis x a) i) =
      if x i 0 = x i a then tone (q x i) else -tone (q x i) := by
  cases a using Fin.cases with
  | zero =>
    have e : rotateAxis x 0 = x := by funext k l; simp [rotateAxis]
    rw [e,if_pos rfl]
  | succ b =>
    have same (j : Fin 5) (e : j ≠ b) : q x i j = q (rotateAxis x b.succ) i j := by
      have ne : j.succ ≠ b.succ := fun h => e (Fin.succ_inj.mp h)
      simp only [q,rotateAxis,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) ne]
    have diff : q (rotateAxis x b.succ) i b = x i 0 := by simp [q,rotateAxis]
    split
    next h =>
      suffices g : q (rotateAxis x b.succ) i = q x i by rw [g]
      funext j
      by_cases d : j=b
      · subst j; exact diff.trans h
      exact (same j d).symm
    next h =>
      apply toneFlip
      exact ⟨b,fun e => h (diff.symm.trans e.symm),same⟩

def evenly (x : X) : Prop :=
  ∀ c : Bool, (∑ z, if color z = c then hole x z else 0) = 4

private theorem uniform (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25)
    (hx : ordered u x) (hk : count u x = 4) (bad : ¬evenly x) :
    ∀ i, 1 ≤ last u i → tone (q x i) = tone (q x 0) := by
  have d : ∃ c : Bool, (∑ z, if color z = c then hole x z else 0) ≠ 4 := by
    by_contra n
    exact bad (fun c => Classical.byContradiction (fun e => n ⟨c,e⟩))
  obtain ⟨c,n⟩ := d
  have eq := colorEq u x hx c
  have ch := charge u x hu hx
  let l : Fin 28 := ⟨u,by omega⟩
  let r : Fin 28 := ⟨u+1,by omega⟩
  have ts (i : Fin 28) : tone (q x i) = -1 ∨ tone (q x i) = 1 := by
    unfold tone; split <;> omega
  have a := ts 0
  have b := ts l
  have e := ts r
  have f := ts 27
  have all : tone (q x l) = tone (q x 0) ∧ tone (q x r) = tone (q x 0) ∧
      tone (q x 27) = tone (q x 0) := by
    have run (A B C D m t : ℤ)
        (ha : A = -1 ∨ A = 1) (hb : B = -1 ∨ B = 1)
        (hc : C = -1 ∨ C = 1) (hd : D = -1 ∨ D = 1)
        (h : A+B+C+D = -2*t) (hn : m ≠ 4)
        (he : 2*m = 4+count u x+(if c then -1 else 1)*t) :
        B=A ∧ C=A ∧ D=A := by
      cases c <;> simp only [Bool.false_eq_true,if_true,if_false,Int.neg_mul,Int.one_mul] at he <;>
        omega
    exact run _ _ _ _ _ _ a b e f ch n eq
  intro i h
  have mem : i = 0 ∨ i = l ∨ i = r ∨ i = 27 := by
    unfold last at h
    rw [Fin.ext_iff,Fin.ext_iff,Fin.ext_iff,Fin.ext_iff]
    dsimp only [l,r]
    split_ifs at h <;> omega
  rcases mem with rfl|rfl|rfl|rfl
  · rfl
  · exact all.1
  · exact all.2.1
  · exact all.2.2

private theorem pairDiff (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25)
    (hx : ordered u x) (hk : count u x = 4) (low : ∀ a, 4 ≤ flips u x a)
    (bad : ∀ a, flips u x a = 4 → ¬evenly (rotateAxis x a))
    (i j : Fin 28) (hi : 1 ≤ last u i) (hj : 1 ≤ last u j)
    (d : i ≠ j) (e : x i 0 = x j 0) :
    ∀ a, (if x i a ≠ x j a then (1:ℤ) else 0) = flips u x a - 4 := by
  have bad0 := bad 0 hk
  have bad' : ¬evenly x := by
    have eq : rotateAxis x 0 = x := by funext k l; simp [rotateAxis]
    rwa [eq] at bad0
  have eq := (uniform u x hu hx hk bad' i hi).trans (uniform u x hu hx hk bad' j hj).symm
  have ts : tone (q x j) ≠ -tone (q x j) := by unfold tone; split <;> omega
  have agree (a : Fin 6) (ha : flips u x a = 4) : x i a = x j a := by
    have same := uniform u _ hu (rotate_ok u x hx a) ((rotate_count u x a).trans ha) (bad a ha)
    have t := (same i hi).trans (same j hj).symm
    rw [rotate_tone,rotate_tone,e,eq] at t
    by_cases s : x j 0 = x i a
    · rw [if_pos s] at t
      by_cases p : x j 0 = x j a
      · exact s.symm.trans p
      rw [if_neg p] at t
      exact False.elim (ts t)
    · rw [if_neg s] at t
      by_cases p : x j 0 = x j a
      · rw [if_pos p] at t; exact False.elim (ts t.symm)
      exact (Bool.eq_not_iff.mpr (Ne.symm s)).trans (Bool.eq_not_iff.mpr (Ne.symm p)).symm
  obtain ⟨r,hr⟩ : ∃ r, x i r ≠ x j r := by
    by_contra no
    exact d (hx.1 (funext fun a => Classical.byContradiction (fun h => no ⟨a,h⟩)))
  obtain ⟨s,ne,hs⟩ : ∃ s, s ≠ r ∧ x i s ≠ x j s := by
    by_contra no
    have one : edge6 (x i) (x j) :=
      ⟨r,hr,fun a h => Classical.byContradiction (fun n => no ⟨a,h,n⟩)⟩
    have ed := (adj u x hx i j).mp ((hx.2 i j).mp one)
    exact ts (by rw [← eq]; exact eq.trans (toneFlip (ed.resolve_right (fun h => h.1 e)).2))
  let f := fun a => if x i a ≠ x j a then (1:ℤ) else 0
  have lower := monotoneZ
    (fun a => (if r = a then 1 else 0) + (if s = a then 1 else 0)) f (by
      intro a
      by_cases b : r = a
      · subst a; simp [ne,f,hr]
      by_cases c : s = a
      · subst a; simp [b,f,hs]
      rw [if_neg b,if_neg c]; unfold f; split <;> omega)
  rw [Finset.sum_add_distrib,Fintype.sum_ite_eq,Fintype.sum_ite_eq] at lower
  apply sharpZ f (fun a => flips u x a - 4)
  · intro a
    have z := low a
    by_cases t : flips u x a = 4
    · simp [f,t,agree a t]
    unfold f; split <;> omega
  · rw [Finset.sum_sub_distrib,allFlips u x hu hx,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    omega

private theorem odd3 (a b c d : Bool)
    (h : (if a then (-1:ℤ) else 1) * (if b then -1 else 1) *
      (if c then -1 else 1) * (if d then -1 else 1) = -1) :
    (a=b ∧ a=c) ∨ (a=b ∧ a=d) ∨ (a=c ∧ a=d) ∨ (b=c ∧ b=d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem two3 (a b c : Bool) : a=b ∨ a=c ∨ b=c := by
  by_cases e : a=b
  · exact .inl e
  by_cases f : a=c
  · exact .inr (.inl f)
  exact .inr (.inr ((Bool.eq_not_iff.mpr (Ne.symm e)).trans (Bool.eq_not_iff.mpr (Ne.symm f)).symm))

private theorem exist_balanced (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25)
    (hx : ordered u x) (hk : count u x = 4) (low : ∀ a, 4 ≤ flips u x a) :
    ∃ a, flips u x a = 4 ∧ evenly (rotateAxis x a) := by
  by_contra none
  have bad : ∀ a, flips u x a = 4 → ¬evenly (rotateAxis x a) :=
    fun a e h => none ⟨a,e,h⟩
  have diff := pairDiff u x hu hx hk low bad
  let l : Fin 28 := ⟨u,by omega⟩
  let r : Fin 28 := ⟨u+1,by omega⟩
  have a : 1 ≤ last u 0 := by unfold last; split_ifs <;> omega
  have b : 1 ≤ last u l := by unfold last; dsimp only [l]; split_ifs <;> omega
  have c : 1 ≤ last u r := by unfold last; dsimp only [r]; split_ifs <;> omega
  have d : 1 ≤ last u 27 := by unfold last; split_ifs <;> omega
  have lv : l.val = u := rfl
  have rv : r.val = u+1 := rfl
  have upper (z : Fin 6) : flips u x z ≤ 5 := by
    rcases two3 (x 0 0) (x l 0) (x r 0) with e|e|e
    · have t := diff 0 l a b (by omega) e z; split at t <;> omega
    · have t := diff 0 r a c (by omega) e z; split at t <;> omega
    · have t := diff l r b c (by omega) e z; split at t <;> omega
  obtain ⟨z,hz⟩ : ∃ z, flips u x z = 5 := by
    by_contra no
    have eq (z) : flips u x z = 4 := by
      have h : flips u x z ≠ 5 := fun h => no ⟨z,h⟩
      have lo := low z
      have hi := upper z
      omega
    have total := allFlips u x hu hx
    simp only [eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
    omega
  have no3 (i j k : Fin 28) (hi : 1 ≤ last u i) (hj : 1 ≤ last u j) (ht : 1 ≤ last u k)
      (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (g : x i z = x j z ∧ x i z = x k z) : False := by
    rcases two3 (x i 0) (x j 0) (x k 0) with e|e|e
    · have h := diff i j hi hj ij e z
      rw [if_neg (not_not.mpr g.1)] at h; omega
    · have h := diff i k hi ht ik e z
      rw [if_neg (not_not.mpr g.2)] at h; omega
    · have h := diff j k hj ht jk e z
      rw [if_neg (not_not.mpr (g.1.symm.trans g.2))] at h; omega
  have hz' : count u (rotateAxis x z) = 5 := (rotate_count u x z).trans hz
  have parity := endSignThrough5 u (rotateAxis x z) hu (by omega)
  rw [if_neg (by omega)] at parity
  simp only [wt,rotateAxis,Equiv.swap_apply_left] at parity
  rcases odd3 _ _ _ _ parity with h|h|h|h
  · exact no3 0 l r a b c (by omega) (by omega) (by omega) h
  · exact no3 0 l 27 a b d (by omega) (by omega) (by omega) h
  · exact no3 0 r 27 a c d (by omega) (by omega) (by omega) h
  · exact no3 l r 27 b c d (by omega) (by omega) (by omega) h

theorem minimumBalanced (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25) (hx : ordered u x)
    (cap : ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False) :
    ∃ y, ordered u y ∧ 1 ≤ count u y ∧ count u y ≤ 4 ∧
      (∀ a, count u y ≤ flips u y a) ∧ (count u y = 4 → evenly y) := by
  obtain ⟨y,hy,lo,hi,min⟩ := minimum u x hu hx cap
  by_cases h : count u y = 4
  · obtain ⟨a,ha,eq⟩ := exist_balanced u y hu hy h (h ▸ min)
    have e := (rotate_count u y a).trans ha
    refine ⟨rotateAxis y a,rotate_ok u y hy a,by omega,e.le,?_,fun _ => eq⟩
    intro z
    rw [e,← h]
    exact min (Equiv.swap 0 a z)
  · exact ⟨y,hy,lo,hi,min,fun t => False.elim (h t)⟩

end Q6TwoAxis.Pair26
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

theorem double_demand (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25)
    (hx : ordered u x) (v : W) (hv : doubl x v = 1) :
    A (hole x) v = 3 + push x (last u) v := by
  obtain ⟨a,ii,jj⟩ := stepOfDouble u x hu hx v hv
  let i := a.castSucc
  let j := a.succ
  have h : q x i = v := ii
  have g : q x j = v := jj
  have pair := (crossing u x hx a).mp (h.trans g.symm)
  have diff : x i 0 ≠ x j 0 := pair.2
  have distinct : i ≠ j := by intro e; exact diff (by rw [e])
  have ij : seq u i j := .inl ⟨rfl,pair.1⟩
  have ji : seq u j i := .inr ⟨rfl,pair.1⟩
  have no : ¬edge v v := by rintro ⟨l,n,_⟩; exact n rfl
  have other (k : Fin 28) (s : i ≠ k) (t : j ≠ k) : q x k ≠ v := by
    intro b
    have l := atMostTwo u x hx i k (h.trans b.symm)
    have r := atMostTwo u x hx j k (g.trans b.symm)
    have c : i.val+1 = j.val := rfl
    unfold seq at l r
    omega
  have ends : push x (last u) v = last u i + last u j := by
    have eq (k : Fin 28) : (if q x k = v then last u k else 0) =
        (if i = k then last u k else 0) + (if j = k then last u k else 0) := by
      by_cases s : i = k
      · subst k; simp [h,distinct.symm]
      by_cases t : j = k
      · subst k; simp [g,distinct]
      simp [other k s t,s,t]
    simp only [push,eq,Finset.sum_add_distrib,Fintype.sum_ite_eq]
  have sum (k : Fin 28) :
      (if edge v (q x k) then (1:ℤ) else 0) +
        (if i = k then 1 else 0) + (if j = k then 1 else 0) =
      (if seq u i k then 1 else 0) + (if seq u j k then 1 else 0) := by
    have irr (l : Fin 28) : ¬seq u l l := by unfold seq; omega
    by_cases s : i = k
    · subst k; simp [h,no,distinct.symm,ji,irr]
    by_cases t : j = k
    · subst k; simp [g,no,distinct,ij,irr]
    have ne := Ne.symm (other k s t)
    rw [if_neg s, if_neg t, adj u x hx, adj u x hx,h,g]
    by_cases p : x i 0 = x k 0
    · have b : x j 0 ≠ x k 0 := fun e => diff (p.trans e.symm)
      simp [ne,p,b]
    · have b := (Bool.eq_not_iff.mpr diff.symm).trans (Bool.eq_not_iff.mpr (Ne.symm p)).symm
      simp [ne,p,b]
  have tally := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => sum k)
  simp only [Finset.sum_add_distrib,Fintype.sum_ite_eq,degree u hu] at tally
  have bound : A (mass x) v = 2 - (last u i + last u j) := by
    unfold mass
    rw [adjPush]; omega
  have each (z : W) :
      (if edge v z then (1:ℤ) else 0) =
        (if edge v z then mass x z else 0) + (if edge v z then hole x z else 0) := by
    by_cases e : edge v z
    · have nd : doubl x z ≠ 1 := fun d => independent u x hu hx v z hv d e
      have := columnTypes u x hx z
      rw [if_pos e, if_pos e, if_pos e]
      unfold hole; omega
    · simp [e]
  have acc := Finset.sum_congr (s₁ := Finset.univ) rfl (fun z _ => each z)
  rw [Finset.sum_add_distrib] at acc
  change A (fun _ => 1) v = A (mass x) v + A (hole x) v at acc
  rw [five,bound] at acc
  omega

theorem cap4 (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25)
    (hx : ordered u x) (hi : count u x ≤ 4) (good : count u x = 4 → evenly x)
    (c : Bool) : (∑ z, if color z = c then hole x z else 0) ≤ 4 := by
  by_cases e : count u x = 4
  · exact (good e c).le
  have h := capBound u x hu hx hi c
  split_ifs at h <;> omega

theorem near4 (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25)
    (hx : ordered u x) (hi : count u x ≤ 4) (good : count u x = 4 → evenly x)
    (v : W) : A (hole x) v ≤ 4 := by
  refine le_trans ?_ (cap4 u x hu hx hi good (!(color v)))
  unfold A; apply monotoneZ
  intro z
  by_cases b : edge v z
  · rw [if_pos b,if_pos (oddStep b)]
  · have := columnTypes u x hx z
    rw [if_neg b]
    unfold hole; split <;> omega

theorem projected_distinct (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25)
    (hx : ordered u x) (hi : count u x ≤ 4) (good : count u x = 4 → evenly x)
    (i j : Fin 28) (ei : 1 ≤ last u i) (ej : 1 ≤ last u j) (ne : i ≠ j) :
    q x i ≠ q x j := by
  intro e
  have both (f : Fin 28 → ℤ) (nz : ∀ k, 0 ≤ f k) (fi : 1 ≤ f i) (fj : 1 ≤ f j) :
      2 ≤ push x f (q x j) := by
    have p := monotoneZ
      (fun k => (if i = k then 1 else 0)+(if j = k then 1 else 0))
      (fun k => if q x k = q x j then f k else 0) (by
        intro k
        by_cases a : i = k
        · subst k; simp [e,ne.symm,fi]
        by_cases b : j = k
        · subst k; simp [ne,fj]
        rw [if_neg a,if_neg b,Int.add_zero]; split
        · exact nz k
        · exact le_rfl)
    rw [Finset.sum_add_distrib,Fintype.sum_ite_eq,Fintype.sum_ite_eq] at p
    exact p
  have m : 2 ≤ mass x (q x j) := both _ (fun _ => by decide) le_rfl le_rfl
  have d : doubl x (q x j) = 1 := by have := columnTypes u x hx (q x j); omega
  have lower := both (last u) (fun k => by unfold last; split_ifs <;> omega) ei ej
  have eq := double_demand u x hu hx _ d
  have b := near4 u x hu hx hi good (q x j)
  omega

theorem double_endpoint (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25)
    (hx : ordered u x) (hi : count u x ≤ 4) (good : count u x = 4 → evenly x)
    (v : W) (hv : doubl x v = 1) :
    A (hole x) v = 4 ↔ ∃ i, 1 ≤ last u i ∧ q x i = v := by
  have eq := double_demand u x hu hx v hv
  have b := near4 u x hu hx hi good v
  have nz (i : Fin 28) : 0 ≤ last u i := by unfold last; split_ifs <;> omega
  constructor
  · intro h
    by_contra no
    have each (i) : (if q x i = v then last u i else 0) = 0 := by
      split
      next e =>
        have z : ¬1 ≤ last u i := fun l => no ⟨i,l,e⟩
        have := nz i
        omega
      rfl
    have t : push x (last u) v = 0 := by simp only [push,each,Finset.sum_const_zero]
    omega
  · rintro ⟨i,l,vv⟩
    have p := monotoneZ (fun j => if i = j then 1 else 0)
      (fun j => if q x j = v then last u j else 0) (by
        intro j
        by_cases a : i = j
        · subst j; simp [vv,l]
        rw [if_neg a]; split
        · exact nz j
        · exact le_rfl)
    rw [Fintype.sum_ite_eq] at p
    change 1 ≤ push x (last u) v at p
    omega

end Q6TwoAxis.Pair26
end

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
    (cap : ∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ 4)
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
    (cap : ∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ 4)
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

def charts4 : List Nat := [105,32790,16777238,134217750,24585,2105353,268443657,2415919113]

namespace FourPorts

-- Four distinct neighbors of a center cannot all be ports. Every hole
-- other than the center would have to pay for at most two incidences.
theorem noStar (len : Nat) (x : X) (hx : ordered len x) (E : N ≃ W)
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
        have eq := columnTypes len x hx (E i)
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
theorem portChart4 (len : Nat) (x : X) (hx : ordered len x) (four : count len x = 4)
    (cap : ∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ 4)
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
  · exact False.elim (noStar len x hx E hE n star cap
      (need _ (dec 1 (by decide))) (need _ (dec 2 (by decide)))
      (need _ (dec 4 (by decide))) (need _ dn))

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
    (cap : ∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ 4)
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
    (shape : Shape k D (fun i => hole x (E i))) :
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
    · change D ∈ ([105, 32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] : List Nat) at hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

theorem cover (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25) (hx : ordered u x)
    (lo : 1 ≤ count u x) (hi : count u x ≤ 4) (bal : count u x = 4 → evenly x) :
    ∃ D H, (D,H) ∈ labels26 ∧ ∃ G : N ≃ W,
      (∀ i j, near i j = true ↔ edge (G i) (G j)) ∧
      ∀ i, occupancy D H i = mass x (G i) := by
  obtain ⟨_,_,_,ct,ch,need,indep⟩ := bounds u x hu hx hi
  have cap := cap4 u x hu hx hi bal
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
  have sh := ofPair u x hx (count u x) ct (fun c => by
    have := ch c
    have := cap c
    split_ifs at * <;> omega) need E hE D db
  obtain ⟨H,lab,G,hG,_,hm⟩ := pairCover u x hx _ hk D hd E hE db sh
  exact ⟨D,H,lab,G,hG,hm⟩
end Q6TwoAxis.Pair26

namespace Cert26
def bits (m : Nat) := (List.range 64).filter (fun i => m.testBit i)
def adj (i : Nat) : List Nat :=
  [i ^^^ 1, i ^^^ 2, i ^^^ 4, i ^^^ 8, i ^^^ 16, i ^^^ 32]
def deg (m i : Nat) : Nat := ((adj i).filter m.testBit).length
def sep (m t : Nat) : Bool := (bits m).all fun i =>
  (adj i).all fun j => !m.testBit j || t.testBit i == t.testBit j
def tip (t : Nat) := (List.range 5).map fun i => (t >>> (6*i)) % 64
def doneAt (m k t : Nat) : Bool :=
  if k = 97 then
    let xs := tip t
    decide xs.Nodup && xs.all fun i => m.testBit i && deg m i == 1
  else
    let a := t % 18446744073709551616
    let b := (t >>> 64) % 18446744073709551616
    let s := bits m
    sep m a && (if k = 98 then
      ((s.filter a.testBit).length ≤ 14 && (s.filter fun i => !a.testBit i).length ≤ 14)
    else sep m b && s.any a.testBit && s.any b.testBit &&
      (s.all fun i => !a.testBit i || !b.testBit i) &&
      (s.any fun i => !a.testBit i && !b.testBit i))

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
    else if lo == hi && doneAt lo k t then
      (t >>> (if k = 97 then 30 else if k = 98 then 64 else 128)) + 1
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
    (reject : ∀ m k t, Fits v m m → doneAt m k t → False)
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
        next ok =>
          obtain ⟨eq,hd⟩ := Bool.and_eq_true_iff.mp ok
          exact False.elim (reject _ _ _ (beq_iff_eq.mp eq ▸ e : Fits v h h)
            (beq_iff_eq.mp eq ▸ hd))
        next => rfl
end Cert26

namespace Cert26
open Q6TwoAxis.Pair26
structure Graph (u : Nat) (w : Fin 28 → Nat) (v : Nat → Bool) : Prop where
  hu : 14 ≤ u ∧ u ≤ 25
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
  · let f := fun n : Nat => w ⟨n%28,by omega⟩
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
    x ∈ [w 0,w ⟨u,by have := g.hu; omega⟩,w ⟨u+1,by have := g.hu; omega⟩,w 27] := by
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
  simp [one] at le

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
    (l : ((bits m).filter a.testBit).length ≤ 14)
    (r : ((bits m).filter fun i => !a.testBit i).length ≤ 14) : False := by
  let f := fun i : Fin 15 => w ⟨i.val,by omega⟩
  let s := (bits m).filter fun i => a.testBit i == a.testBit (w 0)
  have n : s.length ≤ 14 := by
    have t : ∀ x : Bool, (x == true) = x := by decide
    have b : ∀ x : Bool, (x == false) = (!x) := by decide
    unfold s
    cases a.testBit (w 0)
    · simpa only [b] using r
    · simpa only [t] using l
  have nd : ((List.finRange 15).map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact (List.nodup_finRange _).imp (fun {i j} e h => e (Fin.ext (congrArg (@Fin.val 28) (g.inj h))))
  have sub : (List.finRange 15).map f ⊆ s := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    let q : Fin 28 := ⟨i.val,by omega⟩
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (g.bound q),fit.2 _ (g.inside q)⟩,?_⟩
    have eq : root u q = 0 := if_pos (by have := g.hu; dsimp [q]; omega)
    exact beq_iff_eq.mpr ((g.fixed m fit a div q).trans (by rw [eq]))
  have := (nd.length_le_of_subset sub).trans n
  simp at this

theorem Graph.reject (g : Graph u w v) (m k t : Nat) (fit : Fits v m m)
    (yes : doneAt m k t) : False := by
  have mem (x) (h : x ∈ bits m) := (g.occurs x).mp (fit.1 x (List.mem_filter.mp h).2)
  unfold doneAt at yes
  split at yes
  · obtain ⟨nd,all⟩ := Bool.and_eq_true_iff.mp yes
    let xs := [w 0,w ⟨u,by have := g.hu; omega⟩,w ⟨u+1,by have := g.hu; omega⟩,w 27]
    have eq : m.testBit = v := by
      funext i; exact Bool.eq_iff_iff.mpr ⟨fit.1 i,fit.2 i⟩
    have sub : tip t ⊆ xs := by
      intro x hx
      have h := List.all_eq_true.mp all x hx
      simp only [deg,Bool.and_eq_true,beq_iff_eq,eq] at h
      exact g.tipBound x h.1 h.2
    have le := (of_decide_eq_true nd).length_le_of_subset sub
    simp [tip,xs] at le
  · dsimp only at yes
    obtain ⟨sa,rest⟩ := Bool.and_eq_true_iff.mp yes
    split at rest
    · simp only [Bool.and_eq_true] at rest
      exact g.noHalf m fit _ sa (of_decide_eq_true rest.1) (of_decide_eq_true rest.2)
    · simp only [Bool.and_eq_true] at rest
      obtain ⟨⟨⟨⟨sb,aa⟩,bb⟩,ab⟩,cc⟩ := rest
      obtain ⟨i,hi,ai⟩ := List.any_eq_true.mp aa
      obtain ⟨j,hj,bj⟩ := List.any_eq_true.mp bb
      obtain ⟨l,hl,cl⟩ := List.any_eq_true.mp cc
      have aj := List.all_eq_true.mp ab j hj
      obtain ⟨x,rfl⟩ := mem i hi
      obtain ⟨y,rfl⟩ := mem j hj
      obtain ⟨z,rfl⟩ := mem l hl
      simp only [bj,Bool.not_true,Bool.or_false] at aj
      simp only [Bool.and_eq_true] at cl
      rw [g.fixed m fit _ sa x] at ai
      rw [g.fixed m fit _ sa y] at aj
      rw [g.fixed m fit _ sb y] at bj
      rw [g.fixed m fit _ sa z,g.fixed m fit _ sb z] at cl
      unfold root at ai aj bj cl
      split_ifs at ai aj bj cl <;> simp_all
end Cert26

namespace Cert26
abbrev Entry := Nat × Nat × Nat × Nat
def test (x : Entry) := result x.1 x.2.1 x.2.2.1 x.2.2.2
def b0 : List Entry := [(1,62,6,0x1024489162c5e4d5ab30284a8d6605181222dcab7265eed9b2a558b3644acd3ab468f0e7e8d7af569a9562df8f5a34d9d3e1eddbb33db87563d68d3a7c5cf533db9f1a1e58f562cd9723489b22550ab4285934f9f7ecab365d69d785068b0ef8fbe2d3879e386ac2ab56afd56a99b872f449a91a558113ef0eb028d8b1e24acdab1e2ce4f9f3ee5ca6cdb97a2549b022c09362c78a3fab4d812295981460488b72cdc9977c7ae9538b4e9f1a1efac4d5ab3028493970f56ac74e1cb91a855a142c70fcd3ab46ce3c3e7cf58fead36048a56605181222dcb372a5de9d7c78e5b267c3a91aac78b9f3e7bb3e343cb1eac59b346570e18284d6ad4aa5db73e7a6912168c12b850e1a2cd9d6e7e38f6e1e8992b2244cab6552b16dcf9b7064abc3a3570e1425e0c384e448a92a9d958b46b73e75c1926e8d8b5c38ab838304ba1468f17a76eddab566cb36c5de1c3a24f0a3e2c9d3a379b1e6e7e38f6e1ea1c2a5eab5bd7ae5a5c2861f1d3254f54b07f34eb2c2ac48d161e70f143254890b860916b850e7e7cf1da870ad59f3e7deb521589583051c6c7870d16dcf9d6e5638f6e1cb93374e9d19122e5e9e983ae1eb468e6e7ceb63c304ba14e0e15365e913357af5cb96970a3a30f8eab4e8932ad8b9e7071c1a325981460498113042850a162c5e4d3a728182a4ce503140a12bc6af163c39f933e7cd96c59937e5da953674f87b76ecd75e1d9976a54e9f275d8d75e7ca87a65d993363c4ca16a854c1ab060e4d5ebdfb2ccd8f6a75e0c2a4c3be3ef87562e78e1ab0cad5abe9a6ad5e3e48b1aa04876254fbc3aa062e1c7853336ccb93395ebd7b9725ab5e3e48d16a04a814b871e18fe6cb502864e503140a12bc72f163df1eba34e353a7ca87bed134e9ca060a4e3c3cd9b1d3871e2660d583071c3f54eb52b58f17af5da3f9b2d40a193940c50284af1cbc68f7a75f1e396c59f0ec4ab32e4ebd7aeecf950f4cbb3266cd196c58a12233a74a9976dd7ae9a8506a508b62458a93367579f8e5d78792646d0a1526d964cc9af3e6dc191af0e956c589117850e0ba1426529765a352abcf9d70645ba364db161ae0e1422e891a3c3e5dbb76ad59b351a352accb946c59e1c3a44f123e4c5cb937971e5e7e3975e1e61c1a3e6adbd7ae5a6c48a1f2d5295764d07f2ceaac2cc895261eb172452950a0d8a1126d89167e7cf1d98706cdaf5ebdeb541991685091c5c78b1526bcf9d5e363975e1c78b372e5c9a142e5eae983b62ed4a965e7ceae3c508ba24e0e0d363e50b357af5cb969b123a50f969b2e48b1ab879e7071c1a323940c50294093080808),(1,302,4,0x50a142a54ad5995fb7666ce61548d2b0a46957d98438a1a312c2a961562978d5e1c78916c4cbe1c7d99b26f0ea418e8d1e0ccafd6b766724192870916e0c863ee8f3a1469a9da66d9932e70ab8b76eddaab65fab1f5c3892b3a7270039000000000000000000588046006356253071e1a6c74e1d30612bc78e7831e957a34eb32e28f9316c6fce9d3952b163c60a8f354ab162578d58307c60e3a74e54ac58f14906261c983863f26fdeaebc38e1ef4f8b7a36c893a56997664cddb955d8ce78313062a1db17664c5da146df1f7c38f1cb76e74e483034a1c7c5b226e8f3a36e851ab972a5fb73692d2558c3d1492ac6114bc38f92345b126f871f6c5d2062a7865fb56e5d562559971e4e6cdaa57b4ac961624cad33e652585b95664cba40cbc3ac1c3c6491a2c51fbf7db171ef8fbe1c78e4b9aaefdc7070fba3c3c6491b2870b7428d393ae4db91264b18244674e9d1a62aad4a85074608932ee891a5e7d78b1b42858655d52f16ccd9f665c9b42af0e9974689117860e07a14265270aa48b7224c9374686b438608b62458f0f157af5cb95ab51a32dc897e3ed8b666cc93aa45a952e48e983e6ab52a54285dbb75f1f3236a9d6a54c11344cbd870cafdfb75d78716747d59b1d3871b3712584d2c2b85095e3578b5e1c7958e9c3bf1e74fdbbf3648d7225a953b7767585d2c2b853912d4a9d5e357871e2e6ad97b1491ac6114a45896e55b871afcebf1e7cbcdb72d6ae1e28fc91635c9d72248cb9b76baf0eccb951ae4eb3223dc89767dd8bb428d933262e58a15ea976a548993ae8c4a16e853e3e6891ebb766cdad5995ab44d73949616644c0a27417449692c3f675a24e114cc9917060d2f16bc3bf365c93e3c3c49f3342bd7af42b3c3c48f930f54b917860eb42b3069caf5e3dcb9464a912465b35c003a000000000000000000a300c400c6c8d127244539126578d5e2df9b3a61f1e1e7c9d0bb76ed0b8d8f183e646d53a45b122ed0e342b183961c906240c51010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p0 : b0.all test = true := by decide +kernel
def b1 : List Entry := [(1,65834,2,0x1122468d3a7276c5d1127870f0a597afddbb2a9943995d385c982345891262a985c6439985c9874288bb2668c9536b4ead12d891e5e7d78b1b7e755bb69112b068caf1abc591685451f7879e1d7860e5ebd3aebc3b60cbc3028e1a6c79b126e7db956e4cb8f2c1e327697afddbb4a5a43a99e385c981325489164a5855703a985c9874484bb166970a3234db53ad489e6e7db932b7eb5db488558346560d6e55b93247de1e7875e18385ef5ead5aebc3b60cbc305c91c34b8f2e14bcfaf1abc58f0f7ad5ab4e25d574002e0000000000000000008b00d000c6bc6af0e55c917275b171ee44b226ec599366091fb76e9d3972eead1ae4eb52a3c497227cccbbf7e7cf5a3439d2ea6edc8e9c3b72e60aad3a35d993e26fd7af4da912a1ceddbb76e0596355385a915a24c192a368b4ba879985c98722568d33548b52a76ed1cada9d6b0b930e44ad1a66a913adca872f4ee5d5e35c9930fce917e5cf8f37489b2252859abd6ad38a735d0b8000000000000000000022f4000031b72adc38d7274bb922e44bb2664d984448faa34a85ae1e2ad5f5c3ee1d30b85362ed893e3ef8d1ebb76d5a4448558347ccac1ad0abc3af0c3c3c70b0e2832d5ab54a5389d3223c28347bc1871d9f76645933660f5ebd5ab4e9d1d3871e30b943e7274c9912ed9b366bd7000000005c3a0000a3c4000000000000c64c3b52eac59b2224abc3b60cbc30f8f9438347d468b2fdfbb3e7bb161cc9b2f5e7ab6765851330bc260889b665d9b164e9cb56cec97be57d584c11136cc8b272e9c8a2261385d1872648bb2625d8b361e5d36a45b936e1c5bf365cfdd975e3a70e5dd933724599b34d9b1224ccbf36fcb9f5a247d95a25a917a7de99b860e8d2a52b54bb66cd99f3c000000017000e8028c0310000000000318b0eb47b3266c8891af0ed832f0c152ef0a3e3e7061e353e7cf9d3ad5aaf4dc393244abb26fceb62ef0e1b30f8d1e187c68bb56ad4aaf5dc447831a1438ecc9526fcf8b3c6cc57af4e9ce5972e486313e58568930506c95226ce93e4aa384c2d1235a1438eccbb16fce8c7c78d913e56913351cb8f4c1cb57af5eb56b56a7cb70e4c891aec5bf3af0e1b30f8d1e287ca93b56ad529f3dc44785160c38ecc8d16fcf933c6cc4f9f2e5d66972e48c293d585a913030ad16246cd93d469384c35225560c38eccbb26fce947c78d893e3650b345ebd7af5ab2e3c50f95271cb8f4c593071c889221419004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p1 : b1.all test = true := by decide +kernel
def b2 : List Entry := [(1,316,1,0x142850a345c59b37af569b38c92ac615e1d70a562c7cc1a1871f7878d897875e0c3966cdebd5a5ce328c27857875c3168d1f285861c7dd1e7870e89746dd0a3576ed9b2ccd893835a9d6e7db872e549b2af5eab47870e9f0f7afcb96a970e1e2a6cd58b870f192468b9f3e6cb5c2860e0f3160cc555134b0ae18b852e0cbc38e1ea46a91624fccbf6ebaf0e2c7bd3e39e8db830e9ebf366deb5597061439e1e1e25e0cba34fbc3a70ab4bd7ad4d9b6573949615c19787522c789983450e3ef0f3c3af061cbd6e35d6a7648d5225e1c1d5830b3cdcfb70e54bde952eeb4aebc3b32e546b93a3dc89787075a1479d9f762cd93bd7a5cbb8d2b553da62985b932eb832f0e5548d18e4e8f132859f1ce0e3a3ce8dba1468cdebd1dc53b5701298513c2e44bd2a7570c144eadc04c6154b0ae14e44bb2630ab93a6d78d5e2cc8f8c1cf8e9d1efd56854fbc3a3e307983473c1872747bf4d9133ee8d8f8c1e50b1ce851a6c79b176c18b18284acd9b162850af5eba76c19f8fbc39b1e3e583b32754bb52a5091c3474db8b76edd99b6ad549c9c00e4000000000000000001620118018c32f1cbc396785090a7879f971ef06312af469d3e4c5dfbf7af5d98b060d2c38b8f932d6d0655552c1c54b532ecc992785060a94a852f1cbc3bf2e3c6d265566ad9d38af69192c297b4ef9e10e2832c1c306cd9d998c0c9610cac52f1c3178d5e1c7959b39b0698386bc1850b532e49d93167e6d09cb655d64c49b62c5579f163c35a1449e1498386bc187a832bf7abc64c1838e1f3a6bd1a39f8f3e59e1ea65d99324f0a3c1874d9cb37efdebd6e52a142cb0e2e3edcb9726a349da94c0ca610cb462f1cbc3967448a312afcb8d1e289aba0d29ce9cb0bee9194c23f74efae10e346065438996aa5da9528e890a98b062f1cbc6af0efcb8f167e5d09cae65b68c4ab62c4d79f1a3c35c1851d1294385ba147a84e972858e7429d1e24f0a3c1870ed0ad5a933265c34b937a74ebae4009c0000000000000000011a0160018d787624caad3ad8b8c0c7eed7aa5da953abcfaf0e3868fbcecfca1c2e74d787660dbc7c73c1870b3a3c51d127428d9a315ebd7a75674e4eaae7137c3bf8578d38e8c1a5e2c78c14d8f461cd8314a962e2c8c39b0618d8f1a7260a3d38f469d254ac50b4aa30e6c19c9d14d8f1438e4c127669d8b367cb07bf7eeddb72459c1a787db972eecda142370628525843a64e1c3362c509383030e4e8d428533ea62985c1c3052e506c50e3a3048b0c8e197871b76a529ab86122978b1c5e357065e1c73f3c3c51abb366ce8d428533e652585c1a304ad506c48d3c3050b0a5e3a3865e1df9e1e30e491a2cfd4a9428393048e16aa50ed2a54283930e4e94345a992365d895624cca11245010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p2 : b2.all test = true := by decide +kernel
def b3 : List Entry := [(1,65836,1,0x44891a34e9c9db176c49e1c3c2965ebf76ed3a24d8913254dad3ab44b6247979f5e2c6df9d56eaab068caf1abc591685451f7879e1d7860e5ebd3aebc3b60cbc3028e1a6c79b126e7db956e4cb8f2c1e327697afddbb2d70a922d4893234db53ad489e6e7db932b7eb32a37560d2360c9a6e55b93247de1e7875e18385ef5ead5aebc3b60cbc305c91c34b8f2e14bcfaf1abc58f0f7efdfbd467cf960eb90ea61726052912343bb16669136c4aa916a54d1d365e3a70f76edc972c161434ac2e48ba346c54916a449832369bf375489d6c49b956e4db872e7ef5ab569c5504c6154b0af1abc3957245c89764d78b32fceb62e6cc123f2eeddbb729d126848b72e60c953f34ead1a26fc9af5e9836d439985c9824c48950eec9999a2568d3b76eddb80e58d54e152258913064a8da2d2ea1e6617261c895a34cd522d4a9dbb472b6a75ac2e4c3912b4699aa44eb72a1e9136c48bdcbabc6bb32ec9987e75f973e6e50b34b850fb57d70fb874c2e14d8bb624f8fbe347aeddb56ad57aa9d70f221db17764dd8b3648558347ccac1ad0abc3af0c3c3c70b0e283264c893a72d4d3d53e347c3a91625e1d7861b163c2935ebf5ebd9a2658912a4cda72ef0ebc307979f5e2c3cebd6ad5554ac5b93245e1d3660fd7aebcf87a44cd342a29b1e6c5db122c3ca1c1b3e7cf5936ed9b2d5e1436610916e5caa93226a4eab66d225183a58493b34ec99b4225e1822dcb8a7878b3c28f4cbd2a74e1f161e7cf972d559b35aa23ae4a0f84a3d38f4a967479f973a45d187449d99764cd1b147c3d9b365c2bbd7a9d46c51a952f489963ee8f3a2428d3c3874c11b366edd70ecd31267cadf9d7aa95ed2b0d84af69192c248af69587c297b4ef9e1241cae650c6b185b956e1db122eec996746851f7879e1438608cfbf52cbeaeec99a2370c14a961c18a74d59163e17461d0a22ec99a2ad8a362459e1c3d7aa5968d4a91b860a3c387a8d4b5391a78cf2c228d363cf0c362471b1422dcab72658b879d51a5e7668b147a71e9514fcf3f2e7ce9b92645cf9f66cdd714dd12764cd372e56ab56e5cabc2870d9842454993e1d48b5a7448d597e3a70e5ef26ad5a4ddb2848951360cbc30509272ebc5873555ad9b326d666303258492b14bc3bb342cd984225899624c8958e9c397b575a15b064d3624f0c142c7ea26acd6bb27c69f9b3ec4991249cb872b69b127c68b3c30f0a4e147af5eb365f9b22f4c9f3566cc9bd5ebe4d2d6f184cab3b78c248a878e9c3975629d9334fcf8b3646f3d3f60d192cf0f3c30f0a4d1274e59b366eddbce2e486313e5857876c49d0a624d78b2868b3f3cfcb9f2b7e3a70e5eb5594a85693e4b0d85d127428d2f16bc3b12654b3f2e7de1e7850e1b30465df549ae5ca7489b62460a587060e16351cbaf0e7e71e157aecaa71d3872ee893b26c489a9c28a9ebf1d3872f2ac38306a70a3c7252a14ecd3b26fcf3f2e7cdc9166569d5a2468f1912634b9716cb70a4cba346d48b12b87ae1478c5eaf5efd870625e35643a785d1874484bb166970a36b87930ed4bb52279e9f7a64e951b7efdfbd668cf9f91cd6bc61b2bcb5e308a6648687762c989b065e18aa45a953474d97ad5ebcd5b65fa5ee270d852f7118ac22948b7468d9812c48dd3235e9d2a4d95ab4fde1d302aacd5b652f71387c257b8df5e1146048d2b26d12a243958453c30f4a897a34eb322eccbb166c9bf9b5eca122f0c3d324de9512f469daf356d94245d1812e853b3235e9d2aec9bb166cd0725356d9b346d56a303158453324ecd13a4c89593d470d85d127428d372654d984245499522c48d9f36cbc30a4c8916f46bf37548b52a766adb74509136a4c899e2c6d17a66a913adcab7261cb9fbd6ad5a6556cce324ab18578d5e1c4956645d995e2c9bc3afcb9b3048fcbb76ecd97874c1f2761c183284889bf5ebd7ad249c78aeac2e8c095e35d996244915261cec74e1cbd6aebc3bb26fce927e5cf9b942cd2e143ed5abeb87d62e6c92e14f0ebc30f8fbe3478e5cb932fd7b569c39326c552344de953f7ef57a44cd1b5e7d78b1e34e98af5ed5ab556ead4225d8b5c3c6b13245e1d3660552347c9b42a713076c79b176c48b14bd7ad5ab55aa32664de1d2a5de14366091f392e5dfbf7a7cf583439c3a5e8d7a75acc96d460f8568d7870eba3050907b35aec8c293d585b871af0e147448c3f3a5cabb267ebdf7274bbb3eec9994244d89942cd5fb56ad5ca8e1c992a76ab59f3508916b06b126c4c912af0e9c6c50d98253e5cbaf72e534245b125264c145a74abb266c48d942ef1c347ed4f9f2e5dc6c5169d362561c3e3650ba44cd36245d3072cb8f2e1eb850c1c19004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p3 : b3.all test = true := by decide +kernel
def b4 : List Entry := [(1,4126,5,0x40a142834af5ebd9b362b4e972858e502938f5a3433c3c68e89b56a6cb922c6942a8ca58578d5e2d3861ea04be1c785567e9c7867c7ad8b34f4e99666cf930ec595f4b2e5c6543a3861e2a48b52246ce5ca850e4e3d3860e7e35f4e3df1f0ef87560c78d19a66d993aa74b9cb56ac58af5e7662a2e258578d502558b72747c61c7c3b32670c9b155ebce9cc6e3f37cca384e4d6ea2a385e9c3aa04af1aa8599746c78a8c38f87644cd363cd8bb60c59a9528488cbb76ed5ab366a352b70a3c387489e247c98b972a4bbbb76cd06649a942270aad3a4d79f5e1c68e1f367cfbf797260c58bbda9193062c56e147870f0e0f3ad5162d4a91764c90e7e79f973e76eddbb66d329d98c90a8e10cbc72f0e59a94664c93f3cd4b913e70ad17b52831664c9167850e11a34283528489b52255f9f3a3ecddbac5d933e7285f651ee4eabda5f2f08e38d8f064a1cb1f6a5d99324d4a1523458daa542e3c3850b1e6648991bd528352259a943cf4e159d6975162cc9917a5434f0e4873f3cfcb9f3b7aeddb342bb52ecc9926a5089c2ab4e9e5e7d78e5e1c78d166e5d9b351a5e9cad2a70eb468f0d54b9f2d70f146a5650e3a445d0a175a31972568d1eec5932d54bba3c75a952845d1236e0e1a976ad2bbb76a464c18a500c8844c00000000000000000c0448800c6c49916c51b062cbc72f0efcb9f2b52a506a44b15b850e8f9234f12174285dbb568b3265cf8d657a72e74002e00000000000000000000740020c6bc6af163e3071c7db1e6c18b4b957aed74a1db161a79d9f1c3dd8b26d4b957274a127244db838e0d1950294093022448b162cd952967d6a6dcbd22659f1e3e1d50e16c0a3025347ad1ad4a9d22a6fd978c0a113eb4e8d7479d12963d58b3670d58b56aad5b76d2cf0000000072004e000072004000000000c69c30e0eac7a91ac8b1316f4f9d2f6edd39edc3be1cac7a91ad4e973e2e893a858ab028c089e24aa7cfb4f181424f8f1f0f56adaa53c000000002a208a82808a2000000000031a70c1dd9f26798126858b94bf7e7a50f4499e2f74f951a39c9d724658f562cd9c9f3e7dc7ef29b024c08b726d0a942f78b1cb94eb334e5c3522c4d8126044a3d38f4a9d7c78f8e0f7efddbb6e8b1224ce153c5eebcaa953872ec08b42c51f1e394e9dc78c0a1c747a3864e1cb92a24d8912a7e69d1f7ead5a73ee56fbdc5f4f08638f8f0e6e1db9626c0917294ee3c7c78e30285d812624c8dcb94d812a24d8113c52e9c2a7d69d5a3c6cf9f4e9b0244675d7c71f9d3c9c3372cdca97b64cf87523550e563c5cf9f3efdf5a74bba3ce890e1a1dd9f764e58f562cd9a32284d5ab5ab547870f06a36d2c9913ef0b36472d840000000023213103101202000000000318639f8aef59615c19e1c3c3958f142d6891a6db9f6e1e91a27229dab6967e45a7e638472d1e35b066e1dc1c16dcf9e70689b93629c893258e97ad5ab2691667dd9f480000000022a0a882880a020000000003193706859c1afcf9ba6e4dd126644ae1439a9d8e3d3873c5c3536776edcb31e52a562c53e1c1968f4a1c49e3e36f5eb4da4a9562c4bd1a19f8fae1c51f1d3e7cf8f216895c2830e1a2e4cd12b468f92a67c64c1870b9a3c4a51a1df9f3c74dd13348d13a776edc913e7d3369d638470b54ac5ae1c3db0614e44b83478c8d6a75b9f36dc9b70e5ea1c2c5581460498113080410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p4 : b4.all test = true := by decide +kernel
def b5 : List Entry := [(1,69646,4,0x55ab56a31ad5ac48913e7cf0000000074002e000074002000000000c6acd8d161e70f5c3850934f0c3f3e78333244e2cd9322439302858f7225e9f0ef469938c62db666e91a6649b9f1adc3939121c9814e44992c74b918f5ebd6ad56ad8b121c893466e187870e913c48f930f1e3456f6eddfbaf8e1ebd21689b860f3d3874d19ab7af566648e1abe78eb3226c9af3ebc58d1c3e6dfbf76ed5a4b5c897060d5324cc9913864f1b1b3e7cdbf7af56a2c48b326e4c923868dbdb12150a3466e187870f091c2e75fbd7ab517a66991664c91c346c758b1224539f94b88e9e11ca45937245c9b74485093466e187870f0d3b36ab15b22ddc9d5be97d1dfc24871c947291370ba24f8e3e1c78d291629c98126488d9d5992e916e6247392c2e48bd38f4699542c4ba3028d121cfcf1d9b56b3f3d4c9111afce9b6e4cfddbb76ade9522daa2ab972bb0b324689b93625e18147978e5e2c89c3236f5ebd5a448b6a49ae6c6dc2cc89926e8daa16284bc3048e1a1cf6c48916eb78a749c2e48ba244d58b5c385093466e187872f9b3d7a55bb6aa42d12e8c3c3868c93be6c51e5e3978b1a76ad664c64dd915949224e15e3853830704af1abc59934cc9927e788bf3afcd9f1e1cbc7ab553debd3a4a972644af1abc5bf3628f9ab1624391268cdc30787c61c748878f16eddb956d48702040e0000000000000000007020400c6bc72f1629c896e4cd393644c1f337af5b93224393028cad126d78ba44cd0e7e7ce8d1f7af373e6a30e0ed8f36245da1c2c90314ad5ab57af1e54a9121d1812685ce14b870f3e4e7cf9b36c387468c3d38f4cbf367449f172a54890e8c09342e70a1e987451a1cf120d5ab478d2244a656d59ba265991262dd1a302570a7e7c70f652243a3025d0a34dcfb727146873c4a7cf9f7efad90e293225a4b89aae1664999126714997468c095c28f1bbd61c48b78969f99616a449ba36e89095428d183cf4e3d327470d17356dbb766cdcad3be96f34bc239d0a2472561134bc2e893a14f8e3e1c78c11342ee5ca6c9d1a24e489e3174e191236b4f9f35948a9260b270b522f4e185428d3d322470b7a3493f3c766dcacb5e327468c09a64495d3271f9e1afce9b6e4cfddbb36fdebd59e383048d0e36be5487060d0b9c2970e3c24e19b97ef5eacf1d18a645993246871b392a5489176dd91b4ca7970912671499566dd123024d0b9c2970e3c364a9916eddebd589d319edc248e0eb5e60f270ba24b873c3878d13566cc2b142c4deb76e9c890e4c09742970e24685df3679e9ca24ccdeb16edb8b2b449a262ef9b3079e9c7a646b52276e5678ca45bb39928b89615e3978d222dc1912e851a6e4cc1238fcf3f3afcd9f1f3e7a61c2d38f6e7db938a343862f72e35bb763c794bc5ce149870f0d1439f1b364475b3930e1e1a2871435c893244f18b97efdebd1e3074c19c993438d8f92e14c7a74d3a60c488d7261e3d3a7a5bc928e12446932244d58a4c3832f0e3dd9b16684bd32f469f311d3c99322453566e8937245d1a3028c8bb0e14d3566e91374485ba1468c53a6e4d92a24dc9132247c51b18707af623ca9c2930e1e6291a26983b6241a3cd4e983097a36b930efc79f3c76eddb9723db90a958b5c38539126e54852245ba14f871a6c487b60c78c191b7af5c8f6e429562d68d12e851b932150a16e44bd1a647a60c60d0e8f6eddba6d891a322ef9b1ed831e6a44eb73edc9b70e5ea1c2d1eb564f76ecd94a9d1a14bc72f16fcd893e66c589121d0a1268cdc30747c51a789078f1af5eb95acc8704020e0000000000000000007040200c6bc6af1625d0a6e4ccba3648c1f3576edb95224393024d2e146d78ba24cc8d7e7cf0e1f76eb73e6628d0ed4eb5225d2066871a162856b56ad52332ab624489eb87ad1a284997860eb3224df1f7c6875dbb566cf9cc9d1a142df0e726d9931244f999f3ec4890c800000001c801380001c8010000000003193566dc911424cbc30f8d0e16fcf9d4a3538f0e70f172556ad7af1e4c99121c9814645cd12b468f3e4e7cf9d3ac387264c3e38f8d3f367851f17264c890e4c0a322e6891e946c61c1ce919f3e7dfbf76ebe3864f1b9122fdea2c48e936472d8599266449b93270db8b79169f98e16c489b936e48997870f2a346052d127470d17558dd9f3e6aeb4f1c98242af1a7c7848e16725ab917275af66bce2f0921c7294582cac2d893e38f871eb8e0e3a3c68c0a177243c7c7851c726048d324672eb76ed5a15848e2f0b922e44bd38f469824645dca6c5c9922e8918bc70d0a1cfcf1dab7272e78c5c99302af1a1c71f9ea6488bf3a6db933f76eddab2245fb76e9d329eec2cc92e1c4c5b83479c9b30296892270c8d9326448b77af5a174c679b092383ae7583cac2d892e1cf0e1e274e9137448d2b36e489814645cd12b469dab71e31916ed66524e238578e5e3490b70685391265b933071f9e22fcebf367c7cf9e9468b4e3db9f6e4e30e0e5cb4f9f3e3d6ad3593e3425a9d7e6cf126e59b932e7c70bad5ab46bb7593e354499c32d4eb522fcf8e3c5c95dbb72e4a554e9e977452584911a2c4893562458a7c69f0e7e6cf183e664c99122bd162449bd3e60519173449dbad4eb73edc997a870b0f4a352872a90a240c15008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p5 : b5.all test = true := by decide +kernel
def b6 : List Entry := [(1,69658,2,0x48912a538b76ed5a7c7891f27697220c4afddbb5a3afd24731842c54a143d322cc992a5a4b89aae10000000008a82a20a202808000000000c61599126889260e18a8d2ef0ebc28f8fbe2c7958f367070bb76e5caad5ab5952bc6b52a45f9d8e153072e503522cc893e3c3879f276e9d3635ab4d95844d2f0be38f870d6a75f8f3c19a946a15b966e1ca97227eb56ad76eb4671e2876a15f0e5e3c8951a7ee1d7870f140d5ab5fbf7af3c3838e8f6976cce472f8d2f09797d3df8428e5e3c88d7874e372adc39f281afd6a93e7e25a7e6585a915a1470d6e1ca86b851e1c3b5a35db875e1c0e52ec5b5e60f270b522d4a3c3854eddbb646d329e5c2d4a11385569d1b1c2a70e1aed65c1ae143af8e0e1f6675dbadca8d7c7033e1c45f9d7e3cf9e2f48b13b73ab565cbc79728391066458fb226e8f1217294ae9f5ab3495850d270b522d4295a2c48cbf7a69385a916a14a9c7e74a174c59d933e98386bf76ed6ac4b6bcf2e1272c67970936a44a06a8d0a163854bad3ab42af3ebc38f1a3a75fbf46b2e4c1aa1c2cd4a350a56c913a5c72b1eecfbb262dd1e7448d9ab56a54abf36ed3c4538b630b528dc397a24cabe38f8b053f7eeddb74499c2a5d79f5e1c7a20ca468e167894b957ee5da74dc1008380000000000000000202c300031a20cd42b22c5c951265578d5e1ca1fbf76edba24ca8d2ef8fbe2c7870fbb769d3b97a6b50abc78e6458a3a3c5c951267caa91a2dc1c34e4eb936e48993026b56ad4a334b56244f963d58b1264dbc3071b9f6e543dbb76a5b46e55c917275e1c1260f999f3da589154000000002a208a82808a2000000000031856645c9d1265e1838dca8d0efcf9b542d70f1c4e4469f3ecd368d4a916e4df1c32fce9f1b6edb4bb554ae5caec2453851af0e9c6e54c937e7c787543950b746c4ba3068f17296ad5ebd3a4c9ab55c910afcbdd2ae4e991b2c4ab163cf9c9f3e3c7a2c48d5998505370cdf7a29b84e147245c8932dcab726fce970a7c6c9937ef55aa2b6bcf3612816a342856ad5172c679b0940adca93385d79f7275c9132365891ea85c60e38d98b562c489f3e7be3e343cb1eac5893864db8bf7eeddb76db9316546971f6e7cf969d9b92216b956e5c48d0e4e6ad8f4e945814dc2d8a352a45b932f4d9d5caf987370942294a936e5c3851b4eea91b44a93724448ba6ceed5abe0aa26c615e2d78728146b12ae449126fcb8f3f4eab3b73d2ad1a3db8716dcf970b44a937245c89b850eddbb4e7bcdb079b8719ee6d8c215b14562c7b70e5e8932a366d5a6ec9957e5c6bf1e7dc9d7245c893666eddab56adfb76c5d329eec29c393163dc9b7224b910a646bc3b50abc28f8f9c3161c4f542d70f32f8f987c723071c7addba74e7499171c08103800000000000000002034280031a33ea2a9842947070c0db8f22a50bf35c579615a1469438e4c096e55b877e747be3c5c89f33227cf9f39d1e3e343cb1e25d1836a872a174899a2c889220c29008),(1,32798,5,0x1024489176c5db3654ab166c89f3856eddb972c53604a8936045d1b3478a1f2b752d5aac0a11ab598127878a52acc0a1a6049c9b229c3372cdc9970e7ebd7ad4eb4e5c38f120c7c3d68e9c386b76ed466e1e7065c38f1f172d58b377eb474e1c31f7479d1b3448bd126c48d42cd0a15386669d5a3460a1356ad68e9c386a36ef5eb5225ab1625e0c147075f3c6db9f8e19b87a4689c891269da58b87373e79c1a26e4d8b5a35c1c1829c893258e97ad5a3a70e5c3536776edcb9656893c30f8dbd7ae5a93344ad1b5c38a187c749932242d182868b993462d1a25f9f3c74dd13348d13a776edcb921569d633dd845ae1c296897068f0c3235a9d6e7cdb7271c3370e5ea1c2c5581460498113042850a0d2bd7af66cd8ad39a14eb6cc32858e502940c5a3433c3c68e897f6a6a8ca439b85218dbacc21a48b1aa04a81829f1a7c38f3d3a6599b3e4c3b1657e6cb562d40a583864b9c993870ca8728182a48b1b397254e1c30e503140a523548b127e35db7254891635f1f0ef87560c78d19a66d993aa74b9cb56ac58af5e728191871f0ecc99c326c557af3a728182a30e3e1d91334d8f362ed83166a54a1223364ab997af5cb5458b326d8b916a549143e59ed1a141a94244da912b7cbbf3e78750a1518b32659a952445e14393a73a3c1a50e346c5d0a1328cb562dc9b26d4a8e7070a127244c9d96ac5cabb76e5cb2d489e287cadebd72d5162cc9b62e45a952450f9677528d769193062c1c894a141a9424d4895277cbbf3e78ecc383aeddb972cb52278a1f2b528b4637abce8c39b060e79d9f265aa972252f51a141a94244da916a5cf3d3e54ece9d4285464cc9b53a55b162445e143c1a60e382cdddbb72e596a44f143e56a5168c65ab175e72e4c1873a3c1dd9f762cdb2244cb552e44a59a341d12266da917a7ca9d7070d4ba14255c68caba50eecf936a5cab62c79c9d70707383450939226e48b323540c50294093080808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p6 : b6.all test = true := by decide +kernel
def b7 : List Entry := [(1,98318,4,0x489121c5bb76ecda7eccb929956ac648192872e16b5661548d2b0c50e902920cdcb957851f161af871e2332d56ad152054c1cb86ab558591389c3183a40c442b72e59e147a5493c3c39e8d3a7c98b96ac59b3972e4c996edd6481a9163e4d50b481470d3a5274cad56ad5634899d2e46a152c90a240a3435bb75ab24281a9163e4d50b1c71d1e746dd123572e4c996edd548168953e4d48b481870d3c526ccab5ab56654499e2e4aa162a90a240c382dbb756aa428168953e4d48b1a729d5aa90a05a25691626e891a7275c9b7244c981426ad5ab5ab547870f128b7adb1b6ae4393029c8934645df3679b9f6e4e30e0f2244970c69137448d0b7264c0a5a246c891622b16e4d60e0eb06bc3c69c991425e183858e97235ab568d76ddb64ae4393025d0a34645df3675b9f6e4e28d0f2244a70ca8937244c8b7468c095c2874891623326e4d60d0eb073c3a65d1a1425e183878b928e9c3ddbb72e5b94ab196e55ec22dc91722451b952148916e851a5839b123c60c8dbd7ae5b92a729ad59dc22dd12742849b932150a16e44995834c1a1d6eddba6d891a322ef9b3cd489d6e7db936e1cbd43858aa428903240a31008),(1,33050,2,0x142850a549a56ad76ece442a60e3e35c192e19e1e7875e0c38689d7af4e9317265d1e346cf877176ed59cfe7220c6c53c3d307053e35e1d7830e5dbf3a5c74ab46858c1c4ca163a72c8e9c3ad0a3462a1ca858a9cb25ab16b44ad0a3462214987260e18fccb75e7260ca850716f8f8d7c3ae0c3c76fbf7876f0e3ef0f1cbb5e4de747a30e4c19e1c1a1ec893aecfbb166cd5faafeecb513605370a89b0299846289b039b8581cc9aec2303a20cf873a342a48b1af0e1e0a7dc9d726dc89324ed5aa4cc99b14c6eddb92e97d434cc3abea0a6610aa87370e2a48b1834fb93ae4db91266ede8b6d99b942d50a72646d50a38eb73edc3939d75e1d9836f1f1cf061c34d8f360c5cb56ad4a95fbb658513349c2c289984e118c2899a5e14cc2eeab08c17143891ac4cbe1c7dd1b4429e1c344cf06bb763b8b8fe57d834cc3cbec184e1129872214ec9bb166c6363c683450e7c6cd8f7e9b1267dc9b0d143c91635c8932d0e166a75a976a14a98284675ebd6ad56ad468ae7832e8d6a74c95a6459932e50d983e7074e951ab587ce1a2c56a448d2aecd993f70e987870a5aa8f9c346e55b93327ee1d28f0e18a3468507cf0e182864ad322cc9df3afcf9b2e1c58cad52a50a16eddb7c7cc8ba66d9933044e152f61c34af5e9a79bd18c0ea6118946857225d8b367c3df8f35f258154c351cf8aa6116265ab17e12c0aa61f3ba855308b12325ab178fb61cfe1522c4cb562d68918342a79b31cf92c61ab798e7f08b132d58bf37989630f9dd5bcd8458918946850e7eed74e942871aecfbb166c9dbb6ae6ec6285b1846291a25b873e2eeadf1b6175308c922dc898a1c6bf3e6eedb56a448b666c6b73edc3936a14bcb562dc9b72248cd6a15c897a7de8db830e953262d58a15e997664c89936f0c4c1af063e3e70a0e3d5ebd7ad5a758a09da85746da9d2265d18787063e1c78a1f2a1e756b76e5ae6970951f38cc357b2a8fe11ad42b70ed48986a74ad08bf2248efe10e9759be449c21c2ac1ad4a917061e1d383049f33285941d428349cf063e1c71a952845d183d468d0a0e8c143256991365d913356eddbb56a9ce56e44bc3831f0e2278c1f322e75aaf5e3ae717057d838cc337b4bec611ad48b912ec5947274cd09353e58a8e116a79faa151c22c4ac1ae4c916851e1d383029f2b183981d428389cf063e1c71c993045b143c6e85bb76e85a6c78c1f322e99b22d8a1764699132c885220c49010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p7 : b7.all test = true := by decide +kernel
def b8 : List Entry := [(1,98330,2,0x1224489529c5ab576ed6441aa163e5560d3649e1e7875e1438385dbb72ab56acd1b958e153077870b940d48b3224f8f0e3e4eeddbb663bfaf59851330bc25111226f8b2e1c7835c8c3185cf2e1444833e1c79a946e59b932f143ad0a44f951ab2fdeb7499122658bc5a8d0a462c98307ad591120d4e9136448b53ac883352849a916e59b936e1cb953f52dd65c1991226f8f957c5ae143c3a6855a34ed9befeed55a146d6ac889066e58a973ef0f117875e14382ef5e9d29d8b0cec99f2ca6eddb95a9c74c18896ac4b0a4f2e16a443372c5dd938a1ca1f2ab4ead0a36edea746d59d38cc2d4a370e983350ab46952f648963aecfbb262c756a2c48d22750a967850e3a3ce891b356ad4a9576ed3c4c54b630ec6285b184a5a60a5b185a940adc3b62c5e8933e5548d4419e1c1c2cf12bb769d3b8b0951f38cc2ff789c66116883350adc38e6458a3a3c5c951267cad5a74efdcbc77b2a8fe1441948b1cc8b143ee8f450e5c95126556851ae0e1a7275c9b7244c981826b56ad4a334992243c30246bc1871b9f6e543c89131c34a255c913235e1c302570c1c4e448b119a536a45b932ae8d875438cbc38304ba3068f17296ad5ebd3aad56d758b32635c992e442bc3b50abc2830f9c932645eb94ea8ac293cd842b72a5dd93287d61c7275c9118646cb12a85c60e38d989932448bb56ab92214cbc3b50abc28f8f9812706d870b2fddb76db931654bdb6756aa89b02998581cc9aec21ca0562548b72e4e9b3ab558ef214cc267794d7610e502b12a449d3ab722c0a6610ad8a372a45b936e1cb8b3f4eebcdb069986e55e34cc22f19ee6d8c3a758cf7611615b146e1cabf3e5eebb3f44a937244dd3bb556853f44a93726dc91135568572456897a7de95b850e8d3262d58912d58b1264dbc3150abc28f8f9c1961c4c914eda9164dc9b724448d5c30cbe3e61f1c8c1c71eb76e9d39cb2e5c45f50d330eafa8299842b91260a0d9115285abf35c5796128b428d12e0c1c92e44bd1a75b956e1c63e3c5c89f33264c890e8c0c323658936a872a174899a2c889220c29008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p8 : b8.all test = true := by decide +kernel
def b9 : List Entry := [(1,98584,1,0x156ad56966cd1bd7a2ae84cc9069629d8b0f3069a1cfcf93362695ebcf4f8e2560d197879e187830e4284d890a6c18b1d2e526ddbb66cd5ab4a9426c18d16a6499932e50d983e706cd9316abd68b13a60cf8f0e2c7de1c2965eb8a8d0a372cdc99a7e78fbc38629528509623fdc63b85d186c50e261c2831a2d4c933277cf3f3e6cb871632ad7af5da3d387c987bf7af57ae9d30664489873438dd9714e14234a606530f853032984652f9a32987cee9194c2305caf9a53187cde5298c2329de57cdc3e774ef2e1182c3e567cf9b85307542d70c1c2831396ac5ba1448d18ae9e942b97185283e14c3863a30ec58a34d89060f61c187669d8b266cfc74e1db063d5ebd9bc9e74a39b5f185d8b644850634f0f1b786260e78309877a7ce16296eddbb2ae942b93983305e1543863628dc3862ce890a7a71f9e307cd0ba54a142b8e14d8cbe1b8a6c65f08ce0d7065f0dd4f032f8460bd0d70a6f0dd2e8537846712e86b986ea78974c23058798b060e38d8a3a30d8f3f3e2831a2d4c91b850acdbb769f9e3e2eb347870a5bbd6166cfa617830e2a1cd8a0b6e7db872ce8f1a30ccd8a0ccc9132e34ed7af5ead59b4d3b60c49c9b7261e1c18f469d287cb079b56ddb96b5a5c84d83362461b1e2d61c18383051f35245941b362ac850ad5c68d8b1434b8f12156a5ab166970a0c3a95bb6f4f8b2560d1c0e32ddb7a7cd491635c983b4a9428575c9db071c98767dd8b1418d16a648d97624cca112469d3af5d949949eb59b84983cb6e118f4e1d7460a3a3c1873a1425d99762cd451a7c3d9b2e1ab42870c09aeed3de6c7aa1c6c5030b8a343d87061e9c7a35f9e3e76159b372a1c6c51b1e3a25d180ce851a6b1d3876c18a5eaf353b60ce4c0c722439e7a7de9c7a34ed7949d3061ce85451a1dd9f762cd192c6c959b3659dbb6e1e9c5234f8b857ef565184ce1b0a8c2631984627de270d853ef118cc2305a8c2670f85330796dc2313ef1387c23f78cb6e1182c3941cc8b3d38f469f747833a146891d3026cd96b76ec794e1d9a1d2c529161a2873e366c6bf3a5a91628fbc3c1a28798386bc1870a1813666c970ecd3c382c6578ee213a14c891a7a703168a1c698850a5ab16283574f7ac38312952b162a52bfe92d9845ae1439e187851e0c387a55eadc4b61c3e17830a1c7479d181ce853b1668307bd7aa3428707474e1db063cc8d16255e3ca9509912343a58a522d68c7a703168a1c689932a53b343a58a12ec5bd38f46bf3c7ce9ba2649d3a54a142b950e3628dcfb70ed8f3a302831a2c6d95bb766cd9bd0ae5a9303198463528dc386542873d38a46ba3c74c093e2efdb9b246a9122cf464d72e5c9bb28f8c661522c4cb562d4891a60a0cb0e0c1cb960e3a3029f1e1c19b873f7adcd56e850c522459e7a7de9c7a34e998566cdebce24d9c361e27b526f08cb1770e1b0e99f13db8460be25b126f0f09372db846699f12d9874cf896dc2305876a51e8d3839f9f3a26f5e767c7583865d1e746033a146cd46857ae5c746061a6c7aa1c6c5050e6c19b9f6e1cb128c9addbb366cc2bd54f61c3616a51e0c5234e3a3c4950a3a6049a174a1597462589542c51a6648d8e6e7c3372cdc3d1324cbdbb76ecd9a7355ba14f0e0c7a3491d307cd0b9b66bd78eb5c5c9509b121ce853b1651d1e3551a14383031f2d143981b364ac850ab5c70e8d182cb8f120d5a3a70e59706143a957aef4f872550b1c1632bd77a7cb450e35a943a6e6d9b34aeb73f50e16a648d981ad4eb5285d08962658932256cd9b3464b8ab7af2e84cc90a8e19b872c39e1e2ef0a3c1871d9f76685d7af55c3b34ec5bf3cf0e143e5a3468509992145a61c1d1c3174a1d68c1a4ce9b3156addbb36d5a73799332639b16364853c3d60d3c3030f9c8d1a1426c485161d1c3250f2458d2e52ad7af5da3d38ecd9f261efdebd5ebbb261cd0e374d9c2bd69851338ac2c2899856118c2899c5e14cc2eda708c169ef89c5614f7c4c2b08c4f7c4e2f097be36d38460b0e607323429b06244ebd394aae56a2461584639309830e14ecd120eec9bb166cfc284d890a6c18f57af6af5ab535959c561762d306242871b787ac1a7861e0c261de9f3858a53b76d5de5439d1eb071d1814685d46852342b972d8a6176d3845ba346063628287360cdc3967a71f9e3e4a95e657ad36ba4715873b6b5d2c2333b295d2c39ae95b4e1182eb71b38ac3c699db5e119c699d94e1e34ceda708c161db146c1851c2c3895ebd72e4284d890a6c19d8b2830b0eb070d39317cf3f3e6e1474e1c35eb6aea3429193270e1a333ff1653843ae0c39e187851e0c382859ebd7ac38307074b562dd0a3c6a342bd6ed6365271785e0c302ce3234d8f3628287360cdc396251a3372c3a3866e1de9c7e78fca557af5a6649c98385870a7669d8bbe79d9f364cbd78d1a142b971b1e30d8a1214587470c5d2875a31e9f7a7248b1a74cd9b3664b8af5dd9f2cec99a8d5ebbb3e4c3542c71a941674d98af5e9d39b2955cb9d3ec185613052a3428717065c7870a7669d8b18f4e9b247cb512666346850aeb53b50e3528dcfb726485161d1c3174a352872a848a11215002)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p9 : b9.all test = true := by decide +kernel
def b10 : List Entry := [(1,536870942,5,0x102448913e7cf596ad58ab4e8932b6982b25614e19b956e4cbb022c0a3e2c64f129cfd3970cf8f1a566ce1f161ed5ab1627cfacc0a462c7c3ab1670c9b253e7d6acc0a128c58f87542cd2e3cb830e9a3d68d18284d5ad5aa48914932e1c4dc1a1425e0c8e3d3873878353a32245ebd2550f8000000000000000000000001d0831ae0cdc38d762d70f3e3a7aa59d3c64dfe14e1868b0eb875f1efcf9e7071c1a1829c89326d2cf9f6adda90b86291228c9ebd6a42b12b060a392242e182a42b14b46096c19f1c3cecc9b1c2e4485a3052d131c30f1adcfb70f48d132c5eb56ac9a4485c304ae143a38f4e1cf170d4d9debd72d4952b46ae1e25d8bae1c50c3e3a7cf9f1e4485a304ae141870d173252c5a36706143254856245ae14b830e1f324a959193061c2e68f123128d0f1e64a54ec58a18f87067e3eb873e78dd13348d13a77a7cf9f2242d182642b12b860a6c1870d177c79e91227cd1eb46b832304ba1469b9f36dc9b70e5ea1c2c5581460498113042850a15ebd7696ad589b2e48b1a50aa329614e1978d5e2c7a812a063e1c64f0aacfd38f0cf8f1a666ce1f261ed5ab162bd79ca06461c7c3b32670c9b155ebce9ca060a8c38f87644cd363cd8316aa5da9528488cd9d3a650a1293362c2dc1a2445e148e5d387387834b934285ebd455000f800000000000000000001d000831af0ed8315764db173e5abb269d3ca4dfe14e18a930ed8b5f2efcf9e7071c1a2849c91326d2d7af6addaa0d8a312248c9ebd6a83322d0a123942836284a83324d4a115c19f1c3cecc9b2c4e8506a50935231c3172abcfaf0f28d0b1c3e74e9c9a8506c508b6245a3974e1cf0f0d2d5debd72d5162d4ab62e45d939e1c9143e5abd7af1e8506a508b62418b1527529346a56b06245295066449b624d83162f528b169193062c4ea9722512950f1ea5264ec99228f8b067e5e7873e78dc93328d0b977abd7af42835284683322d8a125c18b15277cb9ea142bd52ed4ab832508ba246979f36bc5af0e3e61c1c3540c50294093080808),(1,536871194,2,0x142850a54ab56693a65797e12c289e112bc59f8a1c68fb6f8fca16398996a14aba368855c18f0e1e0cd2b4e9b354ca163c4cc1a3910a666dc190cf0f3c1872a856a54b9a274ad5a713a65b8fe0aa26c610abc39f922c68faef8fc60e391067224cdc18f0e1e14e2d4e9b364aa163c2cc1a3910614f0f3c1872c897264db86265a1c6a14ac58f7af4c5830e0e6c787b60cdcf8d6e1ea856a54b93bd3a74e591d8d3e6a6298568932dc9b52a5d685542d7871ae8d8f1828fcf9f2e5d97264d893e363d7af2d2ad1ae4c89766cf936a542c5b76e5b912649b1664ec897264daf3e36a856a54b8f942d50a8c1c75e9d3964b632f3e18c612aec9b9326d6895a1578b1a3c622147d30e4c1db170cc6fce9c88506bc38fc99d3910a0d3070d762ec8937167360d3070d6e1ea852e4da157065e0c39327360ce853e3e35f0eb831e1c3c68b18284674e9d1a52cad6edd07860c93be6cbbc287179f5e345d0a161a2c8a35a852ae8d997870a117460d07a142a4a70b248d7224c8b6468abc38608b62858f0f197af5ab55ab51a2b9e0c7e3cc95a6459932e50d983e72b54a94285bb76df1f322e99b664cc113854bdab162857af5df1f2a1e997664c89c326dc34af5e9cb7225d8b5e3cd9f0f7edd75e1c58f971d3abab798e7f0890b3c687171e5da4b02a98568d12bc5855e1c79faf2e6f4f2937f842af1a3dc890eecfbb166c9c7b76e6ecc3dfd5844af1a4c5df36fcf8f9b36daf16e4daf3e3c4c51a1da852f2e6b50b2468b726dc892254cdc18f0e18287addb972eb56a3414100c380000000000000000202c300031936f8629846350ae0e182b152856a548af1abc39728f8f0f127ccd0af5ebd0ace8f143e543d32e45d1836c89ca166abd78f1ed5aa3415000f80000000000000000022c03000318b6f86318463438e4494332548972648af1abc59b30f8f0f0a7cad0b76edd0b4d8f183e645d33645b142ec8d3227183961c885220c49010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p10 : b10.all test = true := by decide +kernel
def b11 : List Entry := [(1,536871196,1,0x50a141957af568b4bd6ab3f4e3d28d0c2873c3cf061c766cc853e1eddbb2e2f5aacfd58f523430a1cf0f3c187049f177af5eb559fae1e1851c1c7efdbaf352855e354890e2c7cc94a854916a448d9b1e2871b1e5ab42245ae14192870b1e5a112b85055c1978d5e2d7871e38fdc18f0e1e32e2f5ead266a5c92ab1857875c287a10a25d8b983431f1cf0f3c1872f5795366b9123e28d4a16e0c7870707b428f3b3eec59936568b4bd7ad459a96a2a8ce15e2d7061e844856e1e60d147c73c3cf061c337addb8d366b50a3e48d5226e0c78707560c6459e6e7db872accd97274e8d1bd7a5cb504030e0000000000000000080b0c000c755be18a611954fb0ca615c303291a842af0e3c4ca167c7383864a97b346fd67f7a73c1871319f554c362a98cfe138b862f1abc3af16387863f7ef5eb72859c1c3db9f6e1cba10a544debd2e5b4acfd5daaa61421570c52357870cdcb951e2650b3e39c1c324dd1e746dd0a354e8d1bd7a3c754003e0000000000000000008b00c000c735be18c6119357d14c615c305251abc58f0b1839f1cd0e391264a9bab46fda7f7a73c187137ca658c3f329be56138b862f1abc5af0e3878a3f7ef5eaf1839c1c3dd9f762cda112642debd1e3b8b454dbb2c61422570c4a3578b14ecd991e163073e39a1c2a4e7478f7e9b2267dd1b1e16307942c73a1469b1e6c5db062c60a129b35645935ebc7a142de957cf9785d0a35a18c0c9615629d1a36609342818f96a16edd09c99b160ce85183e6a99b24d4a1716c4cb126564d7af5684e55c4df0efe1746cd0a6c1893c3050f969caa85ba1c18a149616c58a1f746c93830685270c5d895624ccdebd7ebd0a0e8c126850abb266e75ba141b1424e0c19566c5270cdcab7265cd165e7c587a141e1824f0a1e391e2d6a142d4b942cd5336c49982459a942a5eb56acca5af166a99b664da952e509462c1d71e5c297061c3c655a952850b76e499173a62c1839d0a34d8f360d4cdb3266091c2c5ecd8b142bd7ae9db065e3ef0e6c78f960f4cbb32648e1a36e1a57af4e5ba14ec5af1e6cf87befe3cb7ca606530f85303298462e1c2978b0cbc38f3f7ef575e1c70f767dd8b364e3de9d3adaf16dc9ba363051fb6c2ea1c6e1f1b6175308c742999336bcfaf16387de6e7e30e0ed8317977a7360c7e50e16e8dba144a7360ce853e3ef875c1878b1a9d396debd5a9264e1d99b265dd123e6af5aa4a958b266cfdfa7959f1afe15e2d787267dd1b34d8bb6245878a0cf0f4c1cf061c316edcb975e9464c1894ea14f9a98a617070c362431b062cbc73f3c5d7871e28f9aa15ebd797613b60cd8f1c746852f1e7cb07a65c939306d893922cc94af5e3c7b74a8509d2f3e18c61687063a1460a1aa12950a7468c36284978e7e78daf163c31f2d42ddbb7423d456e853a3c71b160cbc7983e685d33649a942ec4cb127143951a844a10a45010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p11 : b11.all test = true := by decide +kernel
def b12 : List Entry := [(1,536936728,1,0x10a1468d3a7276c5db147468f0c557aacc5832a1c2ad8a1e5e7d78d177e753b77162f1ac4a94b070caf1645913187dd1e746dd183556ddbb73565838e8c0c5e3508934645d33645b146e7db956e4cb8f2c1e327657aab49b306ae1870a332279b9f6e549dfacd28db542c8d83271b956e4ca1f7479d1b7460d179b6eddbab55a5838e8c142f44aa12268c93966c4ae18bcfaf1abc58f0f1e3dcab1660d2350a9c5c31b142e3d3dbbd55b14a644e1b6e7db956e4cbdbbd3570c9624e1b5e7d78d5e2c787ab1dadbb8b865a306d89323146872ad8bb628f8fbe387addbb9723d34eb87910ed8b941960e1f32a85b226e8dba30e8f1a2c3890a4d3e7cf8f469425b64b19f34cc3a1668cfe138d8a18766c6363c28d362445b956e4e4995224b9f1a2efdebd5ebd46850a933868dce952a155b8d562f1ac4cb12644c543855b14766c91a1632f2a8b51a142abc68b394d9d58b65f298194c3e14c0ca6119959f1afe17830e18422578b62646946254893af4e4dcb92d77146612832a342871d181ac4c912aec9cb12ac59bb956a1538d8a3a36e8c123428fc2ab726526ac48937468698a870ab6293860a6c48f42bd7ad5a7e6cc1f39562dbb772e5374e31984c0cb0e0c1c3e66f3cb8a6c65f08cb065d1838fcf9bbd6d899666ce373e4ef5bb361ae4fa611a9ba7d308c304d59b38bcfc9322d0891a46f373f50e1534d8f362829b122e3cb47bf7af4f9f3160c1a2ce1a370af5ab529933262cd98392d5cd8b65f49818cc3e24c0c66129569f2afe17850e1842454996e4ca8c523448b9f2e8dcb92ed9a8961283262c1871d182aa4c891aec5d322cc99b344a6deb9729346e55d1b26e8918286a61c1ab860a3f0a6dca9296a9122dd1a2a6261c1ab8656284970a3d0ae4d9834e2e18b8f362829b122c5e15ebd6ad4d94ac5895e34d983e726c5af5dad94c67d5530d8aa633f84e2f1661d9ba264a1f276eddcb98cfb0ca613052c383070f99bcf3649b18fc252c197460e3f3e6edb336dcfd1324ef5bb38b8acf6611b6c67b3094304d499566ce2f3e2cba122544de5e7e61c1a6ae55aad8b91a854e36285971e5c3092e143c74e9d2a542573d63e387d48d12e8dba30d8b12342cf0c9f3d555ab2ebad2941cd330fc39af9584e3a30d893b3231b1e2cec99b4224a11a56ef3a3d60e19746dd1824dcb37265cd452a7c6cd5b66cd5ab45a362d70f3c384cb943662ad7af65a3c3861d9b3e4efbfa4ecd3b266cfb63cd89162966f5264cc9923d4af373ee8f137448d18a54c933266edd2bdc4ba386e16c50e363ce8c1a6c48db73edc9962e446452b24c8d9f35659aad5b97a858abc28610915264e0c3ea46ab362458abd7af56ad2add9b28488926e8dd832e8c0a5e2ca123e70d57aed6ddbb36662c18f0e1812685d99ab1e1c186254b14ac5893652899624628d2a4e54d98a9f1a382578d9c3052f16fcd9f3d7ef5e9d2a157a8d0a15644c90b19664d7ab29ae57c612ae96be308c284e2951a46c197461d12962558b1470d1b94aa6c95961c183864655a75c99542444cd92ecc8c9624d9a5e3452f167e155b93228d3150e156c5270c14d891e2c9cb8fbf5ab3fbcca555933570c13146956645d9914ec593395e6cd48c1d5530f03aafa584e2122e8c2e14ecc8c1314695764dd8b346ca123f0a6d4685229598706ae184970a3d7ef5e85668cf9ba38ae7c61ab6973e3094182e28d2a26c197462991664c956a53e62c183550b2651d121470d1ba4ca5ab9b4509152646099e345dc9b3069c5c31d1815568bb32529913669b9524dc99f8536e548a54c4c383570cac5092e1478bca8536f5faf5eb712d8e2b85d187665091285499b4e5ce2e3c2570c246970a5e7d78d5e2c7a62c38386b3668c9713e7cdab79b967878bbc2830707950a157665d387241872b143ce3b3eecd0b266cc4d9f3e7b959567270cf0f177850e18766cf8b0f0a156ad19a5e72c9993367ec1a7860e072e527cf8ee5230b658c3a16cbe96138d8a372661d9b2e7c5dfaafd951230ac3d289185613137dc3ece17860e3b26ec59b287edde9fc38ce99e19baa74cf0986c5059c36dcfb7265c3dc72e8d94b071d18345971e242a5c2576abb26c58bbb3e61d9a764cdae3c485ae141870caf5ebd572ce3424df299630fcca6f9584e2e18bc5b234b8f0a1cd831230ecd943e589c68d0a15c796edb73e4fa5d23cac2cc9bf3e6ede3652e33849ab36bcf8b7068c1c5c3171e6c5090a2c3a3862f0a155af5eb465c38f1f273965e72a958b367ec1a7860e0cbf5ef62e33657866eb1b2bc26170c38c8d1336bcfaf1639b1e2c5139724293860e3cccf9f3e6c784aebd97151a1438e8d187664b3b266d71e24b8506a51995956a8519766d71e34d4a0624dcb37265c61f1c2e346850a4d3af72e635f453184c14a8d0a1c3e6e893337d59b5e7c5dcb360c9c7460d2e3cb86121458726bf7af546850e1a373a54a85669b22665d9b246858c934e9aa7468d92a24ccd9a744999566c58a3f4ecb3930958a166cc51324db123c5a157af5acd992bc59b3144c943e4ee5438d8a165c7970c24b850e0d1a342857ae2e186971ea871a946e7db932428b0e8e18b8f4a1cad7af5eac784ce7d9713160c38e8d18766473b166db1e14d8906287cb138d1a1429f2e8dcb94f59b0961303262c1870cb3266cfd9b34599336624991772cd83271d1834d8f3628485161d3e7d9b345d9336624993e2efdebd3160c3868dcbb2ae8bb266cc49322ea342930e2e1828fcbb2ae8c2664899b3124c8b5c28f42b930e2e18b8f362829b122c383178d5d357ab099d954e8d18766558b36d8f0a6c48a1f2c4e3970d5e3428572e2e3c61b142428b470c5d79f5e2e61c1cb460f4a552871a848a11215002)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p12 : b12.all test = true := by decide +kernel
def b13 : List Entry := [(1,8421398,3,0x102448916ec5bb366c56acc0a06a4598127878e1d227cd13b76ed5ab156ab028168956045e1d387891f2772e535976aad0a7c6d12b48b1360458129c1970e3c5165cad4e9132cc09145c797061ce48cd0ab469dbefcfc6bb6e8b1224cabe3e1df169c1970e3d7df9f8d56ab028462950ef8b4e0c7960e5a146c5b755e14624691664489bd3e1de959a1568d3a70d19966d58b18284d3a34aeddb972cca962958b127861f1b7af5cb526589562c50c3e3afbf3e78ed4385a448955ae295a34eb83859d1e1cac58c12e851a2b224529356e2a5c38f383855c9d1aac596706860a7224c9bb76ed5ab2ac49e147c5d5bb76e5cb32a58a562c49e187c695ab52f5eb96a4cd12b468a187c75f7e7cf160b5af5eb96a4cb12ac58a187c716befcf9e2a76ad9ad5a54b14ac59e0d50b092b2244b562c5097830e9c375ab48915255958b469d566c5ae1c55c1c1825d0a3c1a9163556ac891524da58b871e566c5ad1ae0d16707060a7224e85a254c9360518126044c10a14285bb16ecd9b0c5a957878e1d127cd0bb76ed5ab0c9b167874e1e147c5dcb8d26cb922c6a812d4295502ab066c58f0c697274b942c7281431b1e6c18b3913542b52a76fbf3f1aedb92a448b1af8f877c3ab066c58f5f7e7e34d9aa06098a343be1d5831e6859a852b16dcd7831489943950a16f4f877a36a856a54e9c346699b664ca12232e4cabb76e5cb34a992664c89e287cadebd72d51a6459932450f96befcf9e3b30e0ea14294eb8c5a953ae0e0e7478b3326508ba24686d0a12a8cdb8c9b163ce0e0d7274ab32639c1a2849c91326eddbb56acb3227891f2736eddb972cd2a6499932278a1f2a366ccbd7ae5aa3548b52a48a1f2d7df9f3c382cebd7ae5aa34c8b32648a1f2c3afbf3e7869d9b6674ea54c933267834c1c446d0a14d9932445e143a70dce9d4284ca565a352a7599b26d8b0d7070a117448f069438d4d9b4284ca369a362c7999b26d4ab83439c1c2849c913a1648d322d40c50294093080808),(1,8421638,3,0x1022448e9c3860b4ecd9a36a24452b46b438303350a6a58a562ca9d136ad52891152e1cd0e0c0ad834b12ac5963c291ddbb72e446460cd330e3756307844ba14b87342c192853c30a8dbd7ae446850ce330e56d62878453912b46b42a15306185875f3c743bb3eec5d83868c9bb366cdabd7ab448e9c385783031c1d7cf3b3f48b1a962958b3a6c4dab56aeddab123a70e19e0c0a706df3aecfcb12ac59e362aeddb8feac64c9c3867c382db167861f1b7af5cad152a70e15e8d0d6c58c3e3a2c589125a316b44ce14b870c0c343c68d125a316b854d12b468c1c1e3a70e182cc8d2d62d1a2670a0c31f0eb62cf9e3aecdd22d60e1aa254c9360618126044a10a14285bb76e74e483033a3d2873a147cd0bb76e6cd48302c91a7c5cb9b3520c0b246ca1c2dd0a34e4eb9126699b664cc1223366cc8b4285170a650b7428d137264c126a44a8e3a26e5c5b76eb89ce853e1c68f95ab42332b761cf86961b2be834b08a3ea4593726c7342ce8d122ae48991278c4e9d1a850a4e1c9926e8d1822d89163c2ae2ebd79c3d327cb56a0c6dfcf9a1a387ee6b0d1c224faa164dd1b72648967448d0a31468d0a16e4a9122d99b7a7dd1a3048c93b0e2dca54285ba36f8f9a308edcba0e4c332428d13922dc89726de9f3246c5bb6e24a9126498bbe6df1f30f8d163c3ac38a34275b666e50b1ce851226d489a7a7cc3d3254e8d8b3a7466858f0a98386b42a726cd997af5cacb9d0a72649183e6ac517ae1f1a3f64d91314685072609137244cd0a0e1c997468c126a44a9e8c5871d1376edcb9556b91244f183e6674eb149f387a64fda3648c52a141d18224dd12354285270e4c937468c116c48b1e157af5cad458b32645e992460f9aa346850b68c5b336f4fba34609192761c5b94a850b746df1f3462ddb9741c98664851a27245b912e4dbd3e6489e8c5871d8a546cdab3a750b0c999332e8d127860f0a983888da14194e9ac5c99133068e34f0f5336cc99222f0c1d6859a15381d20c48192052880804)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p13 : b13.all test = true := by decide +kernel
def b14 : List Entry := [(1,8487170,2,0x1122445976edda74d112077ae5a9688192a6889220629c89305a946964ec90ea6172604a2068850724f8b1e7669d8b37449b5227cc956896cd9a3261a3062c99bb878c4bbd6ad2b726cc123f28d0b977ad22247d51a7260daa162a5da69650e330bb3e8891a7260da2148c9a3160eddb868c193177cdbe3ef8d5c3078c872d548b52b3449d1d76eb4972d10a077ae5a9688192a6889220629c91303a546a68dc50e66172608a2068890714f871e7669d93365a48b3e66cc38d1a5dab41ffe36c617c7cf18b81e58d54e1767cc3e3c6911236885161c0d287922e89332d48955a756891b3a346bb76d222560d1f32d0a960e2aeddb5691121560d1f3366d5a44485583465a912a3acdab48890ab068cad1235e1e7875e183850605b56ad4b94e2929bb1223c281560c2a35e1d7c7c9a62c71c991c269d271758c488f06056850a8d7875f1f38e4c962376eb88911e140af061c2a36f9d767dd99861c9c4893293876653072698b0d7870a055c3070b3c6cc4b974e1b1531225ebb2a88984e17460f9ebd2fbc3ed613ef0f3c30713164c3969d28312851a55c990e454ddbb7ab44b389d64f5614a1cc35221560c283acc488d4a0588b42bc28308ba30f871e3856f5ead116855830a1c1d7cf1d1aecfbb3348b1336269b3577af569cfde1d1850f9c8b16244bb64bdb2baac260fad3af0e1418546cc9912ebe3eb4eb52a50e0d4ab2ebe3e70acd3ab468c0a7af5498b148d7274614b071c983d6cf991246187a4589d36376ede9d12cd2b693e58528730b44856850616b312235281622d0af0a0c12e8c3e2c78e0dbd7a7446a15a141870b5f3c74abb3eecc91764cdca1c2cd2224885220619004),(9,246,8,0x50a1421d8b0c69d76859d9f36d4b95943950a386a9b26ed26cdd5a499470ac1ca050f1870fd53ad4a9aac79b162f62ecd9aac78c2ae4ebb3e71d9a37246a912645b3265091197458dbb7669d36a5c91d3e6a74d5aba93247aab9a70b52e59a94247a51a3b30e4f3e3472b1e6ca919b36853a6acd9724e489d1f24699464d40c16a05281261010),(9,2166,7,0x53a74e050b16274ebf654093ef0e8f18e8f4a1ce851c35366dab0f0e1ebee8f3b3f2871a502878c727648d7224c9476c98cd5abc78d9d35e8d1cfc79d503140a5024a963ee4cba3460430206c911bf7eddba74ea3020d4ad628d8b122268c9e3b0244890eec53bf594ad1a598146a54eba3c45d12386a9d8bf5552e1c558146c58f393a71d1a24e489918284d360498113042850a17eab52a76b1e6c58a12233a6aea4ee499247a51a987068e503140a5024c202020dd4bd7aecf1a68714ad56a302044952a3019319d3660d1d35409583463b3665c183420892a6c09302240a1ca74ea302158a1222fcd9ea752a536048e10aa508bf3675b966e54fa71e5d193),(9,2406,4,0x142850874ddb864c66a9133950a98386cdd16495470aa14b070f522560d18f4e957c78b1c3ee4cba346ea54bf7ef31726473a3474db63cdcf9c2d52fdf64e8d1e36d4eb73e71b962a9c7970ecc9982446e5cb162850af5d1930ed4ad62ed8b122268c9e3b0e9d3a6e1c997468d922336fdcbb756b91264a9e36368d522d4a9da3358ad7224c8daa748b72a7d38f2e1e3d7aed0b15b976ed9b2e0e80150000000000000000003140288031b324e85342cbc71a2224a8dbb36650c7ba89630ae14d0b1262447092b26ad07b6495c70aa14bc7342c48ab922246db3465f9b3ce264ab35d8d515b2c2c89166a548a91228751af3b2ee9298c2b448a5e399122c45e951a6af5eb5697000c80000000000000000028c0310031b322e44b42abc692145875b3465f9e7e6ce9f1f419926644ba30e4cc57ae8c987a5461b2637e74d983471f4e3dc1832683d53b58f1125468332465991265da166854e241851010),(9,524646,4,0x50a1418b8656efdfbd7662c18347171e6e3c3b2acdab12bc72f1a2c7d70edcb9fb775dce563d60c176850d36f8fbe1c7adbb9aac7bc182ec8936f4fbd1a74b1c973a759a97aab7b598c2b46a30ed4b9f2cf0e1d562478c747a50e16e8dba1468acb9b36d54baca9bbb558c2b87362e58f957870f5fbee8f17b67cd230eac50f18e4ec91a2dc9b7224c982446e5cb162850af5e5b9128c5b9367c3b52b58bb62c4889a3278ec3972e5b87265d1a36284dfb976edd9749a16b44853912e8d192a34f1b997ef5e92a44b93268b1b972d4b932e8d1b12b851e1d7a5cb54e8d1b14b449e5e3869d98bc72f1a7d3971e1e3cf9f7ee5dbab54893254f1ba32548933548b52a7470d9b7295062d4adb32e8d9135589362c786d1a0c9b16b669c9b2466a916a54e9f2f66cb16a54e919b32d5a64d8b2f3e7894a3438ec91a6559b56295891e8c38b315efdfbd7aecc1a6871b1e5ebd6aac98cb96ff8292449c2bc72f1ae0c0f142518b766cc9a22483dd9b361a70eac58f1266f4e9d0d387562c78a353070d2e7e850af5d93e34f871f0f58b9222f0c1ea15ebd062f4cbd1a48f87aa5c8bc3075a166854e241851010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p14 : b14.all test = true := by decide +kernel
def b15 : List Entry := [(9,694,6,0x2681428506c509119ca062814604489162f5ab562ab02350ab028f4e993648f9ca74e9c3562cd9723489b2246860aa72af5eb555814ae55997367ce0aa4689b024c08984020850a729520102918ba4689b62e41b146c48f16814285086ca51a54285b326d8b142446f5eb972d362474a1f2d2e9326c58923262d70f3d76ecdb56a8c3562c8b3266c92e3c3cf95a12eda3262ec9b22f0a1d706660d392e5c3a0cc8b324ecfb8324cd8f942cd2818a0518112242e182a9d6ad2d70a666cf17952eab5beb8f1dae7cab32e6d70f5c30552345918b60509b024c0898402080e),(9,2614,6,0x10e3a6bf7ef5eaf41991a841a142a70d1d3742850816a72818a053838e0c9a666c4182846f5ab56aab02350ab0286cc0a3948d10ab419102acc8b62848fd094a85201148d106c51b123c5a45ab56999b304971e946842e18b850e1f4135ab32242e182a895b67cc9aad6a42e186970a3cc0a181d6ad5a6c78c0aa468b2010ccd9066499912e4e9d3a702bd7653a73a3c3250e7429d99347cad076c6e4e4c3940a38d8f153f64eb932e8d186c50b086040d92228c9a72e9c787),(9,524854,6,0x438f3e7a6a17a75ab4acd981471b1ea46883628d89372a58f8dbf7ef5e9f2150a982160c1a70d1d377ad5ab4c9810366091c9122059acc0a3024758117071c19766c818192841a9102d2a34c09302240c2a10acdae1828fc8a4c89202128d085c3170a3d42d5ab4acd9814d8f523441b146c48b0e2e9ad5ab4d8f18253afdf9ab469d2f76ed9b34202810498106851b973044e159a7578db664f8ca141b14234883624f8fbe3878d16916ed5ab4b8f18246651a10b862f3ebc68e566d58a1e2e5cb9f3ef5eace891c34b55281031f9d7468f55ab0282830d89086040a119d02c2a7468c3d38f4c90502063f3c76b952c7c6dfad5af326040e3a34509262c7d71e5c3071b148c5a72e9c787),(9,590374,4,0x12244c993a72d78752147468f0686aaf3a3d48b3a246979f0eac58f3836638b9716ae1e9031e297addf8e8c3ae0c5d58f16e4db92279e9f7a54e991b7ab32247e3c786ac5971f183968f0efda6498b123eacd8b2e983ae1e1ab2e0cf0a3e3ec893e2c78e56ac90a067479d1ba459d123438c0aad5ab46653938f7428d073c5c95ea57ae5c9ce851d307c91a8f1e1d894ac518a469b127e7c5971f295527448d0a462c39ebb76ad59d3a1a70eac58f14f8f17227ccc79e8c5879a3ceac1b50a9c2d1eb56ad52ecf462ceb73e54f172518b07bb768ddb97171e307c8992b34e8f587160d1c90a240c31008),(9,1206,6,0x102850a10d926a6dda319aa44cf1abc799387ea9d6a56b1e2f62ed762d4a973aecfcc1ab063a3c71d993638d0b664db1628488cdbb76e5cb366933276893a346c89e287ca8d9b324bdbd7ae506a45b122868b2e3c5579f16387cb970e8d06648ab322fcf93363e8b1b772a506c48b1e6a50dbd3e548a3262c69d976d193172e4c3b345e953acc893983868f9b3a923276891e98386ab1e2cdb834725cd9b329a326e488e3a3e48d1742f5ebd41b143e5875a3c49c9136e0e38346540c5024c089122c58b3654df74c093d2a7de1e60505cd1eb469d230eca95a34eb322ecfd22cc8913562cd9c35625c3a89970e2944ab12348b32244c7acbf72e5360451933a50fae3c3948d563c5c3764d58b366a1ddab565a65c39a161eccd97287e89562449dfa74d812228c99f566d58f173e5c3764cddd2a7d48b583968f1b3e7dfbeacd975c79e141c2de9f7a5668f5a34e9c32304d3ad5a5cbb76dc1a32fcf8f12ccd9e2f6eddaaad8bd12a78f99ab79ac953309eb2e71c2b478e5a306893b44c9ea872b9f2accb9ba468b2316c0a1360498113080410),(9,3126,6,0x10e3d7ae9ab568142cde7071c1a32a04b3366199110c081424b8f2e18bc68e3e56bdfbf728542071b14664a70c5c38f1bbf42f5ea8d0a1c1d48d1066499913742e4c402291a3150e106c51b129c3170e3c74ad0a14205ab3332ee9194c23540c6a54ea812e0e38326999b1060a11bd6ad556046a156050d983948d10ab419102acc8b6284ae5cb932d5053545acb0a812d4a917064d3624fcda02020e982936440ab50ab02840c5ab4ccd925060409b56a0516645c197a54430206093f3676f1a38b862f1a3ae3628f8e3e34fcebf373862e1c78f961f4135ab32243a5c78609a256d9f326ab48b36d4d41054110145014041c455c1c1a69f9f3b55c9da254cae1e2570c3cc0a181d6ad363c6291a2c8043336419926644b93a74e9c0af5d958a16674d98347281825a9d7478a1c7461d99347cad0bec6e4e4c38e2818a04957264fb63ce8d186c50b086040d92228c9a72e9c787)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p15 : b15.all test = true := by decide +kernel
def b16 : List Entry := [(9,525366,6,0x438e9afdfbd7a7c85626608583069c3474ddeb569930206091cb366cd462e98122072a946a54e911302a34b2a04b52254a383822cd9acc0a3024744b022e0e201040c5b326af4db36693224c0818223558938ecd3b32fce9b3f3dbdf5aac49ba17245b1054110145014041c46959b1280430246083528d48bd38f4c9d2a366dcb949810ac48c147c71f1a1afcebf367d70c3c3a85ab522cc99f7961c1cfcf8d3b55c9da254c8c40215896044d986c7a91a20d8a362458bd9b366031a15eb3f3c7efdc7a70fb63c5940c6a5c93528544302074c11bf7d32e1cd8b1e2f2244058b87383840c0ca1428576ed4a976c58a12234285eaf58b9e6c59c1c2849c91308080890b46491034ea6bd6ad4d80a04302031e9d3048e489afce889c30f165e3978db668f99566d5891e2e5cbbf7e7cf775eb50b0804107460a3a24f4e154c58d39323869e3b76ecf9b5ab295021810284971e1838e15ad5a032b14274c1ca061138a0c1a10c08142576e5c98a04182962056605181274688185020615b362c2020208d67852d1230f8d1cb176b526040a5a2454c3e38f8d0e3c36b5680cac5062d4a9138a0c1a10c081424fcf1da156ab93a5289520e4c3922ecd199f56add9cc581018d8f1c7264a119cb463f3ce4c9d1a987572a58f9b128c5a72e9c787),(9,590886,4,0x12244c98e2eddb971f1e287cadc5c90314977e3b71054110145004051c490a3522543230e5c5ba36e893e3ef8b1e5a3ce9a1c36edd9b32b56aca558b2e483542cd0a3e3c3879f2b0e5dfbf767bb74687153c5e72e4c1874eac90a262c19f0e7e5ed127468f1f376eede76e8d1ea859a142a6d79f5e38787bf658c78f3ab3247def4fb09a24386f74611c2c893e34f871e2e19187a859a142a44fab36ac78b1b314aebf56b3227eed74b09a2498b230e5d8917a54fab361958f163aacebf0d7260c1d58b363968f7a7cbb122f4a8d7879e143a72ad59976e4c96a45af1ed8b0e3c7c6df9d699342c49c1a1c7de1e389031728e4eb93744ab92264c09ad5ab329172c54a2d48953276359be9c7997875f1f0eb071c746c4ba3068f172572e5ea57a749936d59b322e6895a3479f246a3c7877a9499bbc5d5f0d12ae48ab3665589583491a5e7c5971f1838e3a623c78761c5dbb469d32798c244a8dc5d61e5f0d12ae48ad1a7559b5624c98a469b127e7c5971f3e7cb9756aad3a46b956e5cd893e36adfbb75adc72608991a6cac99a2568d3b56abf3a46b953e9cb8f462c3c75c3e3071c7aeddab56743b56880c08c044c08404712b126095b34acd8b4e1c7be3c5c89f33223cf462c3cd1e25e183ab072c1b50a9c2c90a240c31008),(9,4278,6,0x43972e5c0549a9166448d10502271e5c3878a1342b569122c58aeecfb42a70cba34284b03078a4a552efdaaac0a572a60fae3c2570f1c2a91a2c804332e419926644d93a74e9c0649a50e5428d086041b162e488c89c9a8536c5c8b62458f52654285f9ac6ae6f392c2f4e153b3c69f6c79b177264c116c50b12946872020ac7885629589368c98b),(9,6198,6,0x438f5eba6ad5a05eb56999b307251a10c081424b8f2e14bc68e3e56bdfbf417dd6ac48991b50e106c519929c2970e3c6efd0bd7aa34287075234419926644dd0b56a520106cc523550e106c51b129c2970e3c74ad0a14205ab3d9ee8ca61abba465308d5029a953aa04b838e0c9a666c4182846f5ab56aab02350ab0286cc0a3948d10ab419102acc8b6284ad5ab4ccd982522ea9b6ecd992b34e899422f1c34b852f1a3ad3624f8d3f3afcdce14b871e3e587d04d6acc8917efae3c7570f1426895b67cc9aad6a454b2a49a86f32c23570f6e7ceb83255c1c126970a3cc0a181d6ad5a6c78c0aa468b2010ccd9066499912e4e9d3a702bd76539d1e9439d0a7664d1f2b41db19c9872814a04956c78fb932e8d186c50b086040d92228c9a72e9c787),(9,528438,6,0x10e3a6bf7ef5e9f21589942150a1a70d1d377ad5ab4c9810366091c9122059acc0a3024758117071c19566c818132841a9102cde707151a32c089030a842b36ac48a3f3dbdf5aac49ba12245ac6a1bccb09a566d812126100820d4a3522f4e3d3274a8db5699302158a1824f8d3f3afcd9f5c28f0ea16ad5a566cc0a6c7a91a20d8a362458bc84d6acd0a141b142446d9f326acd96342fda1b746def0b838bc69a3ed8f352e49a942a748dab4d8f12706a48d3260b5ab56971e304a51a1c8082b362158a562478b972e5c0bf7e7cf5c3869e3b3d556ace8f14a459d127664d0dad598142498b2e3c38f905020d8a128c5a72e9c787)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p16 : b16.all test = true := by decide +kernel
def b17 : List Entry := [(9,4518,4,0x1428508752a32a77a74eb2ac4b832d4e8f0c7dd1e2ee8dca1ce851a38558dbb74db973e69c4d5a367c64c1873d3ef469d563d58a5624e3a346cad39b7ee4e5628e1f6c7a30e6c187b93a5dc9b9235c8932585b32660911ad5a952a0cc89a2678bc3654e9b7637274e563c54a542871c9d2873a146273a14f873f1e78c9faa75a952e468d762d4a97767c8bb326cd0ba15aab8bf2e5cb54b870f142518b3eccd997468adc3af0e1e665cc33224c95ebd3a743974285d52b469d7264c116449b9712ecd93562c78a3e6a850bb76ed2b4a918b722599714ccd937c68f991b70e9822d891e6871a158c38b240c51010),(9,69798,4,0x43972e5dbb6a6cd9bd5ab242818e3a3d48b3324608ad3abc70d3e6adaabd5ad56acccb943048e2e3d18b2e0d34eaf1a38fdfbf597dd2b2b8f6709c1b44ab32252916664a7065c38f179ab469db8f2b56665c9240cd0b342a50e567449f167e5e7065c38f5c795ab332e492066858a5d2a72b3a24f8b3f2f3831e5e386cd5a34e9fad592140ce8f522ce8918346478a135ab24281a52a8c9830e1548d16665d9926644d93a74e9b29122db1ad72724fa3a7d8678d1cac79c6a743352855d1e3ee4c981321589746051a9d3958f14d8f3629187360c58b92232158a5624da3262d008),(9,6438,4,0x1428508752a32a779b9f7478bba372873a1468e15a73a73b7e7cf0f5429c997468dd4bd39d0a34d8f373e71b952f187260c583b326609118f1e343a0cc933224c7171f49957af5a9d3746c89e3e5672ea17ee319a94df224e1726c4999e34e1faa75a9522e8c0a1d3a50e7428f271e5cd12464c3c7a35e9d3bd39d0a34d8f1b247c8a32718707a176ec9bb41c983e24c8daa748b6245da1c6854b240c51010),(9,528678,4,0x50a142a54652ef4ead3acab12d4e8f2e19c193ee8f4a1c2dd1b7428d1c2ac5c5bbf7ef5d76ac58d1c5c79b8f1e1d9566d5894c3978d163c3570edcb9fb775dce563db06176850d36f8fbe1c7adbbbd1d58f461d3061cf0f0bb224dbd3ef469d392e74ebf66add1b7bc2f4e1d562578d3ed8ba30e3c33a3d2870b746dd0a34565cdb51db176c18f5fbed8f17b67cd230eac50f727648d16e4db91264b1824463c78d0dbd0a176eb43865a9d3049a912abcfaf1a2c7171f2e5cb9f3e72a7468f1f1aa6c526448c56ace8f177448d0da141c9824e48991c6c509ad5994b96e8d897428d1e249cb8f462c3ddbb76e47ab7a74e5e3c51a8c388878f0d78b1edc397316284a542a48b72248b62461f1a7c38f1f3236f5e8f468362466a912f1839a1d1ef4e9d2e6ad1a25f9b462c78a3518707a341b1233548973f62c508f41b120ed8b913466e183c75a1c6854b240c51010),(9,71718,4,0x43a74e9d7aeca44874604ba14ecc9a3e558d870e8d18a871a142b224393029c8933187260c58d92233afdfbd7ab56a321c897060cd522d0a942470d1d363a7ce555a9d3746c8947448d0a1b599549121d1812e85157c70d12bf76edda4c893e3470c8d374e9d164e8d3930f0e19364aa913b4e9b27468d926a44a941c7ab56a94e72a746853e1cfce917e6ce1e253ab5dbb359535c94df224e114e0c11766cd09386678d243a9d36539d0a7c38d1222fcd9ea74df9b255489d28dca9f9d3a7d3a6a9d1a3645b121adcfb72a785461c5938f4e18b878f1ebd7ad5a54890e8c09353852e1c7891f2b7efdea4c891a3a6ead5b548d3324ccd9d237a932246aa1c2a7e5526448d4e147930e2c90a0f0d5ab478d6a448b376ed12a34cdc3af0e18126970a7e7c70f3c52b5ab4a970e302aad49f217ad1a2670a1ef871c3b66cd9533c962af32c23968f1ae853c3874c09a264ad9b365f9d3026d993e68f24281ad5ab56e3aa5c387b60c65b9f6e54f181548d16666d9926644ba30e4d008),(9,593958,4,0x10e5cb96a6c3b70aab322518b260cf8f0e7a74e1f3162b56485033a3c71d18a459d123436ad5bf3eecf997c4d6f0b224e8d342c38e0d3d7275664e8d12685871c7e78fa40c5ca393ae4c512ae489936284d6ad5994896e8d897428d1e284a52aa522fdc5355e342844c9c9a7578dae54fba3ce8d89746091a15187164e5d3861e1e3c79f3dbdfbeb55895628f1bbd61c48c58abccb0b522acdba242550a3460f3d38f4c9d2a386d665664599321d0a1a74c119d22e54abbc52630b522f46953b658a4fa3a7d851f7bd3ec234a914ad24eab0b122f4abd1a74e181cac509b665d9b344a7ad95664311bbc98470ba2455f1c304549934ac5091b6970a6449f1a1cfcebf3678fdab56959b3029b1ea469b122c90a170d2158a56247a30e2d008),(9,16777398,6,0x10e5cb9701526a45991234414085c3878a1342b564d225ae1e2570a1c78a4a5522fd5aaa4abc9e77c235a1c7264e94ae54fae3cb87895c3070aa468b2010ccb906649991364e9d3a701926943950a34218106c58b92232274e4d429b62e45b122c786526542fcd9ac6add1e6fc2b0e157264e8c9e34fb63cd8b916c50b12946872020ac7885629589368c98b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p17 : b17.all test = true := by decide +kernel
def b18 : List Entry := [(9,16779318,6,0x10e3a6bf7ef5eaf41991a841a142a70d1d3742840b4eaccc3f54726b09c6bba46530bd383540c6a54ea8122ad9934ccd882846f5ab555991a855a143628e523442ad06440ab322d8a123f4252a14804523441b146c48f16916ad33364971e946842e18b850e1f4135aacea45fb2a72d7b19ac2f4e0d6a54edb327d70f12b860a286ad4890b860934b851e1d6ad363c2a91a2c8043336419926644b93a74e9c0af5d94e9ce8f0c9439d0a7664d1f2b7e74e50305261c7db1e6c50b086040d92228c9a72e9c787),(9,16777638,4,0x50a10ea54654efd678906063f7edcda8fa57670a40c3248d562558a323df1f7c38f353a5ebde747a50e5628bbb3eecc9b3470ad39d3a72b1e305363d187360c5d8dfbf3a30e6c19d1a3c766ce5a906069e386ce8c9830e7e78ebb347e7461cd83373e5cacd9ae4e8c9234cab1eac52b126cb0b664c9119d3a74355425d6997d69d7c7c6b4385999712ccd917448d13562cf0f155ab43652950a342d9932e4ab52a541991344cbc3652950a342e5cb96b878a128c5b336ccbb3224c952bad0abc3af8f927c6a60d387a3161c906240c51010),(9,16779558,4,0x50a10ea54655eb567c7831fad3a7271e31d0a7c38f270cd4eb73e5cd1c2b4ebd5a93a74e7e3c60a7c78e1d3f3a74e54e8d0f182a74e777529ba55bc271c9d9235c8932fcf8f18a853a3478a9ba97a74e9c9c78c1469b1e6e7ce372a5e30e4c18b07664c9119d3a72aa14eb47461cb332e4dd1b22e891a3c3c556ad0d94aa77ee319b3538f126660d387ea9d6a548ba3628d07664cb928f1e1d066499917e7c9971f4994a7428d12464c3d2bad0abc3af8f927c6a60d387a3c787419916649b9f68549971f183961c906240c51010),(9,17301798,4,0x142854a8cab5686f120c6a745a70e5c34baf3e3599a906491a655896a7430f2e8c38b746dd0a7c7df0e3c68e158f1e1ceb4acdca343958a5625b1e165c7cf9f2e74e972d53a346c49e1828f8dab518cb96e4d8a7225e9f7a34c9c3b7efdebd39d0a3868e9bbf2950a7468dce98a9d1a1a2a5cb54e8d1b15344ad1a32dca5428dbe3470e9eae7caa72e3d18b8c383c7877ed599c906261c76d99347d59b5629589163d3076c79b170c589119d3a74355425d6997d69d5e7c6b4385939712e8d917448d07562cf0f155ab328f0e52a142c7aebf2d18b3ee8d8a4e3c39a2e4a3c786de85d5e35a9d24d48955e7c5971f2e5cba4c893a346c509bb2e5d7acc9d1a2455397362570a3abcfaf1a3d18b0f499127c6a60d387a3c78742e3438d8f553ad0a916c485971f183961c906240c51010),(9,536871094,6,0x102448910d526a459912344d58b5c3860a134eb56972e5dbb6e0d197e7c78a12ccd9e2f295489755a95665dc9936b87895c3070aa468b2316c0a1360498113042850a10d926943950a342d9936c58a12232e74ea74e9dbb6e0d197e7cb9222acd9e1f49950a7726ab1f3069c6c79c9936d8b916c50b12946872326a060b50294093080808),(9,536873014,6,0x10e3a6bf7af576acc8d420d0a153868dd0a14205a9ca062814a04b838e0c9a666c4182846f5ab56aab02350ab0286cc0a3948d10aad4ab322d8a123f4252a14804523441b146c48f16916ad5a666cc125c7a51a10b862e14387d04d6acb9912170c1426895b67cc9aad6a4485c3049a5c28f30286075ab569b1e302a91a2c8043336419926644b93a74e9c0af5d94e9ce8f0c9439d0a7664d1f2b41db19c987281455b1e3ea04b932e8d186c50b086040d92228c9a72e9c787),(9,536873254,4,0x50a1421d4a8ca9de6e7dd1e2ee8dca1ce851a38569ce9d39dbf3e7878c542ac897265d1a3752f4e7428d363cdcf9c6e54bc61c983160ecc998244674e9caa85074608ba2468f0f155ab43652ae50aad0a9138e8c0a341d9932e4a3c78741992664599b7e7c9971f4994a7428d12464c3d2b1419332644cbc30f8f927c6a60d387a3c78746833246599168549971f183961c906240c51010),(9,537395494,4,0x50a142a54652ef4ead3920c2e19c193ee8f4a1c2dd1b7428d1c2b7af5ca91d206ae1db972a30f8ebd3a74e54ac58f1828fc78f0ed2b36ac52b12bcfaf1ab060b2e3e3071d1e1da566d58a562458f4c1db170c723ca542918b8c383b62ed831e973a7241819d1e94385ba36e851a2c609119d3a743554283a3045d12341d58b3c3c556acca3c394a850b1ebae50aad0a9138e8c0a4e3c39a2e4a3c786de85064e8d1824d4895566d79f165c7cb972ec526448c3a346c509972ebd664e8d122a9cb9b12b852f3ebc68f462c3d26449f1a9834e1e8f1e1d0aad0a916c485971f183961c906240c51010),(9,1073742006,6,0x102448913e7cb86a9d9a766499b3e3558b9c3d70e18284d3ad2e5cb4cb870f142599b2f295489755aa92bacb9c708da870ed73e559977264dae1e2570c1c2a91a2c8c5b0284d8126044c10a142857af4e1b27669d99166cf95664eb176c58a12232e753a74d3362c5c911566c7d265429b19ab52eaae69c2f4e1d9e7c6ab1e55c9936d8b916c50b12946872326a060b50294093080808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p18 : b18.all test = true := by decide +kernel
def b19 : List Entry := [(9,1073743926,6,0x10e3a6a142840b566657abba465309f6a546a818e0e1d7064d2814a04b33620c14232950a402291a215683220559916c509169142d33364a6d9a3419922a6ed3336cc911a141a577a7cab62ce0e1424e48993b76dd7af419926644b15367579f926661c1aa0498404251a10b862e14387d04d6acc8752170c1426895b67cc9ab3654c8a96dc1a7a7ce5b1054110105014441c469b9f7a70aad1e2968c1a744d5a8e0e1da254cb0286075ab56eec854b87302831c893ae0e196e7db95302a91a2c8043336419926644b93a74e9c0af5d94eb142ca812d4e9438a0c0c9439d0a7664d1f2b41db19c9872818a04953ee4ca814e8d186c50b086040d92228c9a72e9c787),(9,1073744166,4,0x142850874ddb8653a731e96495470a912b0695787478c8c393062c70fb9336853a346ea54bec9d1a36d4eb73e70ace9ca9d1a182a30e2c9c7a70c5c3b326609118f1e1d06649991265c7d3a74ebd7b8c9d1a30d0e353a7cace9ca9d1a1e2a30e2c6c9119d4992ea1726cc1a72a9d6a548ba3028d128c587271e5d1930e906240c51010),(9,1074266406,4,0x1428506376edca91d206ae1db972c30f8dbb366a9562c7893f3a75b54b5589167ed1b7468506876ddba346d79f0f6559b562579f461c58f98386dd8f3d18b0f1e3372c5eb572c9cb871e9032c1c7d60d1872b54aeca5a316e8dba146920c0ef4fbd1a70338971e3cc1011540105440051c4bcf8d48315891e1918794385ba36e851a8f7e6d9126c3c7876c00440004d59801471261c6959b5629589161a75bb46dd1a15187260c1c7bc18f4fbd1a70b352e74acb9b363c6a97480c488044c084047138347ce5d0011000113e61011c4e0d1c6e7ca966576eac385579f2d28d0e2e8c3a40cac50f18e4ec91a2dc9b7224c9824463c7873a6dbb5699362cf0e18246559b5e7ceaf1b28d0e5629589165c7ce96ba5cf9aa5c993a7ec387468c50a0e4c127244ccc3836316362848e9caab50976ecd862d0a9c3a7efdce0a491270af1ad0a9c3ee4e9912e8d91746094cbb2e85074608ba246d6893abcf8d6871a152c68556655eed0972dd1b12e85186a44eb4385579f5e34d128c587272e3d18b0e906240c51010),(9,37014,5,0x40a142843629648d5224c8b664da9528488cba2c68536576edca66e8d470b60cf871e3e36fced06485470865c97d50a8e10c3a723ed23258432e47eabda70861c34fdd4a6e8d470b60c35f1f7c38f1c2cd4eba346da9724d4a152349925b76a9d36a5c89e3f7aeb93a79d9f3654b383849c1a9234ca3262d40a5024c0891221d8b0a6cd9666c8ad3a369166448e1a4b56adabb731cae645c29833e1c78fdfac985cbef71c23831f2b2b99170be3e9833e1c78e522c6999b6048b945a746d12ac489926ac58a134ead5969568d12ccd9d2f254d9ad7eed4387ab9f2cccb9b5a74689a264aa316c0a1360498113080410),(9,38934,5,0x438f5eba5ab560507eccdb63c6199210c08142366cd5a2c08143662d59a1005ee9194c3287281420a302060d3336cc911b366a3020d8a1822fcd9e5a25e9c7a64e8d3e5aba6ad5a0507eccdb53a6199110c0814256ad56a4c08143662cdaa101feea154c3246a81220a302060cb336cc892b56aa3020d4a1824fcd9d5c29f1c7c68f0e3f42836284ac5dbb72cd994a853e1c6c49e3e36f5eb56a4a912f469b147c75bb4a970e147e4c854b870a1aa568d12fcf9b3c750083148d322550e342944c90a0c483324d4eb52844b150d412d6ad56a5bb2b449a7a65e9f3874f06b566448bf763260cf871c3cb4e8a136cf9934c0c14b56ad5bbaa85ff2f31c239b065a258143ae0e196e7cf181548d161b66cd96a74c09a264aa010ccd9066499912e4e9d3a702bd7636284e99c49f470b93a29b1e2871c989235c897668cc61c7cb56a0ee75d4a35f1c3ca052812d4e9f7265d1a8c38c166a50a886040d92228c9a72e9c307),(9,561174,5,0x10e050a1418a5923548932d4a942446ddab566cb16a56e147870e913c48fa5bb76cd08ecb4192151c297d50a8e11cd8f160cd4b926a5089f39428352849a913a56cb1a11d95fb88fb48c96147eabda708e387db1e2c19a9724d4a152345891bd528352259a946a5cf3d3ef4e153a34ddebd3acd962d4a9d22ecd863e5a850bac5a951b70e9422e891e707250e3496edab4ca3b60cd8b963c49d9b3f7aa506a44b352879e9f3a55c1c706a48d32a0528126044890ac509ab552c8b352d65e62f2f845ff2f31c239b067a7cf383459c1c32acd8a5a2469d2f66cc990ac50d3a6ed599ab469d34acdab14268992ac0a3024c0898402080baf5ab5680d193e34f871c10c081e2848fcebd7954bb56285099c49f470a4fa3bfb846b93a508994040928306d409107ce40a4c89109741b505060a114041d1236a0488342a5cb952aecd5a34ebe3ef8e1a106c4aa9762c50a141b142444e19404141836a0488bb4283a30529107448ebe3ef8e1a147a30e2d5ab568142edd64e0d1f32d4ebc3861a9110c081e284afdfbb76850a0e4c1223508342870c9e372e5c9937a828308083522e8d1e7a70c88362a6893b187573e5928d2a8c5a72e9c307)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p19 : b19.all test = true := by decide +kernel
def b20 : List Entry := [(9,626694,4,0x11e3c3ab562b19121c9814a44991a748c89166cb53a468cd5a35a9d226559b302a45bb4c891fb376edc44d96e1b0ba24f871e3e36fd619c49f470a4fa3a7d84724fa3ef7851f7bd3ec2386923f746d325d1c2e890d7c7df0e3c708debd5aaef1498c2f46923e3b17985ddc397f8aeee11d97f8bcc61abccbfc708e1ae893f3e7af564ad24eab0921cf0f3d3ef469c6a44e9aa2e4899566cc2b1426f363d48d3624dcfd43858aa4282cb86912e4c99156aad7274b947245d1a8a54c191a6c54b952a456acb9d1e2e51d127266316306871b5376ed5ab56d32255b8292449c294df224e11c49f1e34d0b3936e4c172844f9ca36ed5ab0c9f166e5ce1e247ee56acf1d1e2e4aa16397eb3f74789342c7da972869c9b7260895ab56dda6448fdebd5a6c6d392c248f8eb5e29d270db364e938473a24fcf9ebd589c6d392c24873c3cf4f9c34aa9362469b9f8c38b3936e4c172944ab92274cd5ab558dbb4c891fbb725cae44dc2e893e1c78fdfac6cbe94961366fa5f708e247cacae44dc2e893e3ef871e386afb63cdcfc61c59c9b7260c972846ad5b362c5eace890e7479e9f3868dde717ab3a247cd0eb879e1c316d5526c48d363c6db9f8c38b1728c48d5ab62f5d2e2f158549b2971c239d123d49b122ce4d9a7260b947245e9f7a70c9d8a5468a132955ebd5ab242848f9c4c58d4e3c2930e4e5c323161e3c3ad5aa4664f8d0e38789489165891ab76edca7bc91630b624f871e3e36fda15f49c470a4e23f7784724e23a7b851fbbd3dc2386923f751b8a369c2d890d7c7df0e3c708debd6923a6b45c2f46923e3b1758797c39798bac611d9798bcbe1a7fcbcc708e1ad893f3e7af5a174c574b0921cf0f3d3ef469c7244ed27448d19566cc0a91566ad1a75891aae4eb9226559b30ac5092d66cd9566cc096a768996a44a8b2f5aad5928c5cd12748a52a946c61c593970e90a240c15008),(9,1052822,5,0x10e5cb97014a5a25589132414089a7568d1e284d0aa9644b5a3c52d1234ec9532efd9ad5932e1ce8d1e0d5cb183eb4e8a5a3c689a264aa010ccb906649991364e9d3a7018a592354893221810aa75a952e488c89a968536a5c9352254ed1634efd99d393362ce8d1e0d3c7183ed4e926a5ca9192646a020ac7885629589368c98b),(9,1054742,5,0x438f1ebd7bf7e85a5f76cad12706d1326291a20cc8b3253852e1c78daf916af5a6648e1b5c7a51a10b850e6a466895a34e962a9535db2f2ca95020d9812728508179c1c646999b10609512066d5db2f14a810c0818127189934ccdb32446d3624f8d3f373851e2d5ad59b664d3336cc892b56ad33366095db6ecd99bc70d165c7970a1d65a917a65f9e7e6e6893a55355b566d9934ccdb32446cd9b2ccd98237adbb366ae9c3256459b36599b3046499113851e2cb4ead12bc70d3e3c3504b6acc8917d69d5a3c509a45ad9f326acd95a744dab5763a65c39b160cfc79fb875c1c3c29c1a32606d9b365a9d30268992a8043336419926644b93a74e9c0bf7ebb52a78ed79d398d87c70ca830e8d1e15187169b76758506251a1ca051c72644a51ad4e953e2181036488a3269cba71e9c307),(9,1053062,4,0x10e5cb976eda9a342b555a74b332ee8f1866488c52ab42af1c34f9aa142dd56aaab2e3c9030e4a342d72c559977274fba34609506649c98226478a13419926644d93a74e9dbb6c6ecdb33558f3024e353b146b50adcb153e6adb2bd3ad4e563cc0a38d8f461cd83372a58fdfbedeecd5624e451ad4295943958aac19b163c3e6b7bd3958a38d8f461cd83161f246b913542b52a76e3c3939d0a7c39f8fac19b163d366ab1e2628d6a15b962b35c897a35f9e7e3ea856a54e9f9d3af3838d8b0f0ce8f4a1ce85183464b9223458d8a4e194d5a9428d9ad42bd1a74b1c246274e9f152051aecf9e0d2871a2a466cda53e9d16a54bb92239d9f24ecd1d0b24699563d58a5624da3262d010),(9,1054982,4,0x438f1d2060b419926644b93a74e9b19b36bbb9ce8f3a146a30e4c18b3f3e747a913146a50a566cd4e3c2b93ae4c491ae449936488cf9b3693295414b93245d1814689462c7448ea2c64d0bee4eb93649c9812648c52a368d264c66ad9d39d1e153c7091b3974d7225e8d1439f9e3aecd993449b9622dca9f4e3d3864e14ba3261d010),(9,1577222,4,0x438f1d2060b66cd9631e3b52e19a852a74c119b1e3c5a142d5e9438d5c3c6093522f4e3d3e54b863b1efddbb41cb26c59c1a3049a913854f50a0ded4e9438d363c58c12aa45a953b6ad5a7e78c12b668f9748182c91a6559b56295891e2e5cb96a68b12314aa50a3685072609392264d8a1356fdfbb766b5724449c3278d95af558cb96e4d8a7224cc61c44b56bf7af4e92a44bd3228e1a365ab32972dd1b12e851a256edcb9741c917261e9c1424d1992a44d8a0e489a7261e9c326cb1ead59958a12dc895c288997461f1c34789462c38a9daf56ab1bd6284b5a25d0a2469c983cf4e195e38e912d14a8dab5ab4d96a9d1a14fcd893c4ab962b2e5d6aaa5c99235ca967e785097e6ceaf1cbc69f4e5d3864e147a3161d010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p20 : b20.all test = true := by decide +kernel
def b21 : List Entry := [(9,8392854,5,0x43972e5c052968956244c90502269d5a3478a1342448b362c295a369163868edab096aaa0544014150114401c4b830e5a3da162835c9d767ce1e766a89532284c9532eaaabb72b2e0cf8b1e3f5ab2e3c1aa163838aad3ae8d0a5a3c689aae4ed12a6581430804106649991364e9d381418a592354893354eb52a52ddbb2c5a959438e9f3536dda4ac8c04488040c8804871360cbc7166a50ab83878fb8343dc9d9234ca814a049810c081223226a5a14683528649352254ed16342832bb727360cf871e3f7e74f1c7e7360cf871e3859a9d7468c126a50a9192646a020ac7885629589368c98b),(9,8394774,5,0x4381428332446cd9a3419922a74dd04b76ed9666cf9c1b54eb52a519922296850bb36d46a7ba855308eac19b163cccd8f3ed4e9424c48957071c1a9234ca814a04981122458b0a63d9b2ccd915a7432d1e369166448e1a4b1eadab56132e1cd0b1c3c6efdb3eecdd22c6981228b4e865a3c6d12ac48991426aa5911ecaaad7b2bc558ac27c56f258ac2f4f9c2cb8f0e7468dd4bca970e3cf4fb83459c1c321968f14b448d3b6ed5ab3654ad1af0e1d127851fb2a63d64d771bc6549c27c66f1549c2f8f9c5c2871ebb7252a14f871e3f50e160cb478d135af5eb4da4a912f46867e3c51f1c5a7cf8f216895c2830e1b7c7bf3e7ab5678783542c70e9bad5a45952b46b83875d1b12e851e0d48b1aa264ab028c09302261008204e7ce9caa6dba74d9547a70b202154a352a488997e6cea81222b53a6e8d9128e893e38f8b1a3c28fd6ad0192e5428d086040a12ad4e9d26040d91290194a5428d08a762c489154a9b46c9c255c9d7c7c509386500860618147468db0224091e8c5874e9d7eedd552540910e8d1c326d559a376ca8307089b92654091152ed3a6e8911746cc947c71f16347cf0abf7eedda4caab028c08b0304093e34f8b1c3278dcf3e3a8b1ad4e73676e8d3f3e785461c6cb302442a942322440a6c093022f4fb83840c0a9220cad12752951a8c9a71e9c307),(9,8917014,5,0x10e3cf9e966bfb5699302158a1824f8d3e2c7959b56284d0b126d567c7a91634acdab14c090930804106a51a917a71e993a54f8e9122059ab52d4f7a7d70e3ce0d167070ed12a6559b605181260448181542cd9b16285062d4a942470d1d36467ce4d6a8506c5089b6c49f1c7c68b1e3f6ed5ab3658b52b70a3c387489e247ecb1a0cafdc47eabda709c3ed8f1624d4a15237af5aa2c48bd2a48e16a9528352258adc28f0e1eb5458917a5493f3c7ce9b94687281461010926445f7f22059526581120614883c7d59b562969d12343484b6acd0a141a942446d9f326acd96a748dab4ca85d3011220103220121c4bc71f6a748b628d83167070f127068c982b66cd95a74c1192646a020acd8856295891e2e5cb97027cf5362b56605093e3c71c98a255c917668cc62c7c75dbb66c4eacc09462c39d1e3446ab028c08b83460f9cab6ac2a0544014150114401c4f8f8e6858e1eace8f522c698126060a3922652955a746905020d8a128c5a71e9c307),(9,8395014,4,0x14285086c66cdad51e1c3ce273a3ce851ab6edd1a7878dbd3e7230e2c9c31d1ea44c51a942959b3538f0ae4eb937246b912643b326609118f429d1a3426cd72747b912e8d451a60c9536498ddbb366d0653b8292449c22978e7c78d342ce4d9272607893e724d0b76ad5864d0b1c3c28fddb939d0a7c3978f3c7efbf5e3cfdf9784aadb0ba143df1f7c38f1cbf71a1c3ed8f461c58d393649c9812366d0b76ad3f3c28fde957979f143a9792751c32873a14fcf9ebd2a6e11d69c22873c3cf4f9c9d7a6ed1d69c27da1c14d8f461c58d393649c981f246b91274ccd9b494ddb8ca5ed2ab6c2e852f1ce4d9a3ce4c1f32d0e1268587896a7628d2a451930e903240a51010),(9,8917254,4,0x14285062e1947bd3a74d528c5895e3478a3f187078f0e6d9566c6ab122c7a60e1a1dd8f3958a5e387a40c7d28d1694385b775dc7563d1874a145da1434dbe3ef871eb6eef47563d1874c1873c3c2ec8936f4fbd1a74b1c973a759a979e9f3979404510041510014711f0011000135660051c4f4f9c2d52f2f3e59e9c1a9029d56251871e19d1e94385ba36e851a2b2e6cdb4caa5d7c7ce5d3011220103220031c47c004400054d9800c713e3e70ad4babcf957c707163d7dd1eb67cd240cac5230e3c2b93b2468b726dc8932609118f2e5cb9f3e6a972663163a7c74f9ca9d1a3c7e8b12355c9d7244cc62c3a2951a6c509bb76ed59b425aae0a491270ba3c69a1614e4d9272604913e70cdebd7ab4e96a5e9912e8d8a247ce1ab76e5cba0e48b930f0e0a1268cdf36fcf9ebd7a74b53428393049c913225f9b147cd58b1428362444d19b860f343858edebb766cb55428393045d123429f9b127ccd8b141a913466e183a79a1c6858adebd5aed0632e5b93629c893245e183ad0a92386a5cbbaa6eb43864adf3a6c4ae147979f8c5875dbb56f50652e5b93625d0a3449e183cd0b1138665cbbcaaf343868b5f3c6c52d127579f5e3a2951a3d18b0e903240a51010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p21 : b21.all test = true := by decide +kernel
def b22 : List Entry := [(9,8460294,4,0x478f0e2cd6aa5899666d99222257c95225e997e79f9b3f224297264c095c2871d2b56ac8555a9163538f0a5a2599b6648e916b66cca542ab5d61596e1b09f1b4c8f270be3e71d0a3d48b1a3025899666d9922362f3890b44ba146af9b3cf4f987a71e993a56448b956fdeaccc91a4c58d9538b4eae3c604ae14bcf8e1a90a131e1a6cd534e9b93649c9132744cd9322453a6e4d927244c0a32754ddbb56ac8a6ab8292449c2e8f1a68589393629c982844f9ca74e42a7468539306c948a6aafdc78d0a1c3ee8f1a24e4d8a7260895a74dc9b24e489d3226f5ead5aec890a69b92265d1b1425e183ad0a942470d4890a69d3726c9392264c095c28f2f3f18b0e1f56ab191229db5abc79f74689393660548a76ed5864d0b1c3c7efdc7ebc79c3ee8f1a24e4d8a7260499284674e554e9ba3645d12347855fbd7ab56a2c48bd325091c346eb55a8c9f1a3844958b1224537245d121424d19b861e1c287a3169e7c74890aa9d3746c8ba2468c0a5a2579f5e3879d8a546debd7ab4e90f2aa972648bd2af469d12e8c0a247ce1a9f366d3a6a5c992445f9b3a24fd5ab518bd3270e918a5469e48513164c3938f0c8c9878f0e32f9cd953234ccdb3224854a5429f1a7e75f9b3c7cb5dbb76ad6b4d999214ccdde3459f1e227ce1993224566d7985a6b45c27c5d313cac2f4f9c64689165c79c9b7244c0a333449dad5a4a91344cb3227895da2c4899a870b49a2c48999a24e951d22455acd952e1c7a91a2ccc9114a5569d30296891a4c7ddbb76acd90f2b2a746893e2cf871e14e4c09227ce199f3a753a6a9d1a2445f9b3c28fd6ad5193e3470f128c5871d464d2954a3538f0e90a240c15008),(9,536875158,5,0x43972e5cd5a3478a1342ac89096d58b15da16767ce193d5dd9fa458d2d1e345096060a49532ec58ad59a140d48b1c355afaa8cb830ea870f573e598147468c0a5a3c689a264aa010ccb906649991364e9d3a752a5080c5c191060e166042a946a54b9223212d0a7468352864b92a14195f9f19b061c7a72ebce485470a5f542a384e061d39b067c38f1f2cd4bb932e8d1824d4a112b458d0a0cafce8c39b063d3a7363c1a78e3e59a977468c126a50a9192646a020ac7885629589368c98b),(9,536877078,5,0x438f1ebd74d22f56b56999b3048e2e3d28d085c2a6895e3471f2b7ef5eaf41991a841a142a70d1ba142840b495fee9194c23540a5025c1c7064d3336d4a8830508deb56ad556046a156050d98147291a215683220559916c5091fa16ad4a4020d98a46883628d894e147afd7b54291034cc9332254dc8b56ad33366094a34226895e34fae3cb850e2c3c3504b5ab544d6970a7c6871c3c1ad597322fcf8eb830e3cb478a136cf9934c0c14b56ad5b8ea970e1ed833028e0e196e7cf181548d161b66cdbbd594a626a1bccb08e5a3c6ba14198143ce0e1a6e7db9630268992a8043336419926644b93a74e9c0af5eb35287cace9d62c506c50e195061d1a3c2a30e2c2181036488a3269cba71e9c307),(9,537399318,5,0x10e3c74d7ef5e9f21589942150a1a70d1bbd6ad5a64c081b3048e489102b3028c093022e0e3832acd9030265083522059bce0e2a34658112061508566d589147e7b7a12245ac6a1bccb0b8386959b6048c09402289920d4a3522546dab4c9810ac50c127c69f9b3eb851e1d42d5ab4acd9814d8f523441b146c48b170d212dab2e68506a50911b67cc9ab5699476c5db062c78959a942f4ededec5470b52e18fba3c48b3528e0e11706650e3460ad9b2c6847bf6dd1a3cbcfaf1c19a9724d4a1530464991a8082b362158a562478b972e5c09f3e72a7468f1f1b5ab30284a3161c4140836284a3169cba71e9c307),(9,536940678,4,0x10e5cb976edaabd5ad56acccb943048e2e3d18b2e0d342af1a38f99bf7a9322458bdead5ab24284831ca4c8916bd5ab2428199926644e372cdca973f5ab5b5eccb8bc561b8f665c709c48146d12acc8ba3065f9f2e52916744a7063d5ab56665ca125c7a3165c1871a1e284d6ac90a0694aa3260c3855234599976649991364e9d3a6ca448b6c6b4e46f952630a3a7d7cb84e0e563c33529146b50a55d1e3ee4c981321589746051a9d3958f14d8f3629187360c58b92232158a5624da3262d008),(9,537464838,4,0x10e3c748182c856295891e2e5cb96aab56ad3ddd85cd6e5c709c7261c913314aa40a35f9f3c5ca322518b260c3ab56485033a3ce8c522ce891a36284d6ad5994896e8d897428d1e284a52aa522fd5aac7bded449c2bc6996870a11ae54fba3ce8d89746091a15187164e5d3864e147a3161d008),(9,1610612886,5,0x102448913e7cb86a5d99266cf8e562e68f5a3460a134eacb972d2ad1a3c509666cbc953225d654d89eb2e71c218754395cf96665dd1a36b478a5a30689a264aa316c0a1360498113042850a15ebd386c5d99166cf96664ea976a54a12232e6d3a74d2b52a5c911566c7d163429b29cb91eaae69c330e4f3e1872b1e59d1a36d4b926a50a9192646a326a060b50294093080808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p22 : b22.all test = true := by decide +kernel
def b23 : List Entry := [(9,1610614806,5,0x10e3c74abd34c994283324450106850e0891428332445010506044d133850c2c7e450b4ccd92a142bd97fba85530b8386599b3ed8b1425419926a508a81261010946842e18b850e2b22859666c8a6b3468332454dd0af69fee9194c2e0e1a666cfb52a51992225add7af419926644b1536bcfca3530e0e5028c202124c885a316891a3c3504b6acb9752168c1426916b67cc9aad52cdbb499c18a149c23968f5a3051f70684b8327035ab6aa4471032110103012221c41968f131d68f5c1860e7070cb73e2a91a2cc0a181b66cdbaca53481054110105014441c4b478a1cb460d0cc0a383869b9f6e58c09a264aa010ccd9066499912e4e9d3a702bd79d3940c151871f2d5a84e502a30e3059a942a2181036488a3269cba71e9c307),(129,126,8,0x142850b162cd9635d9162754bb52a744b1aed0b15a65d9933670d58b56995762549d62ed8b1e155d9342c56997664cd9caf5ebc7b8d0e353ad8f0f3e58adf69365c916367a91aa45894e3ce1faa75a95ac79b162f1ebb12ac8b0f665c9d7af5dd9f2c56997664cd9a3250911976eddab566cab5e3d9977870e913c48f93172e5495e3470f9d363ae5b468b72a4ea5528d4a913afcf9e2f30e0d1d36757af5e63c3858a934e5cf2f1cbcf9d5e3478b372ecd9573a62f1a787ca1c7488ba14275c5d2578d1f2859d1ce8f1422e891b7070d4bb5695cd98bc71d1f2469e242e8509b716ca5e387c916786b93a50939226dc1c7068ca818a05281261010),(129,366,4,0x142850716eddb8ebc7b32e7c98b62cabc792a44af1abc5bd3af8f0f3e58ad32ecc99b3972e54a97e3c95e2e6895a3479f6a5cb153a32ddb9d3978f192871f177eb322c7d9972671d1e746dd0a3572e54a97e3ca5e2e70a5c3879f6c5cb153c32ddb9b3578f192469f177eab12a7d99726725ab9b7d79f747860f923650e16e851a7275c9b7224c982446e5cb162850af5d8952758bb62c4889a3278ec79f3e7dfb976ead5224c953c6e8d192a449927548b52a7470d17466b1b94ab126c58f191b54e916e55b933e5ebd7aed0b15273178e5e3578b3e9cb8f315e6cf9f3a7526e4eb123c28f8b98386d1a342750786073c3c48c93aa44ea71e5da166854e241851010),(129,65898,2,0x479f3e7dfb56edab5224c933c76fdebd6ad516e56991644dc993048e163b12d5270eccbc384cc5624d8b14bb764a91264ad870624995a24eac3830f1b946950a1c345d4694a9b1b0e0c19233e7ae542960c1c35d8b366a72eb545891b064d3c3030722144a93e355891ea2f4cd52274e146e59b956e4cf97af5ebdfb56edb36244c8b3c76fdebd6ad366851c993028e0e3b12d4a70eccbc382cc4e14b870cbb768b122646d870628996a44eb43850f1ba4699122c549cc592a5a9b0e0c19135ebb66449a142c55d93366ab36b525489b064d3c3050b22242a53e353851e92f4ccd1274e0c5e3978d5e2cfa72e3d004),(129,33070,4,0x142850a952bd78f5add961548b270b0aa4697846b0aa451385234abacc23450916c4cb336906261ce8d3c3a7831f276edb27068c8b6e7e99b664cb9c2b1ea5b636dc1a322db9f38dcad336cc9974c18b1824463c6bd7ae5cad45b93aa45a952474c1f354a950a176edd6e7cc8daa75a953044d13b0e195db6acbffa758c22a48d722599116ccd9d6e7db952664c5cb76283322649ba3675d18942dd0a7c7cd123d76ecdad4592e4b3ad1270aa1628d3930e4d916e4c93e3c24f99a3468507860919275489d685660d383a8dd6375a1c3235b9faa748b42adc9964830ba40c51010),(129,98350,4,0x122448716eddb8f32cbfaf59855234ac2492142a98b1e22f4e8d4c383372e7c98b96ac59b3972e4c995adaa1748996481870d3a5274cbf593163e9cb8d0d5a3dfb6a859d2f78f964c1871c7479d1b7448d5cb932647b76db9f26a45b62c5d2061c34f14b76ead56e5ca512a7c9cc8f7ed5564d0b146e55b93247eedb6e4cabe3ef8b1e2e9830e523459ca6ceadf6e7dd1e285e895a4589ba2469c9d726dc9132605098f5ab469122a4a70c9b937244c8b7468aac38604ae1438f12b76eddfbb7561c1a7af5c56e44aa14607535721c9814e44916c49f0e3d226a91a25c187878e1d34645ddbd7ae516245c99306875f3c76ec993224393028c8b9a25e1e3ab069c36dcfb72adc9964850ba40c31008),(129,98602,2,0x11e3468912edea746a75a38cc3c6b9554e11ae4c3912ec5aa1464dd52268edabaf0ed83269e1838d8f3624dcfb72adc9941858717af5ebd6ad6ad4a762cd9898cd659b2c289984e14cc2eeab08b30246b132d4e9118f8e3b3668f14444910a3e549a62c987272e19004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p23 : b23.all test = true := by decide +kernel
def b24 : List Entry := [(129,33084,1,0x142850af5ebc7b36663825f5184f0ca16e853a3c6874d18f46bc38744b8b32895587d2c3306bc18f0f0e96284bc3a71d8b7468dbf94ac5cc5a3670c152d58b5c2874c583315544d2c2b862e143948d522c4ba34f0e1e766de9d3218f95271a8d1656dd1b942dd0a34d4eb73e64ad16975e1d9835e0c38dcf996e5498e4e18bc76c5db062c60a12b366c58a142bb32754bb52a5091c3474dc7af5d89526e2f5bb6aed3f00000000b10000000000000000000c00c6d8a3c18c4abd1a7490a262ed52a13568d7830a13155e74ad0c61f2f0b1ed2f978468b18aa6ad1a55dd18c612aeebda708d182c53428559932526bbb26f4a8b7a34e9b3e7285ea6fe5ab172727cd298c265de14c611836617dd2f9b846ac2eef3ba708d182c5312a749c9aeb40000000234000000000000000000c0031ba1431a9d2aec98d762cd9f9d7e6ad1a7de1d14f061c293afcb562cfba3631d0a246a83628d891e4c38b068d5ab5d68b560c3836a9d6a54a12a4c99932551a352a51f1c347875db7528532472a94be78d9d6e7db956e4cb270c5cc57a94a334657e5ab173568d49ff99e30ac1a3150b14e0c1f7c78d1c1d4cdd53a48a5bb776a50a0e0c123954a1d9234d0ba542edda0e0c1c1ae4e94354c91b6e7cb270c5d895624cca11245010),(129,98364,1,0x1224489325c59b37af556e5ea153e5960e7878d917875e143966cdebd4db97a44cf965439d1e7870e91746dd1234345dbb7263d5a2558910cdcbbd3a34f93bb763d3a24d8910cdcb9f2b7af5eb969fb62e48a161c7e3c6b6dcfb72658bce0cb871e1ab23debcdcf965c78bae0c3af57b751b962770a173cf4fbd2a35c913b7ed3faac9b9622dcab7265c91f7879e1d7850e0b92aa3debcdcf965c78bae0c386deaf76ed26e5ad122a34b9e767dd931755ad26448bd12750b157850e393ae489bbd7a9d36e5c8d2267cb56a71efb73ee4e9723489965c1873838e8f3a36e891a326060ab366c58912d58b1470d1d371ebd7af6664c7a7074d18f469d9529d9a1d2c53b166cf952729c5e554d9bf98f06291a74913566c59f382a44abb556356850e153f34ea91a2c653a44dd12146a9ca98e19aa522cdbe3e706ce182a91a26d891e4c38b068d5ab38bcbaccb562cdbc3a29e0c3e7175eb33568d3ae8d9f787063a1468a12716eedd912d48b14b06151af0e9b7c7ce5db76e44d523462a144c5ba3675f1f7c70d1e1d45b956e4cb270c5cc4a952245dbb4e9b72e4a8933e55c1c3030d0eb76eed5aadcb943944a9f2722eddb9729ba254499e287cadf7f4eac649ff99e308e4e19b1628dca926e4cb9f8f19f162f3832e1c78e0ca6ceeb8385e895a4589ba2460d0a9932448726051c1d3461d952a4487261c9d186874b146d48d522cca12225008),(129,98604,1,0x478d1a244bb7a9d1a9d68e330f1ae5553846f1ae56d7878d72ae9c23453930e44bb1664dd52268edabaf0ed83269e1838d8f3624dcfb72adc9941858717af5ebd9b36664c7a7074d18f469d3026cd994e2b3525561f4b0b0fa5ee3846bc185093e3c7074b14604debcf4e0e7e78ebb34ec59ba2658913e549ce9932257af6ad5554ec5b13245e1d366291a3e4da156c48a1c1a2af5e5972e3faf4e47d834cc2844916c49d0a7664abb26ec59b3052a57a4c891328f4a9d1a7cd57af56ac9b2f0c3b362d8994225e8d3a44f93befdad9936b43187cbc24b47ca318c255dd18c6124285da54c3e57b4e1162a531ed2f97845aa2aeebda708b14486c9356c95d30ba24e850d762cd184225899624c89b3f26fdeaeec99a36f4f8b7a666897a34e95befed59b2848897664d36246cfbc3af0c14383225ab52aa38a6ec9b12264abc382cd98af5df1f2b4899a9c2863628d891e4c38b272e19004),(129,8487178,2,0x1123468912f5ab569c5d633c4e330953b3a5f630a52a35c9d7225c91644dd8b326cc123f6edd396fdc9d6a544913e66eddbaecf992b25a59438cc2e4c3b3ee48b52a666893b72edd767cca52a6169d5a2469ba44d912942cd5eb569c5d331adf6309562ba56530a52a35c9d7245d93332c49b308891f546950b156aedd4a546dc3a6170a6c49f1f7c68f5dbb6ad22242ac1a3e6560d6855e1d7861e1e38506161c162c58912d5ab54a53e767ee1d78705933660f5ebcfecd947de1f6b0bb26ec59112f0c1bba65e1d3e72ed9b366b511309c2ec9bb166c8893f2d58bb6cd89126a458996ac5d3664d4f787dac2c4991522c49f65550d330d3b66699848e3756aa985c9112ecfbb26ec59b3376cd9b69984ed961265a88dd5612f6caeab093164449f96ac5d3664dc91132d58ba6cc9b92224f99746cc5bb6ad689262ef9b7a7de99b860ebc3878d2224885262c9871418546a70a19004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p24 : b24.all test = true := by decide +kernel
def b25 : List Entry := [(129,8487192,1,0x11e6cd8b26cd970b2f262c39d1e767dd9334f0e1b316edd958ad50a5c7873c3860f9aa54a12c4c3851aa870b53246d8936a5088b590af262cb8f125c2873d3ef4e5126c48992a74659b3656ddbae29427428b3a24c49bb1668f95ab5a9b12649e1ea858abc287061b3046cd9ab45c5e6898b0e7479d9f762cd3c384ca5ebc98b0ebe79e9f7a70a9b3166ddbb6e1e9c3e4c5debc98b0e96ac5deb77327cd298c25327cc298c265de14c6128309dc5182df37097dd2f9b84994a5f3182f098c1777984a18c17dd384bbbcee9c25098c165ae344c58a2e1839d12147e5ab16e851eb76ef2b356d13cb0b22428b3c3cf0a4c1cf061316f4f9c346254a854d993246872ab0e0c4c38b860eb971a5e2b5533470bb267cb2e1c5065ee0d70a6f0d95f053784a595f06b984afecaf8c2509f1fdc537874af8feec24de14185a62c1839e9f38e8f3a30e891a150a9b3264af5ebcf4f9c2d7df9f3d61c18987170c1d4af594f06b9851feca78c2511feea78c2f0a0c389873a30e8f3b3e59d12764cd0a166eddebc98b0ebe78db126d4a3d3ef4e1522765dbb7568956245e9d3e4d6df7e7e71e5c3865baad19b22458a31224de9f7a71e953a6852d952a1556b7171e28e8c3b3e56991764c91a1d7955e767cd169c7970e15295587060d4e3c2960e3832f5e4c5875f3cf4fbd38f4a9d37245991b16eddb3666b5785061b307ce59b76edb87a70f93177af262c3a14c5832ddc25f5184f0943184df570a8c27b7984a0c2772a7d4498c2a309f78e12652a7d5498c2a6de24c61289f78beae14f6f3bc709426305a62c38953664dd12147e13a24e851eb76ef334ceb0bab0aa144873c3d50b3c28f061316f4f9c346254a857ae5c4ad32b270bb265061fe157126f0f1fec93784a698f0ab9849ff6c78c2509e99f0937849ff4c78c24de1418f4f9c4c59d1e746091a1d2c54294caf5f3cecf934c5875ebc98b0ebd51a142da67c2ae61b33e3fdb094abfd33e30bc28313161c71d187479d9f764cd12562859b3a56ddbb766cd568cd9126c78b3c3851e953a60f9a272a542b37261c5a31d1e3ae8c12343a58a36a458d8b6edd39afdad628d8b1e18f4e923e6a54a8575c9db071c98767c91a1d2c51ba24caa91aa459942444868d1a142b366cd192e16ffa758c2f0a3c1871d9fb47951a164cd983b76ed59afd2fb87d9c2ec9bb16f0c1bbc6971e1850f9cb57addc4f5c4e2b0946164cc2b0a6615ae384a0c2771851238bc299c5eb8e12650bb69592c25a895b4e1285ac9db4e12f5c6da7094263059fb76e959338bc2f0a3c184c5bd3e70c5eb972b51230ac2ec9bb165061f6d648e2b0d7ae671584a57a6271586bd7138ac2509e76d6b25878d31b6bc24de14199d94ac961e35ceca7094ceda564b0bc2831d9316f4f9c7260ddbb7713ffa758c26170c6c5098bbe6df1f7c70f5cb96d4fb87d9c27d50b644dd1b2832c1c7461d1e3474ca122844a52a9469214587270c15002),(2147483649,142639126,3,0x10244896ac58a1356e5dbb7294a6aa959ee0cac29438b5a242ce0c29f0e2ce0d0c3234f15ad7af5ca325b295a7b43270a60e2d70a0d342897a34ab83230d0e2cfcf1da35ab527068f06a858ab83272adcbb768991a78ad6bd7a91a1c59f9e3b56fddb35a52a562c53e1c19f161234f15ad7ad5592a558b12f46857a5450e2cf0f1d7069c19384d81460498113042850a6cc9922336e5dbb7255264b4d9f60d2c29438562449d60c49f161ce0d143254f0d9d7af5c93458ae527d43470a60e1991227542917a546b83250d161cfcf1d933a74a7068f0698386b832726dcbb764992a786cebd7a51a2c39f9e3b36fddb33a932664c93e2c19f0e2254f0d9d7ad4da2c599322f4a857a349161cf0f1d7069c19382d40c50294093080808),(2147483649,142639378,2,0x142850bf76edd874a93e34581b127143b50b245b91264a8d3d79a3897258aed5a6165308c27183a20c341ca16a851a2c39f9eaa15a95b225c993b7de1e7875e0c3860a119d3965dbb4284a56a448b7468c14a15252b52245b23458c464e942876c58a312644c951b1a554a141e182255e14864c5be341df1638fce9e197d75ebcc8d16a35283c3059e1422f4cbd2ab069c1876c54bad1c474e1e1ab52245a50e163a70f2d58bb18513c70a916252870a4e3a70f2d58b5a242c74e1e5ab16b448526325ab16e4491325469430f8e3e34f8b3f3a7872214883220649010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p25 : b25.all test = true := by decide +kernel
def b26 : List Entry := [(2147483649,142704912,1,0x10a142bf7af5ea30e1cdb8b1f34708c4225085161c8b226d8a3a30f4cbd2af469c3458edc64a93559b14695ba94aa51a1438b26fce9cac51b16b461d1a9c30f5fbd7ae362868b4d8b7a1d55074eb2709442449aa16e8c1a4c58389937a1d960b4e71709842449a60ed8a1654685a11215e997a55e8d387571e5c30712141a6cd597af428566e45e0c5079b0a3168c9877a54a19746090a8556e49d0c60bab0a30e8c98b7a64c156c5092e1418d161d55e147a54e3f3c74659ab7dcb55b1a33e2c3a95624d8b0618f0e1431143c9174499e2a66ad9a379a388508d6144f2c28c3a316b860a0cc891a2c39e1c2661e9928f4abf3c746a122844a10a0d002),(22,2537,9,0x1468d1890985266d9acf5a3670f5c38ebc3878dd73edcb96b3519b72e59c1c3ae8d9a302991218d0a1526426cc99128d168549b42050e0e1f55addb972a546e5881e307e7af1f4584a442895834e0c106e4cfd0953d82224fcd9f9c3c5583441e183cb071c2e55214196ad22242a9d098cefcf84a850e3c5e68f1960e5b3e409d1644d9102469c9b7260ea91a65091),(22,66025,9,0x1468d9b36edb370f4e291a4ab966e5cf8b84ceb3528dcb1774785322468e98b2e2235a4cc9372c5de1e18d0a1c84e85322468c4a9509912343afcf9f12c3830d0e14583151a1c34f4b1e2a542bd322342872c3830b0e0c523558f3cc8b121cac53b342ea449f3d60e17347ac1a30e3528dcb17ad5a62418d0e3d1a5093f3cfc7d72cdcb9f3a6ca939f7efddbb6edd87060d133854f171f3e6cb7f76e24285561c2eb8f0a183a54a854e8ccb0e0c1ca890a2c38319162a5d9137c7891a1d4d9dabb61c1838dca9a7e78b93444850f3f2addbb48891f262a64f9f2d50a3e3a68f1960e1a7260eca9f3e6d24449d93187c74b1e2a65dbaecf951960e1a7275c9836a46a91665091),(22,524777,9,0x51a312a426176eb56e5cf8dbd79b372e7c74f9f5db973e2d70e3d347ad1a76cdf6cdcb9f747a68f5a34eba3668c0a6448b5db36655e6adcb9614e0d3c3c6cc1f9f3de9f173479d583960d3831a142a4254a8546a4c4831a1c28c8b15644091a1d4a95588d6dcf963cdb73e5c6156850b109f317dcad55ab72e54b1c4850fcb3738f0c1ea871a444854ab7691123e2a5ca9945e95b040e0e9a307cf993460f543851a726dc983aa46a91665091),(22,33554921,9,0x10a952a5118546ccdacf562ce9b9c3d70e3d5cfb72e56ab56e5cabc3a70c0c6850b13213a64ca7129342cd0814272cd9c1a3eb506cc29de6e7dc1c26e8d982e40b24283284c9f3d82428f8b1f1b3878cb07083a307950e542cd0a952a644a345a1526d08143952a546458a90485161c18a468e17459136440d221449091),(22,2147484137,9,0x1468d18909852aedcb96b3519b72e59c1c3ae8d9a302991218d0a15264254a8545913644091a1d4a95288c2d5466dcb957070f39366063428589909ebc7aa1c6911214a46a91665091),(22,10473,8,0x10a544b569458b0d0e1052644d62ed8b1e37468d182a44992a4e8116040c145830751a8a1089483281828c8b11644d910344a952a5120a812c488c6850b13208892a34a870a),(22,526569,8,0x4499321415140c30204548924a850e1b46928422510aa0609342c45a156840e14a952a4282a04b122299122c5482428b0e2c1cb068c),(22,2099433,8,0x4499321415140c30204548924a850e1b4944ca2848a9323948d13468b8324e81130885126859a103852a54857a94faedcb9f9c3c99e5468532245882428b0e2c1cb068c),(22,33556713,8,0x4499321415140c30204548924a850e1b46928422510aa0609342c45a156840e14a952a4282a04b122299122c5482428b0e2c1cb068c),(22,268437737,8,0x1064c484a28186040952a4c4990444951a543851458306d2a8a110a483281828c4a92624d89032468d1a31212814c890c6850a9320848a932a4689),(22,2147485929,8,0x4499327c282a281860408a9124950a1e386d1a4a1089442a81824d0b116855a103852a54a90a0a812c488a6448b152090a2c38bc7ac1cb068c),(22,100663529,8,0x4499321415140c30204548924a850e1b46928422510aa0609342c45a156840e14a952a4282a04b122299122c5482428b0e2c1cb068c),(22,2181038313,8,0x42892a5415140c3020454891c2e8a84225916a0608b226c881a292a541a890a322cc89b22045489342d60e5834612a54a94482a04b12231a142c4c82224a8d2a1ca858a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p26 : b26.all test = true := by decide +kernel
def b27 : List Entry := [(22,10601,7,0x1068d1a312b426c9e70f5c38f0aae7cb322431a146e5ca93210a952a5562364f387ae1c786573e55a146e5cb132146951a0d0a152c4e65ebcc12143e5865838e0c10a1329a7bec12146e54e97b67c9ba373878cb07083a307950e342a55ab4e4d98a346a58be9d78f3ee4eb93661a1c28c8b372e549d1895161c645863428559132078751644d91034885123226152a4c4990a549b5db13120c3075a1c6254a372e589d288daa59b39f080eb614163ffbb08f6e7ce9b7060e312a5c63428598932165d1b7460f2a1c6854ab56aa54711160c3854b5028c08532ecc99b3162a5470f8e162b40a18b6ed3af1e7e99736c49903c3aa59b362bb42b4cb9c3a6e81828c8b3226c881a4428952a95ebdc6871b1e3e5ae5abf3972f1e38fd63cc8b1aa66ce553a5d10a483281828c4a92624d8903284491),(22,67945,7,0x27bf7eeddbb1160c6850e151b76ec152258912a3625daf5da162635a15292a70a58386447851e0c3072bd788d589164486342858abb2668c9e3732644bf5ebb42c4da1536f0f3c3050e0e9306fca855d895624c91a9c2970e7870f3936e4c11333448c8332257aed0b136854a1c5a308ad12bc70d3b32a54bb72e4a7c6a70a3c60cc97a666893b5c9962b55ac94225899624c89592f4ccd1274e24283178e5e34f8fbf7eeddbb1160c6850e151b76ec152258912a366c4a5589342c506dd9eb07155835214193623c2835e0c307213a24e853b2668c9e373e6cc89468da726de1eb069c98324d0916854a1c1352a372c55214587060e89468c15224c93aa45a952906a545870b2428d4a915a2460d3b76edd890695e9561c18348851e58389372cdc98962446342870c959912ec1bd49893ac48f342c4548932d0a943906f5dbac4c953cb0e115a2462f1c3664c89468c1bcd0b3c3d60d393024c93aa45a1528707498352a5e5839e1eb069c98385921462548999a24641a95222c1870b5528d4a915a2578e1a747d1a94ae5a9cb978f1c6910a38906533754ed63c48a372c45b956e4cf97),(22,526697,7,0x112a54a90a0b64f387ae1c784b12229912ae7db972c5484f4f52a372c41b952e7efdfbd7aeb72a68b1b2f76ad5a8c48172266b572cdcb953f2a1546441916246a70a3d260d4624189522666893a3d60e5834e0c99313dfb976edca5589342ce8d183254f1ba3460a9126485522d4a9d2f3cfaf1e386d1a566cd8af25e8d3f54b9a3a6ed5aaf29f0e3f58b9e37356ceaebcfd62e7978e1e36bbd3f54b9d3465089442a81824d0b116855a103890614),(22,2099561,7,0x42a54a94482d93ce1eb871e12c488c6852b9f6e5cb13213a64c894a9342c4da10287068facda95eb6c2ecf928448f3ab06913760cb83071b9f20dc9972c90a0cb36509113313d0b9527b062446b73e58e904850bce1e329527c59f1f276081c32e8dba307950e342a55ab57af5170c0811644db973e5a251a04581028b061c82e48b91264d98889e657b576682818203050601036264410911265e1d36f0c135e7ce2f1a3eb176c58a27a890a362c5d61c583570f1878751a966cd8af25e8d3f4cb9c3a6ee5caf31e8d3f58b9e3b3974daf51cbf1861726cbaf3e7578d1e3abbe3f58b9e3865089483281828c8b11644d9103488512),(22,33556841,7,0x10a952a512ac16c9e70f5c38f09ae7cab12231a146e5cb13213a64c894a9342c4da10287068facda951a961c183845b9520dc9972c90a0c989e85ca951b962a74824285e70f194a93e2cf8f93b040e3a36e8c1e5438d0a956ad5ebc9d78f6e5cf9689468b42a4e8116040a2c1870d98889e657aed0a935e7ce2f1a3eb176c58a27a890a362c5d61c583570f1878751a95ebdc6871a9d3e56e4ebf356af1e34fd53ad0ad33638e563c5d089483281828c8b11644d9103488512),(22,268437865,7,0x1068d1a312b426c9e70f5c38f0aae7cb322431a146e5ca93209e7dfbf766d1a483798eae1442921464589583441b9372606153c6efdbb569112144e8d16e549d82068f3936e4c1d1d468b72a41b933e5eedfbed68d07d418060200060002000000000800181018d20c44287322cc8d1226d08147260f1ba31295eb6f970e367991a24dcb0c6850837265caccaad5b972a90a0c5e38fcc89468d0bf6910a64699163cd4b922a4eddab48890a2760d105e7dc9b7260a0e9a30e8f5234c89929ecdfbb65db126e8d182a78dd4a91215b779f080eb615439d1e7460d1b624c5322430b10aa51a953b5295eb3418103154e9aac789146e59b956e4e78e3e5eed9b2e213a24e851a6240d982b12bd7854afd97460f60502808002800080000000010005040637479d18366989014c89162754bb52a5168c3abcfaf1c3c6d2a95ebda6469b1e3e5a6dabf396af1e38fd63cc8b1aa66c6d53a5d10a483281828c4a92624d8903284491)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p27 : b27.all test = true := by decide +kernel
def b28 : List Entry := [(22,2147486057,7,0x1068d1a3599126852b966e5ca932132644a345a1526d0814383aa54a94d912ae4db972c548556b4584a442895834e0c106e4cb954f46a516e4cb102ef4acd1e7560e3890a0c5234c89931264f5e3c752b366c57644ea973474dd03049a166855a103852a54625482428b0e2c1c306d2a96ad58aed0b532e70f1baf7274d5abc78daa7471cac78bb22c6910a483281828c4a92624d8903284491),(22,33620329,7,0x9efdfbd7af445831a14385875ebd0950a6448b0eb13a23c2839e0c3070d1d373e7c19d2a154a8b0e1548519162468652a4dcb13444951a14454891a2e154a91160c3856b146c58944a54951a26889362c5170c1438f51a94ae4e9b6ec2d4224c1a9e2c68e38906533754ed63c48a372c45b956e4cf97bf7ef5ebd1160c6850e161d7af4254299122c3ac447851e0c3070d1d372a542997e0bda8c8b2428548cd12b469d746c65838e8c12342e64c897e0bbaed0b312a4c8cb12ac59b7876c1a7860a1c1b3860a932a157644d916246970a12bc6af1638f49992ae56ab6ec354244c1aae4ca963890a4b3734ece3c2862f1c2578d5e2cfdebd7ac44857dd1b78745322431a143070d16932a15ba37264d1876c1c7460a9b644c91abf6edaa344cecb362909112bc6af163a54a8552a587460e15ac5191624685cc9912952b0e8c1a26889342c50e0d9c30549950aa547c70ad628c8b1234b85095e3578b1c7a8d4a56e4a112bc69a5e2c9146e588b72adc9bf3cfcebf367cb8f),(22,2147549545,7,0x1064c94f3a74a8552a2c3855214645891a3c329526e589a224a8d0a2f3c72f1e345d74f4e9429352e2418e8f14b071c981aa858a346e54a5e385a214c8d121e5a95285265d49890614b071c983732c383072a2428b0e2d3b38f0ca93120c2960e39306c7aa1c3550b1468b4b57325544851916343178e5e3478b442a99b245d895624cc91a3453d6ad4a14c98d0e0d483150e1468f14952978e168853234487d72cdcb95273d3cb950a8ccb890a3a3c32c1c7260ab22648d1ba549b96268892a3428b8e952a151a7526241852c1c7260dccb0e0c1ca890a2c38b8f4d3a32a4c4830a5838e4c1b2ec8b15644c91a1d4d9d4a53120c5438d146e59b952e4d112966c50f523548b3284889),(22,2621801,7,0x9efdfbd7af445831a14385875ebd0950a6448b0e83264ce88b950a283960c1a2c8d188c191218d0a1042444ce88f0a0e7830c1c3505c917224c9d373e7c19d2a1546441214645891a194a944b776c303bd77f84c1d5870db13231a142c411125468511522468b8552a445830e10ac51b162512952546882224d8b145c3050e3d7af4e9d3d50b583460a386a12ea890a2c38b068c2549112546950b143acd942444d2a9526c4b48853830304dd1a70856284a5cb9ea46aa1c284db1668cbf3afcd9e6e58f97bf7ef5ebd1160c6850e161d7af4254299122c3a0c992bc68b2332242a2848b2204950a562ca0e9a3168d1311e147830c1c3505c917224c9d372a542bf5262418f0e1464599103ae8dba3048d0b993225f770692224c4811332c4ab16e8d1b7875e1828706ce182a4ca8576a4c4830a1d7c71916246970a12bc6af1638f5ebd7a242937e59b9a744aa16b068a64486342870d16932a151a97afdad6c72f84ed6e6c72f85c9d36906383070a322c65910246afdbb6a8d193b2cd8a42444af1abc58e952a1546442b14645891a1732644a4d082224d0b14383670c1526542a8c885628c8b1234b85095e3578b1c78bc9992ae5aacd9b972c691123890a4b3734ece3c2862f1c2578d5e2cf8f),(22,34079081,7,0x9e254a951b962a427cf58385ac1a7064c997ee5ebd728b421548b42a60d163a6e95284a851a21589362c7870da336fdfa5589342c78d8daa748b42ad081c4830a549932f5cb9460ae54298121242a913a60d52a4f8d10ac48f4f16386d2a33a6ae442a78ba0606d53a3ab1e2249a1038906146e59b953e5e254a9521416d38f2e1c2589114c89573edcb962a42f5e84daed4b0e0c103adca9714c891a2d2a4daacd9b972c69112966e69d122978b3f2a542a8c88322c48d0b9c28f2c1cb069c193262f1c368d2b56abbf3f58b9e373a5c95e34daf163abbe3f58b9e34844a21540c1268588b42ad081c4830a0f)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p28 : b28.all test = true := by decide +kernel
def b29 : List Entry := [(22,268960105,7,0x2783264d9bf6ecd4a9115aa14c090c2c42a946a54c1a3c76fddb2e18907468c153d52a448579d1debbfc2c0ef5dfe1307951a54385322430b10aa51a953a6c68ba936fdfa5589362c78d8daa74a312ac481923468c4bb3e7c2bd6f61ddb7fc2d8eedbfe1306cf32344950a1c2ced9bf6693b522d10a24e8d183c6d69d1adcb0c6850a909ea46a9166509113526cda34665ab069c987e79c9b1c6482122744ada2848a932a4589a345e99215489d1a906146e59b953e5e0c992bc68ba95e6cc92bc58e3b2a95fbf114014044405410589c983c76fb93ae8f39306cd22242978e5e2c6a41858a312ac481923468c46b34ead1a31a142a42fdfb732242ae0206602444600425899107260ab22c4950a283a68c3478eca950a8d0bee4eba3c50ab220e4c12343a58a36a46a9166509113064c95e345d4bb2a952be020a140c1c04080d89c9836d8f1a2c88924182978e5e2c6d53a518956240c91a34625d9a7568d18d0a15216e542a352fb53b58f146458ab2204874cbf34ece3c3150e146a54a854680081860307020103624831a9d74799162855910726091a1d2c51b523548b32848892f2664ab559b372e58d222490a4b3734ece3c2862f1c2578d5e2cf8f),(22,2148008297,7,0x112a54a95db972c5484f4f364c1a8c48312a44c9da346cd9bce0d3c3c6cc59bcc191234f0f1b7860eb72c5482122a4c892e2e4c9835189562408991755ad4b36654b14ac59b317984a442891eb069c183241b962e550919a7448f583960d383264c4f2e5c982b5c9d6254899362a8d1685482122a4c892f3c5af1e386d1a566cd893253af1e345d52e68e9bb56a54a4ebc78e1758b9e37356cb94bc71b5e2c78d4f324af16387bd1b54b9d3465089442a81824d0b116855a103890614),(22,100663657,7,0x278952a546e58a909f3d60e16b069c193265fb976e386842b126858c153c6e8d1830af6daba3a7876d5d1d3c261d1dbfebc2e8edff5e1306d48b3cd0b0a644849321548b52a7470da336fdfa5589342c78d8daa748b42ad081c4830a51a94ae4e9ab50899e2c68e4830e5030c08533754ed63c48a372c45b956e4cf978952a54854e0b69c7970e135cf93624453224dcb962a42edfbf2a1546b72b98ede14225893225ac10786090b9c28f1bbd4aa5878608123cdcb37265caca9359b372e59112966e71e122978b3f260d4a942fdab663b78510a624cdbc3cbcfb52e48b15b041e18222e6893ab072c1a7064c98bc70da34abd796bc5b3367c9ce9abc6d53a3ab1e2e844a21540c1268588b42ad081c4830a0f),(22,2181038441,7,0x42a54a9556245a14ae55b972c4c84f4f3a644a4d08342c50e1ea952a372c5482428b0e0c2e3664c894a9342c4da1028706d66d4a8d4b0e0c1c22dca906e4cb96485271e183d50e542cd0a95293cd9b3222e7879a162870e89a952a322c5482428b0e0c2f3c6af1e385d1a972e576a56b173c76bce9b2d5af1e2e99b1b54e8eac78bb42a71089483281828c8b11644d9103488512),(22,26729,7,0x1068d1a312b426120c28102ab9f2cc890c6851b972a4c858b1468d06448a93386a130a3499debb3120c3a79a1c2f6cfbb3669a1626d0a9415462546b7adca4428d9e6468bdd3ef4e9c64586342855913244254c897e7da4449a151e7de1e287240c1546fdfbf45b953c5c7db3e4dc1034e4eb9366148832264d9b362c445831a14384215850b061c6441d1ea65d91324a851a3a6e952a50950a34589d4a95222c1870b15a05095ba4c091b624dc1c7068818114aa485088508483281828c4a92624d8903284491),(22,534633,7,0x112a54a90a0b0906140812c488a644ab9f6e5cb15212a830a9250896264b312a44849835afda7068fb93659e1e72748999024c22242960e5820e0c993215cb8a2c5864688293226b176c58f1da3460a91264ad022c081824a850e11469485084488442a81824d0b116855a103890614),(22,4204649,7,0x41a3468c484c241850205322431a14ae7db972a4c84a952215858719102430d0ea0c28cc4831a1c26d0a94208890a9532644bf3d78f3ef0f14383a40c1546fdfbf45b953c5c7db3e4dc1034e4eb9366148832264d9b362c445831a14384215850b061c6441d1ea65d91324a851a3a6e154a91160c3856814604094c89491126040a1c503151a5438518114aa485088508483281828c4a92624d8903284491),(22,33564777,7,0x42a54a944ab0584830a0409ae7cab12231a146e5cb132132a54a94db279c3cf573e4d8916e5cb152159b52617efe7c203ad84e9bbeef082c7e13b9f082c7e14163ffbb09d363d0896e7c8b72ae0c106e4cb964f4aa526e4ca902ef8b4e1e78e24283150e5420d0a952a25ebcb978f3e593d7af06c5f758c077b09de98c077b0e03bdb7f84e9b30c88096244a935e7c7d62ed8b1ea36ad57664eb176858f1ba0608b42ad081c28b060e1146a485084488483281828c8b11644d9103488512)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p29 : b29.all test = true := by decide +kernel
def b30 : List Entry := [(22,67119209,7,0x1068d1a312b426120c28102ab9f2cc890c6851b972a4c84c99128d168549b42050e0ea952a5384c2418155cf936449b972c5484aa0c11122120c0a5838e24283148832264c4990945030c08125428752b366bb32754b9d3740c126859a156840e14a9518952090a2c38b070c114aa485088508483281828c4a92624d8903284491),(22,2147493993,7,0x1068d1a3599126852b966e5ca93212a7ca910ac2c38c8812186878ea0c28d2b6ecd9a68589b42a50822242a54c9f32255a2d08172974a9c1e3a40c154e9d16440b92b64cd393ae4d985220c899366cd8b11160c6850e10856142c1871910747a997644c92a1468e9b8552a5488b061c2c56814604094c89491126040a1c503151a5438518114aa485088508483281828c4a92624d8903284491),(22,34080873,7,0x11264c990a0a8a06181022a4492542a79f5e3c70d11469485084488442a81824d0b116855a103852a54a90a0b0906140812c488a644ab9f6e5cb1521265506084890444a41814b070958356083890a0c),(22,268961897,7,0x4193262425140c30204a952685882224a8d2a1c28a2c18344549332448a54951a2c8891814386a8994911254686aa1c2a9527068b50246042418518956240c91a346259b3618322468e9b952a132246874814625426448d2814b07291a20634285484c952a151a8c8b15644091a1d4182224424181490a0c52354883284889),(22,2148010089,7,0x11264c993d78f1c34451a521421122110aa0609342c45a156840e14a952a576e5cb1521265506084890444a41814b070958356083890a0c),(22,35653737,7,0x11264c990a0a8a06181022a4492542a79f5e3c70d114a54abd6ad51829d78f665c493a044d983f5ed27500a06080c1018060d8948d12cc88f7874dbc304df1fac5cf0e11464284224450304591334885126859a103852a548549b414f387ae1c258913d5cfb72e4ef5cb9260b66e5c88d9024e983f3ee276022200624400660258908922dc997746ceba3035f1f9c3cf2a1ca841a14c891621265506084890444a41814b070958356083890a0c),(22,69208169,7,0x11264c990a0a8a06181022a4492542a79f5e3c70d114a64a91228d152649a1226048e1aa265142454991ca4689a345c19274089810885126859a103852a548572e5860c48993c764c982c48991b20498930589132a04aa1cb068814c891621265506084890444a41814b070958356083890a0c),(22,2149582953,7,0x44993264f5e3c70d114a428994509152647291a24451a3066cc52207a91ae4e89324e81130885126859a103852a548572e30a49eca112c4c97746cd31264670f5c38f1d93260b122646c812a041814c891621265506084890444a41814b070958356083890a0c),(22,100665449,7,0x44993264282a281860408a9124950a9e7d78f1c34451a521421122110aa0609342c45a156840e14a952a42a70584830a0409ae7c9b122299126e5cb1521265506084890444a41814b070958356083890a0c),(22,301992041,7,0x42a54a944ab0584830a0409ae7cab12231a146e5cb1321313d6a552937265481ea5467dfbf9f080eb617460e9bbe3eaef08613ae8dba30790891adcf916e548372658bd66d4a8c9bf7379f08617460dad3a350896e7c8b72a41b932e5a71e1e90a0c5439508342a54a88b93d62ed8b1ebd6ad3b644e8116040d982d5ebc1b446ca8ef617477b6ff09d377dd6301dec277a6301dec380ef6dfe13a6cc3220258912a4eb176c58f2f3ebc68f28b060e1146a485084488483281828c8b11644d9103488512),(22,2181040233,7,0x44993264f5e3c70d11469485084488442a81824d0b116855a103852a54a94d891644ab936e5cb1521265506084890444a41814b070958356083890a0c),(22,2415921257,7,0x41a3468d66449a14ae59b972a4c84c952a151a8c8b15644091a1d4182224424181490a0c523548832264c9890945030c0812a549893208892a34a870a28b060d114aa485088508483281828c4a92624d8903284491)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p30 : b30.all test = true := by decide +kernel
def b31 : List Entry := [(22,369098857,7,0x9e0c99f2e5c95420d8a1c3612ba66d9932526654a4dcb15a57efbbc203bd85da181dec260f1dbf9f080ef61ce86077b0983d9f080eb61ce86075b0984077aeff0b03bd77f84c1e3a6d8952cc4990444921418a870d542050b233e7c495469372c4e8dfbfb6ae8e9e1db57474f0983c76fa0f6c3b78587b61dbc260f21aba3b7858d5d1dbc261d1dbfebc2e8edff5e13078e9b68589b42a4111214a4414583070d993e151a8dcb15a37efedc203bb8766281ddc260f1dbe83798eae1a1bcc7570983c83798eee1a1bcc777098cc776dff0e63bb6ff84c1e3a6d9162ac8990485092a14386291aa440b42444d1a94a74d5a844cf16347241940c30214cdd53b58f1228dcb116e55b933e5e0c99312552a57efbc4703bb85e6301ddc260f1dbfc56d8e6e1c2b6c7370983dc56d8eee1c2b6c7770986c7775ff0b63bbaff84c1e3a6d8952c4ec30304111214bc7145830688930a654a97efbd6ba39785eb5d1cbc260f1dbe45cf0ede1c2e7876f0983c45ae8ede1c2d7476f0987476ffcf0ba3b7fe784c1e3a6d8932c56c30304121418bc712542842f1a2c8ca950a251a37efbbc103bd85d6301dec260f1dbedf040ef616d8c077b0983cdf040e7616d8c073b0982077b6ff0e03bdb7f84c1e3a6d9162a4ec30304148d28b06121c229dfbf326291a2270c5c38f1d272cd8a9956fab365669d18bc7291a2d091132664aad55aa1235c9952c90a4830a044b3734ece3c2862f1c2578d5e2cfc1932624aa549b962761818208890a5e3aa9d6a54a2c18344498532a546e58ad86060824283178ea66d99324a85085e34591952a144a345b95276181820a46d63cd8b14583090e116e8d4993178e1b6141810906146e5911220dca93966c54cbb46f3e3cdcb242841b932b34e8c5e3948d1684889a352949422578d5e2e81860409146e588b72adc9bf3cfcebf367cb8f),(22,2248147049,7,0x11264c992d489542a78b5e3c70d11469485084488442a81824d0b116855a103852a54a94d891644ab936e5cb1521265506084890444a41814b070958356083890a0c),(8201,4790,6,0x40a142843649a50e5428d0b664db1628488cb972a1d066499912638d8fa4ca8536376ecd563cf9c2b64eb9326db1722d8a16248c98bbb2e7cea8f4adc2878fca1c2d68f3ae0e38326940a3022458b13535eb569e30286c91f2d38f2e1c3de9d38661a69f365bb3674fae1e3a91664489cd9f66c3d3845e997a54faa1cacd9d563c59a154eb56972d32e1c3c5333678bca553e6cbaaf4ab32ee4cae3c6ce9f5c3c70aa468b2316c0a1360498113080410),(8201,6710,6,0x438f7efd7bb76bb56246a106850b1c3254f1b4d42850816aedd6870ab8326999b1060a11bd6ad5aab50ab0286cc0a3948d10b955ab322c881538d8a12b4d893e34fcdce1478b2f1c7d69d1f4134f9b6acd66050c3d3269f9e3a7ed48b2b4eb83260d2e14bcf8f1d6ad5a6c78c0aa468b2010ccd9066499912e4e6d3a74e058b1418b52ad8b1438684302164c39326c911464d3973a9c787),(8201,528950,6,0x439f3e6c7a97acb46040c552268a5aa141b14314881a6c48b3d38f4cbd2afcf3f365ce9f1d76eddbf7d3362c78bab36ac51c325569d5e7d78e1e2e6cf9f2e5d4bd59d1234513167a71e997a5571e3628f8e462d3973a9c787),(8201,70310,4,0x43a74e9b2917efad3a3e74d62d4ab9327472f1e7dd1e317e6d47a72a946a54e9f563dd1e746051a9d3958f14d8f3629187360c58b9223226d3a7467b87a71d1a1cf4f952e4ac917264eab1e6158a362e5cbbf7eedba2c48992a78baabd5ab56485090639499122d76ebc72cc8947060e196e54bd67449f167e5e7063c6978e3eb4e8f155ab24281a52a8c9830e1548d16665d9926644da3164d008),(8201,594470,4,0x1367cf462c3d87156a5297397260c39d0a16e8d922c5e747ad5a5a316e8d972518b071c90314aafcbdc2878d187a718917a65e953e76edda376b5fbd7ab5678e0c120c6871b2f7ebd64e1839b871a5487060d2b141978e169c3973d50b3428708992b0d78b5e1cfad3a3d008),(8201,536871606,6,0x9a74d99321bcb54101034d891450609ab167040f153e7ce80fe9d360488a3265d59b20a040a3e2d68f19429cf94a90085a3050f462e91a26d8b906c51b123c5a6c3912e82020cc933226c42e14bcf935e2c7cb9102d53464cd3024c089030b042e3c2d68f5c2860e),(8201,536873526,6,0x438f32626a141992233add1a0cc9156644dbe3e7940a7069c1930808163822bd7916af5a6648e1b5c7a51a10b85162abcf8e5a307d04d366485c28e0fb522b2e3cc0a2c38e0c9834b850c1d6ad5a6c78c0aa468b2010ccd9066499912e4e6d3a74e04f9d614187468f2814b0e1f5838430206c911464d397189c787),(8201,537395766,6,0x439f3e6c79102d56605291634c09302240c2c10b8f2e145c61f1d3264e4d6ed362465f1a2cacd9e5628e085a3179f5e3878b9b3e7cb5c28f8e462d397189c787),(8201,537461286,4,0x13664c91221af0eac598147070f9f3d18b0eb072d1e31008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p31 : b31.all test = true := by decide +kernel
def b32 : List Entry := [(8201,37046,6,0x40a1428439b5ea976a54ea9122d9936c58a1223365d1636ea50bcd8f3a3448b35286de9f7a70a91a2e48bd2a6519316a051d5024c0891221ddb176cb1227ce15bb76ad5b49b819acbec239f1e34c09342cccd97287ce512ac48995a749ab16284d39356eddb2d5997a858d9f3944c955a744a316c0a1360498113080410),(8201,38966,6,0x43af5e6a6ad5a03f666c430205095da0d68405020914314483122ecd997c71f1a3c384bd3a7cad0a14205fb4ff2f2a194c32872814a04b52ae0e1d7064d1f666db1e1060a11916ad2a5c38f1b1555ac95a24ed13350e15605181130804523442ad06440ab322d8f362848b504d6acdd90b449da256d9f326ab5a9152cad3ae0c95707049a5c28f30286075ab569b1e302a91a2c8043336419926644b93a74e9c0af5e6dd655867d2711c32872814a0c147478d1c52644bd3a7cad076c6e4d5024e3d3a55b1e3ee4cba3461b142c2181036488a3269cb87),(8201,561206,6,0x10e6c9a166c58a1418b52ad8b142470d1b236ed5ab2c5e95b851e1c227891fbd7af5aa8d8a3d2ad8b923e58754a9428362444b15b850f516245e95386d35eb2c5e9522ecd9fa9428362444ab62878b38392871a5028c202022bb7a179b1ea46883628d89162ef4fbd38f4a993b2205952658112061488566d58a5a7448b9b2e5c9935de9f7a54c883628eddbb76b5680fd95019f49c470a4e23bfd847281445418346c430205094b9529f1a106e70a7c38f1f3856048b0aaf567ef18143648fae3c38e5f7f3970e3c7efba3cecf9b342aad12ac089820a44195a744cd972e4c9bd79d9f34f4e3d2a6441b1476fddbb56ac052218102844e19ae54fad3a265cb952aead3af8fbe386841b133851e4c38b23169cb87),(8201,39206,4,0x50a1421d4a936ed6ad4d93a346cf066e5cfb93225e9d38569ce76c5c3e3855f9d3e7950a7265d1a3752eb17264eb73e71b952f187260c583b32660911ad5a952a0cc89a2678bc3655ebd6a74dd1b2278f95a7468d07460c9536c6edd9b3bb738292c22977072537d8450e7061c9b127ce19aa75a9523418ddbaf8f9c3354eb52a45d189439d0a3c5cd07a11d187665cc33224c95d8f46bd3a6c5c993648f91464e30e0f468d06648c93aa44bad1275a1c6854b240c51010),(8201,561446,4,0x142850a9526dd655ab4319c49f470ca1cac52b362d3872e19d1e347dc9912f4e9c2ac6edd9b1e1bf566c586ae1db977c7849f38e25de747a50e16e8dba1469e9f7a70e959ae4eb91264b1824463c6875992e5428d126f76ebe3865f9d7e6cfd0a176ecd5224f996a75a1c3049a912a7858e2f5ab32972dd1b12e851a3c4aeddbb36b329743b738292c3c1c94df611c45c1814ecd9a252d53e34f870a7e6cf093e70cd1a142f32bcf4f9a1d70f3c3860919aa44ed0a176eb43865a9d3049a916e7ca97462c3ddb145891317af47a0d8955225e307343ac508f41b120ed8b913570c1e7a7ccad1275a1c6854b240c51010),(8201,626726,4,0x1364c99122bb7bd9798bcbe113fcbcc708e6c49b063d49d12357af2a3439b1e2858ba30eacdb922f4fbd38f4a98146459dbb76ed6ad5a1bc656467127d1c293e8e9f611cac511566cd18169c397241ac4aacc894e0c28c3e34f871ea859a143e70ac3972a5487260d0e376155aad5ab5d6855f1f2e50f1b644a3161c72ed1bb72e567449a166a5cf143e44adf7ef2b76e7052587b738292c24783929bec3c1c94df6122389342cd0a942e7efdda359d1268508952ef8fbe2cf871e39768b92255d9f366aeddab56d32685893834e4dbc3c5ca1f3944ab9226054abefd53b346cfce3c2930e4e5c307522ccad3a25008),(8201,536875190,6,0x10e5cb96b478a13424cf9f2ec56aad4a966050c3b34ecc8a3e3968f12804332e419926644d93a74e9c09ac932f1ca851a1ea44886041b162e488cd563d589368c98b),(8201,536877110,6,0x438f5eba65e38f959322440af558143f44ab022e0d302440c0a3342850bf6b2f2a194c3db59795612aa052f1ce0e383268fb336d8f18284683322d8a1240404165a247d04d3e6dab359814316cc9ab4b853e3479b95127ed485a24d2e14bcf8f1d6ad5a6c78c0aa468b2010ccd9066499912e4e6d3a74e058b1418d79d2872814e8f1f2ad8b1438684302164c39326c911464d397129c787),(8201,537399350,6,0x10e7cf9b1e440b5598147c7a9165264d3024c089030a442b36ac517127c7484d6afdeb2e5d362444cb83070b9ab5428362844d3624790102cacd8856295895e7d78e1e2e6cf9f2e5c0ad598142498b2e3c414083628f8e462d397129c787),(8201,536875430,4,0x50a1421d4a8ca9de9d3978f0c7dd1e2ee8dca1ce851a3856ddba7354895e3cb9f333558f5625c99374e7360cd8f17746e50e7428d1616cc9982446b56a54a833226899e2f0d953a755a952e468d762d4a97767c8bb326cd0ba15ae3c387999730cc893257af4e9d0e5ad12ecd93562c78a3e6ac58a141b126c5c89a3370c1e6871a158c38b240c51010),(8201,536940710,4,0x4d932642b146458f9f3e5cb8761c568c98316665d9927c78e332261d9a766499b147c748b76e9d3a7398aea9f452630a4fa3a7d84e066a51b962a39d1e2e4889f348c9a932acd9856285ad1e25008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p32 : b32.all test = true := by decide +kernel
def b33 : List Entry := [(8201,536877350,4,0x1428508752a32a779b9f7478bba372873a1468e15a73673b5e7cf2a143ec897265d1a37527a71edcf9c6e54bc61c983160ecc99824463c78d0e83324cc8931c5c7d2655ebd6a74dd1b2278f959b39750aad4a91746050e9d2873a14784a71e5cd12464c3c7a35e9d39d39b1e14bc79b247c8a32718707a34683324649d5225da1c6854b240c51010),(8201,537399590,4,0x50a142a54652ef4ead3978f2e19c193ee8f4a1c2dd1b7428d1c2b7af548e983570edcb953e3a3c7877979f5e385971f7a74e5e3c51f8c383c7877979f4c3858f4c1db170c723cf94a850f462e30e0ed8bb60c7a5ce9d7d79f6c5d1871e19d1e94385ba36e851a2c609118f1e3435e2c7171f3e7cb972eb5664e8d1725499127468f1b1424f8ebd2e5d7ad2553a34649154e5cd8a5a24f2f3ebc70f462c3c78f468362466a912e3ef5e9d3978f147cd461c1ec58a11e836241db172268cdc3079a1c6854b240c51010),(8201,536942630,4,0x1364c890aa1c7b4b8f3336cc9512acc8975c1979f26bc38ea75af5e7070717747a916b67c9ba36e891a3028c8f9f3e3c7875aa3e3879214666d99266453166e549970c7c753a74ec5890e851c3564c39326c9119f3a753a6a9d1a2445f9b3c28fd6acc975fa755a95227dd1b746051a284ab32a921d187428abe386895bb74eab52a44d19a4c895890e85197461f1c346ca53a6c9f1a2445f9b3e7874f6e7e30e2c9c317464c3ad1e25008),(8201,537464870,4,0x4d932642b146458f873e7cb975ab5664e8d17284ab567e5ca3224e8d1e8c593063628f8e0f227cf8f1ed32255aa62abe931851498ef9c244ad4e24bbf85891fbbc557f0a3a7ddf3848953849f1e3490a262c5c31f1c8c3a932acd9856285ad1e25008),(8201,536907926,5,0x499322440a68c9b024c08b838e0d103028c8ba142857af4e1b1766459b3e59993aa5da9528488cba4caddbb54e9b62e44f1f33458de5d7917f7392c27c30ebcb91734392c21874eddcd064b0865da1c97d5610c38f9c626e9e4b0a3e3137584fa3fb737585f1f39187360c79a976a50a91a7797360c39b1e2ee48bb3e64d9625458d4a16e9b52e7dd1b2459a942ae0e11706650e348c98b5028c202021689),(8201,536909846,5,0x438f5eba6ad5a03f666c4302050948b152e1430808085c29f1c7c68f0e3e564c89102bd56050fd12ac08b834c09103028cd0a142bbf666db1e3ed4a98284683322d8a1240404160d42cb9916aa2a17fcbcc708e6c19b9f2cc0a383879c1a1480418a254cb336419926644b93af5e9d3a7018d8a13a67127d1c229b1e2871c987668c88604230e364889f2c8c9a52a9cba70c1d689),(8201,537432086,5,0x10e4c89102ad4b59798bcbe12bcc7bcb09f17fcbcc70be3e39b063cacd962ec0a302544ab022e0e383440c0a3342850af5e3b60c7cb552ed4a942446ddab5659318ed83352e55b147c71f0e2c44f123f468508ec9b160cd4b9424558d08ecaf5eddcd064b09f397917f7392c27d1734392c3a1c97d5613e707363c583352e49a942a44ddab5519508ed4bb60c44b15b850f12bd52a507244b15b852f973cecf9b7070cdebd3acbf62d4a9722ecd863e5aa54a141d122258adc2879c1c706650e34a0518404040b972e4c9a142858657927d1df5c27db1e8c38b1c7468a122280828306441b148c5a52a9cba70c1d689),(8201,537497606,4,0x1363c78b0e45bb4c891fad7af25de2abf8527d1ef9c244f9cbd8aafa4c6145263be70913f53892eae1d1c49747091fbbc557f0a3a7ddf38489f3838962f30bab8797985d1c2455f32ef1c2379977ce1227f1d325d5c3ce992e8e122f8f9ccbfc57570e5ff2ba3848be3ef8e0e7448f1a7149b123550e164851499566cc2b142ca970d2e54a915ab2e7478b94744ac917266316306871b557af56ad5acb123db9c14961edce0a4b09132d0aba36e8c172848f9ca56ecd87edcb9c227ee3c397df9f6c5ca19746dd18245ab56b7658913ea6573c561532b9e2b091c7c532bb0a3e2995d8489fc7f5f2bb0a3faf95d848be3e70cdba2d48996e7caba36e8c172948b3a2478d56ad5995bb2c489fbd8bfd9c96145fece4b0913f8b9c1c96145ce0e4b091e0e4a6fb0f072537d8489f3866f3438dcf95746dd18345ca12ad5ad5f7e7cddc7870c5bbe6db9f2a5ca32255ac565fc526cb0afe29365848d16a44aba365ccba3051d127c7df1c347a3161c2a52abd7ab56485091f3898b1a9c785261c9cb86462c38993264488f5ab548cc951a1c70f12b57af25a62e33852711d74c244f9cbd33e932c61d5f491630913f8b8cae9614574b5d3091ef4c5c670a3f77ae98489f3838962f2ecb1875797458c2471ef2658c3af7922c61227d7ff2d31c257f96ba6122f8f9ccbcc59630e5e6a8b1848be3ef8e0e6c48f527448d164850ba40c94aa30eacd9814645ad1215008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p33 : b33.all test = true := by decide +kernel
def b34 : List Entry := [(268435465,17830038,5,0x43972e5a5bb76e5080a0412a2418917c59b973c7cc959a7568d1e284d0ab5a52a6d7a5a55a35c9912b879f0c385523459e1e3b254ddb95a5a65c39d1a14b47867c58f1f5a74689a264aa010ccb906649991364e9d3a696eddb9024a91221810ac19b163c7cc8daa75a952e488c89b3a9325d7a9a56a55c9922d8b9f0c5894a3439e1e3b458ddb93a9a66c59d1a24d4b867c38f1f6a74a9192646a020ac7885629589368c98b),(268435465,17831958,5,0x438f1ebd7bf72edda0cc95120c48991a78dc9bebef4a5428d0e36f0f087a666895a34e962b7133e2cfcdce14b871e4af4abc3cfcdcd12b469d3e3c3504b66edcb51d32e1cd8b067e3c53e3478f99b2b44bd32746d9b2d4e89a264aa010ccd9066499912e4e9d3a702fdf7878ed79d39f1e1518716b939f0eb429d1a3cd4e953e2181036488a3269cba71e9c307),(268435465,537923734,5,0x10e5cb973568d1e284d0b962c3b3464f5694a9b5e9297758a149c23570f12e0cd72a7c30e14e0d167878c2010ccb906649991364e9d3a755a952e488c8b962c3b3464f4ea4c975ea296f392151c255b1722e0ccf1a7c31624e0d0e7878c2020ac7885629589368c98b),(268435465,537925654,5,0x438f1d35ebd7284070208b820c893832ecd983e6a557b4d893c3055f1f10f8d4e1478b5cbd7ad5a666c91f2d226ad1a25c08346171e5c2870f0d42c58b8e644f4ab468f7c38509a255f167c7cf193569c1a7878c2010ccd9066499912e4e9d3a702e58b0e8d193ced94e8c38b1f78794097065c1a302181036488a3269cba71e9c307),(268435465,537923974,4,0x5cb162850874e737d97665a70ab13146b50a547ba14f8fbe1d583362c5dd1b16cc9922268c9ebd7a3260c58743b72e5cba159b29c9f277970a40a3530e0d5ca96665c8ba243c5093e4e8dba74ef4e6c18b4a1ce8517247c8a3262e84bbd79d9f2d2870bb2248ba24e851b7064d3c3c61010),(268435465,537925894,4,0x5cb162850875e7271ee85270c5df1f7c59f0e0ecc9922268c9ebd7af478f1e1b7265c7858c1d3063e58751a342f322d2873a1448a9386c66d66d4dd1b24593974e187a913146a50a543d66d7dfc748151871e7d99b0c5999766489917064d3c3c61010),(268435465,538448134,4,0x5cb162850975e7c6ac18797461c5ba36e853e3ef8b3e1c4889a327af5ebd1e3c786bc5971e163074c18f961d6e5cb970e831ad5cb272e548ba241c78a127efc78e903053f658debd3a3a40adcb863e5a50e5628a9156247a30e2e84bbd79d9f2d2870bb2248ba24e851b7064d3c3c61010),(268435465,1610616982,5,0x43972e5cd5a3478a1342e58b0ecd19295aaca92d952927acb9c708d5c3c70612e0c8a706ab9f2a5981430804332e419926644d93a74e9dca8c0818aa51a952e488c8a162c3b3464a54a94284f5c90a8f55610c3a76e3242a38432e48547aab0861c7e722325cd38432e47aab9a70861d391192e69c21a78e3e35a977065c1a2444b157850c2020ac7885629589368c98b),(268435465,1610618902,5,0x10e3c7af5d2c8b151e14308084932216899c2978e1a7cb50a141e18284ae56b76952e1c28fc990a970e14354ad1a264c854b870a1aa568d127cd966049c1a4020c342944c90b952833245981030d4a112a3c350b162e3974967c7176cb5c70861cb478d1425a15685ad9f2864d59b76aa372cdca8a3ee0d097065814308043336419926644b93a74e9c0a162c57aeecf966a54d19293970e5029c1a302181036488a3269cba71e9c307),(268435465,1611141142,5,0x10e3c74b22440a96559b60458127069c192cc0a10302ac547850c202124c889102a5bb4c091f70694992cc0a1030a442b36ac5091b42e26b521589376559b562450eb73e7c856295891c34db73e5981270690087064c106a51a912a5c348b1628397495a95923650e2446d9f2864d54a94285b8fb8c90a8e15e3978d0cd4b9f7069c192444b157850c2020acd8856295891e2e5cb9702e58b13e7d74a55a161c35d9f3464a5655187166049c1a304140836284a3169cba71e9c307),(268435465,1610682502,4,0x1721cb972eddbad3970e0d48b3a247cd559ab4685a255c91323c509ad565496cd52050c268991548d573e54b332ecc933226c9d3a74ea31916e6ad1a895d3e961a5f4af9b08d0aac79f7068539126630e6c18b4d932158a323eddb9cb8725c92fa386a7d1be5c23832b1edcb2b147cd39322628d6a14a97244642b14ac49b464c598b162448872ebd6aacc8923ebed68a649c27da9b2649c36cd9324e13e39997168ac374b8b45613ebcd94b8e15e7c70d66499912e903240ad0b342a3dd9b26ac58a1268cbc3051008),(268435465,1611206662,4,0x1721c78e9030590ac52b123c5cb972ddaaad18b260c38fd922e4cda24e8d1b1426b559525b2a74689098a345461d5cf952c9cba70c9c28f462c398b162448875eb557fd949224e15e3978d1ee4d91247e5cf9ebcd94b8e17245d121c35d9f369c79748192056859a150eac58a1268cbc3051008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p34 : b34.all test = true := by decide +kernel
def b35 : List Entry := [(105,38550,8,0x1428508d16bc36ed193151a49947099766cd3d3af8f1c3e2cbb32635a951cd8b1424461d3a74e3548adda317065e1d7878e1f1a51a951cd8b172446853a3468352864a9724c685c657d17f7734c2946a61c7da972c72d1e74689352856c9d726489b1742846ab5afd953a499c70a51ae0d193ed4ebc3878ab32e39b16284a845ad56fdadf945acb0a61ce0c9a3ed8f3c3874b332e35a9528cc911a0cc933226d18b2661010),(105,136854,8,0x50a11ab4586de79f5e3c5b32635a952f62c4dbee59332694a9b2e35e1d7c7ce19b12efb968d4a9d2e2dd1b7c7ccbe386970f3c39b16284a356ad5a2c36f3cfaf1e2d9931ad4a97284a856a54a6df666c6dc3ae0e1a265ca4bbf7d9232674b8bb46dd1a254a5cd8b51a947870a9d9e345da3649f1a3eb879e1d3af5e7070d50a7562ad1a76b9526d8b94ab4e1ab166eb932ad8bb62848f8fa0d8a36247930e2c61010),(105,8394390,8,0x1428508d161b4657efb17264e9b7c78d1c9e7d78f16cc98d6a547362c50911a142353a3461b270685992a6e5deb76dc193e72dd9a2d4a9d3ee0c9a5c787a316ccd931cd8b14250e9dbb6c6a5c6a74b352855c1c7478f9ab6caa5c6c78ab62859c1c3ee0d393a64931a17195f9c9871f563cb1cb479d1a24d4a15b275c99362e8459776ddb7068f9cb76a9362c78fb8346569d1e8c5b33635a9528cc9132261010),(105,16782998,8,0x10e9d3a71aa456f3cfaf1e34a352a39b162e488d0a7468d06a50c952e4abc56f4a8362869b122c34bd0ad7da9d2cd4b926a50a91a3367466294ab62e58f4f1c36c9d22ecc9f563cd8b976edd0a119cd5665da953a39916284a84575599976c58f0d6254a332444d19a142355acb8f15665c7362c509508b5aaad3a599971ad4a94664889f1f419926644da3164d010),(105,134223510,8,0x50a142345af0dbcf3ebc78b2ecc98d6a547362c509118b56ad58d4a1b79e7d78f16499931cd8b172846855a34683324649972965c9922b479d1b368508d4eb2e3c4da971cd8b1425421d6bf7117f7734c29873834e0c9c3ed8f166a5c5b32649a94223e8506a50935227528d2a61010),(105,394902,8,0x50b161d4672d1a953af8f8e6c58f43764dd8b3668ccd9b15a953a3e74e8cd8b1e1f3070d9b163342cb07151eb06bc3cf0e8c38526cd9916e2e3cd4a151c747d469567261cd8f1d6c5cb144a546dbb68c98b9d3660db27475a3c6dc1a7064e281861010),(105,1181334,8,0x50874e332bf7ef5b6ed4a9938747cd9b15a953a3278d5e3cfd872dda953af8f997c70f1a1cd8b17b16195fbed8f1d6c5cb3b3e70cd89d7efb76a553163a5c73a3cecf9c7664d2b1e6c5cbbf7eddbaf1970e2ac8b1a3278ed68cb871eab1568d3b5ca963e3d18b666d997264a6cd8b3a63c387ab262cb8f0ea75ab3f3c4ab9626fcd9f6a5ca9d1f56eddb91a5bf373c5ae1e39b163c7ccce9d19b163c3e60e385e75ebd5ab4b746e78b2e48f9aaede94b462d99b34cc9132f2df9b9e2cf9e4c5a61c1cb479d4a546a81861010),(105,16909974,8,0x11ab56ad161b79e7d78f16cc98d6a54b942536a344a54a4c383570f5c30f0e9d3a2d0bf7ecdebcf4e1a3274dd386ac59bae4cfb62e4a9dfbed4e9bae7c9b52ed89142ab468f1941b146c48f261c59010),(105,537003670,8,0x50a11ab4586de79f5e3c5b32635a952f36c5872e8dbe3e68ccc383570f5c30f0e6c58a129d3a3506c51b122c787d6ad5a2b498706b52a5ca129b51a252a5261c1ab879e4c587281861010),(105,1073874582,8,0x50a11ae58b0d1a953464ecd9b15a953a3e60d39362b52a7560d5c3c60e6c58a129b362d0ad329af462de9f2764db8327130e2cd4b926a50a9d1f56ac66930e0e6c58b949d51a262c5261c1cb479d4a546a81861010),(105,9438870,8,0x50a10ec5bb3618b52af8f1c3a7cd5bb5619362cf4e9c3c7e2dc9cf23362c787cc1c72fbf8cd8b1e5838fad1e32e4646f2ec230ad1e39b163cb463d3ef4e1d1b366c6bf73d7fb738c270fb63c5970e1e3128d6a74a9a3362c4ebec5a953a39d1e767ce1ab136fb26c58f0d7275d9f38ecd19563cd8b664c9119b362d09d31e1c3d7af530a030809050c0109c48c5b8324dd1b3e6a8de7069e9f26e0c9c4c5971e1c49a912a747d5bb7674e8cf8b1e1f3071f3976e4e8d48301420240c280427123164db122c3e5cf16b878e3c7dc1c7069c9b324675ebd5a5ba373c5923e6a8d1a12d18b666dc1a24649cb628c98bb26dc99232df9b9e2cf9e4c5a61c1cb479d4a546a81861010),(105,17827478,8,0x43a74e9c68ade79f5e3c6b52a39b162e488cf9b362d0a6d4b926a44a9d183abd16f498bb3269b122c44ba52a368cd9d3a3314a55b172c7864f1c36c9d22ecc9f563cd8b976edd07316faf5c3ae0c3cccbbd385568d3a49d46bebd68db830eb32ef8e165c38f332444d198b5ab465c38f12ae59b972b1aad55a748a52adcb965e3869f1f419926644da3164d010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p35 : b35.all test = true := by decide +kernel
def b36 : List Entry := [(105,135267990,8,0x50a10e2b1ab19bcf3ebc78e6c58bd8aeddb162ef4f9a7a70e991b366c6bf72c22d7cfef84d24cfafef87d7f7738c268c9c3ed8f165c3878c4a35a9d6a5ca8b664c9119b362d0a73ad3a347ab262cb8f0e462c9b52e49a912a747d5ab0d8d2b8e0e5a3c49c1a322d9932e4675ebd5ab43664e78b2e48f9aaede8d06648cb3224cbc3ad69d1a24fcb939e2cf9e4c5a61c1cb479d4a546a81861010),(105,537921174,8,0x142843a71a2b79e7d78f1ad4a8e6c58bd8b0cafb63cd8b96767ce19b13afb16a553162e39d1e767ce3b326958f362d993244674e8d429dbb714301420240c28042713838358953e6665b7065f1f1ae0e1a462d99b26d8b916c48b1e1f5ab43654e2b79ebc79f70706b52a45d1b342d9932e4a6d5a3468332464997af4a1b79e7c5922f5999766489914a5661c1ab879e4c587281861010),(105,150996630,8,0x116ad5ab1a9436f3cfaf1e2c9332639b162e508cea8d13162930e0e5a3d68c3a366cd8d42843bf7117f7734c28bfbb9a6135ebfbb9a61f5fddcd309a3270fb63cd4b8b664c911a0d48b62450b2e1c3c650a0d4a126a44ea51a55010),(105,553649814,8,0x43a74e9c6a915bcf3ebc78d28d4a8e6c58b92233a746a1669b62e648b62458f0ca4ca8d922ecc9a2498b0e563cd8b971a8508b7ed3a347db1e665c6b52a508d06645b14245ab56acccb942498b2e3cb860e1f419926644da3164d010),(105,1610614422,8,0x50a142345af0dbcf3ebc78b2ecc98d6a547362c509119b16646a1421db706959b70645b326488b42858e50ad528352270b92a14eddb00c000408000c0401000302000300020c6e0e1f356d4e92671c2e0e1f7068ca316ccd936a5c93522513161c547d0ab468d06648c932e521b1a74ea4668e0e0e28d8b1724e4d991742b4eb76f7e516b2c2e0e1f356c400141000140010002800082000280831b8387dc1a328c58f4c3999b2cccb9466489914a546a81861010),(105,151126678,8,0x469d3940c1541b146c48f16ad5ab4586de79f5e3c5b32635a952e5094d97529344a5494a345261c9e7c58d5c3d70c5c28f262c39010),(105,1090650774,8,0x4b970e8569d2a2af767caad1a686261c5999728cc913363e9d38cca51a1cd8b17253a9324c5894a343958f368c98b9d1a1cd99157bd3ed4b953876ad56c5ca252ab4e8d26ac5961f365c3a159316665ca33244cdaa1730e0d5c3c7281829010),(105,151257750,8,0x469d3940c1542acd9b76ec33011202102221121c4f8d0b624cf99957410451105410045071232665f1f16f8d1c502878c4a35a9d2ad8b916c50f16ad5a2b4987160c1ad4a9729365d46894aca345261c9e7c58d5c3d70c5c28f262c39010),(105,553910934,8,0x11a74e5030550ab3a6cc86bdf1f26ac59c1e2a74bb32a1b12668c9ba68c9ab362c7a8143128d2ad8b916c50f16ad5a2b4987160c1ad4a9729365d46894aca345261c9e7c58d5c3d70c5c28f262c39010),(105,1610875542,8,0x142845b161a4e9d0c4405410411401507128fefdb384fb3364d50b1e2930e6c5cb1a333a7468762da2e58fef84f9ab653963fbe13e7b9635c61dfb65ae309f346599b665c9ab165878a9838e4e502960e5a3c60d6a54a119d2e5c3a15546fae58c3bf8a72c613f61ffb7d610203302111300121c47ce547ffe2985c1c767cd627ffe2985c1c767dc1a3294695665ca33224cd8fb76e9d3a9167af1e34a352a5c89f3336bd46894a949870bcf3e3558f368c9ca342d3161ca06281461010),(105,687866518,8,0x469d3940c1542cd06c50c916c48f16ad5ab45a2c61b79e7d78f16648b32635a952e5094d97529344a5494a345261c9e7c58d5c3d70c5c28f262c39010),(105,1224737430,8,0x45ab56ac6a50dbcf3ebc78b24cc98e6c58b94233aa344c58a4c383968f5a30e8d9b36350a10eedd33a49fdf098d54fef84d1f3374fe92734c27b5539a61346517f7734c28bfbb9a6135ebfbb9a61f5fddcd309a327ce352e2d993244683522d89145028b2e1c3c650a0d4a126a44ea51a55010),(105,1761607830,8,0x12e5c38d368556c5ca50ff944aeb0efca257584fffca2575877e512bac27ce7fca3935877e51c9ac27ffe51c9ac3bf28e4d613e70d7f4b2575877a592bac27ffa592bac3bd2c95d613e73fa59c9ac3bd2ce4d613ffd2ce4d61de96726b09f3868cb32e519922294a8d5030b2e1c4c78a9b362c6a14db17254113fff0cc28bfbf86613e89ffb9a6145fddcd309f3889fff866145fdfc3309f44ffdcd30a2feee6984f9c34c9fff866165fdfc3309f64ffdcd30b2feee6984f9c64fffc330b2fefe1984fb27fee698597f7734c27ce1a32d4b926a508965c38a8f19458a52a464991b368b14a548c9323558f148c98b9d2e1c5a1414e92e49c2a749724e13ee749724e173a4b92709f38a355724e151aab92709f71aab9270b8d55c9384f9c34a749338e153a499c709f73a499c70b9d24ce384f9c51aa99c70a8d54ce384fb8d54ce385c6aa671c27ce1a32ccb942565899225568d263e932464c94a342d3161ca06281425010),(32790,10729,9,0x1468d1890a7d6ae59b973eb870a64486342854990854a952893d85aa8cdb972ae0e1e30ecd9f5c3863428589909f4ed93766cfaa1c6854abf6afb93a6cbc4bf7dc9d3758bb62c5170c3cbcf8ea2c89b2206910a2465091)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p36 : b36.all test = true := by decide +kernel
def b37 : List Entry := [(32790,2147486185,9,0x51a3462429eb46ae1c2991218d0a1526427cd99128b420d0a94387615cb8e4e98485161c5c7892e14307291a65091),(32790,26857,8,0x41b366c5888b06342870842bee8f532ec89925428d3f3e74dd2a54a12a1468b13a952a445830e162b40a12b74981236c49b838e0d10314aa28442920ca060a312a498936240c91a3468c484a05322431a142a4c82122a4c89),(32790,76009,8,0x429512fdabf79b163a6cbdfbf5ebc1b0eb7d72c6130a4c896245a1c2a4ce9bac5db163cbcf94583074e895efdfbcdda15a644e1d365d79f28b060eaf7edd4ac52c1c3274bd7a7658997e748957e5cfba36e8c1e6459913344a7d2a57ad5a9ca061b3072d33ab3120c6870a117e74c3f367ab956e5cb13444951a3ea870a),(32790,534761,8,0x429512fdabf79b163a6cbdfbf5ddc1522589132d0e153a6eb176c58f2f3e5160c1d5275fbf7ef376855c183874d97bee8dd62e7979f1c906146459910344a7d2a512f54aedcb953cb0e0c6850b10444951a3ea870a),(32790,4204777,8,0x429512fdabf7ad3c3070e9b2f72d58b0a14896044c9036768d1a30548932549d022c0818b57ddd16840cd322cc9977874dbc3070f2f3e5160c1d4544f9d66a2428b0e3f3a65d1b7e5cf1f5838654a8e0e15a050c2112459136440d129f4a941a35db972aa4c896244990444951a3ea870a),(32790,33564905,8,0x429512fdabf79b163a6cbdfbeeebc1b0eb7d3186130c88096245a1c2a4ce9bac5db163cbcf945830751a93abdcbf4cd9cac78baf3e3920ca060a322c459136440d129f4a952aac48b4295cab72e58990444951a3ea870a),(32790,67119337,8,0x44990afdfb979b163a6cbdfbf5ebc1a2c882932258912a4ce9bac5db163cbcf925428751a53abdf6ecc99bac78baf3e3910aa0609342c45a156840e149f52a54a6c48b2255c9b72e58a90485161c3eb070c),(32790,2147494121,8,0x429512d5a5162c3438414991358bb62c78dd1a3460a91264a93a045810305160c1d46a4e508448e483281828c8b11644d910344a952a5120a812c488c6850b13208892a34a870a),(32790,2147551465,8,0x44993178e1b360ce9d6692224a8d197875e183c2978e223664d856a8a122a4c9a7879e1824a851d1ca46896859a1538527ac1cb068c),(32790,2148010217,8,0x44993178e1b4694e50844af1a3910a6e5e81824d0b116855a1038527ac1cb068c),(32790,2149583081,8,0x44993178e1b4a74d9b6a8a122c899a7879e183a2578d1c885126859a1038527ac1cb068c),(32790,2181040361,8,0x11264c5e386d1a53942112bc68e442a81824d0b116855a1038527ac1cb068c),(32790,2415921385,8,0x41931274e7d49a104448b2a347852f1c5160c1b4aa4d508852f1c3520ca060a312a498936240c919f362427b45a104244aa9324950a287560c1ca4689),(32790,26985,7,0x17efdfa3468c189521307536d84309874685322459e1c18d0a092a4c857af12a3120f0e0c6850b1585498907468533244d0892305c917224c9e3a6e0d1a345b9526428d1894aa5fbfb708379e14429c186468f1b7a74e126e586342854851855295fbe83db3bae14831c186870f1d766cd146e585322441b9526644dba549dc28965ebade7c2185d1e38c4a9d74606342828d16214c91bbb51890aa50eb12a4e95fbf6ea5628c8b1a3c7699b24c49b12065089225d79f),(32790,2147494249,7,0x13a74a8546a2428c8b11644d910746dd182468f0ca54a9556245a14ae55b972c4c84eacda951a966cbade7c2184e9b42258997060e116e54837265cb242832cd942444d3a7498902e46d9332e8dba3078d22242978e),(32790,92265,7,0x5fbf7ddd1834a144b0e140830f0e0c68505167d11e0c6850e322c48495a509ec47831a1438c4a8a2ccc9112709d127428d417245c893278e9b83468b72a4e8d2957efd47a71a943c7645f7275d1e18e4c1b34885126e58ad4997efd276699923c6e45f726de1e14e4c1d38906146e59b9526a44191326dd2770950a345a9923776a372d54a1d6254988bf7edd4a8f8e16aa50d1e3b4a942bee4eba3ce4c0a345a99236c4ab12665089225d79f),(32790,551017,7,0x5fbf7ddc27449d0a3505c917224c9e3a6e254a951b962a42c58a951b962a68cc16152f4a4428f3234559162426a42bb250893ac4c8a6448b312a4485fbef0f1b7874c2c107064cb97293e84a851a21589362c78ed1a305489325695284a851a2d40911baf5a153ae0c9030228dfbf7695624d0b193c6ea9d22d0ab4207120c285d79f),(32790,33581161,7,0x17efdf774a94288f60b0906140812c489578706342828b108346a3e6870a322c5591012cc8922709d127428d1e3a6e152a549b9626429528946a5fbeeb79f08614225c183a6df1e3845b9518d0a162152941bd75e9d3cd0e0962448146e59b9526a841a152adbb377aa5628799166e54988a37efd4ac519163c7699b22c89b2206910a245d79f),(32790,2147510377,7,0x1068d1a3599126852b966e5ca932162c51b6ecd93386a130a34adbb3669a1626d0a941546254baf4e9c64586342855913244254c89568b4205ca5d2a7240c154e9d16440b92b64cd393ae4d985220c899366cd8b11160c6850e108562a576854a322c71910747a997644c92a1468e9ba54a9425428d162752a5488b061c2c56814256dd9b624dc1c7068818114aa485088508483281828c4a92624d8903284491)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p37 : b37.all test = true := by decide +kernel
def b38 : List Entry := [(32790,2147559529,7,0x4e9d2a542a890a2c38c8b3226e8dba3048d083c32952ab568c166e4db93024c9d292674c88d0a1c3d7aebd3a7961c182108962648d72adcb962732a54a74ee367478eba306c8d726dcb962b59b5193ef6d70ce1d7e5bb6b09dcfe59cf70b93a6cca11245b956e4cb96ad529372654bbe2c7a4b833204983890a0c5420d22242978e),(32790,2148018281,7,0x4e9d2a542b365091136ccba36e8c123420f0ca54a25eb569db833204a8106cc1ca95db972b69db06246e9532f0e9b7860e1e18d0a162132830a951b4942258992ef8f1c2cc4a912126dba36664093090a0c5420d22242978e),(32790,2151688297,7,0x13a74a950a8d4485161c22c89b220e8dba3048d083c32952836ad3e60d0a1c3c6e64818a041812c48932132830a9250896264e312ac499121260d3a4c4817624dc9b22664093090a0c5420d22242978e),(32790,2181048425,7,0x13a74a950a8d4485191622c883226e8dba3048d083c32952a5558916852b956e5cb132132a54a94d891ae4db972c548506149b7bdb5c2185dedae10c277d6f3e10c2eb79f08613a6d0896254bbe3c5989322420d5a8e0817ba55e1d23204983890a0c5420d22242978e),(32790,2214602857,7,0x4e9d32644a34911268588b42ad083c3af0c143820f0aa952a536245912ae4db972c5484aa94a9576e5c9962ac294942258996254b3126464b83320498208890a5820e24283178e),(16777238,33620457,9,0x58b5691121511e147830f1cb9712141909d127428f383869091),(16777238,100663785,9,0x58a3468506850915267225cb952a429f3e9d726dcb9f16b46ce1eb870a6448b153c746518572e4c995f6d5d5d3c2eff5aede1365d9bf36fcb9f522d68f1c34f1d4831a1614c09136854a383841091),(16777238,369098985,8,0x41852e5ca9311daf3e5160ca65d9931a38d8f89366cc7abcfd52ed4a8e3a3e74e7cbcfd62ed8b1e1eb95adaecc99d3758bb62c7a79f5e3c70d2952a4f9d355bf36d4b9d3c7efdf7ad74f2f09e3b7f3b9e3dbc27b3b5d3dbc2eff99ede13c74dfbbf6f9784b57ddfbc278bf96dfbc2fcf1d595f77cf0bf3cfce9b3f7da9d6c79b9fa66cb8f624cb15485160e583460b2526252a53e74b5afceb32e6cf1fbf7d3b9e3ddc278edf7ab6cf3709ed6b6cf770b7afe7bb84f1d369efe9afe137b4f7f709e5bb4f7d70bf3c76bf96dfdc2fcf3f3a6cfdf666db1e6e7ea9d2e3d8952c4d1125438a28183550b144654289468cf9b2d73f3cccb9b3a7efdf4ed75e3f09e3b7d5adb78fc279dadb3cec2dedfbc7e13c74da7bfc73f87ded3df6c27aded3dfec2fcf1dad5f77fb0bf3cfce9b3f7d99b6a75b9fac78b8f6458a934244a28184872814a46a91625c10),(16777238,33622377,7,0x27b16afdebd6ad222428b0e3a6e23c28f061e397ee5ebd72e242830b0e3a6e13a24e851e7070d4cb971f9e3b56b369488512706ab932cf0f157874e24283178e5e34f8fb16ad22242a23c28f061e3972e24283213a24e851e7070d17),(16777238,268503401,7,0x9ec59bf6ecd942444933c7613a24e851b357ed5bb569112144cf1d82e48b9126dc1a3332ad5a925c994224b1d22d64a112c4cb126464bd333449d2a90a0c5e3978d3e3ec41b3668d16e5499d3626cd993522427429912664c616aa51a957e7c69d36844913506d5a44485393626d5a444853936844917068c97),(16777238,100665705,7,0x112e5ca952a42a7053ce1eb8709ae7c9b122299126e5cb152078ed4a94285f4feefd8efe1f476f7cf09b422510a1ec49ac1ab071f6e5c9112c55c107879e1d3832e5cb132627a30a0bb7f63a785d1dbbffc26c48a26c08b0245da16685679f5e3c70d2078ed1a53975d5e7d78d1e3910a24d0b116855a107879e1d3890614),(16777238,301992297,7,0x42b56a952a512ac14f387ae1c26b9f2ac488c6851b972c4c81e374afdfbf49b963a5c7db3e4dc107479d1b342ad5ab129da77e5e78d5e3cfb2263881e3746a4e5d5efbd6a54e975e7d78d1e3920c28c8b11644d9107479d1b3488512),(16777238,100729193,7,0x278972e4c994a141db57474f0ba3b7fd784da91626a916a54513ac49b161c34f1d2972e54a8dcb153c7521419126dfbef0f1b1af0e94bf7de1e36f0ea42830e51a94ae4e9ab50899e2c68e483299b3954ed63c48a372c45b956e4cf978972e4c98bc70d3c74a5cb952a4a8505eb5d1cbc2e8edff9e136c49919a2568d242e70a5c38b153c752141912fdf7878dbc3a52adfbef0f1b2af0ea42830e49992ae56aad5091ae4ca96485259b3934ece3c2862f1c2578d5e2cfc4b97264c5e386df3678e94b972a546e58adf3678ea4283225fbb7978e68586b42a6de1e7874a5fbaee95e58389372c2db932ab069b7879e1d485061cb946a5292844af1abc5a41848a372c45b956e4ce3f3cfcebf367cb8f),(16777238,2181103977,7,0x16215ab52a54d9af0e89583278d5e3c70b3c6c95ab54a955aaf0e916852b956e5cb133c6d112147215cb890a0c7479d1b2572e242831d1e746d11214e0e1a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p38 : b38.all test = true := by decide +kernel
def b39 : List Entry := [(16777238,101187945,7,0x9e25cb952a546e58a903c76fdf7878dbc3a7065cb96264c85076d5d1d7c2ecda91625811685453024d0b0e1a40f1d9b7efbc3c6c6bc3a7120c2952e5c7e78ecd9d4a8ae4428892684278b1cf0f0d7874e241851b966e54f978972e54a95214e5c3853224dcbbf3e58a903c76a54a142fd73edcb922258ab820f0f3c3a7065cb96264c5e386903c768d29d250895e3578b1c8851268588b42ad083c3cf0e9c4830a0f),(16777238,302514537,7,0x9ec42b56a944773e0d371a3bd85d1debbfc27589522a448d16b870c6850b1e362af548905f5a77b3788eae1c4776dff09d523459b442870960446156050f322c48852a14215f746ea9d6854514225a5dfbee8f1d16e8da21449c1035526cda332d3834fcf3f363882122744ada349812706882122a4589a306d3834fcf3f362485522746a41851b966e54f97b10ad5aa51272e1c31a147e7cb1e362a0d488d6f3e5c38f373e5e69d5a3461560504b022c8b12214a8508532fdfaa74baf3e3520c543950b6855d1e746c514225aa4e977efbd6a54e975e7d78d12bc58e4830a322ce8f3a36885127040d0f),(16777238,369099113,7,0x9e7cf892e5c15b54eb52a44d8aa345b95274615fbfb6ae8e9e13c76ff0f6c3b784f71aba3b785d1dbfebc278e9b6858530244da15208488928b060e1b067cd9af5a953a30752a4dcb13bf7ea5628d8b1e3b4cdb3264a942897efbbc523bd84f1dbf9f148ef613d9f148eb61a477aeff09e3a6d50e18c0a0a2cc09312ac49901a467c2a345b95274625fbfb55c0eee13c76ff0de63ab84f70de63bb8731ddb7fc278e9b64586302855913208489254287291a245d1a94a74d5a844cf163472418c08533754ed63c48a372c45b956e4cf979306552a542fdf78a6077709e3b7d8adb1cdc2798adb1ddc2d8eeebfe13c74da418c4a942c4e9bb36c4990444852f1c446d1a34284cbf7dd6091dec278edf6d82477b09e6d82473b0923bdb7f84f1d368850e48319162848a93a7099cb36289d3766d9132442553beb4e93966c52f1c3509113320d4a942fdf7ad7472f09e3b7d8b9e1dbc2798b5d1dbc2e8edff9e13c74da214c49922c56bb12ac49902356fab365669d1290a0c5e3978d172664aad55aa1235c9952c90a4b3734ece3c2862f1c2578d5e2cfc9832a9526e589db766d893208890a5e3888da345b95270a9dd7a75b95272cd8ab6ecdb2264884ab746f3e3cdcb222441b95272cd8a5e386a12226641a951b962b75e9d62558932046ede7c79b966e4cacd3a2521418bc72f1a2e8d4a5250895e3578b60409146e588b72adc9bf3cfcebf367cb8f),(16777238,2248147305,7,0x112e5ca952a536245912ae4db972c5481e3b52a50a09e57bbf639787d1dbdf3c26d089168850f624db97244560e2cb06957041e1e7874e0cb972c4c99460c24eedfd8e9e17476efaf09b2e29812124d8116859a159e2d78f1c3481e3b4694e5d250895e3578b1e3910a24d0b116855a107879e1d3890614),(16777238,369100905,7,0x27b13262f1c364d5bf7daa12278d959a744caad7efad3a6cb4e3c2960e1a90a0c2112642af5e0dfbeab750ef613c6efbadd439d84da7b763bd86a1dedbfc26cf1d12c4895277efbd6854e9b6c78b125428741af5e15fbef3748e6e13c6efeadd23bb84da7af63bb8691ddd7fc26cf1d14c8916277efbe6858f1b6a74aaf1c454891a520c2a952fdf7ad7473f09e3aecdb12658aa4284940a22a04ac1cb068c704044c9526c56aad9112ae4cacd3a5a71e2024554a94287bbf63bf87d1dbdf3c26c757ddfbc2fcd9e1fe5b7ef0bf3cfcd9d4429089224ab932c55c101090a0c5e3978d3e3ec4c9922444a37ef9af6c3b784f1bbe76ae8ede136edfd8e9e17476efff09b3c7511226848b42cd0a94142470d933eabd3b7efd325ed87770a214c8b123c75d9b6e4caa122384caacf8f5fbf4cad5d1dec2844b12a44f1d766db932c8890a58386a4283084499366bd6a54e891d056d53ad4a9152246949eb072c1a31c10116264c5e386c9bb7e9be5c399162479d9b6e4d0912b34e89957afad3aecdb726889169c7852c1c35214184224c85360bd6a5489da345b952684889ac79b1624a850e833a13e6c5891ea549b96268890a5e3aa9d6a548a91234a418552a372c55214766d99324a0511502560e583463820207d1a94ac4e5cbc78e442920c10c08533754ed63c48a372c45b956e4cf97)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p39 : b39.all test = true := by decide +kernel
def b40 : List Entry := [(16777238,2516582505,7,0x1624c991220d24fddff0eb61ec77afbb09eeeff875b0f63bd7dd84f1dceff875b0e63bd7dd84f677fc3ad8731debeec278e9b2e90a164449895624d50e5e3c88c14345ca95221514e5dfe8eae12eff475709e2c776fb70963bb7db84f1dceff47570e77fa3ab84f663bb7db8731ddbedc278e9b2ec8b242855913523578f243070b99322514fedfd8e9e1f6fec74f09e76fec74f0bb7f63a784f1df476efaf0fa3b77d784f3a3b77d785d1dbbebc278e9b2ed0b13685578f28386cfad78b2e3c3aad366dcb93966cacd3a3eadd2ab4ead1e35214194ed93566d58f168890a4244490830a5cb952578d1c6c7c49b3662f1c747ce9e3978f1a52a544feefd8e5e1f77ec72f09e777ec72f0bbbf639784f1df476f7cf0fa3b7be784f3a3b7be785d1dbdf3c278e9b1ec49b72e58aa428b072c1a3059293129524e9efe8e6e14f7f473709e4c7777d70a63bbbeb84f1d6f7f47370b7bfa39b84f363bbbeb85b1dddf5c278e9b1ec4ab72e589a224a871450306aa16288ca85128d14e9eff0e7614c77b7db09e4f7f873b0a63bdbed84f1d6f7f873b0b63bdbed84f37bfc39d85b1dedf6c278e9b1ec8b372e549a1225140c243940a523548b12e0808),(134217750,34081001,8,0x4499321415140c30204548924a850e1b4695aaedcbbb3e6910aa0609342c45a156840e14a952a4282a04b122299122c5482428b0e2c1cb068c),(134217750,2148010217,8,0x4499327c282a281860408a9124950a1e386d1a56942112ecc9a4429b97a0609342c45a156840e14a952a5785054096244532245cb152090a2c38bc7ac1cb068c),(134217750,100665577,8,0x449932141b73d78f3ecc991522492a14386d1a55dbce9b3c68e7e3df9d7e78f97664e81824d0b116855a103852a54a90a9c150249b122299122c5482428b0e2c1cb068c),(134217750,2181040361,8,0x11264c9f0a0db50e8c30206999322a4492542878e1b469576e5d993a0609342c45a156840e14a952a42a75db9726c488a6448b152090a2c38bc7ac1cb068c),(134217750,2248147177,8,0x44993214b9ebc78b522492a14386d1a55db97664e81824d0b116855a103852a54a90a9d76e5c9b122299122c5482428b0e2c1cb068c),(134217750,34081129,7,0x44a952a27bf7edc274299123478e8fae7db972c5484f949e6de6e59f9e12fce9714ecd1fbf7ef5b8352c383041a95233449a2c74bd6ab55f9d235ca967e5cfca84e891a9c28f0f583960d383264c4f7efdba50950a20e89362c68f1d2f3cfaf1e386d1a56abce5d7ea9d1e39d1e2eecf9a442a81824d0b116855a103890614),(134217750,2148010345,7,0x112a54a95db972c54827a95215bb4e0c19b2c24a11244ebb32e0c3a3c685322458854836ecb8306ad3094885123cecd3830e4e9912c48906e58a979376dd94244d15132af5a4448b4e3c29d9a33260b922666893a3d60e5834e0c99327af1e386d1a56aca112ecc9a442a81824d0b116855a103890614),(134217750,100665705,7,0x44a952a534f7db429cb870a3c747bb3e4d9126e5cb15213d3cd9d450916e5453f3c25f9d2eec99fb77efbc3c76ed4b0f0c103adca972756b356dc7cb2bee1c3e595f7098422510a6240911764cb3f3c55f9d7e5cf8f583960d383264c4f7efdba50a0a0f6dabb8587b6d5dc2604b122d0a8a20cc9362c4cf1d2f3cfaf1e386d1a55edce9b3c68e7e3df9d7e78f97664e81824d0b116855a103890614),(134217750,2181040489,7,0x10a95ab54a9556245a14ae55b972c40f18274e9d2a512e5c7478ed838e8c0c6850b102e45d93342addab52a0d1a8e1a1c28c8b15644199712cc88e3c609d1a9727575d350895e347d53a5da151c7120c28c8b116441d1e74619133488512),(134217750,101187945,7,0x9efdfb752a546e58a90a50a0ab13548b42a2885624d8b1488f0a3c187059e3b2e5d4b93a6d24449a101a38e241851b966e54509762df9e7e74f97b7320c2a952a5fbef0f1d6e5ce162b7aa312a799162090a1256288ab123178e5e345c9992ae56ab5ca963890a0a18bc7095e3578b7e79f9d7e5cf8f),(134217750,2181562729,7,0x112a54a95db972c5484f95360da4449e18227558914ecd0b9529d9a1726dd6a16083a30591129a74d09562e71e143d60e5834e0c9932dcb96a8509353c5af1e386d1a56a5a112ec59a442a81824d0b116855a103890614),(134217750,2248147305,7,0x44a952a5ba6c488bae4db972c5484f4f360d4b0f0c106a5489d9d0aa5878608362c48f2b1424bbb262e549b759b372e591129a7671e26245418552a71f2cafb870f9657dc262e1f757dc2f0c1eb47dfe5b0bc3cf0c1d6e5cb15b0c0c1024ac5115625d93163d60e5834e0c9932dcb969e8dcb86de3bdb613c62e1d78fabb84c20f6dabb8587b6d5dc260f1d444882122dcb372a5c509273c5af1e386d1a55edce5cbc78e442aa9dac78597664e81824d0b116855a103890614),(134217750,34089065,7,0x44a952a27bf7edc274299123478e8fae7db972c5484ab76ad3c3c60fd0ad7db5f60ef082c7e142248b72a74b8f2ce8f107461d9f348890a5839608383264c856e7af1e7ee5c7478eba30ecf9a24a850e114695a915e72ebf54e8f1ce8f17767c41a442a81824d0b116855a103890614)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p40 : b40.all test = true := by decide +kernel
def b41 : List Entry := [(134217750,67643497,7,0x44a952a27bf7edc29cb870a6448c9e3a3eb9f6e5cb15212aa52a1424b132844982258ab0a9250896264b312a464b83320498208890a5839608383264c8572e584f5d42912c48951f58bb62cecf993c768d182a44992b40898a30548932c08b22cd0a9024a850e11469485084488442a81824d0b116855a103890614),(134217750,2148018281,7,0x44a952a576e5cb15212addab4f0f183326830424483a3025d99348890a5839608383264c9f0addab5460a91255c916042b176c58f183366e3a3c75d187664d12542878e114695a90a1089766441a442a81824d0b116855a103890614),(134217750,100673641,7,0x44a952a534f7db429cb870a3c747bb3e4d9126e5cb15212aa52a5418912658ab0b74e9372c5cfb126460dfacd9b976254b1f7879e1d2320498208890a5839608383264c8572e5b4ef5411b543bd844b122547b32ec8b137e7cf1da3460a7bf7dd6301dec2c8b1e3a3dd9f665c4952740898af458112ec89b22cd0a9024a850e1146957b73a78e7e3df9d7e78f97664e81824d0b116855a103890614),(134217750,2181048425,7,0x10a95ab54a9556245a14ae55b972c40f18274e9d2a512e217fc3ad850bfe1d6c275058fbbec282c7ddf613a3d08962555085438e3a3ce8c0c6850b102e45d93342addab52a54f89460e03bdbed8701dedf6c2744956645810665d9167870a2c183c7083c609d1a97272e915d4211354e97685440f1c7120c28c8b116441d1e74619133488512),(134217750,2214602857,7,0x41a366cd1a3599126852b966e5ca903a609d3a7468c4b974e393ae4c0c6850a902e49d933226dd9b326152a8f5a1c28c4a96624199714cc9083a609d2a97245750885563c5da16107120c28c4a926241c9d72618933284491),(134217750,101189737,7,0x449932627bf7e942542885624d8b1e3a5e79f5e3c70d11469485084488442a81824d0b116855a103852a54a89efdf853970e14c891e3a3eb9f6e5cb1521265506084890444a41814b070958356083890a0c),(134217750,302516329,7,0x16e15ab52a54d9afce89583278d5e3c7083c6095ab54a955aafce916852b956e5cb103c61112147e15fbf7ea5ea3548b52a38a322cc881d2e3dd1e746095fbf7e65e93344ad1a5862a1ca841d2e3dd1e746111214ecf9a),(134217750,2181564521,7,0x11264c993d78f1c34451a56a44e5ca10895e3478e747841a442a81824d0b116855a103852a54a95db972c54849956a8566cc10916e54b96747881a444a41814b070958356083890a0c),(134217750,2416445545,7,0x16e0d9b3264c4a50950a2ce89302154bb52a5160c1a20e982366cd1a31213a14c890c6850a903a61091126a0dab48890a72608dab48890a726109112ecd19),(134217750,102762601,7,0x449932627bf7edd284a85106649b162678e979e7d78f1c34452992a448a29d997767d78f268489812386a899453dfbef0f1d1eccbbb3e4d0911ca4689a306fbb3ef0f3c3a249d022604221449a166840e14a95215cb96d3ce5c387b72e4df9f3c764c1b74db973ec49911b20498836e9b72e7d89322a04aa1cb068814c891621265506084890444a41814b070958356083890a0c),(134217750,2183137385,7,0x44993264f5e3c70d114addab4f0f18274644e5ca10895e3478e747843a304591334885126859a103852a54854abb72e4e9d3b971d1e3ae8c1722ec99a14c8916212655aa0c1091764c81a444a41814b070958356083890a0c),(134217750,2216691817,7,0x44993264f5e3c70d114a64a9ebc78e1aa265142454991ca4689a345c19274089810885126859a103852a548572e5860c48993c764c982c48991b20498930589132a04aa1cb068814c891621265506084890444a41814b070958356083890a0c),(134217750,369100905,7,0x27bf7edbd833264484ef040ef61758c077b098644191624a85141c2268c12c48957d0a64482f11c0eee1798c0777098624189522a449410b460a6448b2f1c3499e3b4e9ccad56511f2cafb870f9657dc26108910885312054b24283178e5e34911764df9e7e74f8fb7528c1853265fbe83db6aee161edb5770983c7578f1c36c28302120c14c890920cc8946e59b952746a529d3678d1c9065030c081228dcb116e55b937e79f9d7e3cf97),(134217750,2248149097,7,0x44993264f5e3c70d11469579d21728422578d1e207221554ed63c5d993a0609342c45a156840e14a952a536246b936e5cb1521265506084890444a41814b070958356083890a0c),(134217750,2449475689,7,0x10a95ab54a9556245a14ae55b972c40f18274e9d2a5124a17fc3ad850bfe1d6c2756e10bbec2b4e8f1a844b12aa873a3ca843a3031a142c40b91764cd0ab76ad4a95128c14f80ef6fb61c077b7db09d1ea46892acc8b020ccbb22c5160c1c20f182746a4e90b942112bc68f103920c28c8b116441d1e74619133488512),(134217750,2248155241,7,0x44a952a5ba6c488bae4db972c5484a936e8304244848304c4d3a74a9217fc3ad850bfe1d6c2747e10beec2f0e9ea2ff875b0bc3cf0e98563d0896254b102e45d93168890a5839608383264c856e5cba372e103bdbed84f1db9bb180e7613b80ef6fb61c077b7db09d3c619162ac88332e8488f124e7af1e2c92a1438451a55edce5cbc78e442aa9dac78597664e81824d0b116855a103890614)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p41 : b41.all test = true := by decide +kernel
def b42 : List Entry := [(134217750,2516582505,7,0x41b72e5c99312971bfa39b878dfd1cdc27b81dddf5c3c0eeefae13c770dfd1cdc386fe8e6e13d80eeefae1c07777d709e3a6150e6254b3120ccba2245160c1a2078a270a5499ebc78d1d1145030c08149d35f3d4ed4b952c74f54a847cb2bee122e795f709e23e5ad7709173d6bb84f1dc3e595f70e173cafb84f61f2d6bb870b9eb5dc278e986e5cb15b0c0c101e90a2c1cb068c104a4cc4f4a9217fc3ad8501debeec2790bfe1d6c280ef5f7613c758bfe1d6c2c0ef5f7613cc5ff0eb616077afbb09e3a618952c411124850b8c54386aa10ac78a764c591b72e54a8512891bfc39d8481dedf6c2788dfe1cec240ef6fb613c770dfe1cec380ef6fb613d86ff0e761c077b7db09e3a6148d6458ab220ccb94583090e103e64c889e8a077c6fb8507b637dc27903bed5dc283db6aee13c7583be37dc2c3db1bee13cc1df6aee161edb57709e3a61a1620dca975e3ca0e1b418242842418193e628183d48d543842224289d3a7468c49485fe8eae142ff475709e40776fb70a03bb7db84f1da2ff47570d17fa3ab84f503bb7db8681ddbedc278e98523472910ac7a214c8b0c6850a902e49d931684889),(24585,37110,8,0x50a1421ceaf5e9cd5225a9d367cad62ed8b1e54285b326509119b2e754a94285b47f6fc630b52ef4f9b464dc9974689112c56e147870f0b5028ea81261010),(24585,39030,7,0x53a74e050b16272a14e8f1c3535c9d5224c9476caf4e5028e3e3c58fb932e8d1810c081b2446050a14195ebd3950a3e70d563cd8b1424466ceb76dc1a337cdbf3e7940a3aa0498112245c7976edea6c08bb3669a163e65a15287169d5c78509a6c09302261008205d193),(24585,561270,7,0x4d972e4c9bcb8f3d3ef4e3d2a6441b1476eddbb3af56ad014086040a12355cb372e29f1e3e70aca8171e5dbcff17fb738c2c0930225dd9b34d0b1f6854a1cbae0e512ac08985c7880a5220cad3a2518b),(24585,39270,4,0x142850874ddb865398cd616495470892af4e8a2cf8f1c3ee4cba346ea549d79b9f74685363c70b549b75b9f72644b53a71b962a5c3b32660911874e9d3af5e75e6871d1a14d8f1f2d36eb438e4c896a74a9b2446853a34684d7225a9d3064a9b24c6edd9b3a83245fedce30b93669a1624e4c0a7c7849f3866a9d6a548970f42859b2b4e89af5eabd3a7cb5f9afd8d92571c2b85342cd0e1e127de9d2b7efba3c76d9f346599b304a85bb56971e147eed7af398d515b2c2b44b43829f1e3e58eddbad0e1f6a74a9a9ae4eb9126599b30cc911a0cc933225d1872651010),(24585,561510,4,0x1428506376ecd9cca1ab175c3b72e59d1a14f8f093e72a5e70e8d1e7a7cb3d3874acd7275c8932609119b76eb438561ddbb3af50a0fd17fb738c25c9117061d9b34d0b0a7c78f9cbd76c526448c3e34dcb9f3cd0e342c543a916644c9a2c48d8bcd0b5c3c61a1c2a8c38bbd62857aef8b07aa5c89ab860f3d3ef4e3d2a656893a51010),(24585,626790,4,0x1364c99122f2e3cf4fbd38f4a98146459dbb76ecebd5ab436e1d50b2e48d542cd0a0a7c78f9c2b2a1debd7aad568508d72adcb9f385ae3cbaff17fb738c38bfdb9c61248bfdb9c6145fedce309222d0b17766cfb42a50e5e70729167448c1a5c7838a522ccad3a25008),(24585,39990,6,0x5ebd7a6d6ad02843aefc00000002301000000000000040c800031a9326ca87664c8a83021810284a1dd6e56d99666c9a70e5c4bd3a7ce1a8742850817ed3f53545acb0a812d4ab83875c19347d99b1060a11bd7ad5a9b76a302855c1912f4e9b307ce523442ad06440ab322d8a12bb7af5066469106448e1a3adcfb72a5c9a60e5971e),(24585,562230,6,0x17af5e9af2850810d8d9adf49c470a72e6caa9321d48b10488dd86fd3970ea45bb3680419685481480e082810604bd3a7ce1a87364d0b362c50a0d8a123868d91bd7acb17a548bb367cd516245e953861010117af3d3e69e9c7a54c9dbefeea932dca973eacdad3a245a60e5971e),(24585,627750,4,0x13a349bb76ebe3e70ad6accaa51badcf912af8e1a2e4aed1bb5993e3449a973e44ad6b775a1536f8f976449f1a3850cad3a2518b0f62eb893544ff2f31c28c3b624e4d9772445ad12f4a99b850ebe3e61f1c7c68b1e877af5e9b76cd9acfe87127d1c25c9242860895526559b12f4e9f386931616983ae3c19008),(24585,1074303030,6,0x4a9522440bab4eb838a4c903024d0ba142832af5da319aa44997a74e1f0f365c3b1752711df6c27ce29321cda91625a9d2a6ab176c58a12232e6dbb5658bd2a4491fa34285c7870a122ac6a504bf6fc630b52ef4f922cd4a3d385489ba9528501011440105444141c4d4bba36f4f922258adc28e0e1aa970a3838f4a99461ce8b5024c20202170a),(24585,1074303270,4,0x1428506376ecd9d6d58bb46dd1a150dfb2a9c49f4709a4c58bab362d3075c283093e72a4e70e8d0a4c18b3d3874acd7275c8932609119d0eb32a12efbf3eb4e89746c8ba306895dbb766d0a0c917fb738c269c9b24468327068939226049f38668d0a171e1c3048cd5227685064e8d1824d48b73e54bddb16285096b44b936f4f92aa5c89a3370c1d6871a152c1e6c78d468362466a916854b17461d51a566ceab122c5240c51010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p42 : b42.all test = true := by decide +kernel
def b43 : List Entry := [(24585,1074368550,4,0x4e9b264c8a9572f315d6c38ffd2e961248c3aa34acd977245e9f2d70a3d38f4a98322cec3bb76ed6acd0a12ae59b973e70ad87976d560544414110104411c4e489736c89342c7da152872ed1bb71fb52e50f912af2ebfc5fedce30e2ff6e7184922ff6e718517fb738c2488b42c5cfb42a50e5da2e4895767cd9abb76ad52022210113102211c4c89342ce0d39365ca1f3944ab92260cad3a1d58b122a54a9122eddbb65fa3a64e358527d1db4c2491872e98b242844f9c2aa4cab36b4e9812685ae1419008),(24585,1611239430,4,0x1363ceab558d8a94844c08484080888471373ee4d922c69e1c7260c97235ab5ba2c8454105041011104713c38e4c1a2266f9b6e7cb926cd6c58947df4130b93668cdbb46dd1a30449573edcbd43858ad7ad55fb27468d91247ec58b37c0c8884844040884713a247cdb12270d58b57c1511050440411047139227cdb224731fd7f14c38bfdf8a613f8febb9c61c5fedce309f398febf8a61c5fefc5309fc7f5dce30e2ff6e7184f9c248febf8a6145fefc5309f47f5dce30a2ff6e7184f9c47f5fc530a2ff7e2984fa3faee718517fb738c27ce12237dd9f3668cdcb6ec9adb628c2c891f376c011105045441104711f746dd1234c48db0022212113102211c4c891f7069c9b7244c9c305ec58a554440105041151104713f3e45b17746c91a3370c34385ac51b1584400848408c8884713f3e49a97726cd113370c3438d0b15288c58a0f2a5488f1716985d5c38aafb4c613f938d2eae1c5c6957f09f39b24c2eae1c557d26309f4b6d17570e2abfb6984f9c25cae8b4c6147be5a6309fc9c697470e4e35df384f9cd92617470ec931df384ff2ba3b69851ef9db4c27ce122290a262c54ba30ea4cab3660d0b5c2830993264488f1b16585d6c392cfb2c613f8b8caeb61c5c6567f09f39d2e932c614bbe996309fc5c6574b0e2e33df584f9c25aa2c2eb61c967d16309f475d175b0e4b3fae984f9cd57491630ea8b1df584ff4ba5ae9851efad74c27ce122290a252a58ba30ea8d2b369031814645ad1215008),(2105353,537002678,6,0x269d3664cab0db93562cbb4287040f153e7ceab01a105020a372e28f8b5a3c650aad8b906c51b123c5a6c3912ebd5b542cb8326101034b8f142cccbb3246c42e14bcf935e2c7cb9102d5fa68c99fb26dc1934c091030b042e3c2d68f5c2860e),(2105353,537004598,6,0x10ebd7ab1e84098a062f1cd0e0830d08363cd890f287cb4fa952b265c3999b3ccc91c20d4a0f6e7db962e4e6d5af5e9b6247cb232651397189c787),(2105353,537004838,4,0x156a54a1421b70ecc9982470b17af5d1930ed0b352e51010),(2105353,537527078,4,0x156a54a1426c39cbc7363cd832f3e2d3871eb06182470b17af5e6a418bc79f0ed0b352e51010),(2105353,537922102,6,0x43af5eac7a10265a7069f1e38a062f1cc4c8830c483336cc90f227cb4fa09ad484020d2e143968c666c83324cc88f6e7db962e4e6d5af5e9d3813940a4c39b1e10c081b247cb232645397189c787),(2105353,538444342,6,0x10e7cf9b1e440b5dd4d799615871c19766cd302440c2c10b8f2e14d48b72c5c61f1d5e64c9c99b16566cf2b147042d18d48975e7d78e1e2e6d59f3e5ae147c7231645397189c787),(2105353,537985702,4,0x13664c91221d7acb8f3324cc8978c597065e7c9ab166051c1c3e7cf9d3ac58734dd12228c9ab3668cdc30785240cb0e1f16b072d1e31008),(2105353,537922342,4,0x4d993a74378aa857ad938577ce12c7d997626599b22e891a304d387141a72a8d5d3975e7c3be2c68543af5df1f2d4a83322699926c5999b6e7cb934e1c31e390ebd1a0cc9196645b962ebcf935e1c70f9f3eace9d615507448d19b860f0a481961c22dcb9f0eb072d1e31010),(2105353,538444582,4,0x13664e9d0d387562c5069d0d5574e5df1634bcf87562c543af4a835226ab126c5959b2ebcf8b4e1c31e390d78b5e1c70f9f3d18b0eb072d1e31010),(2105353,537987622,4,0x4d9932448875eb2e3cb833336cc93322dcb175e7c9af0e6051c1c3e7cfab3a758554d193746cd19b860f0a481961c22dcb9f0eb072d1e31008),(2105353,538509862,4,0x13664c91221af0eac598147070f9f3d18b0eb072d1e31008),(2105353,537925926,4,0x1568d1a0cc919265e1d7af4e9cdb161e3a3c70d5930e4c895e3cd923e583d0af5e3c7b4a8565e54d31872abe71ac2732bbc298c393855df613829f1e34b44a61c3c31f2c8c3b132ccd9866489b52e45010),(2105353,538448166,4,0x1568d0a0ca1cdbcbc7363cd832f3e3d48916dc396973ef5e7070b3a3c8c3a9123e50eb67c5ba36e851a3048c97af5e3c786bc58f0c7cb4f9f2e5cbb16283a2470d5930e4c9b1424f8eaf2e5c9a0a9d1a24e4c1936296894c18b2f3ebc70f462c3b52e45010),(2105353,545788198,4,0x50a952850bd3a72a562c78a3f1e1af163e3071d0e7de5e7c7a61c2d3070d3eddb0031000153660011c4ac5230ed832912645df363df1f7c38f4b9d3800c400045598014712b12bcfb8328c38f0d2870b746dd0a7478d182470b11a34285e657a5cb74284db16e8d9f343ae1e6871a163048cb52251010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p43 : b43.all test = true := by decide +kernel
def b44 : List Entry := [(2105353,545331238,4,0x5587367ce9caab3a24f8b1a3c28fd6ad5193e3470f128c58709932242aa6e891a726cc0a32b44af3ebc70f9b3ea5ead39fba362891aa4c893e3478e262c7d30e129c7860f267cf8efea3e3898b1e0c7c7230eb4789626599b6648991bd7af568f35fd1766519336243af1e48f9a1d62c48914e3a30eb47db3ee8d9374485093466e183c9033438d0b352251008),(268443657,537923766,6,0x10e5cb96b478a13424cf9f2eb5ca39dd62b0b832e0d182cb8f0a3e3968f12804352accb906649991364e9d3a75535ebd7203810c08183e687563cd8b152e488cd563d589368c98b),(268443657,537925686,6,0x10e3c991220382060519b962c50a0cc9113464f5ebd7979f2c39c1a7065e1e30808085a247d0b162e4f72b44d12ad8b0f7c7cf193569c1a7878c2010ccd9066499912e4e6d3a74ee58b0808083d64c39326c911464d397129c787),(268443657,538447926,6,0x10e7cf9b1ee40bd6958a60498116e54b3834a4c905020c3e3c5c49f1d7a45ab299f16326959b522443c30ac51e5e7d78e1e2e6cf9f2e5dcbc98b3a346171e3628f8e462d397129c787),(268443657,537924006,4,0x172c58a1421d3ab344ab65d9c2ac52f1cbcf8f5226b066c58a97746c5b3264889a327af5e8c983161d261db972d68f147c989a36e9d3633674a1cac5095e3ca97247c8a3262e8499aac78bb2248ba24e851b7064d3c3c61010),(268443657,537989286,4,0x4d932642b146458f9f3e5cb8772f464c18b3a3461f1e266c51f1d2272ebf69fd3634d23aa7d1c248a91464d3165264b9a3eacd861cf0f1856285ad1e25008),(268443657,537925926,4,0x172c58a1421d7ab3d38f2a5df1f7c59f0e0ecc9922268c9ebd7af4d8f183a60c2578f3e58751a342f322d2873a1448a9386c69d3746c952bd29d0a1c49b962e543d66d7dff7aa2b6587bdd55b2c256ed515b2c376eaad9612a296894c391871e7d99b0c5999766489917064d3c3c61010),(268443657,538448166,4,0x172c58a1427cbaede3560c54ba30ea448b746dd0a1ef8fbe2cf87122268c9ebd7af4d8f183a60c2578f3e58749b72e5ad1e28f899f3e52a1438fdebcbcf965e387a30e2e8499aac78bb2248ba24e851b7064d3c3c61010),(268443657,537991206,4,0x5cb1624489eb47be3ef8b3e1c2849a327af5ebd363c60e983095e3cf961d267cf8f1e1e4755af78687c9d7bc2299924c599916e5599b265c31f1d6e9d37ec5b952e4889fa6e8959226d1930eb47897064d3c3c61008),(268443657,538513446,4,0x1364c990ac519163e1cf9f2e5dcbd193062ce8d187c78d8a3e383c89cbafda7f56bdaefe1abbc557f0956353e8f7ce12a46ad7b5dfc35778aafe12ac6a7d1ef9c2548924c591872ea4c9a3eacd861cf0f1856285ad1e25008),(268443657,553654326,6,0x438f5eba65e38f95b942057b4e86d51c9ac2a870ab664d33367da151045a106c48a48af410106c49a142af8fbe342270a5c38f165a247d04d6af5692ea8d7b19ac2d0a8a5a3c4db3250f9ab4b853e347875ab4d8f0aa468b2010ccd9066499912e4e6d3a74ecb9326c911464d397129c787),(268443657,554176566,6,0x10e7cf9b1ee5e80e981220a442a14a4cab3669b1628f8f17127c75e909adda6c48cbe345959b10ac4bc28ac51e5e7d78e1e2e6cf9f2e5dc817ab3024693166854828105171e3628f8e462d397129c787),(268443657,553652646,4,0x172a54a1421db9eac79b7c7df1a7c385b326488962a7af5ebd36b56a2cc9d5225c9240c2578f3e687342cd0abc3c51010),(268443657,553717926,4,0x4d932642b146458f9f3e5cb8772f342cecd3322ecc947c7899b147c75bb74e9d39d718b42a5073e3c5c9113e69193526559b56285ad1e25008),(268443657,554176806,4,0x172a54a1427c7b72950a368c5876c5db061ef8fbe34f87122258a9ebd7af4d8f5ab51968c5bb3666a912e483a40c2578f3e687342cd0abc3c51010),(268443657,553719846,4,0x5ca95ab35875e9b27468d9f0ecc991241a1d6653d38f7c38d124e19b9f0f3e4ad1344cb322ccd8f6e7d187265caca5429f1a7c38b1ebd7af4d8f5ab53a2ecc9b464ea912e483a40c2578f3e687342cd0abc3c51008),(268443657,554242086,4,0x4d932642b146458f873e7cb9772f567448d342c903147c78d8a3e383cf9f1e3dab890a1a7c78b863e39187526559b56285ad1e25008),(268443657,1611141174,6,0x439f3e6c79102d3024e0d2932c0a1030a442b36ac517127c7484d62c5072e9b122250c9aa94285b7069c192444abc28610102cacd88562579f562978e1e2e6cf9f2dfc0b962c3b3464a5660518127068c262c414083628f8e462d397129c787),(268443657,1610682534,4,0x4d932642b146458f9f3e5cb8762b556a54b332ef0a3324e8d332261d99266c51f1d22ddba74dfb19cb870db24fa38523aa7d1c2383372c54b92227cd2326a4cab36f0a1856285ad1e25008),(268443657,1611141414,4,0x50a9528508f1e1db1011000115e60011c468404400044f980047138346558a562578e566d79f165c7cf972d53a346c52d128c58fae7db978c383c7876c0001100000000000000000000088000319a1011000113660051c4e0d19566d5895e7d58a4c3858f4c1db170c488962a62c58a142bd7972dfad1e284a316ecd9f0ed0b552ed0a922268cbc3051010),(268443657,1610684454,4,0x5c9b2642a871ea62b4dfe5859922d44ab322ccd975c1979f26bc38e70685191f3e7c78f0ea262cdca932e18f8ea74e9d97264d92235aa4f64b9d0a3439b9f2a4a7b73f187164e18ba3261d68f1262c5891223d7a74dd1b2554897464c3a40cb47b42cd0a8a1268cbc3051008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p44 : b44.all test = true := by decide +kernel
def b45 : List Entry := [(268443657,1611206694,4,0x1364c990ac519163e1cf9f2e5dcacc9d1a2462c587668cbc30523164c18d8a3e383c89f3d73fa969912abbc557f0d5de2abf84954fa3df386a7d1ef9c24889a2a98b170c7c7230ea4cab36f0a1856285ad1e25008),(268443657,538022022,4,0x1364c99122f5e8c903161ce0d3c3c6051916161cbb16edaabd193062c39e1e3e64c5cb15b1fd7caec344ab3225dd127c7df169c19f0e327af5eacfd411004045401114713322dcab8325c31f1d48b3a24e8f18342aab52accbb324cc89b2722d5ba74dfb1bcb923aa7d1c2187372c54b92227d1935264d2b36f0f1856285ad0a25008),(268443657,538023942,4,0x4d8f1e2c3bd62c516244c9a7861992666cf373edcb132a5c353a74ec5930e4c9b2446f5ebd72b2e74289183e68758b1229d374488ba36f8fbe1c28d197860f5eb76df1a337cd9e6e7db958c38b270c5d1930e264c890aaf5e8f0db932e943a40c7cb0e7069e1e3028cad1215008),(268443657,538546182,4,0x1363c78b0e45abd7aaef155fc35778aafe12553e8f7ce1a9f47be7092227c7526c48b29326959b7878c2b142ca970d2e54a90b9d1e8c58c1a1c6ee58b15b1fd7caec28febe576123465284caec244aba365dd127c7df167c38d193caaf462c3ab522ce891a7878c0a95793169c785261c9cb86462c3899326448bd7af5a7f33e96b8e1aa452952e8c3a40c4959b3e5873834f0f1814645ad1215008),(268443657,1611239430,4,0x1363c78b0ee5bb4c891f1bfc575708dde2abf84f8dfe2bab846ef155fc27c90dff2ba38467d1ef9c27c6ff95d1c233e8f7ce13e488d5fe2bab86aef155fc27eaff15d5c35778aafe13e4aaff95d1c353e8f7ce13f57fcae8e1a9f47be709f244471ab749b1234dcf96526559b5628c24282ca970d2e52e1c6ee55ab518b933187162e46b5664e8d1724d953a344ab9f6e5e30e2c54c58b15eb557ee4d91247d7cae68ac3de57345613ebddb14961eeed8a4b09f24be5734561ef2b9a2b09f5eed8a4b0f776c52584f9222bcd91cd61ee6c8e6b09f5ce4a6db0f672536d84f925e6c8e6b0f736473584fae72536d87b3929b6c27c9111d7dd9f365da166854d197860a0a95385261c9cb86462c3899326448a91caff25d6c257792cfe13e57fd2e96129f4bbeb09f2457f92eb612bbc967f09f2bfe974b094fa5df584f922337f92eb619bbc967f09f9bfe974b0ccfa5df584f929bfc975b0cdde4b3f84fcdff4ba58667d2efac27c9111c5d2062c94aa30eacdb83490a1814645ad1215008),(2415919113,1610649750,5,0x40a162c50a17eab52a5dd9b2444d192952a50a17e5da2a2b258570eb46485470da2a3d5584706479a564b0ae1dd0c9734e147aab9a708e0c3519316a04b832a0538346da972444b157850c08b962c489b22fd3175c5a2b0e4735ae384726176cb5c708e0c8c5b42cc09136045a152eecd8a1a24d19296ead395254d66ca89eb2e71c2383166048689148c5932ac08bf2e6dc1a70658143080410),(2415919113,1610651670,5,0x43bf5ebc7b9424c85451aaf59611c286a99449cb738e11ca89eb2e71c23850d128043024419917669d9930d0a062c54dd4b341ca5b4ea30a735ae384726176cb5c708e0c8040a34c090d1240cbc30cc8946e59b95666cb93bf5ebd3a772575cdab258528d4041409706445a14e8d18685230e2444b15464cda72e9c307),(2415919113,1611173910,5,0x43bf5ebc7b922850b46485470da2a3d5584774325cd3851eaae69c238692228080856295897669d9930d0a062c54da59122054b6e0d383259814206055bb365c18226a4991122054b6e0d2932598142061488562848da172db834e0c9820d4a3522dcb157e6cb8bbf5ee55a8c08113102c587668c886841e18291871697264dcb08083b3451418322054d1294695462cda72e9c307),(2415919113,1611239430,4,0x1723c78756a45636a7261c28cd234d890d2c4644e934400008ea40001316713224a8d1132b468e156f1b49b86c295a4dc361248da4dc36146d26e1b092238da49d5614ad24eab09246d24eab0a3692755849111d89b2dc36148d96e1b09244d96e1b0a26cb70d84911c4d94eab0a46ca755849226ca7558513653aac24888e1a6a8b9226558a12dcb157e6c5970d225c95a34d8a972970e3756ad46e58b91ad7d53a351871b2cdcbc51a54509ab7e4a972644c51a6caa72e1918b0f1e1d4916e93a246b2b8ab45c295c55a2e1248dc55a2e146e2ad170922391d35a2e148e9ad1709244e9ad170a274d68b849111d95c51b4e14ae28da709246e28da70a37146d384911c8e98da70a474c6d38492274c6d38513a6369c24888e1ae0d191536552000045c900002a39c4c48a93248d2e1cac50d125ab4665666a51a24d5132d488e24dcb157e6c597ad7db4ab429d1a251871b2c9cb874818298b162448bf0ed68a649c3b149324e1256a24b4561b4a491270922391cd324e14a6d9927092b4e691270da89336d849111d8b26b4561c4a49937092365d5a2b0ec5252eb84911c4e699370e2c9b36d849647352eb84d9b6975c24888e1a903240ad0b342a1d58b2eecd8a1268cbc3051008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p45 : b45.all test = true := by decide +kernel
def b46 : List Entry := [(2415919113,1619007510,5,0x43bf3e7c7b1424542bac8537096c4628d570946abd6584b1515532396149c2589e71386c249cb738e12c56a14293d6584b12315ce3849eb2e71c258a8a12c092010419917850c3b34ecc861c34da593224407040c0a336285872c489a2866a50a0cc9112cf0a1840404159a264488d01b3024c0a102c62706156ecd9706089a926442d12bc70d7e6c793bf3d740b962c3b3464a526049c1a304295c6480814506092a34205462c3a9d1a3718146060c902572a302062a942294a8d464cda71e9c307),(2415919113,1619529750,5,0x43bf3e7c7b122a54a1411eaae69c2488962a8080856295897850c3b34ecc861c34dc84b62c5072d4894326aa50a16dc1a70649112cf0a184040a88562978e562578d566c78bbf3e7cb5d02a58b0ecd1960618112894a905022316142470d462cda71e9c307),(2415919113,1619529990,4,0x50a9528508f3eddb7068ca316fcd8f8a3630e0f1e1db00004400000000000000000000220000c668404400044d9801471383465589562930e5e3559b163d3070d0e7db1011000115660031c468000088000000000000000000011000031b83465206562978e566d5891e9468b4a1c2922258a98b162850bf1e5cbb4a491270af1cbc68a128c5874819a164815a151eecd922268cbc3051010),(2415919113,1619073030,4,0x5c8f1e1dbb32644e5c3850d22a6ab52b539565b86c25691666488ce14bc70d126a42a5c385556a55c9112e0d197e6c98f0d7e4ad1b45a95b2444ce5c39d0a353568d7225c1a326eddb7068cbf363efcfab513162314a8d4c38da71e191930f1e1dbb3264566c5999214348a95a3449a90aaa36e969ad170922d44ad66c5999222bc68e153568d12e0d197e6c98fbf3eb544a549462c3928d369c7874818298b162448bf1e9d3b4a49127092228c9af1cbc68748192056859a151eecd8a1268cbc3051008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p46 : b46.all test = true := by decide +kernel
def data := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39 ++ b40 ++ b41 ++ b42 ++ b43 ++ b44 ++ b45 ++ b46
theorem combine {a b : List Entry} (x : a.all test = true) (y : b.all test = true) :
    (a ++ b).all test = true := by rw [List.all_append,x,y]; rfl
set_option maxHeartbeats 20000000 in
theorem ok : data.all test = true := combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (p0) p1) p2) p3) p4) p5) p6) p7) p8) p9) p10) p11) p12) p13) p14) p15) p16) p17) p18) p19) p20) p21) p22) p23) p24) p25) p26) p27) p28) p29) p30) p31) p32) p33) p34) p35) p36) p37) p38) p39) p40) p41) p42) p43) p44) p45) p46
end Cert26

namespace Cert26
open Q6TwoAxis.Pair26
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem tables : data.map (fun e => (e.1,e.2.1)) = labels26 ∧
    labels26.all (fun a => decide (a.1 < 2^32 ∧ a.2 < 2^32 ∧ a.1 &&& a.2 = 0)) := by decide +kernel
theorem get (d h : Nat) (lab : (d,h) ∈ labels26) :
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

theorem graph (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25) (hx : ordered u x)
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

theorem massPair (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25) (hx : ordered u x)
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
theorem reject (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25) (hx : ordered u x)
    (D H : Nat) (lab : (D,H) ∈ labels26) (G : N ≃ W)
    (hG : ∀ i j, near i j = true ↔ edge (G i) (G j))
    (hm : ∀ i, occupancy D H i = mass x (G i)) : False := by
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
    have zero := Cert26.sound v S g.bd one g.degree g.reject 28 _ _ code
      (Cert26.up fit g.bd i (i+32) ha hb)
    exact Nat.zero_ne_one (zero.symm.trans (eq_of_beq proof))

theorem closed (cap : ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False)
    (u v : Nat) (huv : u+v=26) (hu : 14 ≤ u ∧ u ≤ 25)
    (a : Fin (u+1) → Word) (b : Fin (v+1) → Word)
    (ha : segment u a) (hb : segment v b)
    (sep : ∀ i j, a i ≠ b j ∧ ¬edge6 (a i) (b j)) : False := by
  obtain ⟨z,hz⟩ := glue u v huv a b ha hb sep
  obtain ⟨x,hx,lo,hi,_,bal⟩ := minimumBalanced u z hu hz cap
  obtain ⟨D,H,lab,G,hG,hm⟩ := cover u x hu hx lo hi bal
  exact reject u x hu hx D H lab G hG hm
end Q6TwoAxis.Pair26
end

open Q6TwoAxis
theorem Q6TwoAxis.Pair26.from_cap (h : SnakeInBox.LongestSnakeInTheBox 5 ≤ 13) :
    ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False := by
  intro z inj rel
  have := FiveWordBridge.from_graph h 14 z ⟨inj,rel⟩
  omega

open private OMA.R_SnakeInBox_snake_small_dimensions_R1.hi5 from OMAReductions.R_SnakeInBox_snake_small_dimensions_R1

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1.H1 := by
  intro u v total range
  rintro ⟨a,b,_,ha,hb,sep⟩
  exact Pair26.closed (Pair26.from_cap OMA.R_SnakeInBox_snake_small_dimensions_R1.hi5) u v total
    (by omega) a b ha hb sep
