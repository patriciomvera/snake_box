import Spec
import Scene
import LitM108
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
open Q6TwoAxis
theorem Q6TwoAxis.Pair26.from_cap (h : SnakeInBox.LongestSnakeInTheBox 5 ≤ 13) :
    ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False := by
  intro z inj rel
  have := FiveWordBridge.from_graph h 14 z ⟨inj,rel⟩
  omega
open Q6TwoAxis Q6TwoAxis.Pair26 Cert26.L
private def target2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (a b c : Nat), a+b+c = 49 → b = 26 → a ≤ c →
    ¬ ∃ (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
        (r : Fin (c+1) → Fin 6 → Bool),
      (∀ k, m 0 k = false) ∧
      (∀ i j : Fin (b+1), i.val+1 = j.val → i.val ≤ 2 →
        ∀ k : Fin 6, (m i k ≠ m j k ↔ k.val = i.val)) ∧
      ord a l ∧ ord b m ∧ ord c r ∧
      (∀ i j, l i = m j ↔ i.val = a ∧ j.val = 0) ∧
      (∀ j k, m j = r k ↔ j.val = b ∧ k.val = 0) ∧
      (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k))

theorem middle26 (hc : SnakeInBox.LongestSnakeInTheBox 5 ≤ 13) : target2 := by
  intro a b c sum hb ha
  subst b
  rintro ⟨l,m,r,_,_,hl,hm,hr,lm,mr,sep⟩
  have hz : ordered 27 m := by
    refine ⟨hm.1,fun i j => ?_⟩
    change edge6 _ _ ↔ _
    rw [show edge6 (m i) (m j) ↔ _ from hm.2 i j]
    unfold Pair26.seq
    omega
  have el (i j) : edge6 (l i) (l j) ↔ i.val+1 = j.val ∨ j.val+1 = i.val := hl.2 i j
  have er (i j) : edge6 (r i) (r j) ↔ i.val+1 = j.val ∨ j.val+1 = i.val := hr.2 i j
  let z := fun i : Fin 25 => if h : i.val ≤ a then l ⟨i.val,by omega⟩ else r ⟨i.val-(a+1),by omega⟩
  have both (i j : Fin 25) : (z i = z j → i = j) ∧ (edge6 (z i) (z j) ↔ along a i j) := by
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
  refine scene (from_cap hc) a (by omega) m hz z (fun {i j} => (both i j).1) (fun i j => (both i j).2) ?_ stop25
  intro i j
  unfold z touch
  split
  · rw [eq_comm,lm]; dsimp; omega
  · rw [mr]; dsimp; omega
#print axioms middle26
