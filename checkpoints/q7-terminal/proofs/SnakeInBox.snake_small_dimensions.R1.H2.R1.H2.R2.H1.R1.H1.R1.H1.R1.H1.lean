import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib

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
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1.H1 := by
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
open private OMA.R_SnakeInBox_snake_small_dimensions_R1.hi5 from OMAReductions.R_SnakeInBox_snake_small_dimensions_R1

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1.H1 :=
  FiveWordBridge.low OMA.R_SnakeInBox_snake_small_dimensions_R1.hi5
