import Transfer
namespace Census
open SnakeCut SnakeForestOrbit SnakePairPacking SnakeCross45Parallel SnakeJointNormal
  Q7.Orbit012347 Batch SnakeOneCrossing
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def rows : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, k => (List.range 8).flatMap fun i =>
      if k ≤ i then (rows n i).map (i :: ·) else []

theorem listed (l : List Nat) (k : Nat) (hp : l.Pairwise (· ≤ ·))
    (hl : ∀ i ∈ l, k ≤ i) (hu : ∀ i ∈ l, i < 8) : l ∈ rows l.length k := by
  induction l generalizing k with
  | nil => exact List.mem_cons_self
  | cons i l ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp hp
    rw [List.length_cons,rows,List.mem_flatMap]
    refine ⟨i,List.mem_range.mpr (hu i (by simp)),?_⟩
    rw [if_pos (hl i (by simp))]
    exact List.mem_map.mpr ⟨l,ih i h2 h1 (fun j hj => hu j (by simp [hj])),rfl⟩

def value (l : List Nat) (n : Nat) := (BitVec.ofBoolListLE (l.map (·.testBit n))).toNat
def readRow (l : List Nat) := [0,value l 0,value l 1,value l 2]
def digit (a b c : Bool) := a.toNat + 2*b.toNat + 4*c.toNat

theorem normal (u v x y : Word 6) :
    ∃ f : Word 6 → Word 6, Isometry f ∧
      [pack (f u),pack (f v),pack (f x),pack (f y)] ∈ (rows 6 0).map readRow := by
  let key := fun i => digit (v i ^^ u i) (x i ^^ u i) (y i ^^ u i)
  let le := fun i j => decide (key i ≤ key j)
  let l := (List.finRange 6).mergeSort le
  have perm : l.Perm (List.finRange 6) := List.mergeSort_perm _ _
  have len : l.length = 6 := by rw [perm.length_eq,List.length_finRange]
  have nd := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp
    (perm.symm.nodup (List.nodup_finRange 6)))
  let q : Fin 6 → Fin 6 := fun i => l[i.val]'(by omega)
  have inj : Function.Injective q := by
    intro i j h
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
    · exact (nd _ _ (by omega) (by omega) lt h).elim
    · exact eq
    · exact (nd _ _ (by omega) (by omega) gt h.symm).elim
  have sur : Function.Surjective q := by
    intro i
    obtain ⟨j,hj,eq⟩ := List.getElem_of_mem (perm.mem_iff.mpr (List.mem_finRange i))
    exact ⟨⟨j,by omega⟩,eq⟩
  let f := move q (pack (permute q u))
  have applyf (w : Word 6) (i : Fin 6) : f w i = (w (q i) ^^ u (q i)) := by
    simp [f,move,decode_packed,translate,permute]
  let r := List.ofFn (fun i => key (q i))
  have sorted : l.Pairwise (fun i j => le i j = true) :=
    List.pairwise_mergeSort (le:=le) (by simp [le]; intros; omega) (by simp [le]; intros; omega) _
  have hp : r.Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj ij
    simp only [r,List.length_ofFn] at hi hj
    simp only [r,List.getElem_ofFn]
    exact of_decide_eq_true (List.pairwise_iff_getElem.mp sorted i j (by omega) (by omega) ij)
  have mem := listed r 0 hp (by simp) (by
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    have aux : ∀ a b c, digit a b c < 8 := by decide
    exact aux _ _ _)
  rw [show r.length = 6 from List.length_ofFn] at mem
  refine ⟨f,move_iso _ _ inj sur,List.mem_map.mpr ⟨r,mem,?_⟩⟩
  have z : f u = fun _ => false := by funext i; simp [applyf]
  have bits : ∀ a b c, (digit a b c).testBit 0 = a ∧
      (digit a b c).testBit 1 = b ∧ (digit a b c).testBit 2 = c := by decide
  have e0 : r.map (·.testBit 0) = List.ofFn (f v) := by
    rw [List.map_ofFn]; congr 1; funext i; rw [applyf]; exact (bits _ _ _).1
  have e1 : r.map (·.testBit 1) = List.ofFn (f x) := by
    rw [List.map_ofFn]; congr 1; funext i; rw [applyf]; exact (bits _ _ _).2.1
  have e2 : r.map (·.testBit 2) = List.ofFn (f y) := by
    rw [List.map_ofFn]; congr 1; funext i; rw [applyf]; exact (bits _ _ _).2.2
  unfold readRow value
  rw [e0,e1,e2,z]
  rfl

theorem independent (f : Word 6 → Word 6) (iso : Isometry f) (u v : Word 6) :
    IndependentPorts (pack u) (pack v) → IndependentPorts (pack (f u)) (pack (f v)) := by
  simp only [IndependentPorts,ne_eq,pack_injective.eq_iff,iso.1.eq_iff,
    Bool.eq_false_iff,packAdj,iso.2,imp_self]
