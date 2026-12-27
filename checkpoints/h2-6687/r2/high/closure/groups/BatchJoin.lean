module
public import BatchBase
import CheckedJoins
import FiveJoin
import Subsets

private theorem changeEq (b : Bool) (l : List Bool) :
    Chunks.changes b l = SnakeCut.changes b l := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih => simp only [Chunks.changes, SnakeCut.changes, ih]

private theorem equiv (r xs : List Nat) :
    Chunks.done r xs ↔ Higher.Fifth.Done r xs := by
  have h : Chunks.count = Higher.crossings := by
    funext p
    exact changeEq _ _
  unfold Chunks.done Chunks.ban
  rw [h]
  rfl

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
private theorem joined
    (h1231 : Chunks.done [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60])
    (h1221 : Chunks.done [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60])
    (h127 : Chunks.done [0, 12, 48, 7] [11, 19, 20])
    (h409 : Chunks.done [0, 40, 48, 9] [17, 24])
    (h40331 : Chunks.done [0, 40, 48, 33] [34])
    (h40332 : Chunks.done [0, 40, 48, 33] [7, 11])
    (h40333 : Chunks.done [0, 40, 48, 33] [25, 38])
    (h40334 : Chunks.done [0, 40, 48, 33] [31])
    (h40251 : Chunks.done [0, 40, 48, 25] [11, 26, 31])
    (h40252 : Chunks.done [0, 40, 48, 25] [7, 14, 35, 38])
    (h40351 : Chunks.done [0, 40, 48, 35] [24])
    (h40352 : Chunks.done [0, 40, 48, 35] [7, 11, 37])
    (h40353 : Chunks.done [0, 40, 48, 35] [13, 31])
    (h40111 : Chunks.done [0, 40, 48, 11] [7, 13, 19, 31])
    (h40112 : Chunks.done [0, 40, 48, 11] [21, 55])
    (h407 : Chunks.done [0, 40, 48, 7] [24, 31, 47])
    : ¬ SnakeAllCrossings.CaseWitness 5 :=
  Higher.fiveOfGroups
    ((equiv _ _).mp h1231)
    ((equiv _ _).mp h1221)
    ((equiv _ _).mp h127)
    ((equiv _ _).mp h409)
    (Higher.Fifth.combine4033 ((equiv _ _).mp h40331) ((equiv _ _).mp h40332) ((equiv _ _).mp h40333) ((equiv _ _).mp h40334))
    (Higher.Fifth.combine4025 ((equiv _ _).mp h40251) ((equiv _ _).mp h40252))
    (Higher.Fifth.combine4035 ((equiv _ _).mp h40351) ((equiv _ _).mp h40352) ((equiv _ _).mp h40353))
    (Higher.Fifth.combine4011 ((equiv _ _).mp h40111) ((equiv _ _).mp h40112))
    ((equiv _ _).mp h407)

public theorem apply_fiveTriangle
    (h1231 : Chunks.done [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60])
    (h1221 : Chunks.done [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60])
    (h127 : Chunks.done [0, 12, 48, 7] [11, 19, 20])
    (h409 : Chunks.done [0, 40, 48, 9] [17, 24])
    (h40331 : Chunks.done [0, 40, 48, 33] [34])
    (h40332 : Chunks.done [0, 40, 48, 33] [7, 11])
    (h40333 : Chunks.done [0, 40, 48, 33] [25, 38])
    (h40334 : Chunks.done [0, 40, 48, 33] [31])
    (h40251 : Chunks.done [0, 40, 48, 25] [11, 26, 31])
    (h40252 : Chunks.done [0, 40, 48, 25] [7, 14, 35, 38])
    (h40351 : Chunks.done [0, 40, 48, 35] [24])
    (h40352 : Chunks.done [0, 40, 48, 35] [7, 11, 37])
    (h40353 : Chunks.done [0, 40, 48, 35] [13, 31])
    (h40111 : Chunks.done [0, 40, 48, 11] [7, 13, 19, 31])
    (h40112 : Chunks.done [0, 40, 48, 11] [21, 55])
    (h407 : Chunks.done [0, 40, 48, 7] [24, 31, 47])
    : (
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  let fork := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ v ≠ w
  triangle → False) :=
  (ofFive (joined h1231 h1221 h127 h409 h40331 h40332 h40333 h40334 h40251 h40252 h40351 h40352 h40353 h40111 h40112 h407)).1
#print axioms apply_fiveTriangle

public theorem apply_fiveFork
    (h1231 : Chunks.done [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60])
    (h1221 : Chunks.done [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60])
    (h127 : Chunks.done [0, 12, 48, 7] [11, 19, 20])
    (h409 : Chunks.done [0, 40, 48, 9] [17, 24])
    (h40331 : Chunks.done [0, 40, 48, 33] [34])
    (h40332 : Chunks.done [0, 40, 48, 33] [7, 11])
    (h40333 : Chunks.done [0, 40, 48, 33] [25, 38])
    (h40334 : Chunks.done [0, 40, 48, 33] [31])
    (h40251 : Chunks.done [0, 40, 48, 25] [11, 26, 31])
    (h40252 : Chunks.done [0, 40, 48, 25] [7, 14, 35, 38])
    (h40351 : Chunks.done [0, 40, 48, 35] [24])
    (h40352 : Chunks.done [0, 40, 48, 35] [7, 11, 37])
    (h40353 : Chunks.done [0, 40, 48, 35] [13, 31])
    (h40111 : Chunks.done [0, 40, 48, 11] [7, 13, 19, 31])
    (h40112 : Chunks.done [0, 40, 48, 11] [21, 55])
    (h407 : Chunks.done [0, 40, 48, 7] [24, 31, 47])
    : (
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  let fork := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ v ≠ w
  ¬triangle ∧ fork → False) :=
  (ofFive (joined h1231 h1221 h127 h409 h40331 h40332 h40333 h40334 h40251 h40252 h40351 h40352 h40353 h40111 h40112 h407)).2
#print axioms apply_fiveFork
