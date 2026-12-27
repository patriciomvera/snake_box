
import Residual
import ApiSix

/- Historical application audit only: ApiSix is a sealed local compiled donor.
   Not an OMA public source-only submission.  The following H1/H2 bodies are
   copied verbatim from the pinned C6.H2 reduction (see source-manifest.json). -/
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → ∀ n ∈ [7, 21], has n → False

def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → ∀ n ∈ [3, 15, 23, 29, 31, 60, 61, 63], has n → False

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

private theorem fixedFork (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool)
    (h0 : ∃ i j, s i ≠ s j ∧ q i = (fun k : Fin 6 => (0 : Nat).testBit k.val) ∧ q j = (fun k : Fin 6 => (0 : Nat).testBit k.val))
    (h12 : ∃ i j, s i ≠ s j ∧ q i = (fun k : Fin 6 => (12 : Nat).testBit k.val) ∧ q j = (fun k : Fin 6 => (12 : Nat).testBit k.val))
    (h48 : ∃ i j, s i ≠ s j ∧ q i = (fun k : Fin 6 => (48 : Nat).testBit k.val) ∧ q j = (fun k : Fin 6 => (48 : Nat).testBit k.val)) :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  ∃ u v w, port u ∧ port v ∧ port w ∧ near u v ∧ near u w ∧ v ≠ w := by
  refine ⟨(fun k : Fin 6 => (0 : Nat).testBit k.val),
    (fun k : Fin 6 => (12 : Nat).testBit k.val),
    (fun k : Fin 6 => (48 : Nat).testBit k.val), h0,h12,h48,?_,?_,?_⟩
  · refine ⟨?_, (fun k : Fin 6 => (4 : Nat).testBit k.val), ⟨2,by decide,by decide⟩, ⟨3,by decide,by decide⟩⟩
    intro h
    exact (by decide : (0 : Nat).testBit 2 ≠ (12 : Nat).testBit 2) (congrFun h 2)
  · refine ⟨?_, (fun k : Fin 6 => (16 : Nat).testBit k.val), ⟨4,by decide,by decide⟩, ⟨5,by decide,by decide⟩⟩
    intro h
    exact (by decide : (0 : Nat).testBit 4 ≠ (48 : Nat).testBit 4) (congrFun h 4)
  · intro h
    exact (by decide : (12 : Nat).testBit 2 ≠ (48 : Nat).testBit 2) (congrFun h 2)

theorem c6H1 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro s q inj rel a b c d e f g total b2 c2 d2 e2 f2 shape nt h0 h12 h48 n hn pn
  exact sixFork s q inj rel a b c d e f g total b2 c2 d2 e2 f2 shape ⟨nt,fixedFork s q h0 h12 h48⟩

theorem c6H2 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro s q inj rel a b c d e f g total b2 c2 d2 e2 f2 shape nt h0 h12 h48 n hn pn
  exact sixFork s q inj rel a b c d e f g total b2 c2 d2 e2 f2 shape ⟨nt,fixedFork s q h0 h12 h48⟩

#oma_guard proof c6H1 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1
#oma_guard proof c6H2 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H2
#print axioms c6H1
#print axioms c6H2

