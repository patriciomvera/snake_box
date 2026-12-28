import Lean

/- Translate the first port to zero and permute the six projected coordinates.
   The triangle becomes [0,40,48]. Normalize a fourth distinct port by
   the stabilizer of that triple. H1 collects the fourth ports used in the
   existing 6-crossing groups. H2 keeps the other forms explicitly.
   The run lengths, crossing order along the path and both layers are
   preserved by each coordinate change. -/
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 40 → has 48 → ∀ n ∈ [7, 9, 11, 25, 33], has n → False

def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 40 → has 48 → ∀ n ∈ [3, 15, 24, 27, 31, 35, 39], has n → False

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1
theorem physicalCore : ∃ P : (Fin 52 → Bool × Fin 64) → List Nat → List Nat → Prop,
    P = (fun z w d => (Function.Injective z∧
 (∀ i j, ((z i).1=(z j).1∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val))∨
 ((z i).1≠(z j).1∧ (z i).2=(z j).2)↔i.val+1=j.val∨ j.val+1=i.val)∧
 (z 0).1=(z 51).1∧ w.Nodup∧ d.Nodup∧ w.length=46∧ d.length=6∧
 (∀ x,x ∈ w↔∃ i,(z i).2.val=x)∧
 (∀ x,x ∈ d↔∃ i j : Fin 52,i.val+1=j.val∧ (z i).2.val=x∧ (z j).2.val=x∧ (z i).1≠(z j).1)∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y))≤2)∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9))) := ⟨_,rfl⟩
theorem donorSet : ∃ t : Array (List Nat), t = #[[0, 12, 48, 7],[0, 12, 48, 21],[0, 40, 48, 7, 11, 13],[0, 40, 48, 7, 11, 19],[0, 40, 48, 7, 11, 24],[0, 40, 48, 7, 11, 31],[0, 40, 48, 7, 11, 33],[0, 40, 48, 7, 11, 35],[0, 40, 48, 7, 11, 36],[0, 40, 48, 7, 11, 47],[0, 40, 48, 7, 24, 31],[0, 40, 48, 7, 24, 59],[0, 40, 48, 7, 25, 31],[0, 40, 48, 7, 25, 33],[0, 40, 48, 7, 25, 34],[0, 40, 48, 7, 31, 33],[0, 40, 48, 7, 31, 47],[0, 40, 48, 7, 31, 59],[0, 40, 48, 7, 33, 34],[0, 40, 48, 7, 33, 38],[0, 40, 48, 7, 33, 62],[0, 40, 48, 7, 35, 37],[0, 40, 48, 7, 47, 55],[0, 40, 48, 9, 17, 24],[0, 40, 48, 9, 17, 57],[0, 40, 48, 9, 24, 55],[0, 40, 48, 9, 31, 55],[0, 40, 48, 11, 13, 14],[0, 40, 48, 11, 13, 24],[0, 40, 48, 11, 13, 31],[0, 40, 48, 11, 13, 33],[0, 40, 48, 11, 19, 24],[0, 40, 48, 11, 19, 25],[0, 40, 48, 11, 19, 33],[0, 40, 48, 11, 19, 35],[0, 40, 48, 11, 19, 59],[0, 40, 48, 11, 21, 24],[0, 40, 48, 11, 21, 31],[0, 40, 48, 11, 21, 33],[0, 40, 48, 11, 25, 26],[0, 40, 48, 11, 25, 33],[0, 40, 48, 11, 28, 31],[0, 40, 48, 11, 31, 33],[0, 40, 48, 11, 33, 34],[0, 40, 48, 11, 33, 38],[0, 40, 48, 25, 26, 28],[0, 40, 48, 25, 31, 33],[0, 40, 48, 25, 33, 38],[0, 40, 48, 33, 31, 34],[0, 40, 48, 33, 31, 38],[0, 40, 48, 33, 34, 36]] := ⟨_,rfl⟩
def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 40 → has 48 → ∀ n ∈ [7, 9, 11, 25, 33], has n → ∃ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Classical.choose physicalCore) z w d ∧ ∃ j : Fin 51, ((Classical.choose donorSet)[j.val]?.getD []) ⊆ d
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Classical.choose physicalCore) z w d → (∃ j : Fin 51, ((Classical.choose donorSet)[j.val]?.getD []) ⊆ d) → False
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro geo excluded s q inj adj a b c d e f g sum hb hc hd he hf shape has p0 p40 p48 n hn pn
  obtain ⟨z,w,d,hz,hit⟩ := geo s q inj adj a b c d e f g sum hb hc hd he hf shape p0 p40 p48 n hn pn
  exact excluded z w d hz hit
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
theorem samePorts (d s : List Nat) (hd : d.Nodup) (hs : s.Nodup)
    (dl : d.length = 6) (sl : s.length = 6) (sub : s⊆d) : d.Perm s := by
  apply (List.perm_ext_iff_of_nodup hd hs).mpr
  intro x
  refine ⟨?_,fun h=>sub h⟩
  intro hx
  apply Classical.byContradiction
  intro no
  have t := (List.nodup_cons.mpr ⟨no,hs⟩).length_le_of_subset
    (show x::s ⊆ d from fun y hy => by
      rcases List.mem_cons.mp hy with rfl | m
      · exact hx
      · exact sub m)
  simp [dl,sl] at t
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.physicalCore) z w d → ∀ j : Fin 51, 0≤j.val → j.val<2 → ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet)[j.val]?.getD []) ⊆ d → False
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.physicalCore) z w d → ∀ j : Fin 51, 2≤j.val → j.val<27 → ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet)[j.val]?.getD []) ⊆ d → False
def H3 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.physicalCore) z w d → ∀ j : Fin 51, 27≤j.val → j.val<48 → ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet)[j.val]?.getD []) ⊆ d → False
def H4 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z∧
 (∀ i j, ((z i).1=(z j).1∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val))∨
 ((z i).1≠(z j).1∧ (z i).2=(z j).2)↔i.val+1=j.val∨ j.val+1=i.val)∧
 (z 0).1=(z 51).1∧ w.Nodup∧ d.Nodup∧ w.length=46∧ d.length=6∧
 (∀ x,x ∈ w↔∃ i,(z i).2.val=x)∧
 (∀ x,x ∈ d↔∃ i j : Fin 52,i.val+1=j.val∧ (z i).2.val=x∧ (z j).2.val=x∧ (z i).1≠(z j).1)∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y))≤2)∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9)∧
 ([0,40,48,33] : List Nat) ⊆ d∧ (∃ q ∈ ([(31,34),(31,38),(34,36)] : List (Nat × Nat)), d.Perm ([0,40,48,33]++[q.1,q.2]))) → False
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro a b c g z w d hp ex
  obtain ⟨j,hj⟩ := ex
  by_cases j0 : j.val < 2
  · exact a z w d hp j (by omega) j0 hj
  by_cases j1 : j.val < 27
  · exact b z w d hp j (by omega) j1 hj
  by_cases j2 : j.val < 48
  · exact c z w d hp j (by omega) j2 hj
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.physicalCore] at hp
  rcases hp with ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap⟩
  have cases : j.val=48 ∨ j.val=49 ∨ j.val=50 := by omega
  rcases cases with e|e|e
  · have eq : ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet)[48]?.getD []) = ([0,40,48,33,31,34] : List Nat) := by
      rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet]
      decide +kernel
    have sub : ([0,40,48,33,31,34] : List Nat) ⊆ d := by
      rw [e,eq] at hj
      exact hj
    have hroot : ([0,40,48,33] : List Nat) ⊆ d := fun x hx => sub ((by decide : ([0,40,48,33] : List Nat) ⊆ [0,40,48,33,31,34]) hx)
    have perm : d.Perm [0,40,48,33,31,34] := samePorts d _ dn (by decide) dl rfl sub
    exact g z w d ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap,hroot,⟨(31,34),by decide,perm⟩⟩
  · have eq : ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet)[49]?.getD []) = ([0,40,48,33,31,38] : List Nat) := by
      rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet]
      decide +kernel
    have sub : ([0,40,48,33,31,38] : List Nat) ⊆ d := by
      rw [e,eq] at hj
      exact hj
    have hroot : ([0,40,48,33] : List Nat) ⊆ d := fun x hx => sub ((by decide : ([0,40,48,33] : List Nat) ⊆ [0,40,48,33,31,38]) hx)
    have perm : d.Perm [0,40,48,33,31,38] := samePorts d _ dn (by decide) dl rfl sub
    exact g z w d ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap,hroot,⟨(31,38),by decide,perm⟩⟩
  · have eq : ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet)[50]?.getD []) = ([0,40,48,33,34,36] : List Nat) := by
      rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.donorSet]
      decide +kernel
    have sub : ([0,40,48,33,34,36] : List Nat) ⊆ d := by
      rw [e,eq] at hj
      exact hj
    have hroot : ([0,40,48,33] : List Nat) ⊆ d := fun x hx => sub ((by decide : ([0,40,48,33] : List Nat) ⊆ [0,40,48,33,34,36]) hx)
    have perm : d.Perm [0,40,48,33,34,36] := samePorts d _ dn (by decide) dl rfl sub
    exact g z w d ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap,hroot,⟨(34,36),by decide,perm⟩⟩
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
#print axioms OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.main
