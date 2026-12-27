import Transfer
import Z333556Exclusion
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
namespace Q7.Orbit333556
open SnakeCut SnakeOneCrossing SnakePairPacking Cert333556
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 31, 39, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


theorem setDonor (u : List Nat) (same : ∀ x, x ∈ u ↔ x ∈ [0, 31, 39, 56]) (B : Nat → Prop) : Batch.Excluded u B := by
  intro p a b c d e len ord sh hb hc hd _ eq
  have he : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 31, 39, 56] := by subst u; exact same
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet p a b c d e len ord sh hb hc hd he).2
  exact refutes (assign p) (linkRoots (h.model cut))
end Q7.Orbit333556

#print axioms Q7.Orbit333556.setDonor
namespace New333556
theorem row0_7_57_62 (B : Nat → Prop) : Batch.Excluded [0, 7, 57, 62] B := by
  have same : ∀ x : Nat, x ∈ [0, 56, 39, 31] ↔ x ∈ [0, 31, 39, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; first | rfl | omega
  let p : Fin 6 → Fin 6 := fun i => ([3, 4, 5, 1, 2, 0] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([5, 3, 4, 0, 1, 2] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _ (Q7.Orbit333556.setDonor [0, 56, 39, 31] same B)
  decide +revert
#print axioms row0_7_57_62
theorem row0_7_59_60 (B : Nat → Prop) : Batch.Excluded [0, 7, 59, 60] B := by
  have same : ∀ x : Nat, x ∈ [0, 56, 31, 39] ↔ x ∈ [0, 31, 39, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; first | rfl | omega
  let p : Fin 6 → Fin 6 := fun i => ([3, 4, 5, 0, 1, 2] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([3, 4, 5, 0, 1, 2] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _ (Q7.Orbit333556.setDonor [0, 56, 31, 39] same B)
  decide +revert
#print axioms row0_7_59_60
theorem row0_15_49_62 (B : Nat → Prop) : Batch.Excluded [0, 15, 49, 62] B := by
  have same : ∀ x : Nat, x ∈ [0, 39, 56, 31] ↔ x ∈ [0, 31, 39, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; first | rfl | omega
  let p : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 4, 5, 0] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([5, 0, 1, 2, 3, 4] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _ (Q7.Orbit333556.setDonor [0, 39, 56, 31] same B)
  decide +revert
#print axioms row0_15_49_62
theorem row0_15_55_56 (B : Nat → Prop) : Batch.Excluded [0, 15, 55, 56] B := by
  have same : ∀ x : Nat, x ∈ [0, 39, 31, 56] ↔ x ∈ [0, 31, 39, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; first | rfl | omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _ (Q7.Orbit333556.setDonor [0, 39, 31, 56] same B)
  decide +revert
#print axioms row0_15_55_56
theorem row0_31_35_60 (B : Nat → Prop) : Batch.Excluded [0, 31, 35, 60] B := by
  have same : ∀ x : Nat, x ∈ [0, 31, 56, 39] ↔ x ∈ [0, 31, 39, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; first | rfl | omega
  let p : Fin 6 → Fin 6 := fun i => ([2, 3, 4, 0, 1, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([3, 4, 0, 1, 2, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _ (Q7.Orbit333556.setDonor [0, 31, 56, 39] same B)
  decide +revert
#print axioms row0_31_35_60
theorem row0_31_39_56 (B : Nat → Prop) : Batch.Excluded [0, 31, 39, 56] B := by
  have same : ∀ x : Nat, x ∈ [0, 31, 39, 56] ↔ x ∈ [0, 31, 39, 56] := fun _ => Iff.rfl
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _ (Q7.Orbit333556.setDonor [0, 31, 39, 56] same B)
  decide +revert
#print axioms row0_31_39_56
