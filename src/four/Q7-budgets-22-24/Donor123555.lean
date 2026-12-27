import Transfer
import Z123555Exclusion
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
namespace Q7.Orbit123555
open SnakeCut SnakeOneCrossing SnakePairPacking Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


theorem setDonor (u : List Nat) (same : ∀ x, x ∈ u ↔ x ∈ [0, 61, 6, 56]) (B : Nat → Prop) : Batch.Excluded u B := by
  intro p a b c d e len ord sh hb hc hd _ eq
  have he : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 61, 6, 56] := by subst u; exact same
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet p a b c d e len ord sh hb hc hd he).2
  exact refutes (assign p) (linkRoots (h.model cut))
end Q7.Orbit123555

namespace Census
theorem entry0_61_6_56 (B : Nat → Prop) : Batch.Excluded [0, 61, 6, 56] B := by
  intro p a b c d e len ord sh hb hc hd _ eq
  exact Q7.Orbit123555.ordered_excluded p a b c d e len ord sh hb hc hd eq
#print axioms entry0_61_6_56
theorem entry0_5_62_56 (B : Nat → Prop) : Batch.Excluded [0, 5, 62, 56] B := by
  have same : ∀ x : Nat, x ∈ [56, 61, 6, 0] ↔ x ∈ [0, 61, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _ (Q7.Orbit123555.setDonor [56, 61, 6, 0] same B)
  decide +revert
#print axioms entry0_5_62_56
theorem entry0_47_14_48 (B : Nat → Prop) : Batch.Excluded [0, 47, 14, 48] B := by
  have same : ∀ x : Nat, x ∈ [56, 6, 0, 61] ↔ x ∈ [0, 61, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([4, 0, 5, 1, 2, 3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([1, 3, 4, 5, 0, 2] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _ (Q7.Orbit123555.setDonor [56, 6, 0, 61] same B)
  decide +revert
#print axioms entry0_47_14_48
theorem entry0_47_62_48 (B : Nat → Prop) : Batch.Excluded [0, 47, 62, 48] B := by
  have same : ∀ x : Nat, x ∈ [6, 61, 56, 0] ↔ x ∈ [0, 61, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 5, 4, 1, 2, 3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 3, 4, 5, 2, 1] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 6 false _ (Q7.Orbit123555.setDonor [6, 61, 56, 0] same B)
  decide +revert
#print axioms entry0_47_62_48
theorem entry0_5_56_62 (B : Nat → Prop) : Batch.Excluded [0, 5, 56, 62] B := by
  have same : ∀ x : Nat, x ∈ [56, 61, 0, 6] ↔ x ∈ [0, 61, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _ (Q7.Orbit123555.setDonor [56, 61, 0, 6] same B)
  decide +revert
#print axioms entry0_5_56_62
theorem entry0_47_48_62 (B : Nat → Prop) : Batch.Excluded [0, 47, 48, 62] B := by
  have same : ∀ x : Nat, x ∈ [6, 61, 0, 56] ↔ x ∈ [0, 61, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 5, 4, 1, 2, 3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 3, 4, 5, 2, 1] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 6 false _ (Q7.Orbit123555.setDonor [6, 61, 0, 56] same B)
  decide +revert
#print axioms entry0_47_48_62
theorem entry0_14_47_48 (B : Nat → Prop) : Batch.Excluded [0, 14, 47, 48] B := by
  have same : ∀ x : Nat, x ∈ [56, 0, 6, 61] ↔ x ∈ [0, 61, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([4, 0, 5, 1, 2, 3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([1, 3, 4, 5, 0, 2] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _ (Q7.Orbit123555.setDonor [56, 0, 6, 61] same B)
  decide +revert
#print axioms entry0_14_47_48
theorem entry0_62_47_48 (B : Nat → Prop) : Batch.Excluded [0, 62, 47, 48] B := by
  have same : ∀ x : Nat, x ∈ [6, 56, 61, 0] ↔ x ∈ [0, 61, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 5, 4, 1, 2, 3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 3, 4, 5, 2, 1] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 6 false _ (Q7.Orbit123555.setDonor [6, 56, 61, 0] same B)
  decide +revert
#print axioms entry0_62_47_48
theorem entry0_28_33_62 (B : Nat → Prop) : Batch.Excluded [0, 28, 33, 62] B := by
  have same : ∀ x : Nat, x ∈ [56, 0, 61, 6] ↔ x ∈ [0, 61, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 5, 2, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 3, 4, 5, 2] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _ (Q7.Orbit123555.setDonor [56, 0, 61, 6] same B)
  decide +revert
#print axioms entry0_28_33_62
theorem entry0_34_61_62 (B : Nat → Prop) : Batch.Excluded [0, 34, 61, 62] B := by
  have same : ∀ x : Nat, x ∈ [6, 0, 61, 56] ↔ x ∈ [0, 61, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 5, 1, 2, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 2, 3, 4, 5, 1] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 6 false _ (Q7.Orbit123555.setDonor [6, 0, 61, 56] same B)
  decide +revert
#print axioms entry0_34_61_62
theorem entry0_61_33_62 (B : Nat → Prop) : Batch.Excluded [0, 61, 33, 62] B := by
  have same : ∀ x : Nat, x ∈ [6, 56, 0, 61] ↔ x ∈ [0, 61, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([1, 5, 0, 2, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([2, 0, 3, 4, 5, 1] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 6 false _ (Q7.Orbit123555.setDonor [6, 56, 0, 61] same B)
  decide +revert
#print axioms entry0_61_33_62
theorem entry0_33_61_62 (B : Nat → Prop) : Batch.Excluded [0, 33, 61, 62] B := by
  have same : ∀ x : Nat, x ∈ [6, 0, 56, 61] ↔ x ∈ [0, 61, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([1, 5, 0, 2, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([2, 0, 3, 4, 5, 1] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 6 false _ (Q7.Orbit123555.setDonor [6, 0, 56, 61] same B)
  decide +revert
#print axioms entry0_33_61_62
