import Transfer
import Z112466Exclusion
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
namespace Q7.Orbit112466
open SnakeCut SnakeOneCrossing SnakePairPacking Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


theorem setDonor (u : List Nat) (same : ∀ x, x ∈ u ↔ x ∈ [0, 3, 52, 56]) (B : Nat → Prop) : Batch.Excluded u B := by
  intro p a b c d e len ord sh hb hc hd _ eq
  have he : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 3, 52, 56] := by subst u; exact same
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet p a b c d e len ord sh hb hc hd he).2
  exact refutes (assign p) (linkRoots (h.model cut))
end Q7.Orbit112466

namespace Census
theorem entry0_3_52_56 (B : Nat → Prop) : Batch.Excluded [0, 3, 52, 56] B := by
  intro p a b c d e len ord sh hb hc hd _ eq
  exact Q7.Orbit112466.ordered_excluded p a b c d e len ord sh hb hc hd eq
#print axioms entry0_3_52_56
theorem entry0_59_36_56 (B : Nat → Prop) : Batch.Excluded [0, 59, 36, 56] B := by
  have same : ∀ x : Nat, x ∈ [56, 3, 52, 0] ↔ x ∈ [0, 3, 52, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _ (Q7.Orbit112466.setDonor [56, 3, 52, 0] same B)
  decide +revert
#print axioms entry0_59_36_56
theorem entry0_47_44_48 (B : Nat → Prop) : Batch.Excluded [0, 47, 44, 48] B := by
  have same : ∀ x : Nat, x ∈ [56, 3, 0, 52] ↔ x ∈ [0, 3, 52, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 4, 5, 2, 3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 4, 5, 2, 3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _ (Q7.Orbit112466.setDonor [56, 3, 0, 52] same B)
  decide +revert
#print axioms entry0_47_44_48
theorem entry0_49_6_56 (B : Nat → Prop) : Batch.Excluded [0, 49, 6, 56] B := by
  have same : ∀ x : Nat, x ∈ [0, 56, 3, 52] ↔ x ∈ [0, 3, 52, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([1, 2, 3, 0, 4, 5] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([3, 0, 1, 2, 4, 5] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _ (Q7.Orbit112466.setDonor [0, 56, 3, 52] same B)
  decide +revert
#print axioms entry0_49_6_56
theorem entry0_33_62_56 (B : Nat → Prop) : Batch.Excluded [0, 33, 62, 56] B := by
  have same : ∀ x : Nat, x ∈ [56, 52, 3, 0] ↔ x ∈ [0, 3, 52, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([1, 2, 0, 5, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([2, 0, 1, 4, 5, 3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _ (Q7.Orbit112466.setDonor [56, 52, 3, 0] same B)
  decide +revert
#print axioms entry0_33_62_56
theorem entry0_13_14_48 (B : Nat → Prop) : Batch.Excluded [0, 13, 14, 48] B := by
  have same : ∀ x : Nat, x ∈ [0, 56, 52, 3] ↔ x ∈ [0, 3, 52, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([4, 5, 1, 0, 2, 3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([3, 2, 4, 5, 0, 1] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _ (Q7.Orbit112466.setDonor [0, 56, 52, 3] same B)
  decide +revert
#print axioms entry0_13_14_48
theorem entry0_61_62_48 (B : Nat → Prop) : Batch.Excluded [0, 61, 62, 48] B := by
  have same : ∀ x : Nat, x ∈ [3, 56, 52, 0] ↔ x ∈ [0, 3, 52, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([4, 5, 1, 0, 2, 3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([3, 2, 4, 5, 0, 1] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 3 false _ (Q7.Orbit112466.setDonor [3, 56, 52, 0] same B)
  decide +revert
#print axioms entry0_61_62_48
theorem entry0_33_56_62 (B : Nat → Prop) : Batch.Excluded [0, 33, 56, 62] B := by
  have same : ∀ x : Nat, x ∈ [56, 52, 0, 3] ↔ x ∈ [0, 3, 52, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([1, 2, 0, 5, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([2, 0, 1, 4, 5, 3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _ (Q7.Orbit112466.setDonor [56, 52, 0, 3] same B)
  decide +revert
#print axioms entry0_33_56_62
theorem entry0_61_48_62 (B : Nat → Prop) : Batch.Excluded [0, 61, 48, 62] B := by
  have same : ∀ x : Nat, x ∈ [3, 56, 0, 52] ↔ x ∈ [0, 3, 52, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([4, 5, 1, 0, 2, 3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([3, 2, 4, 5, 0, 1] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 3 false _ (Q7.Orbit112466.setDonor [3, 56, 0, 52] same B)
  decide +revert
#print axioms entry0_61_48_62
theorem entry0_44_47_48 (B : Nat → Prop) : Batch.Excluded [0, 44, 47, 48] B := by
  have same : ∀ x : Nat, x ∈ [56, 0, 3, 52] ↔ x ∈ [0, 3, 52, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 4, 5, 2, 3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 4, 5, 2, 3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _ (Q7.Orbit112466.setDonor [56, 0, 3, 52] same B)
  decide +revert
#print axioms entry0_44_47_48
theorem entry0_56_33_62 (B : Nat → Prop) : Batch.Excluded [0, 56, 33, 62] B := by
  have same : ∀ x : Nat, x ∈ [56, 0, 52, 3] ↔ x ∈ [0, 3, 52, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([1, 2, 0, 5, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([2, 0, 1, 4, 5, 3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _ (Q7.Orbit112466.setDonor [56, 0, 52, 3] same B)
  decide +revert
#print axioms entry0_56_33_62
theorem entry0_48_61_62 (B : Nat → Prop) : Batch.Excluded [0, 48, 61, 62] B := by
  have same : ∀ x : Nat, x ∈ [3, 0, 56, 52] ↔ x ∈ [0, 3, 52, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([4, 5, 1, 0, 2, 3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([3, 2, 4, 5, 0, 1] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 3 false _ (Q7.Orbit112466.setDonor [3, 0, 56, 52] same B)
  decide +revert
#print axioms entry0_48_61_62
