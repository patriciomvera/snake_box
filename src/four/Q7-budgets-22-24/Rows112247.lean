import Transfer
import Z112247Exclusion
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
namespace Q7.Orbit112247
open SnakeCut SnakeOneCrossing SnakePairPacking Cert112247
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 35, 44, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


theorem setDonor (u : List Nat) (same : ∀ x, x ∈ u ↔ x ∈ [0, 35, 44, 48]) (B : Nat → Prop) : Batch.Excluded u B := by
  intro p a b c d e len ord sh hb hc hd _ eq
  have he : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 35, 44, 48] := by subst u; exact same
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet p a b c d e len ord sh hb hc hd he).2
  exact refutes (assign p) (linkRoots (h.model cut))
end Q7.Orbit112247

#print axioms Q7.Orbit112247.setDonor
namespace New112247
theorem row0_33_38_56 (B : Nat → Prop) : Batch.Excluded [0, 33, 38, 56] B := by
  have same : ∀ x : Nat, x ∈ [0, 48, 35, 44] ↔ x ∈ [0, 35, 44, 48] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; first | rfl | omega
  let p : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 4, 0, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([4, 0, 1, 2, 3, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _ (Q7.Orbit112247.setDonor [0, 48, 35, 44] same B)
  decide +revert
#print axioms row0_33_38_56
theorem row0_35_36_56 (B : Nat → Prop) : Batch.Excluded [0, 35, 36, 56] B := by
  have same : ∀ x : Nat, x ∈ [0, 35, 48, 44] ↔ x ∈ [0, 35, 44, 48] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; first | rfl | omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 4, 2, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 2, 3, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _ (Q7.Orbit112247.setDonor [0, 35, 48, 44] same B)
  decide +revert
#print axioms row0_35_36_56
theorem row0_35_44_48 (B : Nat → Prop) : Batch.Excluded [0, 35, 44, 48] B := by
  have same : ∀ x : Nat, x ∈ [0, 35, 44, 48] ↔ x ∈ [0, 35, 44, 48] := fun _ => Iff.rfl
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _ (Q7.Orbit112247.setDonor [0, 35, 44, 48] same B)
  decide +revert
#print axioms row0_35_44_48
theorem row0_49_50_60 (B : Nat → Prop) : Batch.Excluded [0, 49, 50, 60] B := by
  have same : ∀ x : Nat, x ∈ [35, 0, 48, 44] ↔ x ∈ [0, 35, 44, 48] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; first | rfl | omega
  let p : Fin 6 → Fin 6 := fun i => ([4, 5, 2, 3, 1, 0] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([5, 4, 2, 3, 0, 1] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 35 false _ (Q7.Orbit112247.setDonor [35, 0, 48, 44] same B)
  decide +revert
#print axioms row0_49_50_60
