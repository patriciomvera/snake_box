import Transfer
import Z123556Exclusion
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
namespace Q7.Orbit123556
open SnakeCut SnakeOneCrossing SnakePairPacking Cert123556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 29, 38, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


theorem setDonor (u : List Nat) (same : ∀ x, x ∈ u ↔ x ∈ [0, 29, 38, 56]) (B : Nat → Prop) : Batch.Excluded u B := by
  intro p a b c d e len ord sh hb hc hd _ eq
  have he : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 29, 38, 56] := by subst u; exact same
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet p a b c d e len ord sh hb hc hd he).2
  exact refutes (assign p) (linkRoots (h.model cut))
end Q7.Orbit123556

#print axioms Q7.Orbit123556.setDonor
namespace New123556
open Q7.Orbit123556
theorem allFour (w : List Nat) (cut : ∀ b, PoolCut w b) :
    ∀ b, missing w (exclL b) = 4 ∧ missing w (exclR b) = 4 ∧ missing w (outside b) = 0 :=
  fun b => disjoint_exact w b (cut b) (by cases b <;> rfl)
#print axioms allFour
theorem row0_11_50_60 (B : Nat → Prop) : Batch.Excluded [0, 11, 50, 60] B := by
  have same : ∀ x : Nat, x ∈ [0, 38, 56, 29] ↔ x ∈ [0, 29, 38, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([2, 0, 3, 4, 5, 1] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([1, 5, 0, 2, 3, 4] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _ (Q7.Orbit123556.setDonor [0, 38, 56, 29] same B)
  decide +revert
#print axioms row0_11_50_60
theorem row0_13_54_56 (B : Nat → Prop) : Batch.Excluded [0, 13, 54, 56] B := by
  have same : ∀ x : Nat, x ∈ [0, 38, 29, 56] ↔ x ∈ [0, 29, 38, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 5, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 5, 3, 4] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _ (Q7.Orbit123556.setDonor [0, 38, 29, 56] same B)
  decide +revert
#print axioms row0_13_54_56
theorem row0_22_39_56 (B : Nat → Prop) : Batch.Excluded [0, 22, 39, 56] B := by
  have same : ∀ x : Nat, x ∈ [0, 56, 29, 38] ↔ x ∈ [0, 29, 38, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 3, 5, 1, 2, 4] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 1, 5, 2] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _ (Q7.Orbit123556.setDonor [0, 56, 29, 38] same B)
  decide +revert
#print axioms row0_22_39_56
theorem row0_23_38_56 (B : Nat → Prop) : Batch.Excluded [0, 23, 38, 56] B := by
  have same : ∀ x : Nat, x ∈ [0, 29, 56, 38] ↔ x ∈ [0, 29, 38, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 1, 2, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 1, 2, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _ (Q7.Orbit123556.setDonor [0, 29, 56, 38] same B)
  decide +revert
#print axioms row0_23_38_56
theorem row0_26_35_60 (B : Nat → Prop) : Batch.Excluded [0, 26, 35, 60] B := by
  have same : ∀ x : Nat, x ∈ [0, 56, 38, 29] ↔ x ∈ [0, 29, 38, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([2, 0, 5, 3, 4, 1] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([1, 5, 0, 3, 4, 2] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _ (Q7.Orbit123556.setDonor [0, 56, 38, 29] same B)
  decide +revert
#print axioms row0_26_35_60
theorem row0_29_38_56 (B : Nat → Prop) : Batch.Excluded [0, 29, 38, 56] B := by
  have same : ∀ x : Nat, x ∈ [0, 29, 38, 56] ↔ x ∈ [0, 29, 38, 56] := fun _ => Iff.rfl
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _ (Q7.Orbit123556.setDonor [0, 29, 38, 56] same B)
  decide +revert
#print axioms row0_29_38_56
theorem row0_37_57_62 (B : Nat → Prop) : Batch.Excluded [0, 37, 57, 62] B := by
  have same : ∀ x : Nat, x ∈ [29, 56, 0, 38] ↔ x ∈ [0, 29, 38, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([5, 1, 0, 3, 4, 2] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([2, 1, 5, 3, 4, 0] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 29 false _ (Q7.Orbit123556.setDonor [29, 56, 0, 38] same B)
  decide +revert
#print axioms row0_37_57_62
theorem row0_45_49_62 (B : Nat → Prop) : Batch.Excluded [0, 45, 49, 62] B := by
  have same : ∀ x : Nat, x ∈ [29, 0, 56, 38] ↔ x ∈ [0, 29, 38, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([5, 1, 0, 2, 3, 4] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([2, 1, 3, 4, 5, 0] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 29 false _ (Q7.Orbit123556.setDonor [29, 0, 56, 38] same B)
  decide +revert
#print axioms row0_45_49_62
