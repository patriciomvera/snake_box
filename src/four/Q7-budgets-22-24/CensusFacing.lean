import Finite
namespace Census
open SnakeCut SnakeForestOrbit SnakePairPacking SnakeCross45Parallel SnakeJointNormal
  Q7.Orbit012347 Batch SnakeOneCrossing SnakeAllCrossings
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem ordered_cover (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (bd : b+d=22 ∨ b+d=24) (pw : (Ports p a b c d e len).Pairwise IndependentPorts) :
    ∃ f : Word 6 → Word 6, Isometry f ∧ Good (mapped f p) ∧ Shape (mapped f p) a b c d e ∧
      Ports (mapped f p) a b c d e len ∈ retained := by
  let i : Fin 52 := ⟨a,by omega⟩
  let j : Fin 52 := ⟨a+1+b+1,by omega⟩
  let k : Fin 52 := ⟨a+1+b+1+c,by omega⟩
  let l : Fin 52 := ⟨a+1+b+1+c+1+d+1,by omega⟩
  obtain ⟨f,iso,m⟩ := normal (p i).2 (p j).2 (p k).2 (p l).2
  have good : Good (mapped f p) := by
    constructor
    · intro r s rs
      have eq := congrArg Prod.fst rs
      have eq2 := congrArg Prod.snd rs
      exact ord.1 (Prod.ext eq (iso.1 eq2))
    intro r s
    rw [←ord.2]
    simp only [productAdj,mapped,iso.2,iso.1.eq_iff]
  have pp : (Ports (mapped f p) a b c d e len).Pairwise IndependentPorts := by
    have eq : Ports (mapped f p) a b c d e len = (Ports p a b c d e len).map (act f) := by
      simp only [Ports,col,packedVertex,List.map_cons,List.map_nil,act,decode_packed,mapped]
    rw [eq,List.pairwise_map]
    apply pw.imp_of_mem
    intro u v hu hv h
    have hit (z : Nat) (hz : z ∈ Ports p a b c d e len) : ∃ w : Word 6, z = pack w := by
      simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩
    obtain ⟨w,rfl⟩ := hit u hu
    obtain ⟨z,rfl⟩ := hit v hv
    simp only [act,decode_packed]
    exact independent f iso w z h
  refine ⟨f,iso,good,sh,?_⟩
  rw [←checked,List.mem_filter]
  refine ⟨m,?_⟩
  change Ports (mapped f p) a b c d e len ∈ _ at m
  obtain ⟨r,_,eq⟩ := List.mem_map.mp m
  rw [←eq]
  exact admissible _ _ _ _ _ _ len good sh hb hc hd bd pp _ _ _ eq.symm

def Realized (u : List Nat) (n : Nat) :=
  ∃ (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47),
    Good p ∧ Shape p a b c d e ∧ 2≤b ∧ 2≤c ∧ 2≤d ∧ b+d=n ∧ Ports p a b c d e len = u

theorem iff_realized (u : List Nat) (n : Nat) : ¬ Realized u n ↔ Excluded u (· = n) := by
  constructor
  · intro h p a b c d e len g s hb hc hd bd eq
    exact h ⟨p,a,b,c,d,e,len,g,s,hb,hc,hd,bd,eq⟩
  · rintro h ⟨p,a,b,c,d,e,len,g,s,hb,hc,hd,bd,eq⟩
    exact h p a b c d e len g s hb hc hd bd eq

theorem facing (hw : CaseWitness 4) :
    ∃ (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47),
      Good p ∧ Shape p a b c d e ∧ 2≤b ∧ 2≤c ∧ 2≤d ∧ b+d≤26 ∧
      (Ports p a b c d e len).Pairwise IndependentPorts ∧
      (b+d=22 ∨ b+d=24 → ∃ u ∈ retained, Realized u (b+d)) := by
  obtain ⟨p,a,b,c,d,e,len,ord,sh,hb,hc,hd,cap,pw,_⟩ := case4_facing hw
  refine ⟨p,a,b,c,d,e,len,ord,sh,hb,hc,hd,cap,pw,?_⟩
  intro bd
  obtain ⟨f,_,g,s,m⟩ := ordered_cover p a b c d e len ord sh hb hc hd bd pw
  exact ⟨_,m,_,a,b,c,d,e,len,g,s,hb,hc,hd,rfl,rfl⟩
#print axioms ordered_cover
#print axioms facing
