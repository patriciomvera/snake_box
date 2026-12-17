
import Cross45FacingPC

namespace SnakeCross45Parallel
open SnakeCut SnakeOneCrossing SnakeAllCrossings SnakeTwoCrossings

abbrev Ends := Nat × Nat
abbrev PortRow := Nat × Nat × Nat × Nat

def rowsInOrder (a c e : Ends) : List PortRow :=
  [(a.1,c.1,c.2,e.1),(a.1,c.1,c.2,e.2),(a.1,c.2,c.1,e.1),(a.1,c.2,c.1,e.2),
   (a.2,c.1,c.2,e.1),(a.2,c.1,c.2,e.2),(a.2,c.2,c.1,e.1),(a.2,c.2,c.1,e.2)]

-- Try each ordering of the three components, then every choice of
-- the two outer endpoints and each orientation of the central pair.
-- This deliberately does not assume components have distinct endpoints.
def componentRows (a c e : Ends) : List PortRow :=
  rowsInOrder a c e ++ rowsInOrder a e c ++ rowsInOrder c a e ++
  rowsInOrder c e a ++ rowsInOrder e a c ++ rowsInOrder e c a

theorem componentRows_length (a c e : Ends) : (componentRows a c e).length = 48 := by
  simp [componentRows,rowsInOrder]

theorem componentRows_has_ordered (a c e : Ends) :
    (a.2,c.1,c.2,e.1) ∈ componentRows a c e := by
  simp [componentRows,rowsInOrder]

structure ForestRow where
  mask : Nat
  outer₁ : Ends
  middle : Ends
  outer₂ : Ends
  edges : Nat

def ForestRow.rows (c : ForestRow) := componentRows c.outer₁ c.middle c.outer₂

-- Coverage is the proof left to build: the catalogue must contain a
-- row for each occupied three-run half (with its true boundary sites)
-- or subsequently justify normalising it to one.
def CoversFour (catalogue : List ForestRow) : Prop :=
  ∀ (p : Fin 52 → Bool × Word 6) (a b c d e : Nat)
      (len : a+b+c+d+e=47),
    let s := (p 0).1
    Ordered (productAdj (@wordAdj 6)) p →
    sideSequence p = List.replicate a s ++ List.replicate (b+1) (!s) ++
      List.replicate (c+1) s ++ List.replicate (d+1) (!s) ++ List.replicate (e+1) s →
    2≤b → 2≤c → 2≤d → b+d≤26 →
    ∃ row ∈ catalogue, row.mask = occupiedOn p s ∧ row.edges=a+c+e ∧
      (packedVertex p ⟨a,by omega⟩, packedVertex p ⟨a+1+b+1,by omega⟩,
       packedVertex p ⟨a+1+b+1+c,by omega⟩,
       packedVertex p ⟨a+1+b+1+c+1+d+1,by omega⟩) ∈ row.rows

def rejected (row : ForestRow) (ports : PortRow) : Bool :=
  excludesTotal row.mask ports.1 ports.2.1 ports.2.2.1 ports.2.2.2 (47-row.edges)

theorem no_four_from_catalogue (catalogue : List ForestRow)
    (covers : CoversFour catalogue)
    (checked : ∀ row ∈ catalogue, ∀ ports ∈ row.rows, rejected row ports = true) :
    ¬ CaseWitness 4 := by
  intro w
  obtain ⟨p,a,b,c,d,e,len,ord,shape,mb,mc,md,cap,_,_,no⟩ := case4_facing w
  obtain ⟨row,mem,mask,total,ports⟩ := covers p a b c d e len ord shape mb mc md cap
  have result := checked row mem _ ports
  unfold rejected at result
  rw [mask, show 47-row.edges=b+d by omega] at result
  rw [no] at result
  contradiction

def controlForest : ForestRow := ⟨6353901916915782795,(7,47),(25,62),(22,37),22⟩

theorem control_rows_have_fixture :
    controlForest.rows.length = 48 ∧ (62,47,7,22) ∈ controlForest.rows := by
  decide +kernel

#print axioms no_four_from_catalogue
#print axioms control_rows_have_fixture
end SnakeCross45Parallel

