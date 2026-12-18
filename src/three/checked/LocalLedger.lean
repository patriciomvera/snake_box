import EndpointCover
import MaskCheck
namespace C3Sat
open C3Rows SnakeCross3PortColor

abbrev Key := Nat × Nat × Nat × Nat

def scope := Rechecked.Near25P12MaskCoverccc8920e75a5_0Vals ++
  [13917613168373575819, 13935032405212844171, 13953641827953586315,
   14096562001510969483, 14096562001510977675, 16223456040148316299]

def candidates (m : Nat) : List Key :=
  let es := ends m
  es.flatMap fun x => es.flatMap fun y => es.filterMap fun z =>
    if x ≠ y ∧ x ≠ z ∧ y ≠ z then some (m,x,y,z) else none

theorem ports_covered {n s m x y z : Nat} (mark : Marked n s m x y z) :
    (m,x,y,z) ∈ candidates m := by
  obtain ⟨hx,hy,hz,xy,xz,yz⟩ := marked_ends mark
  exact List.mem_flatMap.mpr ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,
    List.mem_filterMap.mpr ⟨z,hz,if_pos ⟨xy,xz,yz⟩⟩⟩⟩

def orders {α : Type} (e : Nat × Nat × Nat × Nat × α) : List Key :=
  let (m,x,y,z,_) := e
  [(m,x,y,z),(m,y,x,z),(m,x,z,y),(m,z,x,y),(m,y,z,x),(m,z,y,x)]

def checkedKeys := entries.flatMap orders ++ trees.flatMap orders

theorem key_excluded {m x y z : Nat} (h : (m,x,y,z) ∈ checkedKeys) :
    LightExcluded 0 23 m x y z := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨⟨n,a,b,c,l⟩,mem,k⟩ := List.mem_flatMap.mp h
    simp only [orders,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k
    rcases k with (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩)
    all_goals exact sealed _ mem _ _ _ (by simp)
  · obtain ⟨⟨n,a,b,c,l⟩,mem,k⟩ := List.mem_flatMap.mp h
    simp only [orders,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k
    rcases k with (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩)
    all_goals exact trees_sealed _ mem _ _ _ (by simp)

def initial := scope.flatMap candidates
def capacity := initial.filter fun (m,x,y,z) => room m x y z
def pending := capacity.filter fun key => !checkedKeys.contains key

theorem local_cover {s m x y z : Nat} (hm : m ∈ scope) (mark : Marked 25 s m x y z) :
    LightExcluded 0 23 m x y z ∨ (m,x,y,z) ∈ pending := by
  by_cases h : (m,x,y,z) ∈ checkedKeys
  · exact Or.inl (key_excluded h)
  by_cases fit : FitsRoot 0 23 m x y z
  · obtain ⟨k,hk,_,_,_,ok⟩ := fit
    exact Or.inr (List.mem_filter.mpr ⟨List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨m,hm,ports_covered mark⟩,fits_room (by omega : k+(23-k)=23) ok⟩,
      by simp [h]⟩)
  exact Or.inl (light_of_impossible fit)

set_option maxHeartbeats 80000000
set_option maxRecDepth 16000
theorem counts : initial.length = 432 ∧ capacity.length = 330 ∧ pending.length = 186 := by decide +kernel
end C3Sat
