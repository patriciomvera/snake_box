import Child20
import Child24
import Child60
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram SnakeForestSearch
namespace C3Stem
def parent : State := ⟨28,18446514774791684096,268488843,5⟩
def av := 17293593269630140416
def branch (t : State) :=
  extremalMasks literal6 12 25 5 t (excludeSite literal6 t.x av)

def parentMasks := extremalMasks literal6 12 25 6 parent av

theorem children : next literal6 parent =
    [⟨29,17293593269630140416,805359755,5⟩,
     ⟨24,17293593269630140416,285266059,5⟩,
     ⟨20,17293593269630140416,269537419,5⟩,
     ⟨60,17293593269630140416,1152921504875335819,6⟩] := by
  rfl

theorem parent_covered {m : Nat} (h : m ∈ parentMasks) :
    m ∈ C3Joint.stem12 ∨ m ∈ masks20 := by
  unfold parentMasks at h
  rw [extremalMasks] at h
  split at h
  · rw [children] at h
    obtain ⟨t,ht,mem⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact Or.inl mem
    · have := List.contains_iff_mem.mp (List.all_eq_true.mp covers24 m mem)
      simp [masks24] at this
    · exact Or.inr (List.contains_iff_mem.mp (List.all_eq_true.mp covers20 m mem))
    · have := List.contains_iff_mem.mp (List.all_eq_true.mp covers60 m mem)
      simp [masks60] at this
  · simp at h
end C3Stem
