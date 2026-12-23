import CenterPrefix
namespace Joint24
open SPL SPP SFS SnakePairTail SnakePairSecond LeftToSolvePilot SnakeCenter SnakePairPrunedFirst Center24Buckets
def visit (p : Nat → Bool) : Nat → Nat → Bool
| 0,m => m == 0
| k+1,m => m == 0 || (p m.log2 && visit p k (m ^^^ oneBit m.log2))

theorem visit_ok {p : Nat → Bool} {k m z : Nat}
    (h : visit p k m = true) (b : m.testBit z = true) : p z = true := by
  induction k generalizing m with
  | zero => simp [visit] at h; simp [h] at b
  | succ k ih =>
    have nz : m ≠ 0 := by intro e; simp [e] at b
    rw [visit,beq_eq_false_iff_ne.mpr nz,Bool.false_or,Bool.and_eq_true] at h
    by_cases e : m.log2 = z
    · exact e ▸ h.1
    · exact ih h.2 (by simp [Nat.testBit_xor,oneBitTest,e,b])


def cover : Nat → Nat → Nat → Nat → Bool
| 0,x,_,m => known24 (m,x)
| k+1,x,f,m =>
  !stay l6 (k+1) ⟨x,f,0,0⟩ || visit (fun y =>
    cover k y (f &&& (l6.all ^^^ l6.adj[x]!)) (m ||| oneBit y)) 6 (f &&& l6.adj[x]!)
theorem cover_ok {k : Nat} {s : State} (hx : s.x < 64)
    (h : cover k s.x s.free s.selected = true) :
    (endpoints l6 k s).all known24 = true := by
  induction k generalizing s with
  | zero => simpa [endpoints,cover] using h
  | succ k ih =>
    apply List.all_eq_true.mpr
    intro m hm
    rw [endpoints] at hm
    split at hm
    · rename_i gate
      have allow : stay l6 (k+1) ⟨s.x,s.free,0,0⟩ = true := gate
      rw [cover,allow,Bool.not_true,Bool.false_or] at h
      obtain ⟨t,ht,u⟩ := List.mem_flatMap.mp hm
      obtain ⟨i,hi,eq⟩ := List.mem_filterMap.mp ht
      dsimp only at eq
      split at eq
      · rename_i free
        simp only [Option.some.injEq] at eq
        subst t
        have dim : i < 6 := Nat.lt_of_lt_of_le (List.mem_range.mp hi) (Nat.min_le_left _ _)
        let y := s.x ^^^ 2^i
        have hy : y < 64 := Nat.xor_lt_two_pow (n:=6) hx (Nat.pow_lt_pow_right (by decide) dim)
        have adj : l6.adj[s.x]!.testBit y = true := by
          rw [← configure6_exact]
          exact (neighbors_exact hx).trans (List.any_eq_true.mpr ⟨i,List.mem_range.mpr dim,by simp [y,Nat.shiftLeft_eq]⟩)
        have fy : (s.free &&& l6.adj[s.x]!).testBit y = true := by
          rw [Nat.testBit_and,adj,Bool.and_true]; exact free
        have child := visit_ok h fy
        exact List.all_eq_true.mp (ih hy child) m u
      · simp at eq
    · simp at hm
theorem branch {k : Nat} {s : State}
    (checks : ∀ t ∈ next l6 s, (endpoints l6 k t).all known24 = true) :
    (endpoints l6 (k+1) s).all known24 = true := by
  rw [endpoints]
  split
  · rw [List.all_flatMap]; exact List.all_eq_true.mpr checks
  · rfl
end Joint24
#print axioms Joint24.cover_ok
