import Zero
open SFE SPL SPP SFS SnakeForestCert C3Rank12 SnakePairTail SnakePairSecond LeftToSolvePilot
namespace FastNine
def visit (p : Nat → Bool) : Nat → Nat → Bool
| 0,m => m == 0
| k+1,m => m == 0 || (p m.log2 && visit p k (m ^^^ oneBit m.log2))

def freeAfter (x f : Nat) := f &&& (l6.all ^^^ l6.adj[x]!)
def cert (rows : List Nat) : Nat → Nat → Nat → Nat → Bool
| 0,x,f,s => visit (fun z => rows.contains (s ||| oneBit z)) 64 (freeAfter x f)
| k+1,x,f,s =>
  let g := freeAfter x f
  visit (fun y => cert rows k y g (s ||| oneBit y)) 6 (f &&& l6.adj[x]!)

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

def Fits (x f av : Nat) := ∀ z < 64, av.testBit z = true → (freeAfter x f).testBit z = true

theorem sound (rows : List Nat) (k : Nat) (s : State) (av m : Nat)
    (hx : s.x < 64) (fit : Fits s.x s.free av)
    (h : cert rows k s.x s.free s.selected = true)
    (hm : m ∈ eM l6 0 24 k s av) : m ∈ rows := by
  induction k generalizing s av with
  | zero =>
    rw [eM] at hm
    split at hm
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
      obtain ⟨z,hz,g⟩ := List.mem_flatMap.mp hu
      split at g
      · rename_i b
        simp [sideMasks] at g
        subst u
        rw [cert] at h
        simpa using (visit_ok h (fit z (List.mem_range.mp hz) b))
      · simp at g
    · simp at hm
  | succ k ih =>
    rw [eM] at hm
    split at hm
    · obtain ⟨t,ht,u⟩ := List.mem_flatMap.mp hm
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
        have fit' : Fits y (freeAfter s.x s.free) (xS l6 y av) := by
          intro z hz b
          have all : l6.all.testBit z = true := by
            change (2^64-1).testBit z=true
            rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hz
          simp [xS,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,all] at b
          conv => lhs; arg 1; unfold freeAfter
          rw [Nat.testBit_and,Nat.testBit_xor,all]
          have hf := fit z hz b.1
          unfold freeAfter at hf
          rw [hf,b.2.1]; rfl
        rw [cert] at h
        have child := visit_ok h fy
        exact ih _ _ hy fit' child u
      · simp at eq
    · simp at hm
end FastNine
#print axioms FastNine.sound
