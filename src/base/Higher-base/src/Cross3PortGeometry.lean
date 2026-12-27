import Cross3Ports
namespace SnakeCross3Ports
open SnakeForestSearch SnakePairProgram SnakePairParity SnakePairSecond SnakePairTail
  SnakePairLiteral LeftToSolvePilot

theorem allowed {m port v : Nat} (bound : v < 64)
    (h : m.testBit v = false ∨ v = port) :
    (unblocked cfg m (oneBit port)).testBit v = true := by
  have pos : cfg.all.testBit v = true := by
    change (2^64-1).testBit v = true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true bound
  simp only [unblocked,Nat.testBit_or,Nat.testBit_xor,pos,oneBitTest]
  rcases h with h | rfl <;> simp [*]

theorem passes_sound {m k : Nat} (a : OtherPath k) (b : OtherPath (22-k))
    (allowedA : ∀ v ∈ a.suffix, v < 64 ∧
      (m.testBit v = false ∨ v = a.suffix.getLastD a.root))
    (allowedB : ∀ v ∈ b.root::b.suffix, v < 64 ∧
      (m.testBit v = false ∨ v = b.root))
    (rootBound : a.root < 64)
    (apart : ∀ u ∈ a.root::a.suffix, ∀ v ∈ b.root::b.suffix,
      v ≠ u ∧ singleFlip 6 u v = false) :
    passes m a.root (a.suffix.getLastD a.root) b.root k = true := by
  let av := unblocked cfg m (oneBit (a.suffix.getLastD a.root))
  have fit : ∀ v ∈ a.suffix, v < 64 ∧ (unroot cfg av a.root).testBit v = true := by
    intro v hv
    obtain ⟨bd,good⟩ := allowedA v hv
    have hit := allowed bd good
    have miss : (oneBit a.root).testBit v = false := by
      rw [oneBitTest]
      exact decide_eq_false (fun eq => (List.nodup_cons.mp a.nodup).1 (eq ▸ hv))
    have pos : cfg.all.testBit v = true := by
      change (2^64-1).testBit v = true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true bd
    have hit' : av.testBit v = true := hit
    exact ⟨bd,by simp only [unroot,Nat.testBit_and,Nat.testBit_xor,hit',pos,miss]; decide⟩
  have path := suffix_has_trace rootBound a.induced (List.nodup_cons.mp a.nodup).2 fit
  have host : Fits b (excludeSite cfg a.root (unblocked cfg m (oneBit b.root))) := by
    intro v hv
    obtain ⟨bd,good⟩ := allowedB v hv
    obtain ⟨neq,noadj⟩ := apart a.root (by simp) v hv
    exact ⟨bd,excludeSite_preserves rootBound bd (allowed bd good) neq noadj⟩
  have val := paired_sound path a.induced a.nodup b host (fun u hu => apart u (by simp [hu]))
  rw [a.length] at val
  simp only [av] at val
  rw [show cfg = literal6 from configure6_exact] at val
  simpa only [passes] using val

theorem portColor {x : Nat} {xs : List Nat} (route : InducedSuffix x xs)
    (boundX : x < 64) (boundY : ∀ y ∈ xs, y < 64) :
    color (xs.getLastD x) = if xs.length % 2 = 0 then color x else !(color x) := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    have byy := boundY y (by simp)
    have f : color y = !(color x) := (induced_alternates route boundX boundY).1
    have tail := ih route.2.2 byy (fun v hv => boundY v (by simp [hv]))
    rw [List.getLastD_cons,tail]
    by_cases even : ys.length % 2 = 0
    · have odd : (y::ys).length % 2 ≠ 0 := by simp only [List.length_cons]; omega
      simp [even,f] <;> omega
    · have even' : (y::ys).length % 2 = 0 := by simp only [List.length_cons]; omega
      simp [even,f] <;> omega

theorem actualPortOdd {k : Nat} (a : OtherPath k) (start : a.root=25)
    (finish : a.suffix.getLastD a.root=0 ∨ a.suffix.getLastD a.root=10)
    (bound : ∀ v ∈ a.suffix, v<64) : k % 2 = 1 := by
  have p := portColor a.induced (by simp [start]) bound
  rw [a.length] at p
  have root : color a.root = true := start ▸ (by decide +kernel : color 25 = true)
  have last : color (a.suffix.getLastD a.root) = false := by
    rcases finish with h | h
    · rw [h]
      decide +kernel
    · rw [h]
      decide +kernel
  simp only [root,last,Bool.not_true] at p
  by_cases even : k%2=0
  · simp [even] at p
  · omega

#print axioms passes_sound
#print axioms actualPortOdd
end SnakeCross3Ports
