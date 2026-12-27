namespace Wedge

private theorem commonPos {a b x : Nat} (hx : x ∈ cube)
    (ha : adjacent a x) (hb : adjacent b x) : 0 < overlap a b := by
  rw [overlap,List.countP_eq_length_filter]
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hx,Bool.and_eq_true_iff.mpr ⟨ha,hb⟩⟩)

-- If two subfamilies occupy disjoint neighborhoods, both contribute
-- their whole count to any larger family.
private theorem separatedSum (s t d : List Nat) (sd : s ⊆ d) (td : t ⊆ d)
    (sep : ∀ a ∈ s, ∀ b ∈ t, 0 < overlap a b → False) :
    cube.countP (near s) + cube.countP (near t) ≤ cube.countP (near d) := by
  have inc (u : List Nat) (sub : u ⊆ d) (x : Nat) (yes : near u x) : near d x := by
    obtain ⟨a,ha,hit⟩ := List.any_eq_true.mp yes
    exact List.any_eq_true.mpr ⟨a,sub ha,hit⟩
  have both (x : Nat) (hx : x ∈ cube) (y : near s x) (z : near t x) : False := by
    obtain ⟨a,ha,hit⟩ := List.any_eq_true.mp y
    obtain ⟨b,hb,hit'⟩ := List.any_eq_true.mp z
    exact sep a ha b hb (commonPos hx hit hit')
  suffices aux : ∀ l : List Nat, l ⊆ cube →
      l.countP (near s) + l.countP (near t) ≤ l.countP (near d) from
    aux cube (fun _ h => h)
  intro l
  induction l with
  | nil => intro; simp
  | cons x xs ih =>
    intro sub
    have rec' := ih (fun u hu => sub (List.mem_cons_of_mem x hu))
    have hx := sub (List.mem_cons_self (a := x) (l := xs))
    simp only [List.countP_cons]
    cases y : near s x <;> cases z : near t x
    · simp; omega
    · rw [inc t td x z]; simp; omega
    · rw [inc s sd x y]; simp; omega
    · exact (both x hx y z).elim

private theorem pairSize (a b : Nat) (ha : a < 64) (hb : b < 64) (ab : a ≠ b) :
    10 ≤ cube.countP (near [a,b]) := by
  have sum : cube.countP (adjacent a) + cube.countP (adjacent b) =
      cube.countP (near [a,b]) + overlap a b := by
    unfold overlap
    generalize cube = l
    induction l with
    | nil => simp
    | cons x xs ih =>
      have eq : near [a,b] x = (adjacent a x || adjacent b x) := by simp [near]
      simp only [List.countP_cons,eq]
      cases adjacent a x <;> cases adjacent b x <;> simp <;> omega
  rw [six a ha,six b hb] at sum
  have small : overlap a b ≤ 2 := two a b ha hb ab
  omega

-- A matching partitions into singletons and pairs, contributing six
-- and at least ten neighboring columns respectively.
set_option maxHeartbeats 1000000 in
theorem matching (d : List Nat) (nd : d.Nodup) (lt : ∀ x ∈ d, x < 64)
    (uniq : ∀ a ∈ d, ∀ b ∈ d, ∀ c ∈ d, a ≠ b → a ≠ c →
       0 < overlap a b → 0 < overlap a c → b = c) :
    5 * d.length ≤ cube.countP (near d) := by
  suffices aux : ∀ n, d.length ≤ n → 5 * d.length ≤ cube.countP (near d) from
    aux d.length (Nat.le_refl _)
  intro n
  induction n generalizing d with
  | zero => intro h; omega
  | succ n ih =>
    intro len
    cases d with
    | nil => simp
    | cons a t =>
      obtain ⟨na,nt⟩ := List.nodup_cons.mp nd
      have atail : t ⊆ a::t := fun _ h => List.mem_cons_of_mem _ h
      have ma : a ∈ a::t := by simp
      have ne (x) (hx : x ∈ t) : a ≠ x := fun e => na (e ▸ hx)
      have bound (r : List Nat) (sub : r ⊆ t) (rn : r.Nodup) :
          5 * r.length ≤ cube.countP (near r) := by
        have rs := rn.length_le_of_subset sub
        apply ih r rn (fun x hx => lt x (atail (sub hx)))
        · exact fun x hx y hy z hz => uniq x (atail (sub hx)) y (atail (sub hy)) z (atail (sub hz))
        · rw [List.length_cons] at len; omega
      by_cases existsPair : ∃ b ∈ t, 0 < overlap a b
      · obtain ⟨b,hb,pos⟩ := existsPair
        have mb := atail hb
        have rev : 0 < overlap b a := by
          simpa only [overlap,Bool.and_comm] using pos
        have sub : [a,b] ⊆ a::t := by
          intro x hx
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
          rcases hx with rfl|rfl
          · exact ma
          · exact mb
        have sep := separatedSum [a,b] (t.erase b) (a::t) sub
          (fun _ hx => atail (List.mem_of_mem_erase hx)) (by
            intro x hx y hy xy
            obtain ⟨ny,yt⟩ := nt.mem_erase_iff.mp hy
            have my := atail yt
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
            rcases hx with hx|hx <;> rw [hx] at xy
            · exact ny (uniq a ma y my b mb (ne y yt) (ne b hb) xy pos)
            · exact ne y yt (uniq b mb a ma y my (ne b hb).symm ny.symm rev xy))
        have bi := bound (t.erase b) List.erase_subset (nt.erase b)
        have card := pairSize a b (lt a ma) (lt b mb) (ne b hb)
        rw [List.length_erase_of_mem hb] at bi
        rw [List.length_cons]
        omega
      · have single : [a] ⊆ a::t := by simp
        have sep := separatedSum [a] t (a::t) single atail (by
          intro x hx b hb pos
          rw [List.mem_singleton.mp hx] at pos
          exact existsPair ⟨b,hb,pos⟩)
        have same : near [a] = adjacent a := by funext x; simp [near]
        rw [same,six a (lt a ma)] at sep
        have bi := bound t (fun _ h => h) nt
        rw [List.length_cons]
        omega
end Wedge
