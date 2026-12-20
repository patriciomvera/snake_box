namespace Wedge

variable {p : Path} {k : Nat} {w d : List Nat}

-- Without a fork, intersecting neighborhood pairs form a matching.
-- Each pair contributes at least ten distinct columns. An isolated
-- port contributes six. The entire sheet has only 12+k empty columns.
theorem Sheet.forkLarge (h : Sheet p k w d) (lo : 7 ≤ k) : Fork p := by
  apply Classical.byContradiction
  intro nf
  have bd : ∀ x ∈ d, x < 64 := by
    intro x hx
    obtain ⟨u,_,eq⟩ := h.port x hx
    exact eq ▸ pack_lt u
  have lower : 5 * d.length ≤ cube.countP (near d) := by
    apply matching d h.distinct bd
    intro a ha b hb c hc ab ac uv uz
    obtain ⟨u,pu,eu⟩ := h.port a ha
    obtain ⟨v,pv,ev⟩ := h.port b hb
    obtain ⟨z,pz,ez⟩ := h.port c hc
    apply Classical.byContradiction
    intro bc
    exact nf ⟨u,v,z,pu,pv,pz,liftNear u v a b eu ev ab uv,liftNear u z a c eu ez ac uz,
      fun e => bc (ev.symm.trans ((congrArg pack e).trans ez))⟩
  have partitioned := h.split (near d)
  have occupied := h.union d (fun _ hx => hx)
  have empty := List.countP_le_length (l := emptyCols w) (p := near d)
  have area := h.capacity.1
  have count := h.size
  omega

-- Valid on an arbitrary axis. The small-count and large-count proofs
-- meet at seven without transferring the 9-hole bound to that case.
theorem forkAt {v : Fin 52 → Word 7}
    (ord : Function.Injective v ∧ ∀ i j, wordAdj (v i) (v j) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (a : Fin 7)
    (count : 5 ≤ (List.ofFn (fun i : Fin 51 => (v i.castSucc,v i.succ))).countP
      (fun t => t.1 a != t.2 a)) : Fork (pathAt v a) := by
  rw [← countAt] at count
  obtain ⟨l,r,h⟩ := projection (pathAt v a) (goodAt ord a)
  rcases Nat.lt_or_ge (changes (pathAt v a 0).1 (tailSides (pathAt v a) 0 51 rfl)) 7 with low|high
  · exact h.fork count (by omega)
  · exact h.forkLarge high

end Wedge
