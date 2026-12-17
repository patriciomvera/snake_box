
import Cross45CataloguePC
import ForestOrbit

namespace SnakeCross45Parallel
open SnakeCut SnakeOneCrossing SnakePairPacking SnakePairRoute SnakeForestOrbit
  SnakeForestSearch LeftToSolvePilot

def NoTwoThroughWords (m x y z w total : Nat) : Prop :=
  ∀ {k r : Nat}, k+r=total →
    ∀ a : Fin (k+1) → Word 6, ∀ b : Fin (r+1) → Word 6,
    Ordered (@wordAdj 6) a → Ordered (@wordAdj 6) b →
    pack (a 0)=x → pack (a (Fin.last k))=y →
    pack (b 0)=z → pack (b (Fin.last r))=w →
    (∀ i, i.val ≠ 0 → i.val ≠ k → m.testBit (pack (a i)) = false) →
    (∀ j, j.val ≠ 0 → j.val ≠ r → m.testBit (pack (b j)) = false) →
    (∀ i j, a i ≠ b j ∧ ¬ wordAdj (a i) (b j)) → False

private theorem as_last {len : Nat} (q : Fin (len+1) → Word 6) (o : Ordered (@wordAdj 6) q) :
    (toOtherPath q o).suffix.getLastD (toOtherPath q o).root = pack (q (Fin.last len)) :=
  toOtherPath_last q o

theorem noThrough_of_check {m x y z w total : Nat}
    (cert : excludesTotal m x y z w total=true) :
    NoTwoThroughWords m x y z w total := by
  intro k r sum a b oa ob hx hy hz hw avoidA avoidB apart
  let p := toOtherPath a oa
  let q := toOtherPath b ob
  have stA : p.root = pack (a 0) := rfl
  have stB : q.root = pack (b 0) := rfl
  have endA : p.suffix.getLastD p.root = pack (a (Fin.last k)) := as_last a oa
  have endB : q.suffix.getLastD q.root = pack (b (Fin.last r)) := as_last b ob
  have ca : ∀ v ∈ p.suffix, v<64 ∧
      (m.testBit v=false ∨ v=p.suffix.getLastD p.root) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := numeric_member a hv
    refine ⟨pack_lt _,?_⟩
    by_cases last : i.val=k
    · right
      rw [endA,show i=Fin.last k from Fin.ext last]
    · exact Or.inl (avoidA i (by omega) last)
  have cb : ∀ v ∈ q.root::q.suffix, v<64 ∧
      (m.testBit v=false ∨ v=q.root ∨ v=q.suffix.getLastD q.root) := by
    intro v hv
    rcases List.mem_cons.mp hv with e | l
    · rw [e,stB]
      exact ⟨pack_lt _,Or.inr (Or.inl rfl)⟩
    · obtain ⟨i,hi,rfl⟩ := numeric_member b l
      refine ⟨pack_lt _,?_⟩
      by_cases last : i.val=r
      · right; right
        rw [endB,show i=Fin.last r from Fin.ext last]
      · exact Or.inl (avoidB i (by omega) last)
  have member {n : Nat} (p : Fin (n+1) → Word 6) (h : Ordered (@wordAdj 6) p)
      {v : Nat} (hv : v ∈ (toOtherPath p h).root :: (toOtherPath p h).suffix) :
      ∃ i, v=pack (p i) := by
    rcases List.mem_cons.mp hv with e | e
    · exact ⟨0,e⟩
    · obtain ⟨i,_,rfl⟩ := numeric_member p e
      exact ⟨i,rfl⟩
  have ap : ∀ u ∈ p.root::p.suffix, ∀ v ∈ q.root::q.suffix,
      v ≠ u ∧ singleFlip 6 u v = false := by
    intro u hu v hv
    obtain ⟨i,rfl⟩ := member a oa hu
    obtain ⟨j,rfl⟩ := member b ob hv
    obtain ⟨diff,nadj⟩ := apart i j
    exact ⟨fun h => diff (pack_injective h.symm),
      Bool.eq_false_iff.mpr (fun h => nadj ((packAdj _ _).mp h))⟩
  have yes := passesGuarded_sound p q ca cb (by rw [stA]; exact pack_lt _) ap
  rw [endA,endB,stA,stB,hx,hy,hz,hw] at yes
  have neg := not_excluded_of_accept yes
  rw [sum,cert] at neg
  contradiction

def movePort (p : Fin 6 → Fin 6) (t x : Nat) : Nat :=
  pack (move p t (decode x))

private theorem move_port_eq {p : Fin 6 → Fin 6} {t x : Nat}
    {w : Word 6} (eq : pack w=x) :
    pack (move p t w)=movePort p t x := by
  rw [←eq,movePort,decode_packed]

theorem noThrough_transport {p : Fin 6 → Fin 6} {t m target x y z w total : Nat}
    (injective : Function.Injective p) (surjective : Function.Surjective p)
    (image : OrbitImage p t m target)
    (closed : NoTwoThroughWords target (movePort p t x) (movePort p t y)
      (movePort p t z) (movePort p t w) total) :
    NoTwoThroughWords m x y z w total := by
  intro k r sum a b oa ob hx hy hz hw avoidA avoidB apart
  let f := move p t
  have iso := move_iso p t injective surjective
  have mapped {n : Nat} {q : Fin (n+1) → Word 6} (o : Ordered (@wordAdj 6) q) :
      Ordered (@wordAdj 6) (f ∘ q) :=
    by
      constructor
      · intro i j h
        exact o.1 (iso.1 h)
      · intro i j
        exact (iso.2 (q i) (q j)).trans (o.2 i j)
  apply closed sum (f ∘ a) (f ∘ b) (mapped oa) (mapped ob)
    (move_port_eq hx) (move_port_eq hy) (move_port_eq hz) (move_port_eq hw)
  · intro i h₀ h₁
    exact (image_sound image (a i)).symm.trans (avoidA i h₀ h₁)
  · intro j h₀ h₁
    exact (image_sound image (b j)).symm.trans (avoidB j h₀ h₁)
  · intro i j
    exact ⟨fun eq => (apart i j).1 (iso.1 eq),fun ad => (apart i j).2 ((iso.2 _ _).mp ad)⟩

theorem representative_check_rejects_member {p : Fin 6 → Fin 6} {t m target x y z w total : Nat}
    (injective : Function.Injective p) (surjective : Function.Surjective p)
    (image : OrbitImage p t m target)
    (cert : excludesTotal target (movePort p t x) (movePort p t y)
      (movePort p t z) (movePort p t w) total=true) :
    NoTwoThroughWords m x y z w total :=
  noThrough_transport injective surjective image (noThrough_of_check cert)


-- Move a different 25-vertex mask into the audited control forest.
-- This certificate is independent of how an orbit key was selected.
private def swap01 (i : Fin 6) : Fin 6 := if i=0 then 1 else if i=1 then 0 else i

theorem concrete_orbit_rejection :
    NoTwoThroughWords 1072072334798328104 30 12 36 54 25 := by
  have inj : ∀ i j : Fin 6, swap01 i = swap01 j → i=j := by decide +kernel
  have surj : ∀ i : Fin 6, ∃ j : Fin 6, swap01 j = i := by decide +kernel
  have image : OrbitImage swap01 35 1072072334798328104 6353901916915782795 := by
    unfold OrbitImage
    decide +kernel
  have mapped : movePort swap01 35 30=62 ∧ movePort swap01 35 12=47 ∧
      movePort swap01 35 36=7 ∧ movePort swap01 35 54=22 := by decide +kernel
  apply representative_check_rejects_member (p:=swap01) (t:=35) (target:=6353901916915782795)
    (fun a b => inj a b) surj image
  obtain ⟨a,b,c,d⟩ := mapped
  rw [a,b,c,d]
  exact four_fixed_total_25

#print axioms concrete_orbit_rejection

#print axioms representative_check_rejects_member
end SnakeCross45Parallel

