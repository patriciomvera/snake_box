import Eliminate
import OddEnds
namespace Higher
open SnakeCut SnakeOneCrossing SnakePairPacking SnakeJointNormal SnakeForestOrbit Q7.Orbit001247
set_option maxHeartbeats 3000000

variable {k : Nat} {p : Path} {w d : List Nat}

theorem independent (g : Good p) {x y} (a : Double p x) (b : Double p y) :
    adjacent x y = false := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := a
  obtain ⟨u,v,uv,cu,cv,dif⟩ := b
  by_cases e : x=y
  · rw [e,adjacent,Nat.xor_self]; rfl
  have dis : j.val < u.val ∨ v.val < i.val := by
    have a : i ≠ u := fun q => e (ci.symm.trans (q.symm ▸ cu))
    have b : i ≠ v := fun q => e (ci.symm.trans (q.symm ▸ cv))
    have c : j ≠ u := fun q => e (cj.symm.trans (q.symm ▸ cu))
    omega
  apply Bool.eq_false_iff.mpr
  intro ad
  have edge (a b : Fin 52) (ca : col p a=x) (cb : col p b=y) (s : (p a).1=(p b).1) :
      a.val+1=b.val ∨ b.val+1=a.val := by
    rw [←ca,←cb] at ad
    exact (g.2 a b).mp (.inl ⟨s,(adj_pack _ _).mp ad⟩)
  rcases dis with h|h
  · by_cases s : (p i).1=(p u).1
    · have := edge i u ci cu s; omega
    have := edge i v ci cv (by rw [Bool.eq_not_of_ne s,Bool.eq_not_of_ne dif];simp)
    omega
  · by_cases s : (p j).1=(p u).1
    · have := edge j u cj cu s; omega
    have := edge j v cj cv (by rw [Bool.eq_not_of_ne s,Bool.eq_not_of_ne dif];simp)
    omega

def Compatible (k : Nat) (d : List Nat) :=
  d.length = k ∧ d.Nodup ∧ (∀ x ∈ d, x < 64) ∧ (∀ x ∈ d, ∀ y ∈ d, adjacent x y = false) ∧
  ∀ s ⊆ d, ∀ b, (∀ y ∈ s, odd6 y = b) → cube.countP (near s) ≤ 2*s.length + cap k

theorem compatible (h : Sheet p k w d) : Compatible k d := by
  refine ⟨h.size,h.distinct,?_,?_,h.cut⟩
  · intro x hx
    obtain ⟨i,j,_,rfl,_⟩ := (h.ports x).mp hx
    exact pack_lt _
  intro x hx y hy
  exact independent h.good ((h.ports x).mp hx) ((h.ports y).mp hy)

def EquivalentTo (d donor : List Nat) :=
  ∃ f, Isometry f ∧ donor ⊆ d.map (act f)

def Left (k : Nat) (rs : List (List Nat)) (donor : List Nat) :=
  ∀ d, Compatible k d → (∃ r ∈ rs, r ⊆ d) → ¬EquivalentTo d donor → Banned k d

theorem useDonor {rs : List (List Nat)} {donor : List Nat}
    (done : Banned k donor) (rest : Left k rs donor) : ∀ r ∈ rs, Banned k r := by
  intro r hr p g e dbl
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  have s : r ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have ex : Banned k d := by
    by_cases t : EquivalentTo d donor
    · obtain ⟨f,i,u⟩ := t
      exact transfer i u done
    exact rest d (compatible h) ⟨r,hr,s⟩ t
  exact ex p g e (fun x hx => (h.ports x).mp hx)

#print axioms useDonor
