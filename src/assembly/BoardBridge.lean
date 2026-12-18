import Assemble
open SnakeCut SnakeOneCrossing SnakeAllCrossings
namespace Integration


variable {V : Type} {g : V → V → Prop}
inductive Chain (g : V → V → Prop) : V → List V → Prop where
  | nil (a) : Chain g a []
  | cons {a b xs} (fresh : a ∉ b::xs)
      (first : ∀ x ∈ b::xs, g a x ↔ x = b)
      (rest : Chain g b xs) : Chain g a (b::xs)

private theorem symmAdj {x y : Word 7} : wordAdj x y ↔ wordAdj y x := by
  constructor <;> rintro ⟨i,ne,h⟩ <;> exact ⟨i,Ne.symm ne,fun j hj => (h j hj).symm⟩

private theorem irrel (x : Word 7) : ¬ wordAdj x x := by
  rintro ⟨_,ne,_⟩
  exact ne rfl

theorem prefixOrdered (code : V → Word 7) (inj : Function.Injective code)
    (adj : ∀ x y, wordAdj (code x) (code y) ↔ g x y)
    (k : Nat) {a : V} {xs : List V} (ch : Chain g a xs) (len : k ≤ xs.length) :
    ∃ p : Fin (k+1) → Word 7, Ordered (@wordAdj 7) p ∧ p 0 = code a ∧
      ∀ i, ∃ x ∈ a::xs, p i = code x := by
  induction k generalizing a xs with
  | zero =>
    refine ⟨fun _ => code a, ⟨fun i j _ => by omega, ?_⟩, rfl, fun _ => ⟨a, by simp, rfl⟩⟩
    intro i j
    have h : i = j := by omega
    subst j
    simp [irrel]
  | succ k ih =>
    cases ch with
    | nil => simp at len
    | @cons a b xs fresh first rest =>
      obtain ⟨p,⟨pi,pa⟩,ph,inside⟩ := ih rest (by simpa using len)
      have different (i) : code a ≠ p i := by
        obtain ⟨x,hx,e⟩ := inside i
        rw [e]
        exact fun eq => fresh ((inj eq).symm ▸ hx)
      have link (i) : wordAdj (code a) (p i) ↔ i = 0 := by
        obtain ⟨x,hx,e⟩ := inside i
        rw [e,adj,first x hx]
        exact ⟨fun h => pi (e.trans ((congrArg code h).trans ph.symm)),
          fun h => inj (e.symm.trans ((congrArg p h).trans ph))⟩
      refine ⟨Fin.cases (code a) p, ⟨?_,?_⟩, rfl, ?_⟩
      · intro i j
        cases i using Fin.cases <;> cases j using Fin.cases <;> simp [different,Ne.symm (different _),pi.eq_iff]
      · intro i j
        cases i using Fin.cases <;> cases j using Fin.cases
        · simp [irrel]
        · simp only [Fin.cases_zero, Fin.cases_succ, link, Fin.val_zero, Fin.val_succ, Fin.ext_iff]; omega
        · rw [symmAdj]
          simp only [Fin.cases_zero, Fin.cases_succ, link, Fin.val_zero, Fin.val_succ, Fin.ext_iff]; omega
        · simp [pa]
      · intro i
        cases i using Fin.cases with
        | zero => exact ⟨a,by simp,rfl⟩
        | succ i =>
          obtain ⟨x,hx,e⟩ := inside i
          exact ⟨x,List.mem_cons_of_mem _ hx,e⟩

theorem upper_of_cases
    (c2 : ¬ CaseWitness 2) (c3 : ¬ CaseWitness 3)
    (c4 : ¬ CaseWitness 4) (c5 : ¬ CaseWitness 5)
    (c6 : ¬ CaseWitness 6) (c7 : ¬ CaseWitness 7)
    (code : V → Word 7) (inj : Function.Injective code)
    (adj : ∀ x y, wordAdj (code x) (code y) ↔ g x y)
    {a : V} {xs : List V} (ch : Chain g a xs) : xs.length ≤ 50 := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨p,hp,_⟩ := prefixOrdered code inj adj 51 ch h
  exact noOrdered52_of_cases c2 c3 c4 c5 c6 c7 ⟨p,hp⟩
end Integration

namespace Integration
variable {V : Type} (mem : V → Fin 7 → Prop) [∀ a i, Decidable (mem a i)]
def bits (x : V) : Word 7 := fun i => decide (mem x i)
theorem bits_inj (ext : ∀ x y, (∀ i, mem x i ↔ mem y i) → x = y) :
    Function.Injective (bits mem) := by
  intro x y h
  apply ext x y
  intro i
  have hi := congrFun h i
  simpa [bits] using hi

theorem bits_adj (x y : V) :
    wordAdj (bits mem x) (bits mem y) ↔
    ∃ i, ∀ j, (¬ (mem x j ↔ mem y j)) ↔ j = i := by
  constructor
  · rintro ⟨i,ne,same⟩
    refine ⟨i, fun j => ⟨fun h => Classical.byContradiction fun d => h ?_, ?_⟩⟩
    · simpa [bits] using same j d
    · rintro rfl h
      apply ne
      simpa [bits] using h
  · rintro ⟨i,h⟩
    refine ⟨i, fun e => (h i).mpr rfl ?_, fun j d => ?_⟩
    · simpa [bits] using e
    · have he := Classical.byContradiction fun hn => d ((h j).mp hn)
      simpa [bits] using he
end Integration
#print axioms Integration.upper_of_cases
#print axioms Integration.bits_adj
