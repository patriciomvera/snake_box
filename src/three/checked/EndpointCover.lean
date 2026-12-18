import TreeRows
namespace C3Sat
open C3Rows SnakeCut SnakeOneCrossing SnakeTwoForest SnakePairPacking
  SnakeCross3PortColor LeftToSolvePilot SnakeForestCert

def nbr (m p : Nat) : List Nat :=
  (List.range 64).filter fun q => m.testBit q && singleFlip 6 p q

def ends (m : Nat) := (List.range 64).filter fun p => m.testBit p && decide ((nbr m p).length ≤ 1)

private theorem unpacked {p : Nat} (hp : p<64) : ∃ w : Word 6, pack w=p := by
  let w : Word 6 := fun i => p.testBit i.val
  refine ⟨w,Nat.eq_of_testBit_eq ?_⟩
  intro i
  by_cases hi : i<6
  · exact pack_bit w ⟨i,hi⟩
  have le : 2^6 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt w) le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hp le)]

private theorem endpoint {m k : Nat} {a : Fin (k+1) → Word 6} {i : Fin (k+1)}
    (ord : Ordered (@wordAdj 6) a) (e : i.val=0 ∨ i.val=k)
    (occ : m.testBit (pack (a i)) = true)
    (locality : ∀ w, m.testBit (pack w) = true → wordAdj (a i) w → ∃ j, w=a j) :
    pack (a i) ∈ ends m := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (pack_lt _),Bool.and_eq_true_iff.mpr ⟨occ,decide_eq_true ?_⟩⟩
  let j : Fin (k+1) := ⟨if i.val=0 then min k 1 else k-1,by split <;> omega⟩
  have sub : nbr m (pack (a i)) ⊆ [pack (a j)] := by
    intro v mem
    obtain ⟨bound,h⟩ := List.mem_filter.mp mem
    obtain ⟨w,rfl⟩ := unpacked (List.mem_range.mp bound)
    obtain ⟨bit,edge⟩ := Bool.and_eq_true_iff.mp h
    have adj := (packAdj _ _).mp edge
    obtain ⟨l,rfl⟩ := locality w bit adj
    have step := (ord.2 i l).mp adj
    have eq : l=j := Fin.ext (by simp only [j]; split <;> omega)
    simp [eq]
  exact List.Nodup.length_le_of_subset (List.nodup_range.filter _) sub

attribute [local irreducible] ends pack
theorem marked_ends {n s m x y z : Nat} (h : Marked n s m x y z) :
    x ∈ ends m ∧ y ∈ ends m ∧ z ∈ ends m ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨a,c,H,f,_,_,mc,iso,supp,hx,hy,hz⟩ := h
  subst x y z
  have left : Ordered (@wordAdj 6) (f ∘ H.left) :=
    ⟨fun _ _ e => H.leftOrdered.1 (iso.1 e),fun i j => (iso.2 _ _).trans (H.leftOrdered.2 i j)⟩
  have right : Ordered (@wordAdj 6) (f ∘ H.right) :=
    ⟨fun _ _ e => H.rightOrdered.1 (iso.1 e),fun i j => (iso.2 _ _).trans (H.rightOrdered.2 i j)⟩
  have endR : ∀ j : Fin (c+1), j.val=0 ∨ j.val=c → pack (f (H.right j)) ∈ ends m := by
    intro j hj
    refine endpoint (m:=m) (i:=j) right hj ((supp (f (H.right j))).mpr (.inr ⟨j,rfl⟩)) ?_
    intro w bit edge
    rcases (supp w).mp bit with ⟨i,rfl⟩|r
    · exact False.elim ((H.apart i j).2 ((iso.2 _ _).mp (wordAdj_sym 6 edge)))
    · exact r
  refine ⟨endpoint (m:=m) left (i:=Fin.last a) (.inr rfl) ((supp (f (H.left (Fin.last a)))).mpr (.inl ⟨Fin.last a,rfl⟩)) ?_,
    endR 0 (.inl rfl),endR (Fin.last c) (.inr rfl),?_,?_,?_⟩
  · intro w bit edge
    rcases (supp w).mp bit with l|⟨j,rfl⟩
    · exact l
    · exact False.elim ((H.apart (Fin.last a) j).2 ((iso.2 _ _).mp edge))
  · exact fun e => (H.apart (Fin.last a) 0).1 (iso.1 (pack_injective e))
  · exact fun e => (H.apart (Fin.last a) (Fin.last c)).1 (iso.1 (pack_injective e))
  · intro e
    have eq := congrArg Fin.val (H.rightOrdered.1 (iso.1 (pack_injective e)))
    change 0=c at eq
    omega
end C3Sat
