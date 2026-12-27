import Transfer
namespace Census
open SnakeCut SnakePairPacking SnakeCross45Parallel Q7.Orbit012347
theorem apartFacing (p : Path) (ord : Good p) (i j : Fin 52)
    (s : (p i).1 = (p j).1) (gap : i.val+1 < j.val) :
    IndependentPorts (col p i) (col p j) := by
  constructor
  · intro e
    have q := ord.1 (show p i = p j from Prod.ext s (pack_injective e))
    omega
  · apply Bool.eq_false_iff.mpr
    intro yes
    have h := (ord.2 i j).mp (Or.inl ⟨s,(packAdj _ _).mp yes⟩)
    omega

theorem facingIndependent (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    (Ports p a b c d e len).Pairwise IndependentPorts := by
  let i : Fin 52 := ⟨a,by omega⟩
  let j : Fin 52 := ⟨a+1+b+1,by omega⟩
  let k : Fin 52 := ⟨a+1+b+1+c,by omega⟩
  let l : Fin 52 := ⟨a+1+b+1+c+1+d+1,by omega⟩
  have s := sides p a b c d e len sh
  have si : (p i).1 = (p 0).1 := by rw [s,side,if_pos (by simp [i])]
  have sj : (p j).1 = (p 0).1 := by rw [s,side,if_pos (by simp only [j];omega)]
  have sk : (p k).1 = (p 0).1 := by rw [s,side,if_pos (by simp only [k];omega)]
  have sl : (p l).1 = (p 0).1 := by rw [s,side,if_pos (by simp only [l];omega)]
  change List.Pairwise IndependentPorts [col p i,col p j,col p k,col p l]
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,List.Pairwise.nil,and_true]
  exact ⟨⟨apartFacing p ord i j (si.trans sj.symm) (by simp [i,j];omega),
          apartFacing p ord i k (si.trans sk.symm) (by simp [i,k];omega),
          apartFacing p ord i l (si.trans sl.symm) (by simp [i,l];omega)⟩,
         ⟨apartFacing p ord j k (sj.trans sk.symm) (by simp [j,k];omega),
          apartFacing p ord j l (sj.trans sl.symm) (by simp [j,l];omega)⟩,
          apartFacing p ord k l (sk.trans sl.symm) (by simp [k,l];omega),by simp⟩

def PhysicalBudgetExcluded (B : Nat → Prop) : Prop :=
  ∀ (p : Path) (a b c d e : Nat), a+b+c+d+e=47 → Good p → Shape p a b c d e →
    2≤b → 2≤c → 2≤d → B (b+d) → False
#print axioms facingIndependent
