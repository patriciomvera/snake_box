import R7Bridge
import R21Bridge
import SixCheck26
namespace ApplySix
open SnakeCut SnakePairPacking Q7.Orbit001247 Higher
def restore27 (z : Fin 52 → Bool × Fin 64) : Path :=
  fun i => ((z i).1,fun j => (z i).2.val.testBit j.val)
theorem back27 (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    col (restore27 z) i = (z i).2.val := by
  exact (show ∀ y : Fin 64, pack (fun j : Fin 6 => y.val.testBit j.val) = y.val by decide) (z i).2
theorem link27 {z : Fin 52 → Bool × Fin 64} {d : List Nat}
    (inj : Function.Injective z)
    (adj : ∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
      ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val)
    (nd : d.Nodup) (len : d.length = 6)
    (mem : ∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) :
    crossings (restore27 z) = 6 ∧ ∃ w, Sheet (restore27 z) 6 w d := by
  let p := restore27 z
  have pair (i j) : (p i).2=(p j).2 ↔ (z i).2=(z j).2 := by
    rw [← Wedge.pack_injective.eq_iff]
    change col (restore27 z) i = col (restore27 z) j ↔ _
    rw [back27,back27,Fin.val_inj]
  have g : Good p := by
    constructor
    · intro i j e
      apply inj
      exact Prod.ext (show (p i).1 = (p j).1 from congrArg Prod.fst e) ((pair i j).mp (congrArg Prod.snd e))
    intro i j
    unfold productAdj
    rw [← adj_pack,pair]
    change ((z i).1=(z j).1 ∧ adjacent (col (restore27 z) i) (col (restore27 z) j)) ∨ _ ↔ _
    rw [back27,back27]
    exact adj i j
  have ports (x) : x ∈ d ↔ Double p x := by
    unfold Double p
    simp only [back27]
    exact mem x
  obtain ⟨w,u,h⟩ := sheetOf g
  have perm : d.Perm u := List.perm_ext_iff_of_nodup nd h.distinct |>.mpr fun x =>
    (ports x).trans (h.ports x).symm
  have eq := perm.length_eq.symm.trans len
  have count := h.size.symm.trans eq
  rw [count] at h
  exact ⟨count,w,⟨h.good,h.nd,nd,h.seen,ports,len,h.area,h.balance⟩⟩
#print axioms link27
theorem use7 (refute : ∀ f, CertR7.Roots f → False) : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨z,w,d,inj,adj,ends,_,nd,_,len,_,mem,_,_,sub⟩
  obtain ⟨count,v,h⟩ := link27 inj adj nd len mem
  exact refute _ (Bridge7.linkRoots h count sub)
#print axioms use7
theorem use21 (refute : ∀ f, CertR21.Roots f → False) : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  rintro ⟨z,w,d,inj,adj,ends,_,nd,_,len,_,mem,_,_,sub⟩
  obtain ⟨count,v,h⟩ := link27 inj adj nd len mem
  exact refute _ (Bridge21.linkRoots h count sub)
#print axioms use21
end ApplySix
