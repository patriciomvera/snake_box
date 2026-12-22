import Block0
import Block1
import Block2
import Block3
import Block4
import Block5
import Block6
import Ant0
import Ant1
import Ant2
import Ant3
import Root25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
theorem mergeA (a b : List (List N)) (ha : blockA (productA a)) (hb : blockA (productA b)) :
    blockA (productA (a ++ b)) := by
  intro r hr
  rw [productA,List.flatMap_append,List.mem_append] at hr
  exact hr.elim (ha r) (hb r)
set_option maxRecDepth 8192 in
theorem normalizedA : blockA (menu 2147483649 2) := by
  rw [menu,if_neg (by decide),if_pos rfl]
  rw [options,LHS,RHS]
  exact (mergeA _ _ (mergeA _ _ (mergeA _ _ (mergeA _ _ (mergeA _ _ (mergeA _ _ B0 B1) B2) B3) B4) B5) B6)
def checkedA := ap0 ++ ap1 ++ ap2 ++ ap3
theorem banksA : checkedA.all (passes 2147483649) := by
  simp only [checkedA,List.all_append,ap0_ok,ap1_ok,ap2_ok,ap3_ok,Bool.and_self]
theorem exactA : idsA = checkedA.map Prod.fst ∧ ∀ t ∈ checkedA, t.2.2.2 = [] := by decide +kernel

theorem excludeA (x : X) (hx : ordered 26 x)
    (E : N ≃ W) (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (db : ∀ i : N, (2147483649:Nat).testBit i.val = true ↔ doubl x (E i) = 1)
    (l : List N) (h : l ∈ menu 2147483649 2) (inl : ∀ i, i ∈ l ↔ hole x (E i) = 1) :
    False := by
  obtain ⟨H,hl,F,adj,fix,hit⟩ := normalizedA l h
  have hm : ∀ i, cell25 2147483649 H i = mass x (E (F i)) := by
    intro i
    have t := columnTypes 26 x hx (E (F i))
    have ind := (hit i).trans (inl (F i))
    unfold hole at ind
    rw [cell25,fix i]
    split
    next a => have := (db _).mp a; omega
    next a =>
      have := mt (db _).mpr a
      split
      next b => have := ind.mp b; omega
      next b => have := mt ind.mpr b; omega
  rw [exactA.1] at hl
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
  obtain ⟨lt,dis,ok⟩ := unpack banksA t ht
  obtain ⟨r,m,mem,_⟩ := layerRoot 26 x rfl hx 2147483649 t.1 (F.trans E)
    (fun i j => (congrArg (· = true) (adj i j)).to_iff.trans (hE _ _))
    hm (by decide) lt dis _ _ _ ok
  rw [exactA.2 t ht] at mem
  exact List.not_mem_nil mem
#print axioms excludeA
end Q6TwoAxis.Mid25
