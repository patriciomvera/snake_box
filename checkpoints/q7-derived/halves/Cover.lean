import C26
import R26
import Small
import QBound
import QMin
import CExtra
import RExtra
import QGlue
import Common13
namespace Q6TwoAxis.Pair26

def charts (k : ℤ) : List Nat := if k=1 then [1] else if k=2 then [9,129,2147483649] else if k=3 then [22,8201,268435465] else charts4

theorem pairCover (u : Nat) (x : X) (hx : ordered u x) (k : ℤ)
    (hk : k=1 ∨ k=2 ∨ k=3 ∨ k=4) (D : Nat) (hd : D ∈ charts k) (E : N ≃ W)
    (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (db : ∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1)
    (notstar : D ≠ 278) (shape : Shape k D (fun i => hole x (E i))) :
    ∃ H, (D,H) ∈ labels26 ∧ ∃ G : N ≃ W,
      (∀ i j, near i j = true ↔ edge (G i) (G j)) ∧
      (∀ i : N, H.testBit i.val = true ↔ hole x (G i) = 1) ∧
      ∀ i, occupancy D H i = mass x (G i) := by
  have rows : ∃ l ∈ family D, ∀ i, i ∈ l ↔ hole x (E i) = 1 := by
    rcases hk with rfl|rfl|rfl|rfl
    · change D ∈ ([1] : List Nat) at hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl
      · exact case1 _ shape
    · change D ∈ ([9, 129, 2147483649] : List Nat) at hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl
      · exact case9 _ shape
      · exact case129 _ shape
      · exact case2147483649 _ shape
    · change D ∈ ([22, 8201, 268435465] : List Nat) at hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl
      · exact case22 _ shape
      · exact case8201 _ shape
      · exact case268435465 _ shape
    · change D ∈ ([278, 105, 32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] : List Nat) at hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · contradiction
      · exact case105 _ shape
      · exact case32790 _ shape
      · exact case16777238 _ shape
      · exact case134217750 _ shape
      · exact case24585 _ shape
      · exact case2105353 _ shape
      · exact case268443657 _ shape
      · exact case2415919113 _ shape
  have zone : D ∈ zones := by
    rcases hk with rfl|rfl|rfl|rfl <;> simp [charts,charts4,zones] at hd ⊢ <;> omega
  obtain ⟨l,h,inl⟩ := rows
  obtain ⟨H,hl,F,adj,fix,hit⟩ := reduce26 D zone l h
  refine ⟨H,hl,F.trans E,fun i j => ?_,fun i => (hit i).trans (inl (F i)),fun i => ?_⟩
  · change near i j = true ↔ edge (E (F i)) (E (F j))
    rw [adj i j,hE]
  · change occupancy D H i = mass x (E (F i))
    have t := columnTypes u x hx (E (F i))
    have ind := (hit i).trans (inl (F i))
    unfold hole at ind
    rw [occupancy,fix i]
    split
    next a => have := (db _).mp a; omega
    next a =>
      have := mt (db _).mpr a
      split
      next b => have := ind.mp b; omega
      next b => have := mt ind.mpr b; omega

open Area in
set_option maxHeartbeats 5000000 in
theorem cover (u : Nat) (x : X) (hu : 13 ≤ u ∧ u ≤ 26) (hx : ordered u x)
    (lo : 1 ≤ count u x) (hi : count u x ≤ 4)  :
    ∃ D H, (D,H) ∈ labels26 ++ Extra.labels26 ∧ ∃ G : N ≃ W,
      (∀ i j, near i j = true ↔ edge (G i) (G j)) ∧
      ∀ i, occupancy D H i = mass x (G i) := by
  obtain ⟨_,_,_,ct,ch,need,indep⟩ := bounds u x hu hx hi
  have cap : ∀ c : Bool, (∑ z, if color z = c then hole x z else 0) ≤ 5 := fun c => by have := ch c; split_ifs at * <;> omega
  have hk : count u x = 1 ∨ count u x = 2 ∨ count u x = 3 ∨ count u x = 4 := by omega
  have chart : ∃ E : N ≃ W, (∀ i j, near i j = true ↔ edge (E i) (E j)) ∧
      ∃ D ∈ charts (count u x), ∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1 := by
    by_cases sm : count u x ≤ 2
    · obtain ⟨E,e,D,d,b⟩ := smallPorts u x hx (by omega) cap need indep
      refine ⟨E,e,D,?_,b⟩
      unfold charts
      split_ifs at * <;> first | assumption | omega
    by_cases four : count u x = 4
    · rw [four]
      exact portChart4 u x hx four cap need indep
    have ht : count u x = 3 := by omega
    obtain ⟨a,b,c,ab,ac,bc,same,found⟩ := ports3 u x hx ht
    have ha := (found a).mpr (.inl rfl)
    have hb := (found b).mpr (.inr (.inl rfl))
    have hc := (found c).mpr (.inr (.inr rfl))
    obtain ⟨E,hE,D,hd,ports⟩ := portChart u x hx a b c ab ac bc same
      (indep a c ha hc) (indep b c hb hc) cap (need a ha) (need b hb) (need c hc)
    rw [ht]
    exact ⟨E,hE,D,hd,fun i => (ports i).trans (found (E i)).symm⟩
  obtain ⟨E,hE,D,hd,db⟩ := chart
  let f := fun i => hole x (E i)
  have hw : Wide.Shape (count u x) D f := Wide.ofPair u x hx _ ct cap need E hE D db
  by_cases hExcess : Area.score f (Area.side false) > 4 ∨ Area.score f (Area.side true) > 4
  · have k4 : count u x = 4 := by
      by_contra ne
      have sh := ofPair u x hx (count u x) ct (fun c => by
        have := ch c
        split_ifs at * <;> omega) need E hE D db
      have a := sh.cap false
      have b := sh.cap true
      unfold f at hExcess
      split_ifs at * <;> omega
    rw [k4] at hd hw
    have both : D ∈ Extra.zones ∧ ∃ l ∈ Extra.family D, ∀ i, i ∈ l ↔ f i = 1 := by
      simp only [show charts 4 = charts4 from rfl,charts4,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨by decide,Extra.case278 _ hw hExcess⟩
      · exact ⟨by decide,Extra.case105 _ hw hExcess⟩
      · exact ⟨by decide,Extra.case32790 _ hw hExcess⟩
      · exact ⟨by decide,Extra.case16777238 _ hw hExcess⟩
      · exact ⟨by decide,Extra.case134217750 _ hw hExcess⟩
      · exact False.elim (Extra.case24585 _ hw hExcess)
      · exact False.elim (Extra.case2105353 _ hw hExcess)
      · exact False.elim (Extra.case268443657 _ hw hExcess)
      · exact False.elim (Extra.case2415919113 _ hw hExcess)
    obtain ⟨zone,l,h,inl⟩ := both
    obtain ⟨H,hl,F,adj,fix,hit⟩ := Extra.reduce26 D zone l h
    refine ⟨D,H,List.mem_append.mpr (.inr hl),F.trans E,fun i j => ?_,fun i => ?_⟩
    · change near i j = true ↔ edge (E (F i)) (E (F j))
      rw [adj i j,hE]
    · change occupancy D H i = mass x (E (F i))
      have t := columnTypes u x hx (E (F i))
      have ind := (hit i).trans (inl (F i))
      unfold f hole at ind
      rw [occupancy,fix i]
      split
      next a => have := (db _).mp a; omega
      next a =>
        have := mt (db _).mpr a
        split
        next b => have := ind.mp b; omega
        next b => have := mt ind.mpr b; omega

  have sh : Shape (count u x) D f := by
    refine ⟨hw.bit,hw.total,?_,hw.port⟩
    intro c
    split
    next eq =>
      have b := ofPair u x hx (count u x) ct (fun c => by
        have := ch c
        split_ifs at * <;> omega) need E hE D db
      exact (b.cap c).trans (by rw [if_pos eq])
    next => cases c <;> omega
  have ns : D ≠ 278 := by
    rintro rfl
    have a := sh.cap false
    have v : Area.score f (Area.side false) ≤ 4 := a.trans (by split <;> omega)
    have r0 := sh.bit 0
    have r1 := sh.bit 1
    have r2 := sh.bit 2
    have r3 := sh.bit 3
    have r4 := sh.bit 4
    have r5 := sh.bit 5
    have r6 := sh.bit 6
    have r7 := sh.bit 7
    have r8 := sh.bit 8
    have r9 := sh.bit 9
    have r10 := sh.bit 10
    have r11 := sh.bit 11
    have r12 := sh.bit 12
    have r13 := sh.bit 13
    have r14 := sh.bit 14
    have r15 := sh.bit 15
    have r16 := sh.bit 16
    have r17 := sh.bit 17
    have r18 := sh.bit 18
    have r19 := sh.bit 19
    have r20 := sh.bit 20
    have r21 := sh.bit 21
    have r22 := sh.bit 22
    have r23 := sh.bit 23
    have r24 := sh.bit 24
    have r25 := sh.bit 25
    have r26 := sh.bit 26
    have r27 := sh.bit 27
    have r28 := sh.bit 28
    have r29 := sh.bit 29
    have r30 := sh.bit 30
    have r31 := sh.bit 31
    obtain ⟨e1,t1⟩ := sh.port 1 (by decide)
    rw [show neighbors 1 = [0,3,5,9,17] from by decide +kernel] at t1
    obtain ⟨e2,t2⟩ := sh.port 2 (by decide)
    rw [show neighbors 2 = [0,3,6,10,18] from by decide +kernel] at t2
    obtain ⟨e4,t4⟩ := sh.port 4 (by decide)
    rw [show neighbors 4 = [0,5,6,12,20] from by decide +kernel] at t4
    obtain ⟨e8,t8⟩ := sh.port 8 (by decide)
    rw [show neighbors 8 = [0,9,10,12,24] from by decide +kernel] at t8
    rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at v
    simp only [Area.score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at v t1 t2 t4 t8
    omega
  obtain ⟨H,lab,G,hG,_,hm⟩ := pairCover u x hx _ hk D hd E hE db ns sh
  exact ⟨D,H,List.mem_append.mpr (.inl lab),G,hG,hm⟩
#print axioms cover
end Q6TwoAxis.Pair26
