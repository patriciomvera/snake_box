import Lean
namespace Component26

def step (x y : Nat) := (List.range 6).any fun i => x ^^^ (1 <<< i) == y
def sites (m : Nat) := (List.range 64).filter m.testBit
def good (m tag : Nat) : Bool :=
  let s := sites m
  let side := tag.testBit
  if tag < 64 then
    m.testBit tag && s.all fun y => !(step tag y)
  else
    (s.filter side).length ≤ 14 && (s.filter (fun i => !(side i))).length ≤ 14 &&
      s.all fun i => (List.range 6).all fun j =>
        let y := i ^^^ (1 <<< j)
        !m.testBit y || side i == side y

def restored : List Nat := [6416268772469163147, 9917834937763153035, 10638799968620798411, 11640446539105882251, 11640447621437640843, 11640448600690184331, 13878729782008795275, 13878729919447748747, 13878737478590189707, 13878737616029143179, 13882094425029526667, 13882128509889987723, 13946279652714926219, 13946279652851238027, 13946279652985193611, 13946279653117576331, 13946279653250748555, 13946279653251531915, 13946281851738181771, 13946281852274004107, 13946323616000159883, 13953571614366942347, 14059829242421604555, 14059830324736848075, 14095156551022047435, 14486711608135697547, 14486711608402035851, 14493440619564024971, 14494073920542782603, 15064016785503208587, 15097520004313171083, 15098919682481374347, 15098919682615329931, 15099456244289684619, 15099490329150145675, 15566457315395683467, 15637389009510253707, 15639351637765833867, 16216096063932911755]

def tags : List Nat := [645186699, 911525003, 20, 508874891, 508874891, 508874891, 1044697227, 1044697227, 1044697227, 1044697227, 1045480587, 1045480587, 508874891, 645186699, 779142283, 911525003, 1044697227, 1045480587, 508874891, 1044697227, 508866699, 1045480587, 4503806325846219, 4503806325846219, 4503806325846219, 645186699, 911525003, 911525003, 25, 779142283, 779142283, 645186699, 779142283, 779142283, 779142283, 661701771, 645186699, 645186699, 508874891]

set_option maxHeartbeats 5000000 in
theorem checked (m : Nat) (hm : m ∈ restored) : ∃ t, good m t := by
  have ok : restored.all (fun a => tags.any (good a)) := by decide +kernel
  exact List.any_eq_true.mp (List.all_eq_true.mp ok m hm) |>.imp fun _ h => h.2

theorem small (m : Nat) (hm : m ∈ restored)
    (live : ∀ z, z < 64 → m.testBit z → ∃ y ∈ sites m, step z y)
    (n : Nat) (p : Fin (n+1) → Nat)
    (inj : ∀ i j, p i = p j → i=j)
    (mem : ∀ i, p i ∈ sites m)
    (adj : ∀ i j, i.val+1=j.val → step (p i) (p j)) : n ≤ 13 := by
  obtain ⟨tag,ok⟩ := checked m hm
  unfold good at ok
  dsimp only at ok
  split at ok
  next lt =>
    obtain ⟨hit,iso⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨y,hy,e⟩ := live tag lt hit
    have no := List.all_eq_true.mp iso y hy
    simp [e] at no
  next ge =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨l,r⟩,keep⟩ := ok
    have same (i : Fin (n+1)) : tag.testBit (p i) = tag.testBit (p 0) := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        obtain ⟨j,hj,hit⟩ := List.any_eq_true.mp (adj i.castSucc i.succ rfl)
        have e := List.all_eq_true.mp (List.all_eq_true.mp keep _ (mem i.castSucc)) j hj
        have yes := (List.mem_filter.mp (mem i.succ)).2
        rw [beq_iff_eq.mp hit,yes] at e
        simp at e
        exact e.symm.trans ih
    let s := (sites m).filter (fun z => tag.testBit z == tag.testBit (p 0))
    have bound : s.length ≤ 14 := by
      unfold s
      have t : ∀ x : Bool, (x == true) = x := by decide
      have f : ∀ x : Bool, (x == false) = (!x) := by decide
      cases tag.testBit (p 0)
      · simpa only [f] using r
      · simpa only [t] using l
    have nd : ((List.finRange (n+1)).map p).Nodup := by
      rw [List.Nodup,List.pairwise_map]
      exact (List.nodup_finRange _).imp (fun {i j} e h => e (inj i j h))
    have sub : (List.finRange (n+1)).map p ⊆ s := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
      exact List.mem_filter.mpr ⟨mem i,beq_iff_eq.mpr (same i)⟩
    have le := Nat.le_trans (nd.length_le_of_subset sub) bound
    simp only [List.length_map,List.length_finRange] at le
    omega
#print axioms small
end Component26
