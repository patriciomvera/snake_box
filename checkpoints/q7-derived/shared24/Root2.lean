import Quick
section
namespace C3Low
open SFE SPL SPP SFS
  SnakeForestCert C3Rows
open C3Rank12
def leaf (v : C3Rank12.Node) := eM l6 0 24 17 v.1 v.2
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem split_front (k : Nat) (v : C3Rank12.Node) {m : Nat}
    (mem : m ∈ eM l6 0 24 (17+k) v.1 v.2) :
    ∃ w ∈ front k v, m ∈ leaf w := by
  induction k generalizing v with
  | zero => exact ⟨v,List.mem_cons_self,mem⟩
  | succ k ih =>
    rw [Nat.add_succ,eM] at mem
    split at mem
    · obtain ⟨t,ht,child⟩ := List.mem_flatMap.mp mem
      obtain ⟨w,hw,hit⟩ := ih (t,xS l6 t.x v.2) child
      exact ⟨w,List.mem_flatMap.mpr ⟨t,ht,hw⟩,hit⟩
    · simp at mem

set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem low_front {r m : Nat} (hr : r = 0) (h : m ∈ masks 24 r) : ∃ w ∈ stems, m ∈ leaf w := by
  subst r
  exact split_front 7 (starting l6,startAvailable l6) h
set_option maxHeartbeats 600000000 in
theorem children {s : State} {a : Nat} {l : List Nat}
    (kids : ∀ t ∈ next l6 s,
      (eM l6 0 24 16 t (xS l6 t.x a)).all l.contains = true) :
    (eM l6 0 24 17 s a).all l.contains = true := by
  apply List.all_eq_true.mpr
  intro m mem
  rw [eM] at mem
  split at mem
  · obtain ⟨t,h,u⟩ := List.mem_flatMap.mp mem
    exact List.all_eq_true.mp (kids t h) m u
  · simp at mem
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r00 : State × Nat := (⟨13,18446655239545421824,28875,4⟩,18446620054636462080)
def l00 : List Nat := [264602097512640715,280364696208437451,4876288115938980043,4880791509408968907,4880791578127397067,9308530520865665227,9308532719888920779,9342026041097744587,9342028240121000139,9450395025819332811,10492414202163261643,10492414202194718923,10492416401186517195,10492416401217974475,10636528290727489739,13938230798351102155,13938230935621234891,13938232997374357707,13938233134644490443,14080096385620013259,15073139021139964107,15073139158410096843,15106204771777016011,15140690867933966539,15140690868051407051,15215002409385619659,15250329717986062539,15714192851626913995]
open SFS
set_option maxHeartbeats 600000000 in
theorem f00_0 :
    (eM l6 0 24 16 ⟨29,18446620054636462080,536899787,5⟩
      (xS l6 29 r00.2)).all l00.contains = true := by
  decide +kernel
end C3Low
end
#print axioms C3Low.f00_0
