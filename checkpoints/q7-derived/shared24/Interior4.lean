import Interior
section
namespace C3Low
open SFE SPL SPP SFS
  SnakeForestCert C3Rows
open C3Rank12
def leaf (v : C3Rank12.Node) := eM l6 12 24 5 v.1 v.2
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem split_front (k : Nat) (v : C3Rank12.Node) {m : Nat}
    (mem : m ∈ eM l6 12 24 (5+k) v.1 v.2) :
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
theorem low_front {r m : Nat} (hr : r = 12) (h : m ∈ masks 24 r) : ∃ w ∈ stems, m ∈ leaf w := by
  subst r
  exact split_front 7 (starting l6,startAvailable l6) h
set_option maxHeartbeats 600000000 in
theorem children {s : State} {a : Nat} {l : List Nat}
    (kids : ∀ t ∈ next l6 s,
      (eM l6 12 24 4 t (xS l6 t.x a)).all l.contains = true) :
    (eM l6 12 24 5 s a).all l.contains = true := by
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
def l00 : List Nat := [277689567220625611,5937441081556758731,5937448778138153163,6043846319318266059,6513338881761374411,9339492646033322187,9448143086555263179,9448144168870506699,9481920083626586315,9483045983533428939,9483045983667384523,9483470395155706059,9483606734597550283,9483610015936049355,10491851320959725771,10491853519982981323,13915712800081342667,13915714999104598219,13935134711061180619,13935136910084436171,13935416203202818251,13937667985836634315,13937670184859889867,14057577305035010251,14059829104848433355,14059830187163676875,14079393952325202123,14079530291767046347,14079533573105545419,14081782074400862411,14095156396269269195,14095156413448876235,15070042933850042571,15072576208625496267,15142798719768096971,15142806416349491403,15214301058406052043,15214439596871151819,15718696519972712651]
open SFS
set_option maxHeartbeats 600000000 in
theorem f00_0 :
    (eM l6 12 24 4 ⟨29,18446620054636462080,536899787,5⟩
      (xS l6 29 r00.2)).all l00.contains = true := by
  decide +kernel
end C3Low
end
#print axioms C3Low.f00_0
