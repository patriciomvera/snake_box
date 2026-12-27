import Test32
import BandD
namespace Dispatch3
open SnakeCross3PortColor SFE SPL SPP SFS SnakeForestCert C3Rows C3Rank12 C3Affine DepthNine
def fresh (e : Row) := FastBand.band 7 9 e.2 15 e.1.1.x e.1.1.free e.1.1.selected e.1.2
theorem xsSmall : bundle.all (fun e => decide (e.1.1.x < 64)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem acceptedD (cert : bundle.all fresh = true) (bank24OK : originals.all goodPair = true) {s : Nat} (hs : 7 ≤ s ∧ s ≤ 9) : C3Banks.Ranked 24 s := by
  apply ranked_of_rows
  intro m hm x y z mark
  unfold masks at hm
  rw [show 24-s=15-s+9 by omega] at hm
  obtain ⟨w,hw,u⟩ := DepthNine.reach s 9 start m hm
  rw [selected] at hw
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
  have hx : e.1.1.x < 64 := of_decide_eq_true (List.all_eq_true.mp xsSmall e he)
  have found : m ∈ e.2 := FastBand.sound hs (by omega) _ _ _ hx u (by
    rw [show s+(15-s)=15 by omega]
    exact List.all_eq_true.mp cert e he)
  have hm' : m ∈ available := List.contains_iff_mem.mp (List.all_eq_true.mp linked m (List.mem_flatMap.mpr ⟨e,he,found⟩))
  have donor : ∀ v ∈ donors, ∀ X Y Z, Marked 24 s v X Y Z → LightExcluded s 24 v X Y Z := by
    intro v hv X Y Z h
    obtain ⟨⟨j,d⟩,hj,rfl⟩ := List.mem_map.mp hv
    exact Pool.applyCheck (lo:=7) (d:=d) (List.all_eq_true.mp bank24OK (j,d) hj) hs.1 h
  rcases List.mem_append.mp hm' with h | h
  · exact donor _ h _ _ _ mark
  obtain ⟨⟨a,d,b,ps⟩,ha,rfl⟩ := List.mem_map.mp h
  exact useAny (List.all_eq_true.mp imgsOK (a,d,b,ps) ha) donor mark
end Dispatch3
#print axioms Dispatch3.acceptedD
