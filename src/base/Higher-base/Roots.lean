import Normalize
import Endpoint
namespace Higher
open SnakeCut SnakeOneCrossing SnakeAllCrossings SnakeCrossingCaps Q7.Orbit001247
set_option maxHeartbeats 0
set_option maxRecDepth 32000

def width (k : Nat) := (k+1)/2
def candidates (n : Nat) := ((Census.rows 6 0).map Census.readRow).filterMap
      (fun r => if n = 3 ∧ r[3]? ≠ some 0 then none else some (r.take n))
def raw (k : Nat) := (candidates (width k)).filter fun s =>
  decide s.Nodup && (s.all odd6 || s.all (fun x => !odd6 x))
def roots (k : Nat) := (raw k).filter fun s => decide (cube.countP (near s) ≤ 2*s.length + cap k)

theorem rootCover {k} (lo : 5 ≤ k) (hi : k ≤ 7) (hw : CaseWitness k) :
    ∃ s ∈ roots k, ¬ Banned k s := by
  obtain ⟨i,x,g,rfl⟩ := hw
  let p : Path := fun j => splitWord (swapWord i (x j))
  have ord : Good p := by
    refine ⟨?_,fun a b => (arbitrary_cut_adj i _ _).symm.trans (g.2 a b)⟩
    intro a b eq
    have t := congrArg (fun z => swapWord i (joinWord z)) eq
    apply g.1
    simpa [p,join_split,swapWord_invol] using t
  have e : crossings p = count i x := by simp [crossings,tailSides,p,count,sideSequence]
  obtain ⟨w,d,h⟩ := sheetOf ord
  obtain ⟨b,s,sub,len,nd,m⟩ := majority d (width (count i x)) (by rw [h.size,e]; unfold width; omega)
  have t := fun z hz => (h.ports z).mp (sub hz)
  obtain ⟨f,iso,mem⟩ := normalize s (by rw [len]; unfold width; omega) t
  obtain ⟨dn,c,mono⟩ := routed s (nd h.distinct) t iso b m
  have movedAll : ∀ y ∈ s.map (act f), Double (movePath f p) y := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact movedDouble (t z hz)
  obtain ⟨w',d',h'⟩ := sheetOf (moved iso ord)
  have cut := h'.cut (s.map (act f)) (fun y hy => (h'.ports y).mpr (movedAll y hy)) c mono
  rw [show crossings (movePath f p) = count i x from e] at cut
  refine ⟨s.map (act f),List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨?_,?_⟩,decide_eq_true cut⟩,
    fun z => z _ (moved iso ord) e movedAll⟩
  · rw [←len]; exact mem
  · simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,List.all_eq_true]
    exact ⟨dn,by cases c; exact .inr (fun y hy => by simp [mono y hy]); exact .inl mono⟩

theorem discharge {k} (a : 5 ≤ k) (b : k ≤ 7) (r : ∀ s ∈ roots k, Banned k s) :
    ¬ CaseWitness k := by
  intro w
  obtain ⟨s,m,h⟩ := rootCover a b w
  exact h (r s m)
#print axioms discharge
#eval [5,6,7].map fun k => ((raw k).length,roots k)
