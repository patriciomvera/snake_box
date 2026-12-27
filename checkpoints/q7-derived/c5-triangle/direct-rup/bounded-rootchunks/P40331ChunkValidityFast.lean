import P40331RootLink
import P40331RootChunks
namespace Q7.KReach.P40331ChunkValidityFast
open Wedge CertK Q7.KReach Q7.KReach.P40331Public Q7Rup
open Q7Direct.P40331RootChunks
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem flat : chunks.toList.flatten = Q7Direct.P40331Roots.words := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem sound {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 40, 48, 33] ⊆ d) (fit : Wedge.KFifth.Fits [0, 40, 48, 33] [34] d) : ValidRoots (total t p d) := by
  intro j hj w hw
  apply P40331RootLink.sound h ori sub fit w
  rw [← flat]
  have b : j < chunks.size := by exact hj
  apply List.mem_flatten_of_mem (l := get j) _ hw
  unfold get
  rw [getElem!_pos chunks j b]
  exact Array.getElem_mem_toList b
end Q7.KReach.P40331ChunkValidityFast
#print axioms Q7.KReach.P40331ChunkValidityFast.sound
