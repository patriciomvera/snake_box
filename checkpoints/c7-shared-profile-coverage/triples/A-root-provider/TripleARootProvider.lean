import TripleARupRoots
import TripleARootProof000
import TripleARootProof001
import TripleARootProof002
import TripleARootProof003
import TripleARootProof004
import TripleARootProof005
import TripleARootProof006
import TripleARootProof007
import TripleARootProof008
import TripleARootProof009
import TripleARootProof010
import TripleARootProof011
import TripleARootProof012
import TripleARootProof013
import TripleARootProof014
import TripleARootProof015
import TripleARootProof016
import TripleARootProof017
namespace TripleARoot
open Wedge CertH7 Q7.OrbitH7
def stripGroup0 : List (List Nat) := [R00000Words, R00032Words, R00064Words, R00096Words, R00128Words, R00160Words, R00192Words, R00224Words]
theorem stripGroup0Sound {p : Wedge.Path} {d t : List Nat} (h : Physical d t p) : ∀ l ∈ stripGroup0, ∀ w ∈ l, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro l hl
  simp only [stripGroup0,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact R00000Proof h
  · exact R00032Proof h
  · exact R00064Proof h
  · exact R00096Proof h
  · exact R00128Proof h
  · exact R00160Proof h
  · exact R00192Proof h
  · exact R00224Proof h
def stripGroup1 : List (List Nat) := [R00256Words, R00288Words, R00320Words, R00352Words, R00384Words, R00416Words, R00448Words, R00480Words]
theorem stripGroup1Sound {p : Wedge.Path} {d t : List Nat} (h : Physical d t p) : ∀ l ∈ stripGroup1, ∀ w ∈ l, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro l hl
  simp only [stripGroup1,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact R00256Proof h
  · exact R00288Proof h
  · exact R00320Proof h
  · exact R00352Proof h
  · exact R00384Proof h
  · exact R00416Proof h
  · exact R00448Proof h
  · exact R00480Proof h
def stripGroup2 : List (List Nat) := [R00512Words, R00544Words, R00576Words, R00608Words, R00640Words, R00672Words, R00704Words, R00736Words]
theorem stripGroup2Sound {p : Wedge.Path} {d t : List Nat} (h : Physical d t p) : ∀ l ∈ stripGroup2, ∀ w ∈ l, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro l hl
  simp only [stripGroup2,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact R00512Proof h
  · exact R00544Proof h
  · exact R00576Proof h
  · exact R00608Proof h
  · exact R00640Proof h
  · exact R00672Proof h
  · exact R00704Proof h
  · exact R00736Proof h
def stripGroup3 : List (List Nat) := [R00768Words, R00800Words, R00832Words, R00864Words, R00896Words, R00928Words, R00960Words, R00992Words]
theorem stripGroup3Sound {p : Wedge.Path} {d t : List Nat} (h : Physical d t p) : ∀ l ∈ stripGroup3, ∀ w ∈ l, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro l hl
  simp only [stripGroup3,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact R00768Proof h
  · exact R00800Proof h
  · exact R00832Proof h
  · exact R00864Proof h
  · exact R00896Proof h
  · exact R00928Proof h
  · exact R00960Proof h
  · exact R00992Proof h
def stripGroup4 : List (List Nat) := [R01024Words, R01056Words, R01088Words, R01120Words, R01152Words, R01184Words, R01216Words, R01248Words]
theorem stripGroup4Sound {p : Wedge.Path} {d t : List Nat} (h : Physical d t p) : ∀ l ∈ stripGroup4, ∀ w ∈ l, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro l hl
  simp only [stripGroup4,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact R01024Proof h
  · exact R01056Proof h
  · exact R01088Proof h
  · exact R01120Proof h
  · exact R01152Proof h
  · exact R01184Proof h
  · exact R01216Proof h
  · exact R01248Proof h
def stripGroup5 : List (List Nat) := [R01280Words, R01312Words, R01344Words, R01376Words, R01408Words, R01440Words, R01472Words, R01504Words]
theorem stripGroup5Sound {p : Wedge.Path} {d t : List Nat} (h : Physical d t p) : ∀ l ∈ stripGroup5, ∀ w ∈ l, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro l hl
  simp only [stripGroup5,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact R01280Proof h
  · exact R01312Proof h
  · exact R01344Proof h
  · exact R01376Proof h
  · exact R01408Proof h
  · exact R01440Proof h
  · exact R01472Proof h
  · exact R01504Proof h
def stripGroup6 : List (List Nat) := [R01536Words, R01568Words, R01600Words, R01632Words, R01664Words, R01696Words, R01728Words, R01760Words]
theorem stripGroup6Sound {p : Wedge.Path} {d t : List Nat} (h : Physical d t p) : ∀ l ∈ stripGroup6, ∀ w ∈ l, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro l hl
  simp only [stripGroup6,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact R01536Proof h
  · exact R01568Proof h
  · exact R01600Proof h
  · exact R01632Proof h
  · exact R01664Proof h
  · exact R01696Proof h
  · exact R01728Proof h
  · exact R01760Proof h
def stripGroup7 : List (List Nat) := [R01792Words, R01824Words, R01856Words, R01888Words, R01920Words, R01952Words, R01984Words, R02016Words]
theorem stripGroup7Sound {p : Wedge.Path} {d t : List Nat} (h : Physical d t p) : ∀ l ∈ stripGroup7, ∀ w ∈ l, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro l hl
  simp only [stripGroup7,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact R01792Proof h
  · exact R01824Proof h
  · exact R01856Proof h
  · exact R01888Proof h
  · exact R01920Proof h
  · exact R01952Proof h
  · exact R01984Proof h
  · exact R02016Proof h
def stripGroup8 : List (List Nat) := [R02048Words, R02080Words, R02112Words, R02144Words, R02176Words, R02208Words, R02240Words, R02272Words]
theorem stripGroup8Sound {p : Wedge.Path} {d t : List Nat} (h : Physical d t p) : ∀ l ∈ stripGroup8, ∀ w ∈ l, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro l hl
  simp only [stripGroup8,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact R02048Proof h
  · exact R02080Proof h
  · exact R02112Proof h
  · exact R02144Proof h
  · exact R02176Proof h
  · exact R02208Proof h
  · exact R02240Proof h
  · exact R02272Proof h
def stripGroup9 : List (List Nat) := [R02304Words, R02336Words, R02368Words, R02400Words, R02432Words, R02464Words, R02496Words, R02528Words]
theorem stripGroup9Sound {p : Wedge.Path} {d t : List Nat} (h : Physical d t p) : ∀ l ∈ stripGroup9, ∀ w ∈ l, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro l hl
  simp only [stripGroup9,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact R02304Proof h
  · exact R02336Proof h
  · exact R02368Proof h
  · exact R02400Proof h
  · exact R02432Proof h
  · exact R02464Proof h
  · exact R02496Proof h
  · exact R02528Proof h
def stripGroup10 : List (List Nat) := [R02560Words, R02592Words, R02624Words, R02656Words, R02688Words, R02720Words, R02752Words, R02784Words]
theorem stripGroup10Sound {p : Wedge.Path} {d t : List Nat} (h : Physical d t p) : ∀ l ∈ stripGroup10, ∀ w ∈ l, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro l hl
  simp only [stripGroup10,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact R02560Proof h
  · exact R02592Proof h
  · exact R02624Proof h
  · exact R02656Proof h
  · exact R02688Proof h
  · exact R02720Proof h
  · exact R02752Proof h
  · exact R02784Proof h
def stripGroup11 : List (List Nat) := [R02816Words, R02848Words, R02880Words, R02912Words, R02944Words, R02976Words, R03008Words, R03040Words]
theorem stripGroup11Sound {p : Wedge.Path} {d t : List Nat} (h : Physical d t p) : ∀ l ∈ stripGroup11, ∀ w ∈ l, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro l hl
  simp only [stripGroup11,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact R02816Proof h
  · exact R02848Proof h
  · exact R02880Proof h
  · exact R02912Proof h
  · exact R02944Proof h
  · exact R02976Proof h
  · exact R03008Proof h
  · exact R03040Proof h
def stripGroup12 : List (List Nat) := [R03072Words, R03104Words, R03136Words, R03168Words, R03200Words, R03232Words, R03264Words, R03296Words]
theorem stripGroup12Sound {p : Wedge.Path} {d t : List Nat} (h : Physical d t p) : ∀ l ∈ stripGroup12, ∀ w ∈ l, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro l hl
  simp only [stripGroup12,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact R03072Proof h
  · exact R03104Proof h
  · exact R03136Proof h
  · exact R03168Proof h
  · exact R03200Proof h
  · exact R03232Proof h
  · exact R03264Proof h
  · exact R03296Proof h
def stripGroup13 : List (List Nat) := [R03328Words, R03360Words, R03392Words, R03424Words, R03456Words, R03488Words, R03520Words, R03552Words]
theorem stripGroup13Sound {p : Wedge.Path} {d t : List Nat} (h : Physical d t p) : ∀ l ∈ stripGroup13, ∀ w ∈ l, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro l hl
  simp only [stripGroup13,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact R03328Proof h
  · exact R03360Proof h
  · exact R03392Proof h
  · exact R03424Proof h
  · exact R03456Proof h
  · exact R03488Proof h
  · exact R03520Proof h
  · exact R03552Proof h
def stripGroup14 : List (List Nat) := [R03584Words, R03616Words, R03648Words, R03680Words, R03712Words, R03744Words, R03776Words, R03808Words]
theorem stripGroup14Sound {p : Wedge.Path} {d t : List Nat} (h : Physical d t p) : ∀ l ∈ stripGroup14, ∀ w ∈ l, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro l hl
  simp only [stripGroup14,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact R03584Proof h
  · exact R03616Proof h
  · exact R03648Proof h
  · exact R03680Proof h
  · exact R03712Proof h
  · exact R03744Proof h
  · exact R03776Proof h
  · exact R03808Proof h
def stripGroup15 : List (List Nat) := [R03840Words, R03872Words, R03904Words, R03936Words, R03968Words, R04000Words, R04032Words, R04064Words]
theorem stripGroup15Sound {p : Wedge.Path} {d t : List Nat} (h : Physical d t p) : ∀ l ∈ stripGroup15, ∀ w ∈ l, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro l hl
  simp only [stripGroup15,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact R03840Proof h
  · exact R03872Proof h
  · exact R03904Proof h
  · exact R03936Proof h
  · exact R03968Proof h
  · exact R04000Proof h
  · exact R04032Proof h
  · exact R04064Proof h
def stripGroup16 : List (List Nat) := [R04096Words, R04128Words, R04160Words, R04192Words, R04224Words, R04256Words, R04288Words, R04320Words]
theorem stripGroup16Sound {p : Wedge.Path} {d t : List Nat} (h : Physical d t p) : ∀ l ∈ stripGroup16, ∀ w ∈ l, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro l hl
  simp only [stripGroup16,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact R04096Proof h
  · exact R04128Proof h
  · exact R04160Proof h
  · exact R04192Proof h
  · exact R04224Proof h
  · exact R04256Proof h
  · exact R04288Proof h
  · exact R04320Proof h
def stripGroup17 : List (List Nat) := [R04352Words, R04384Words, R04416Words]
theorem stripGroup17Sound {p : Wedge.Path} {d t : List Nat} (h : Physical d t p) : ∀ l ∈ stripGroup17, ∀ w ∈ l, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro l hl
  simp only [stripGroup17,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl
  · exact R04352Proof h
  · exact R04384Proof h
  · exact R04416Proof h
def groups : List (List (List Nat)) := [stripGroup0, stripGroup1, stripGroup2, stripGroup3, stripGroup4, stripGroup5, stripGroup6, stripGroup7, stripGroup8, stripGroup9, stripGroup10, stripGroup11, stripGroup12, stripGroup13, stripGroup14, stripGroup15, stripGroup16, stripGroup17]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem mapping : Q7Direct.TripleARupRoots.words = groups.flatten.flatten := rfl
set_option maxHeartbeats 2000000 in
theorem rootsSound {p : Wedge.Path} {d t : List Nat} (h : Physical d t p) :
  ∀ w ∈ Q7Direct.TripleARupRoots.words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  rw [mapping] at hw
  obtain ⟨s,hs,m⟩ := List.mem_flatten.mp hw
  obtain ⟨g,hg,sg⟩ := List.mem_flatten.mp hs
  simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripGroup0Sound h s sg w m
  · exact stripGroup1Sound h s sg w m
  · exact stripGroup2Sound h s sg w m
  · exact stripGroup3Sound h s sg w m
  · exact stripGroup4Sound h s sg w m
  · exact stripGroup5Sound h s sg w m
  · exact stripGroup6Sound h s sg w m
  · exact stripGroup7Sound h s sg w m
  · exact stripGroup8Sound h s sg w m
  · exact stripGroup9Sound h s sg w m
  · exact stripGroup10Sound h s sg w m
  · exact stripGroup11Sound h s sg w m
  · exact stripGroup12Sound h s sg w m
  · exact stripGroup13Sound h s sg w m
  · exact stripGroup14Sound h s sg w m
  · exact stripGroup15Sound h s sg w m
  · exact stripGroup16Sound h s sg w m
  · exact stripGroup17Sound h s sg w m
end TripleARoot
#print axioms TripleARoot.rootsSound
