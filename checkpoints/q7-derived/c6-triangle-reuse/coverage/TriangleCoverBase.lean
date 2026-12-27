import SixRootModel
namespace TriangleCover
open Wedge Higher Higher.Family
def rfun (p : Nat) (i : Fin 6) : Fin 6 :=
  ⟨(p / 6^i.val) % 6, Nat.mod_lt _ (by decide)⟩
def image (p v x : Nat) : Nat :=
  pack (fun j : Fin 6 => v.testBit j.val != x.testBit (rfun p j).val)
def subsetBits (code : Nat) (l : List Nat) : List Nat :=
  l.zipIdx |>.filter (fun t => code.testBit t.2) |>.map Prod.fst
theorem subsetBits_sub (code : Nat) (l : List Nat) : subsetBits code l ⊆ l := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact List.fst_mem_of_mem_zipIdx ((List.mem_filter.mp hp).1)
theorem extra {p : Path} {k : Nat} {w d : List Nat}
    (h : Sheet p k w d) (l : List Nat) (small : l.length < k) :
    ∃ x ∈ d, x ∉ l := by
  apply Classical.byContradiction
  intro no
  have sub : d ⊆ l := by
    intro x hx
    exact Classical.byContradiction (fun bad => no ⟨x,hx,bad⟩)
  have le := h.distinct.length_le_of_subset sub
  rw [h.size] at le
  omega
theorem validPort {p : Path} {k : Nat} {w d : List Nat} (h : Sheet p k w d) (x : Nat) (hx : x∈d) : x<64 := by
  obtain ⟨i,j,_,eq,_,_⟩ := (h.ports x).mp hx
  rw [←eq]
  exact pack_lt _
def transformed (p : Path) (r v : Nat) : Path :=
  fun i => ((p i).1,fun j => v.testBit j.val != (p i).2 (rfun r j))
theorem goodMap {p : Path} (g : Good p) (r t v : Nat)
    (back : ∀ i : Fin 6, rfun t (rfun r i) = i)
    (forth : ∀ i : Fin 6, rfun r (rfun t i) = i) : Good (transformed p r v) := by
  let u := fun i : Fin 6 => v.testBit (rfun t i).val
  have inj (i j : Fin 52) (a : (p i).1=(p j).1) (b : (p i).2=(p j).2) : i=j :=
    g.1 (Prod.ext a b)
  obtain ⟨inj',adj',_,_⟩ := transport (fun i => (p i).1) (fun i => (p i).2) inj g.2 u (rfun r) (rfun t) back forth
  refine ⟨?_,?_⟩
  · intro i j eq
    have a := congrArg (fun z : Bool × Word 6 => z.1) eq
    apply inj' i j (show (p i).1=(p j).1 from a)
    have b := congrArg (fun z : Bool × Word 6 => z.2) eq
    simpa [u,back,transformed] using b
  · simpa [u,back,transformed,wordAdj,FlipAt] using adj'
theorem colMap (p : Path) (r v : Nat) (i : Fin 52) :
    col (transformed p r v) i = image r v (col p i) := by
  unfold col transformed image
  apply congrArg pack
  funext j
  rw [pack_bit]
theorem doubleMap {p : Path} {x : Nat} (h : Double p x) (r v : Nat) :
    Double (transformed p r v) (image r v x) := by
  obtain ⟨i,j,a,b,c,d⟩ := h
  exact ⟨i,j,a,by rw [colMap,b],by rw [colMap,c],d⟩

inductive Witness where
  | adj
  | cap (mask : Nat)
  | iso (r t v k : Nat)
def decode (perms : Array (Nat × Nat)) (donors : Array (List Nat)) (code : Nat) : Witness :=
  if code=0 then .adj else if code<64 then .cap code else
    let (r,t) := perms[(code-64)/donors.size/64]?.getD (0,0)
    .iso r t ((code-64)/donors.size%64) ((code-64)%donors.size)
def check (donors : Array (List Nat)) (l : List Nat) : Witness → Bool
  | .adj => l.any (fun x => l.any fun y => adjacent x y)
  | .cap mask =>
    let t := subsetBits mask l
    let b := odd6 (t.headD 0)
    t.all (fun x => odd6 x == b) && decide (2*t.length+9 < cube.countP (near t))
  | .iso r t v k =>
    decide (k<donors.size) &&
    (List.range 6).all (fun n =>
      let i : Fin 6 := ⟨n%6,Nat.mod_lt _ (by decide)⟩
      rfun t (rfun r i) == i && rfun r (rfun t i) == i) &&
    (donors[k]?.getD []).all (fun x => (l.map (image r v)).contains x)
def test (perms : Array (Nat × Nat)) (donors : Array (List Nat)) (l : List Nat) (code : Nat) : Bool :=
  check donors l (decode perms donors code)
theorem soundWitness (donors : Array (List Nat))
    (hDonors : ∀ i : Fin donors.size, Banned 6 donors[i]) (l : List Nat) (w : Witness)
    (ok : check donors l w = true) : Banned 6 l := by
  cases w with
  | adj =>
    intro p g e dbl
    change l.any (fun x => l.any fun y => adjacent x y) = true at ok
    obtain ⟨x,hx,px⟩ := List.any_eq_true.mp ok
    obtain ⟨y,hy,py⟩ := List.any_eq_true.mp px
    have no := Higher.independent g (dbl x hx) (dbl y hy)
    rw [no] at py
    exact Bool.noConfusion py
  | cap mask =>
    let t := subsetBits mask l
    let b := odd6 (t.headD 0)
    change (t.all (fun x => odd6 x == b) && decide (2*t.length+9 < cube.countP (near t))) = true at ok
    obtain ⟨a,bound⟩ := Bool.and_eq_true_iff.mp ok
    have c : ∀ y ∈ t, odd6 y = b := fun y hy => beq_iff_eq.mp (List.all_eq_true.mp a y hy)
    have big : 2*t.length+9 < cube.countP (near t) := of_decide_eq_true bound
    exact Higher.Family.capacity (s:=l) (t:=t) (subsetBits_sub mask l) b c big
  | iso r t v k =>
    intro p g e dbl
    simp only [check,Bool.and_eq_true_iff] at ok
    obtain ⟨⟨bound,perm⟩,hs⟩ := ok
    have bk : k < donors.size := of_decide_eq_true bound
    have back (i : Fin 6) : rfun t (rfun r i) = i := by
      have a := List.all_eq_true.mp perm i.val (List.mem_range.mpr i.isLt)
      simpa [Nat.mod_eq_of_lt i.isLt] using beq_iff_eq.mp (Bool.and_eq_true_iff.mp a).1
    have forth (i : Fin 6) : rfun r (rfun t i) = i := by
      have a := List.all_eq_true.mp perm i.val (List.mem_range.mpr i.isLt)
      simpa [Nat.mod_eq_of_lt i.isLt] using beq_iff_eq.mp (Bool.and_eq_true_iff.mp a).2
    have donor := hDonors ⟨k,bk⟩
    have e' : crossings (transformed p r v) = 6 := e
    apply donor (transformed p r v) (goodMap g r t v back forth) e'
    intro x hx
    rw [Array.getElem?_eq_getElem bk,Option.getD_some] at hs
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp hs x hx))
    rw [←eq]
    exact doubleMap (dbl y hy) r v
theorem testSound (perms : Array (Nat × Nat)) (donors : Array (List Nat))
    (hDonors : ∀ i : Fin donors.size, Banned 6 donors[i]) (l : List Nat) (code : Nat)
    (ok : test perms donors l code = true) : Banned 6 l :=
  soundWitness donors hDonors l (decode perms donors code) ok
end TriangleCover
#print axioms TriangleCover.testSound
namespace TriangleCover
open Wedge Higher Higher.Family
def codeAt (w : Array (Array Nat)) (i j : Nat) := ((w[i]?.getD #[])[j]?.getD 0)
def values (r : List Nat) (cand : Array Nat) (i j : Nat) := r ++ [cand[i]?.getD 0,cand[j]?.getD 0]
def rowOK (perms : Array (Nat × Nat)) (donors : Array (List Nat)) (r : List Nat)
    (cand : Array Nat) (w : Array (Array Nat)) (i : Nat) : Bool :=
  (List.range cand.size).all fun j => if i=j then true else test perms donors (values r cand i j) (codeAt w i j)
theorem finish (perms : Array (Nat × Nat)) (donors : Array (List Nat))
    (hDonors : ∀ i : Fin donors.size, Banned 6 donors[i])
    (r : List Nat) (len : r.length=4) (cand : Array Nat) (witness : Array (Array Nat))
    (cover : ∀ x : Fin 64, x.val ∉ r → (∀ z ∈ r, adjacent z x.val = false) →
       ∃ i : Fin cand.size, cand[i]?.getD 0 = x.val)
    (checkedRows : ∀ i : Fin cand.size, rowOK perms donors r cand witness i.val = true) :
    Banned 6 r := by
  intro p g e dbl
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  have sub : r ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  obtain ⟨x,hx,nx⟩ := extra h r (by omega)
  obtain ⟨y,hy,ny⟩ := extra h (x::r) (by simp [len])
  have yn : y ∉ r := fun hy => ny (List.mem_cons_of_mem _ hy)
  have xa : ∀ z ∈ r, adjacent z x = false :=
    fun z hz => Higher.independent g (dbl z hz) ((h.ports x).mp hx)
  have ya : ∀ z ∈ r, adjacent z y = false :=
    fun z hz => Higher.independent g (dbl z hz) ((h.ports y).mp hy)
  obtain ⟨i,ei⟩ := cover ⟨x,validPort h x hx⟩ nx xa
  obtain ⟨j,ej⟩ := cover ⟨y,validPort h y hy⟩ yn ya
  change cand[i.val]?.getD 0 = x at ei
  change cand[j.val]?.getD 0 = y at ej
  have neq : i.val ≠ j.val := by
    intro eq
    have same : y=x := by rw [←ej,←ei,eq]
    exact ny (by simp [same])
  have ok := List.all_eq_true.mp (checkedRows i) j.val (List.mem_range.mpr j.isLt)
  have check : test perms donors (values r cand i.val j.val) (codeAt witness i.val j.val) = true := by
    simpa [neq] using ok
  apply testSound perms donors hDonors _ _ check p g e
  intro z hz
  simp only [values,ei,ej,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hz|hz
  · exact dbl _ hz
  · rw [hz]; exact (h.ports x).mp hx
  · rw [hz]; exact (h.ports y).mp hy
end TriangleCover
#print axioms TriangleCover.finish
