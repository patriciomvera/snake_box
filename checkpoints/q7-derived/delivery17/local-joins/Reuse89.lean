import Link87
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → ∀ n ∈ [3, 15, 23, 29, 31, 60, 61, 63], has n → False

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
namespace Wedge

def light : List Nat := [7,11,19,35,21,22,25,26,37,38,41,42]
def heavy : List Nat := [31,47,55,59,61,62]
def forkBase : List Nat := [0,12,48]

-- A fork-preserving permutation to a donor, plus an optional translation
-- by 12 when the fourth square corner is known to be a port.
def order (n : Nat) (i : Fin 6) : Fin 6 :=
  if n=35 then ([0,1,5,4,3,2] : List (Fin 6))[i.val]'(by simp)
  else if n=19 ∨ n=31 then ([0,1,4,5,2,3] : List (Fin 6))[i.val]'(by simp)
  else if n=11 then ([0,1,3,2,4,5] : List (Fin 6))[i.val]'(by simp)
  else if n=22 then ([1,0,2,3,4,5] : List (Fin 6))[i.val]'(by simp)
  else if n=25 then ([0,1,3,2,4,5] : List (Fin 6))[i.val]'(by simp)
  else if n=26 then ([1,0,3,2,4,5] : List (Fin 6))[i.val]'(by simp)
  else if n=37 then ([0,1,2,3,5,4] : List (Fin 6))[i.val]'(by simp)
  else if n=38 then ([1,0,2,3,5,4] : List (Fin 6))[i.val]'(by simp)
  else if n=41 then ([0,1,3,2,5,4] : List (Fin 6))[i.val]'(by simp)
  else if n=42 then ([1,0,3,2,5,4] : List (Fin 6))[i.val]'(by simp)
  else i

def origin (n : Nat) := if n = 31 then 12 else 0
def sendTo (n : Nat) := if n ∈ [7,11,19,35,31] then 7 else 21
def source12 (n : Nat) := if n = 31 then 60 else if n=19 ∨ n=35 then 48 else 12
def source48 (n : Nat) := if n = 31 then 0 else if n=19 ∨ n=35 then 12 else 48
def shift (n : Nat) (u : Word 6) := fun i => bits (origin n) (order n i) != u (order n i)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem shiftData : ∀ m : Fin 64, m.val ∈ 31 :: light →
    let n := m.val
    let anchor := if n=31 then square else forkBase
    (∀ i, order n (order n i) = i) ∧
    origin n ∈ anchor ∧ source12 n ∈ anchor ∧ source48 n ∈ anchor ∧ sendTo n ∈ [7,21] ∧
    (∀ i, shift n (bits (origin n)) i = bits 0 i) ∧
    (∀ i, shift n (bits (source12 n)) i = bits 12 i) ∧
    (∀ i, shift n (bits (source48 n)) i = bits 48 i) ∧
    (∀ i, shift n (bits n) i = bits (sendTo n) i) := by decide

def AtDonor (s : Fin 52 → Bool) : Prop :=
  ∃ (q : Fin 52 → Word 6) (n : Nat), Good (fun i => (s i,q i)) ∧
    ¬Triangle (fun i => (s i,q i)) ∧ Carries s q 0 ∧ Carries s q 12 ∧
    Carries s q 48 ∧ n ∈ [7,21] ∧ Carries s q n

set_option maxHeartbeats 4000000 in
theorem route (s : Fin 52 → Bool) (q : Fin 52 → Word 6) (n : Nat) (lt : n < 64)
    (g : Good (fun i => (s i,q i))) (nt : ¬Triangle (fun i => (s i,q i)))
    (anch : ∀ a ∈ (if n=31 then square else forkBase), Carries s q a)
    (fine : n ∈ 31 :: light) (pn : Carries s q n) : AtDonor s := by
  obtain ⟨back,a,b,c,slot,v0,v12,v48,vn⟩ := shiftData ⟨n,lt⟩ fine
  obtain ⟨inj,adj,lift,tr⟩ := transport s q (fun i j e f => g.1 (Prod.ext e f)) g.2
    (bits (origin n)) (order n) (order n) back back
  let q' := fun i => shift n (q i)
  have take (a b : Nat) (src : Carries s q a) (dest : ∀ i, shift n (bits a) i = bits b i) :
      Carries s q' b := by
    have h := lift (bits a) src
    change Port (fun i => (s i,q' i)) (shift n (bits a)) at h
    rw [funext dest] at h
    exact h
  exact ⟨q',sendTo n,⟨fun i j e => inj i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj⟩,
    tr nt,take _ _ (anch _ a) v0,take _ _ (anch _ b) v12,take _ _ (anch _ c) v48,
    slot,take _ _ pn vn⟩

theorem Normal.donor {s : Fin 52 → Bool} (given : Normal s) : AtDonor s := by
  obtain ⟨q,n,g,nt,anc,hn,pn⟩ := given
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl
  · exact ⟨q,21,g,nt,anc _ (by decide),anc _ (by decide),anc _ (by decide),by decide,pn⟩
  · exact route s q 31 (by decide) g nt anc (by decide) pn

end Wedge
namespace Wedge
-- Verify the single-column table, using only the four-port incidence
-- inequalities and the no-triangle premise of these two public statements.
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem forkTable : ∀ m : Fin 64, let x := m.val
    x ∉ forkBase → x ≠ 60 → near forkBase x = false →
    (overlap 0 x = 0 ∨ overlap 12 x = 0) →
    (overlap 0 x = 0 ∨ overlap 48 x = 0) →
    x ∈ light ∨ x ∈ heavy ∨
      (odd6 x = false ∧ 18 ≤ cube.countP (near [0,12,48,x])) := by decide

-- Two distinct weight-five words differ in exactly the positions of
-- their zeros and therefore always share a neighbor.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem heavyNear (a b : Nat) (ha : a ∈ heavy) (hb : b ∈ heavy)
    (ab : a ≠ b) : 0 < overlap a b := by
  simp only [heavy,List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.notHeavyTriple (h : Sheet p k w d) (nt : ¬Triangle p)
    (u v z : Nat) (a : u ∈ d) (b : v ∈ d) (c : z ∈ d)
    (uv : u ≠ v) (zu : z ≠ u) (zv : z ≠ v)
    (hu : u ∈ heavy) (hv : v ∈ heavy) (hz : z ∈ heavy) : False := by
  have no := h.noThird nt a b c uv zu zv (heavyNear _ _ hu hv uv)
  have su := heavyNear _ _ hu hz (Ne.symm zu)
  have sv := heavyNear _ _ hv hz (Ne.symm zv)
  omega

theorem Sheet.extra (h : Sheet p k w d) (l : List Nat) (small : l.length < k) :
    ∃ x ∈ d, x ∉ l := by
  apply Classical.byContradiction
  intro no
  have bd := h.distinct.length_le_of_subset (show d ⊆ l by
    intro a ha
    exact Classical.byContradiction (fun e => no ⟨a,ha,e⟩))
  rw [h.size] at bd
  omega
end Wedge

namespace Wedge
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem sixRoute (s : Fin 52 → Bool) (q : Fin 52 → Word 6)
    (inj : ∀ i j, s i = s j → q i = q j → i = j)
    (adj : ∀ i j, ((s i = s j ∧ wordAdj (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (count : jumps (List.ofFn s) = 6)
    (nt : ¬Triangle (fun i => (s i,q i)))
    (p0 : Carries s q 0) (p12 : Carries s q 12) (p48 : Carries s q 48) : AtDonor s := by
  by_cases sq : Carries s q 60
  · exact (normalized s q inj adj (by omega) nt p0 p12 p48 sq).donor
  let p : Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j e => inj i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj⟩
  obtain ⟨w,d,h⟩ := projection p g
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [eq] at count
  rw [count] at h
  have anc : ∀ a ∈ forkBase, Carries s q a := by
    intro a ha
    simp only [forkBase,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> assumption
  have sub : forkBase ⊆ d := fun a ha =>
    (anc a ha).port (by simp [forkBase] at ha; omega) h
  apply Classical.byContradiction
  intro nd
  have large (x : Nat) (hx : x ∈ d) (nx : x ∉ forkBase) : x ∈ heavy := by
    obtain ⟨z,pz,hz⟩ := h.port x hx
    have lt : x < 64 := hz ▸ (show pack z < 64 from pack_lt _)
    have ez : z = bits x := by
      funext i
      exact (pack_bit z i).symm.trans (congrArg (fun a : Nat => a.testBit i.val) hz)
    have px : Carries s q x := by rwa [ez] at pz
    have nz : x ≠ 60 := fun e => sq (e ▸ px)
    have notAdj : near forkBase x = false := by
      apply Classical.byContradiction; intro bad
      obtain ⟨a,ha,ad⟩ := List.any_eq_true.mp (show near forkBase x = true from by
        cases t : near forkBase x <;> simp [t] at bad ⊢)
      obtain ⟨u,pu,hu⟩ := h.port a (sub ha)
      exact separate s q adj u z pu pz ((adj_pack _ _).mp (by rw [hu,hz]; exact ad))
    have noThird (a : Nat) (bs : a ∈ forkBase) (ne : 0 ≠ a) (pos : 0 < overlap 0 a) :=
      h.noThird nt (sub (by decide : 0 ∈ forkBase)) (sub bs) hx ne
        (fun e => nx (e.symm ▸ (by decide : 0 ∈ forkBase))) (fun e => nx (e.symm ▸ bs)) pos
    rcases forkTable ⟨x,lt⟩ nx nz notAdj
      (noThird 12 (by decide) (by decide) (by decide))
      (noThird 48 (by decide) (by decide) (by decide)) with fine|high|⟨mono,big⟩
    · have n31 : x ≠ 31 := by rintro rfl; exact absurd fine (by decide : 31 ∉ light)
      exact False.elim (nd (route s q x lt g nt (by rw [if_neg n31]; exact anc)
        (List.mem_cons_of_mem _ fine) px))
    · exact high
    have subs : [0,12,48,x] ⊆ d := by
      intro y hy
      by_cases e : y = x
      · exact e.symm ▸ hx
      · exact sub (by simpa [forkBase,e] using hy)
    have bound := h.cut [0,12,48,x] subs false (by
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl
      · decide
      · decide
      · decide
      · exact mono)
    change 18 ≤ cube.countP (near [0,12,48,x]) at big
    simp only [List.length_cons,List.length_nil,cap] at bound
    omega
  obtain ⟨a,ha,na⟩ := h.extra forkBase (by decide)
  obtain ⟨b,hb,nb⟩ := h.extra (a::forkBase) (by simp [forkBase])
  obtain ⟨c,hc,nc⟩ := h.extra (a::b::forkBase) (by simp [forkBase])
  simp only [List.mem_cons,not_or] at nb nc
  exact h.notHeavyTriple nt a b c ha hb hc (Ne.symm nb.1) nc.1 nc.2.1
    (large a ha na) (large b hb nb.2) (large c hc nc.2.2)

end Wedge

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
open Wedge

set_option maxHeartbeats 4000000 in
theorem reuse6 (done : H1) : H2 := by
  intro s q inj adj a b c d e f g sum b2 c2 d2 e2 f2 shape port near triangle nt has p0 p12 p48 _ _ _
  have count : jumps (List.ofFn s) = 6 := by
    rw [shape]
    simp only [List.append_assoc,jumpsRun,stepRun,lastRun]
    decide
  obtain ⟨q',n,sound,nt',a0,a12,a48,hn,pn⟩ := sixRoute s q inj adj count nt p0 p12 p48
  exact done s q' (fun i j l m => sound.1 (Prod.ext l m)) sound.2 a b c d e f g
    sum b2 c2 d2 e2 f2 shape nt' a0 a12 a48 n hn pn

#print axioms reuse6
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
