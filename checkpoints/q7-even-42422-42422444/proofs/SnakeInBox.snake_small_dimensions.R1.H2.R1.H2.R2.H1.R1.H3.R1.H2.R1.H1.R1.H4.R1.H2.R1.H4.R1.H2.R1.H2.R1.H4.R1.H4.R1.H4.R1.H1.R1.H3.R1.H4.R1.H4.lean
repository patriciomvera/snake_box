import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1
import Mathlib
namespace Q7.Orbit123555
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit123555
namespace Q7.Orbit123555
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit123555
namespace Cert123555
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert123555
namespace Q7.Orbit123555
open Cert123555
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s37596 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98966515908636) (lf 1044923081459761178) (lf 57349)) (node (lf 16107577516) (lf 981901273039798312) (lf 16107577516) (lf 16107577516)) (node (lf 48934106587159) (lf 8855419056655101018196) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007219) (lf 747672307753074696) (lf 2007219) (lf 2007219))) (node (node (lf 46731190509573) (lf 105565599039546) (lf 8560081971703559094304) (lf 46731190509573)) (node (lf 66524816023593) (lf 9150566939844758159404) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101305051) (lf 134699301552136) (lf 15101305051) (lf 15101305051)) (node (lf 3187075) (lf 1044917583901540364) (lf 3187075) (lf 3187075))) (node (node (lf 120957017759892) (lf 136354877866086) (lf 1071947978161602598) (lf 120957017759892)) (node (lf 869299194305118384) (lf 7084387493895012302902) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 130307766132933) (lf 1103509463061299236) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244331) (lf 127550328750092) (lf 3244331) (lf 3244331))) (node (node (lf 57727649128487) (lf 9150566931048665137180) (lf 882806687000985656) (lf 57727649128487)) (node (lf 44535388921925) (lf 9150666026733141884986) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630363545428901930) (lf 1103509466953613406) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3490135) (lf 8560289130689348747284) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630618117) (lf 12482723880) (lf 972868784883023898) (lf 4630618117)) (node (lf 1387139475112869908) (lf 1053965465221333032) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122609976533143) (lf 8412724221582542372950) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798679) (lf 7010555456314998652936) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429905047) (lf 123158187999296) (lf 747687700915863588) (lf 14429905047)) (node (lf 1414164371814629418) (lf 8264961099116549947444) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025195735) (lf 134705744510988) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195149) (lf 738678302235164684) (lf 3195149) (lf 3195149))) (node (node (lf 35736342749213) (lf 7822194192156302082076) (lf 7305766428382346068006) (lf 35736342749213)) (node (lf 14295867589) (lf 8265096208204882935862) (lf 14295867589) (lf 14295867589)) (node (lf 108203214782563847118798886) (lf 134705073340458) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506485) (lf 747678904554307604) (lf 3506485) (lf 3506485))) (node (node (lf 89464347826477860678565896) (lf 954857684640038952) (lf 8560226103384309628990) (lf 89464347826477860678565896)) (node (lf 7449747535) (lf 9150539929242110165056) (lf 7449747535) (lf 7449747535)) (node (lf 15906480301) (lf 666607514460258312) (lf 15906480301) (lf 15906480301)) (node (lf 3514795) (lf 738672807227195414) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42334217674757) (lf 112161729380396) (lf 855785088431357978) (lf 42334217674757)) (node (lf 34638441930775) (lf 7896017206044386557996) (lf 34638441930775) (lf 34638441930775)) (node (lf 1549304248956297300) (lf 9150593986731289870426) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 8120901689) (lf 8191246156226359771144) (lf 8120901689) (lf 8120901689))) (node (node (lf 14563844233) (lf 119860995244116) (lf 1071946878649974820) (lf 14563844233)) (node (lf 12685058221) (lf 8412580087702768582708) (lf 12685058221) (lf 12685058221)) (node (lf 123710025212113) (lf 1103478675795738646) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227927) (lf 972867685371379724) (lf 3227927) (lf 3227927))) (node (node (lf 1351717) (lf 7822239228152575868956) (lf 101160036270122) (lf 1351717)) (node (lf 13356277897) (lf 8855473083357955145782) (lf 13356277897) (lf 13356277897)) (node (lf 9076870068535266394278) (lf 134702523039800) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309887) (lf 6789122476433113088020) (lf 3309887) (lf 3309887))) (node (node (lf 1351106279510458380) (lf 1026919677798285352) (lf 1044953867785797706) (lf 1351106279510458380)) (node (lf 131956429430988) (lf 8634085138372831739968) (lf 131956429430988) (lf 131956429430988)) (node (lf 1974385) (lf 7969669054559328321544) (lf 1974385) (lf 1974385)) (node (lf 3162479) (lf 792716002755739670) (lf 3162479) (lf 3162479)))) (node (node (node (lf 3288473613) (lf 123157382692916) (lf 1071971067906097178) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 8265006130714777223212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950553) (lf 9150666047623862812768) (lf 16711950553) (lf 16711950553)) (node (lf 134156258083004) (lf 882786895388639244) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 50031738724379) (lf 128657491050586) (lf 8560145024297365651492) (lf 50031738724379)) (node (lf 12819325111) (lf 9150548929844295155764) (lf 12819325111) (lf 12819325111)) (node (lf 15504023779) (lf 1103486373048336416) (lf 15504023779) (lf 15504023779)) (node (lf 3211553) (lf 127550328487948) (lf 3211553) (lf 3211553))) (node (node (lf 30239724216359) (lf 9150449837458353291292) (lf 828759093425930288) (lf 30239724216359)) (node (lf 15638143113) (lf 9150539925943575281722) (lf 15638143113) (lf 15638143113)) (node (lf 132506789404901) (lf 1103512763743715396) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342667) (lf 8560036929110215540756) (lf 3342667) (lf 3342667))) (node (node (lf 4228243499) (lf 918839882200645672) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 8412724216084984234060) (lf 48933972254741) (lf 48933972254741)) (node (lf 132506789224625) (lf 6051252706886319079432) (lf 132506789224625) (lf 132506789224625)) (node (lf 3449251) (lf 8560226081394077073430) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155655) (lf 112160655638556) (lf 828752495148040218) (lf 155655)) (node (lf 1466419) (lf 1080980466318344232) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 8634085149367948017748) (lf 47834326425623) (lf 47834326425623)) (node (lf 1859795) (lf 7305658325498614562824) (lf 1859795) (lf 1859795))) (node (node (lf 10182981059645083369476) (lf 119859250413626) (lf 7674674284960909033504) (lf 10182981059645083369476)) (node (lf 106115288719541) (lf 8855446056262632734764) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305045) (lf 1103489669972656136) (lf 15101305045) (lf 15101305045)) (node (lf 3318163) (lf 91262015455244) (lf 3318163) (lf 3318163))) (node (node (lf 990895282853224596) (lf 774704900767809564) (lf 7969786164642314584102) (lf 990895282853224596)) (node (lf 869298094524989600) (lf 9150422830154240180278) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 9003074085041039229092) (lf 1103486373450989606) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440941) (lf 1044957166320730124) (lf 3440941) (lf 3440941))) (node (node (lf 31339370061861) (lf 8855446047466539712540) (lf 7674737348549831868472) (lf 31339370061861)) (node (lf 1495239061920104516) (lf 8265060184905422045248) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15973843179) (lf 720650709317550088) (lf 15973843179) (lf 15973843179)) (node (lf 3359067) (lf 82466190868502) (lf 3359067) (lf 3359067)))) (node (node (node (lf 188423) (lf 14362001448) (lf 101158828195866) (lf 188423)) (node (lf 103915996995749) (lf 1053967664244621352) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076770979996205891734) (lf 8486529212276024311894) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130791) (lf 8560081958509419560968) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416376981) (lf 1080969471201902599) (lf 7231871364596804927524) (lf 12416376981)) (node (lf 104466222637234) (lf 7084387492795500675124) (lf 104466222637234) (lf 104466222637234)) (node (lf 123160269373654) (lf 1103472078591655956) (lf 123160269373654) (lf 123160269373654)) (node (lf 3326221) (lf 855771894291628044) (lf 3326221) (lf 3326221))) (node (node (lf 10625756950164884652048) (lf 6715425576528734748700) (lf 8560262118987189125158) (lf 10625756950164884652048)) (node (lf 125358554316997) (lf 8486466144289054965814) (lf 125358554316997) (lf 125358554316997)) (node (lf 128108608643239) (lf 1103486374122078256) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424567) (lf 855765297221812244) (lf 3424567) (lf 3424567))) (node (node (lf 58827831894059) (lf 1026915279751708712) (lf 1044942872669405252) (lf 58827831894059)) (node (lf 6375989319) (lf 8486466149786613104704) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929871) (lf 7674512142180183867400) (lf 62129856929871) (lf 62129856929871)) (node (lf 3457381) (lf 6789149499130388987926) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9887797121270329483268) (lf 123156845821996) (lf 972878680487821338) (lf 9887797121270329483268)) (node (lf 93696104730989123407855638) (lf 8855247897879028072492) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384981) (lf 9150621008329054142554) (lf 14564384981) (lf 14564384981)) (node (lf 136904835801273) (lf 8191327221019652587528) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14564139169) (lf 128657088397396) (lf 7305703376888051138596) (lf 14564139169)) (node (lf 1564735) (lf 9150449850652492824628) (lf 1564735) (lf 1564735)) (node (lf 123710025113761) (lf 134700241338390) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162395) (lf 792724797103849484) (lf 3162395) (lf 3162395))) (node (node (lf 55528357437477) (lf 7084387479601361141788) (lf 972881979022753834) (lf 55528357437477)) (node (lf 15638143175) (lf 7822284280641524072506) (lf 15638143175) (lf 15638143175)) (node (lf 9076870067985174806694) (lf 1103509464403476536) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195205) (lf 720657309206052884) (lf 3195205) (lf 3195205))) (node (node (lf 130304007577765) (lf 1116991671687872552) (lf 8560289163674697580624) (lf 130304007577765)) (node (lf 5704933443) (lf 9150611986836148224064) (lf 5704933443) (lf 5704933443)) (node (lf 7584161873) (lf 738665108095582216) (lf 7584161873) (lf 7584161873)) (node (lf 3342703) (lf 7674674279463350894614) (lf 3342703) (lf 3342703)))) (node (node (node (lf 5435957257) (lf 131953475846196) (lf 1044957166320730138) (lf 5435957257)) (node (lf 9076653869361651826838) (lf 9150449846254446313516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 9150639028225121796196) (lf 1794139) (lf 1794139)) (node (lf 16040845503) (lf 972858889278226444) (lf 16040845503) (lf 16040845503))) (node (node (lf 10404369013426501148690) (lf 126458870415456) (lf 7969885242734605287460) (lf 10404369013426501148690)) (node (lf 35738356162593) (lf 8412724202890844700724) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876069) (lf 1103503965234642976) (lf 1876069) (lf 1876069)) (node (lf 3359011) (lf 855785088431357964) (lf 3359011) (lf 3359011))) (node (node (lf 88859811120685952352403462) (lf 7896161312436369653788) (lf 8560145030894435418160) (lf 88859811120685952352403462)) (node (lf 1044953874094915720) (lf 9150548933142830039098) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16712016103) (lf 1103509465343000646) (lf 16712016103) (lf 16712016103)) (node (lf 3211601) (lf 972858889278406676) (lf 3211601) (lf 3211601))) (node (node (lf 7449600047) (lf 1008911876090232872) (lf 7449600047) (lf 7449600047)) (node (lf 1531270608053633044) (lf 8855464088253328293964) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1085498367650955440) (lf 6789122469836043321352) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 3187075) (lf 8560289131788860375062) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548899) (lf 125354795368476) (lf 91262283989018) (lf 548899)) (node (lf 3959873587) (lf 1080981565829988392) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038389123694614) (lf 9150611997831264501844) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2040053) (lf 8191102041038283653128) (lf 2040053) (lf 2040053))) (node (node (lf 117110136348821) (lf 128655343566906) (lf 855771895097180192) (lf 117110136348821)) (node (lf 136902151184567) (lf 8855473077860397006892) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832803997) (lf 1103500665089097736) (lf 14832803997) (lf 14832803997)) (node (lf 3383707) (lf 104457765601292) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 1008892084880736284) (lf 7231952430489609371686) (lf 6375612447)) (node (lf 5033746499) (lf 8265006136212335362102) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 1103496269055787046) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 6124994653782087483412) (lf 3244337) (lf 3244337))) (node (node (lf 57728185999397) (lf 9150620974244193681436) (lf 936849882932133944) (lf 57728185999397)) (node (lf 120960239378628) (lf 9150503900445091135552) (lf 120960239378628) (lf 120960239378628)) (node (lf 15906726117) (lf 792708304429219848) (lf 15906726117) (lf 15906726117)) (node (lf 3490139) (lf 999881586956779542) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740061023700435124228) (lf 15435874344) (lf 118753161723930) (lf 9740061023700435124228)) (node (lf 103915996881045) (lf 1117019159478976552) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348821) (lf 8855473100950141190230) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023639) (lf 7969822176946659196936) (lf 2023639) (lf 2023639))) (node (node (lf 14563942551) (lf 119860458373196) (lf 7969741127546529169444) (lf 14563942551)) (node (lf 12752216242) (lf 8412553066105004310580) (lf 12752216242) (lf 12752216242)) (node (lf 53332690018337) (lf 1103490770289606676) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260687) (lf 936836688792256524) (lf 3260687) (lf 3260687))) (node (node (lf 15100813469) (lf 7896017197248293535772) (lf 882802288551657514) (lf 15100813469)) (node (lf 12027736546106338197510) (lf 8855419040162426601526) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805324288167) (lf 1103496269726875696) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359035) (lf 936830091722440724) (lf 3359035) (lf 3359035))) (node (node (lf 10994736881380318609451) (lf 819754091852234792) (lf 1044943972181033030) (lf 10994736881380318609451)) (node (lf 62128917192781) (lf 8265123235300205346880) (lf 62128917192781) (lf 62128917192781)) (node (lf 110620845065368920025317422) (lf 6051207670890045292552) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3408231) (lf 8781397859094644441110) (lf 3408231) (lf 3408231)))) (node (node (node (lf 385041) (lf 131952938975276) (lf 972881979022753818) (lf 385041)) (node (lf 105015777091751) (lf 8412535047308448284716) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885015) (lf 8634103170363527299168) (lf 16711885015) (lf 16711885015)) (node (lf 9187586568371679461560) (lf 81365605449740) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 972878685320429716) (lf 125358687682646) (lf 8191147092427720228900) (lf 972878685320429716)) (node (lf 35738356211759) (lf 9150503893848021368884) (lf 35738356211759) (lf 35738356211759)) (node (lf 1013431976714764448) (lf 1103509462121775126) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293467) (lf 91264431472652) (lf 3293467) (lf 3293467))) (node (node (lf 125906229502117) (lf 7527136358968959959068) (lf 1071965570347876394) (lf 125906229502117)) (node (lf 15638077637) (lf 8633941019886220738618) (lf 15638077637) (lf 15638077637)) (node (lf 57731273498665) (lf 1103503967247908926) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211591) (lf 8781370836397368541204) (lf 3211591) (lf 3211591))) (node (node (lf 129754989985965) (lf 1008906378532012072) (lf 129754989985965) (lf 129754989985965)) (node (lf 6107586579) (lf 9150639008433912496192) (lf 6107586579) (lf 6107586579)) (node (lf 132507192107241) (lf 828737101985169416) (lf 132507192107241) (lf 132507192107241)) (node (lf 3391859) (lf 7674728322658879438870) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1543675923) (lf 112162400469046) (lf 6493992592248802672672) (lf 1543675923)) (node (lf 31339772813353) (lf 8412670155297269645356) (lf 31339772813353) (lf 31339772813353)) (node (lf 1558297154224209946) (lf 9150666050922397696102) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 15973728446) (lf 82465117093900) (lf 15973728446) (lf 15973728446))) (node (node (lf 15944730714125) (lf 1117015860944044039) (lf 8191291207615796346916) (lf 15944730714125)) (node (lf 106115691421873) (lf 9150593965840568942644) (lf 106115691421873) (lf 106115691421873)) (node (lf 1603338648727339076) (lf 1103478676735262756) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227943) (lf 972878680487821324) (lf 3227943) (lf 3227943))) (node (node (lf 15436529831) (lf 8634031075386093895708) (lf 8560226095687728234544) (lf 15436529831)) (node (lf 58829040083011) (lf 8486511182484352008250) (lf 58829040083011) (lf 58829040083011)) (node (lf 16712081641) (lf 134705744511050) (lf 16712081641) (lf 16712081641)) (node (lf 3375445) (lf 8560117993903508357140) (lf 3375445) (lf 3375445))) (node (node (lf 62125695672361) (lf 1080969471201902632) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307415701) (lf 8855491109851092566092) (lf 119311307415701) (lf 119311307415701)) (node (lf 974899) (lf 6493992579054663139336) (lf 974899) (lf 974899)) (node (lf 10469212167) (lf 87963749056538) (lf 10469212167) (lf 10469212167))))) (node (node (node (node (lf 2483101701) (lf 136349911810076) (lf 882796790993436698) (lf 2483101701)) (node (lf 102266796671155) (lf 1080983764853276712) (lf 102266796671155) (lf 102266796671155)) (node (lf 135804250415255) (lf 9150639019429028773972) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 828737101985300488) (lf 2023543) (lf 2023543))) (node (node (lf 10256777031044682629126) (lf 116561118134336) (lf 8560226086891635212320) (lf 10256777031044682629126)) (node (lf 16711688377) (lf 6863008549512073887796) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034775) (lf 134700240912396) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260681) (lf 114354578210828) (lf 3260681) (lf 3260681))) (node (node (lf 4228112407) (lf 1116978477548240924) (lf 7969822193439333613606) (lf 4228112407)) (node (lf 55531042021381) (lf 9150449851752004452406) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731273252903) (lf 1103512761730449446) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375413) (lf 8559964871516177481748) (lf 3375413) (lf 3375413))) (node (node (lf 57727649128457) (lf 810742494416699432) (lf 8560289150480558047288) (lf 57727649128457)) (node (lf 1062970472298815684) (lf 8412670166292385923136) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16175177933) (lf 5534689829625983565832) (lf 16175177933) (lf 16175177933)) (node (lf 3244383) (lf 6125057705276382412822) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1188972292932182022) (lf 98967589650476) (lf 96761989693466) (lf 1188972292932182022)) (node (lf 9002857884217955877012) (lf 6715425585324827770924) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691900407449987498068) (lf 9150666042126304673878) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16577650871) (lf 7305766411889671651336) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805747849) (lf 128656551526476) (lf 855774093314965540) (lf 10805747849)) (node (lf 12685107357) (lf 7822284277342989189172) (lf 12685107357) (lf 12685107357)) (node (lf 6510288977) (lf 1103509461987557396) (lf 6510288977) (lf 6510288977)) (node (lf 3195157) (lf 90162772344844) (lf 3195157) (lf 3195157))) (node (node (lf 2617548835) (lf 8855247889082935050268) (lf 972874282441244714) (lf 2617548835)) (node (lf 15436792007) (lf 8855446061760190873654) (lf 15436792007) (lf 15436792007)) (node (lf 135805726941351) (lf 1103512762401538096) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506491) (lf 6051252713483388846100) (lf 3506491) (lf 3506491))) (node (node (lf 26941055131661) (lf 954862082686615592) (lf 8781695123058330501190) (lf 26941055131661)) (node (lf 15101206733) (lf 8855419045659984740416) (lf 15101206733) (lf 15101206733)) (node (lf 16175194347) (lf 7010438362724686807048) (lf 16175194347) (lf 16175194347)) (node (lf 3441003) (lf 936831191234199574) (lf 3441003) (lf 3441003)))) (node (node (node (lf 647215) (lf 102266661453876) (lf 114354578604058) (lf 647215)) (node (lf 105015642841239) (lf 9150422824656682041388) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272277) (lf 8855473106447699329120) (lf 15101272277) (lf 15101272277)) (node (lf 2007229) (lf 81366679191564) (lf 2007229) (lf 2007229))) (node (node (lf 32437673631771) (lf 136353804124246) (lf 7305739405685070168100) (lf 32437673631771)) (node (lf 11732412989545260630046) (lf 9150539922645040398388) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1859683) (lf 16442277914) (lf 1859683) (lf 1859683)) (node (lf 3473693) (lf 104457765732364) (lf 3473693) (lf 3473693))) (node (node (lf 15302295717) (lf 8412580074508629049372) (lf 999917870841004074) (lf 15302295717)) (node (lf 15637979273) (lf 9150503897146556252218) (lf 15637979273) (lf 15637979273)) (node (lf 66528037642341) (lf 1103496271069052996) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342663) (lf 6494001592850987663380) (lf 3342663) (lf 3342663))) (node (node (lf 3288719399) (lf 864793387331960872) (lf 3288719399) (lf 3288719399)) (node (lf 119861130461395) (lf 8855401037858544992332) (lf 119861130461395) (lf 119861130461395)) (node (lf 132507192074417) (lf 74771756957704) (lf 132507192074417) (lf 132507192074417)) (node (lf 3539315) (lf 936831191234461718) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1220629) (lf 125356540198966) (lf 7305658338692754096160) (lf 1220629)) (node (lf 66524279136297) (lf 8412679162496524402732) (lf 66524279136297) (lf 66524279136297)) (node (lf 122060556427474) (lf 1103464381204840456) (lf 122060556427474) (lf 122060556427474)) (node (lf 925793) (lf 882787994900283404) (lf 925793) (lf 925793))) (node (node (lf 1279038238836817932) (lf 131956697071716) (lf 891803990382428198) (lf 1279038238836817932)) (node (lf 106115557171377) (lf 8855473082258443518004) (lf 106115557171377) (lf 106115557171377)) (node (lf 1603338648727093284) (lf 134701180862500) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3457321) (lf 1044943972181000204) (lf 3457321) (lf 3457321))) (node (node (lf 22542605918217) (lf 8265105201110486532124) (lf 7305766438277950718008) (lf 22542605918217)) (node (lf 12175328513094859710530) (lf 9150611983537613340730) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 61030076604459) (lf 1103512764549021776) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490133) (lf 936830091722833940) (lf 3490133) (lf 3490133))) (node (node (lf 91882494582086001678942224) (lf 1026932871938015272) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9002984002601856041108) (lf 8412679184486756958292) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1666396739890462770) (lf 738665110645800968) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 15704342535) (lf 891800691847462938) (lf 15704342535) (lf 15704342535)))))) (node (node (node (node (node (lf 155653) (lf 100066027552796) (lf 747687700647411738) (lf 155653)) (node (lf 131954281685164) (lf 1008922871206674472) (lf 131954281685164) (lf 131954281685164)) (node (lf 52232775721031) (lf 9150566961834990714964) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023651) (lf 6494001586253917896712) (lf 2023651) (lf 2023651))) (node (node (lf 46732801187861) (lf 112162668904506) (lf 7010591498306157215776) (lf 46732801187861)) (node (lf 11511056563710617616424) (lf 8412724198492798189612) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 14832853205) (lf 1103478674856214536) (lf 14832853205) (lf 14832853205)) (node (lf 3195139) (lf 1071939182068416524) (lf 3195139) (lf 3195139))) (node (node (lf 990895282853224596) (lf 131957099724906) (lf 6789194543922755797030) (lf 990895282853224596)) (node (lf 869299194305118368) (lf 7822257256844736544822) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 128108474179749) (lf 1103512761596231716) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309867) (lf 1044949469739221004) (lf 3309867) (lf 3309867))) (node (node (lf 31338833174537) (lf 8412724189696705167388) (lf 7674728341350577111096) (lf 31338833174537)) (node (lf 44535388921869) (lf 7822338327135587500096) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630361895557480490) (lf 1103512766159634536) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3178841) (lf 8781695095570539806740) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630683653) (lf 12885426216) (lf 1044926379994693658) (lf 4630683653)) (node (lf 11363446580124630417428) (lf 1080987063388209192) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9076798002144061571270) (lf 8486511197877514797142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798647) (lf 7305703361494888349704) (lf 7986798647) (lf 7986798647))) (node (node (lf 14362787991) (lf 125357211287616) (lf 6494001601647080685604) (lf 14362787991)) (node (lf 1414164371814629402) (lf 8412535051706494795828) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321435) (lf 1103464382010146836) (lf 15101321435) (lf 15101321435)) (node (lf 3244301) (lf 747685501624123404) (lf 3244301) (lf 3244301))) (node (node (lf 53328528777233) (lf 8412490002516081475612) (lf 855775193632063526) (lf 53328528777233)) (node (lf 15369609413) (lf 8855392018564662329398) (lf 15369609413) (lf 15369609413)) (node (lf 108203214755541699262988326) (lf 134705744511018) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3522869) (lf 81366679240724) (lf 3522869) (lf 3522869))) (node (node (lf 58827026571307) (lf 963864884028997672) (lf 8560262132181328658494) (lf 58827026571307)) (node (lf 5302214727) (lf 8043744292016778559552) (lf 5302214727) (lf 5302214727)) (node (lf 8855504637150434525356) (lf 6493920521460625080328) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3375461) (lf 7674584207470803320854) (lf 3375461) (lf 3375461)))) (node (node (node (lf 42334217805837) (lf 116559775957036) (lf 891813885987192858) (lf 42334217805837)) (node (lf 31339772698647) (lf 8043591158634331406380) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509781) (lf 8855464095949909688410) (lf 123709622509781) (lf 123709622509781)) (node (lf 66527500640313) (lf 8781541966586139164680) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14564139157) (lf 123159530176596) (lf 6789194542823244169252) (lf 14564139157)) (node (lf 12685058205) (lf 8486367063997741006900) (lf 12685058205) (lf 12685058205)) (node (lf 123710025212065) (lf 1103483073842315286) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277079) (lf 999889283538255884) (lf 3277079) (lf 3277079))) (node (node (lf 55528894275619) (lf 7896026204447548293148) (lf 972878680487821354) (lf 55528894275619)) (node (lf 14564335815) (lf 9150620988537844842550) (lf 14564335815) (lf 14564335815)) (node (lf 8781695141208057757862) (lf 1103496270263746616) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3350935) (lf 7010483405318030360596) (lf 3350935) (lf 3350935))) (node (node (lf 1351104630041640972) (lf 1035926877187244072) (lf 1044957166320730186) (lf 1351104630041640972)) (node (lf 1728595) (lf 8855446067257749012544) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 8559964864919107715080) (lf 62129856913457) (lf 62129856913457)) (node (lf 3244399) (lf 7969786155846221561878) (lf 3244399) (lf 3244399)))) (node (node (node (lf 5435957261) (lf 125356405981236) (lf 999917870841004058) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 8412580083304722071596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843417) (lf 8855473108646722584676) (lf 1843417) (lf 1843417)) (node (lf 16577847519) (lf 891794094777597964) (lf 16577847519) (lf 16577847519))) (node (node (lf 50031738740763) (lf 131956025983066) (lf 7305793448880598712356) (lf 50031738740763)) (node (lf 105565935583414) (lf 8412697181293080428596) (lf 105565935583414) (lf 105565935583414)) (node (lf 15772459235) (lf 1103489671583268896) (lf 15772459235) (lf 15772459235)) (node (lf 3244321) (lf 855780690384781324) (lf 3244321) (lf 3244321))) (node (node (lf 56628540153895) (lf 8412634117704157593628) (lf 7969822198936891752496) (lf 56628540153895)) (node (lf 1044953874766020804) (lf 8412679170193105797178) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 136904835916005) (lf 1103496271203270726) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457357) (lf 792714901499232276) (lf 3457357) (lf 3457357))) (node (node (lf 7449468971) (lf 954868679756480552) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522516036) (lf 8634085144969901506636) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1085498367919587536) (lf 6125039683181291503624) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3473785) (lf 8781587010278994346006) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548871) (lf 116558702215196) (lf 855774093314916378) (lf 548871)) (node (lf 3691421747) (lf 1117009263874179112) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 8855446078252865290324) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 747672309900558344) (lf 1859763) (lf 1859763))) (node (node (lf 12147990677) (lf 123157785346106) (lf 7969822190140798730272) (lf 12147990677)) (node (lf 12416639157) (lf 9150593961442522431532) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 1103490769484300296) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 2818785292) (lf 3350935) (lf 3350935))) (node (node (lf 2214846491) (lf 810733698323644444) (lf 8560081975002093977638) (lf 2214846491)) (node (lf 4765294659) (lf 7527136373262611120182) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 1103489671985922086) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457325) (lf 1071984262045827084) (lf 3457325) (lf 3457325))) (node (node (lf 26940786647049) (lf 9150593952646429409308) (lf 8191246182614638837816) (lf 26940786647049)) (node (lf 1495239061920104460) (lf 8412634137495366893632) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15839617250) (lf 738665108095467528) (lf 15839617250) (lf 15839617250)) (node (lf 3391835) (lf 855766396733440022) (lf 3391835) (lf 3391835)))) (node (node (node (lf 319495) (lf 14630469672) (lf 104457765732378) (lf 319495)) (node (lf 99517816152213) (lf 1080989262411497512) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 8855464093750886432854) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130775) (lf 8781442887394336833544) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563860629) (lf 131954281152576) (lf 7305658340891777351716) (lf 14563860629)) (node (lf 104466222637234) (lf 7527109350565335220276) (lf 104466222637234) (lf 104466222637234)) (node (lf 1843297) (lf 1103478675661520916) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 882793492458504204) (lf 3162383) (lf 3162383))) (node (node (lf 10625756967207516225552) (lf 7084360458003596869660) (lf 8560289140584953397286) (lf 10625756967207516225552)) (node (lf 1630279) (lf 8855401025763917086774) (lf 1630279) (lf 1630279)) (node (lf 135805726957799) (lf 1103489672657010736) (lf 135805726957799) (lf 135805726957799)) (node (lf 3522871) (lf 882786895388688404) (lf 3522871) (lf 3522871))) (node (node (lf 58827831861283) (lf 1053936877918584872) (lf 8781695121958818873412) (lf 58827831861283)) (node (lf 7449731143) (lf 8634040102376557953088) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929839) (lf 8559955857719852957704) (lf 62129856929839) (lf 62129856929839)) (node (lf 3506533) (lf 7010510428015306260502) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9887797121271134814221) (lf 125355869110316) (lf 1044936275599491098) (lf 9887797121271134814221)) (node (lf 93696104703966975552176150) (lf 9150395803058917769260) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272279) (lf 8855491117547673960538) (lf 15101272279) (lf 15101272279)) (node (lf 1121531563521933528) (lf 8560262102494514708488) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14564139145) (lf 131955623329876) (lf 792723699337134116) (lf 14564139145)) (node (lf 35738356244535) (lf 8265060178308352278580) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709890961569) (lf 1103496267982045206) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195163) (lf 828753594659684364) (lf 3195163) (lf 3195163))) (node (node (lf 55528894308389) (lf 8264979100320919928860) (lf 1044939574134423594) (lf 55528894308389)) (node (lf 14564253833) (lf 8043645209526441345082) (lf 14564253833) (lf 14564253833)) (node (lf 1908841) (lf 1103512762938409016) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 7674566191972782178324) (lf 3227973) (lf 3227973))) (node (node (lf 103365905588388) (lf 864791188308672552) (lf 8781695128555888640080) (lf 103365905588388)) (node (lf 5704933395) (lf 8855473088855513284672) (lf 5704933395) (lf 5704933395)) (node (lf 62129454063665) (lf 747672307484540936) (lf 62129454063665) (lf 62129454063665)) (node (lf 3408241) (lf 8560117995003019984918) (lf 3408241) (lf 3408241)))) (node (node (node (lf 3288604689) (lf 136351522422836) (lf 1071984262045827098) (lf 3288604689)) (node (lf 9076653868811560468630) (lf 9150503889449974857772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 9150666049822886068324) (lf 52232909840411) (lf 52232909840411)) (node (lf 16510730462) (lf 999880487445102604) (lf 16510730462) (lf 16510730462))) (node (node (lf 1286173) (lf 128657893703776) (lf 8191246171619522560036) (lf 1286173)) (node (lf 4362592289) (lf 8486511179185817124916) (lf 4362592289) (lf 4362592289)) (node (lf 57731139264581) (lf 1103509462792863776) (lf 57731139264581) (lf 57731139264581)) (node (lf 3309861) (lf 882806686598234124) (lf 3309861) (lf 3309861))) (node (node (lf 1491111) (lf 8043735265026314502172) (lf 8560181059691454447664) (lf 1491111)) (node (lf 1044953874766020744) (lf 8265123232001670463546) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 136905372803301) (lf 1103512763877933126) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244369) (lf 8560081965106489327636) (lf 3244369) (lf 3244369))) (node (node (lf 1450033) (lf 1026926274868150312) (lf 1450033) (lf 1450033)) (node (lf 1531272257522401300) (lf 9150611993433217990732) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1085497268139327664) (lf 8560009900915381501960) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 3219847) (lf 8781695096670051434518) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 9518817198302440767492) (lf 126454307012636) (lf 792724797103849498) (lf 9518817198302440767492)) (node (lf 12282405043) (lf 1117010363385823272) (lf 12282405043) (lf 12282405043)) (node (lf 122610110882003) (lf 8855473099850629562452) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007269) (lf 8560036922513145774088) (lf 2007269) (lf 2007269))) (node (node (lf 116560313417877) (lf 131953878499386) (lf 8560181050895361425440) (lf 116560313417877)) (node (lf 16711622839) (lf 9150620983040286703660) (lf 16711622839) (lf 16711622839)) (node (lf 14832738461) (lf 1103503963624030216) (lf 14832738461) (lf 14832738461)) (node (lf 3178761) (lf 107756703137804) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 1026906483658653724) (lf 7305739406784581795878) (lf 2080595991)) (node (lf 1613893) (lf 8412580088802280210486) (lf 1613893) (lf 1613893)) (node (lf 65428391796839) (lf 1103500667102363686) (lf 65428391796839) (lf 65428391796839)) (node (lf 3260721) (lf 675621310784782356) (lf 3260721) (lf 3260721))) (node (node (lf 57727112224777) (lf 8855491083462813499420) (lf 1044936275599638584) (lf 57727112224777)) (node (lf 129756332400836) (lf 7896161332227578953792) (lf 129756332400836) (lf 129756332400836)) (node (lf 15906726093) (lf 855758700151930888) (lf 15906726093) (lf 15906726093)) (node (lf 3539291) (lf 1044917583901573142) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1188959098322862084) (lf 15704342568) (lf 127550328487962) (lf 1188959098322862084)) (node (lf 9002857885867424759972) (lf 1080992560946429992) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882133) (lf 9150621006130030886998) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023607) (lf 8191183105831576469512) (lf 2023607) (lf 2023607))) (node (node (lf 12416376969) (lf 123158993305676) (lf 8560036937906308562980) (lf 12416376969)) (node (lf 12953559227) (lf 8855274923874838855732) (lf 12953559227) (lf 12953559227)) (node (lf 6510338129) (lf 1103496267847827476) (lf 6510338129) (lf 6510338129)) (node (lf 3293455) (lf 972865486348091404) (lf 3293455) (lf 3293455))) (node (node (lf 123708011454621) (lf 8043591149838238384156) (lf 891809487940616234) (lf 123708011454621)) (node (lf 12027736550504384708614) (lf 9150566945342316298294) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108608413863) (lf 1103500667773452336) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391803) (lf 972858889278275604) (lf 3391803) (lf 3391803))) (node (node (lf 10994736881380318601250) (lf 837768490630152232) (lf 8560226107782356140102) (lf 10994736881380318601250)) (node (lf 12396644407632502292496) (lf 8412697187890150195264) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 13503521126143398363182) (lf 6124994647185017716744) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 3539303) (lf 792716001010860054) (lf 3539303) (lf 3539303)))) (node (node (node (lf 647185) (lf 1116987273641295879) (lf 999903577189629978) (lf 647185)) (node (lf 105015777091735) (lf 8855256905078282829868) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777879) (lf 8855464099248444571744) (lf 1777879) (lf 1777879)) (node (lf 1121530463204868280) (lf 720657306387382284) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 972878684649324680) (lf 126458199326806) (lf 8560081973902582349860) (lf 972878684649324680)) (node (lf 34638576148527) (lf 7896161325630509187124) (lf 34638576148527) (lf 34638576148527)) (node (lf 1013431976714698912) (lf 134700912082970) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326235) (lf 1044926379994693644) (lf 3326235) (lf 3326235))) (node (node (lf 12081004709) (lf 7896071240443822080028) (lf 118753161986090) (lf 12081004709)) (node (lf 14027366537) (lf 8855301948771138011194) (lf 14027366537) (lf 14027366537)) (node (lf 66528037642343) (lf 1103509464806129726) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227975) (lf 6125057704176870785044) (lf 3227975) (lf 3227975))) (node (node (lf 129754989961380) (lf 1026920777309929512) (lf 129754989961380) (lf 129754989961380)) (node (lf 14430150867) (lf 9150666030031676768320) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107217) (lf 855758700152045576) (lf 132507192107217) (lf 132507192107217)) (node (lf 3424627) (lf 8560172038198548529174) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1812111379) (lf 116560447045686) (lf 747685501892608032) (lf 1812111379)) (node (lf 66524279136309) (lf 8855392013067104190508) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558295504352788506) (lf 9150666053121420951658) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 991345) (lf 738672804676943884) (lf 991345) (lf 991345))) (node (node (lf 18143888187405) (lf 136354475212896) (lf 792724797103882278) (lf 18143888187405)) (node (lf 106115691389105) (lf 8486529193584326639668) (lf 106115691389105) (lf 106115691389105)) (node (lf 1603338648727339044) (lf 1103483074781839396) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3309863) (lf 1044936275599491084) (lf 3309863) (lf 3309863))) (node (node (lf 15436529831) (lf 8855392004271011168284) (lf 8191327243009885143088) (lf 15436529831)) (node (lf 58829979623499) (lf 8855446063959214129210) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117024664621465828) (lf 1103500669920936016) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391829) (lf 882786895791685652) (lf 3391829) (lf 3391829))) (node (node (lf 62126769446957) (lf 1116998268757737512) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510330671253) (lf 9150639015030982262860) (lf 121510330671253) (lf 121510330671253)) (node (lf 811091) (lf 6789140484234552836104) (lf 811091) (lf 811091)) (node (lf 12482723847) (lf 828750296124751898) (lf 12482723847) (lf 12482723847))))) (node (node (node (node (lf 4630585349) (lf 11543085096) (lf 891803990382395418) (lf 4630585349)) (node (lf 1482805) (lf 1117012562409111592) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 9150666041026793046100) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147495) (lf 855758700152176648) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777044238822162438) (lf 117660629778496) (lf 8560262115688654241824) (lf 10256777044238822162438)) (node (lf 1116998273120780468) (lf 7527091336166825705524) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 105784551419033653416149022) (lf 16441884684) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293449) (lf 118753161592844) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 6641602571436743295004) (lf 8191183122324250886182) (lf 6375596055)) (node (lf 11953868503918561476612) (lf 8265060179407863906358) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 56631493189671) (lf 134701985955882) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391797) (lf 8781325800401094754324) (lf 3391797) (lf 3391797))) (node (node (lf 57728185999369) (lf 819749693805658152) (lf 8781695115361749106744) (lf 57728185999369)) (node (lf 5436465227) (lf 8486457142587358347328) (lf 5436465227) (lf 5436465227)) (node (lf 16175177901) (lf 666607513386516488) (lf 16175177901) (lf 16175177901)) (node (lf 3277151) (lf 738672805079711766) (lf 3277151) (lf 3277151)))) (node (node (node (lf 42333143965709) (lf 100067101294636) (lf 972874282441244698) (lf 42333143965709)) (node (lf 9002857885867424645268) (lf 6862999537914772619308) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1549291054346977364) (lf 8486511200076538052698) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2039929) (lf 855758700957646856) (lf 2039929) (lf 2039929))) (node (node (lf 12416458901) (lf 131955086458956) (lf 90164919877668) (lf 12416458901)) (node (lf 12953559221) (lf 7896071253637961613364) (lf 12953559221) (lf 12953559221)) (node (lf 53332287299617) (lf 1103469879702585366) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227925) (lf 792723697592205324) (lf 3227925) (lf 3227925))) (node (node (lf 2885984291) (lf 9150395794262824747036) (lf 1044931877552914474) (lf 2885984291)) (node (lf 14027382981) (lf 9150593966940080570422) (lf 14027382981) (lf 14027382981)) (node (lf 131407143297191) (lf 1103486374658949176) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522875) (lf 6125039689778361270292) (lf 3522875) (lf 3522875))) (node (node (lf 24741897609229) (lf 963869282075574312) (lf 972891874627551306) (lf 24741897609229)) (node (lf 16174948557) (lf 9150566950839874437184) (lf 16174948557) (lf 16174948557)) (node (lf 16175194343) (lf 7231799291609604079624) (lf 16175194343) (lf 16175194343)) (node (lf 3457387) (lf 972859988790034454) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9961593105864873607174) (lf 105565196386356) (lf 118753161986074) (lf 9961593105864873607174)) (node (lf 100617327796375) (lf 7527136367765052981292) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885013) (lf 9150621011627589025888) (lf 16711885013) (lf 16711885013)) (node (lf 1941725) (lf 792714901499052044) (lf 1941725) (lf 1941725))) (node (node (lf 50029859676187) (lf 123159932829786) (lf 828752496356163620) (lf 50029859676187)) (node (lf 106115691405495) (lf 8265105214304626065460) (lf 106115691405495) (lf 106115691405495)) (node (lf 6913040483) (lf 1103472079396962336) (lf 6913040483) (lf 6913040483)) (node (lf 3490077) (lf 107756703268876) (lf 3490077) (lf 3490077))) (node (node (lf 125356406571173) (lf 8486367050803601473564) (lf 1044953867785797674) (lf 125356406571173)) (node (lf 15638143185) (lf 8265096210403906191418) (lf 15638143185) (lf 15638143185)) (node (lf 62129454227497) (lf 1103500669115629636) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162443) (lf 6789149498030877360148) (lf 3162443) (lf 3162443))) (node (node (lf 4228259887) (lf 1008908577555300392) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 9150548943038434689100) (lf 1744981) (lf 1744981)) (node (lf 132507191877809) (lf 936823494652674056) (lf 132507191877809) (lf 132507191877809)) (node (lf 3252619) (lf 972859988790296598) (lf 3252619) (lf 3252619)))) (node (node (node (lf 29139004465171) (lf 128655075131446) (lf 747685504040091680) (lf 29139004465171)) (node (lf 35737953542185) (lf 8486466138791496826924) (lf 35737953542185) (lf 35737953542185)) (node (lf 14899970267) (lf 1103469878763061256) (lf 14899970267) (lf 14899970267)) (node (lf 925761) (lf 82468338319372) (lf 925761) (lf 925761))) (node (node (lf 1279039888305586188) (lf 136354743648356) (lf 91264431505446) (lf 1279039888305586188)) (node (lf 106115557171361) (lf 9150620987438333214772) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108474425541) (lf 1103496268921569316) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522857) (lf 114354578604044) (lf 3522857) (lf 3522857))) (node (node (lf 57727112241189) (lf 8855401011470265925660) (lf 7674701319752812838968) (lf 57727112241189)) (node (lf 12175328519692063703115) (lf 9150620990736868098106) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 58830516477995) (lf 1103503968992739416) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539285) (lf 8560226080294565445652) (lf 3539285) (lf 3539285))) (node (node (lf 91882494649641645491159056) (lf 1080976068271767592) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9003002017000365523092) (lf 8855401042256591503444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023669) (lf 7969732104954111623176) (lf 2023669) (lf 2023669)) (node (lf 16643981319) (lf 87965896540186) (lf 16643981319) (lf 16643981319)))))) (node (node (node (node (node (lf 286725) (lf 102265050841116) (lf 90162772344858) (lf 286725)) (node (lf 16107700401) (lf 1026937269984591912) (lf 16107700401) (lf 16107700401)) (node (lf 52232775720983) (lf 8412724220483030745172) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023635) (lf 6789149491433807593480) (lf 2023635) (lf 2023635))) (node (node (lf 10182836931262867980292) (lf 116560715481146) (lf 7305739403486046912544) (lf 10182836931262867980292)) (node (lf 11511308769138242404404) (lf 8486511174787770613804) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 14832853197) (lf 1103483072902791176) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 87963077918732) (lf 3260675) (lf 3260675))) (node (node (lf 120958896832669) (lf 136355146301546) (lf 7305703377987562766374) (lf 120958896832669)) (node (lf 869299194305052832) (lf 8264979114614571089974) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 130307497435301) (lf 134701314818086) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326251) (lf 999917870841004044) (lf 3326251) (lf 3326251))) (node (node (lf 57728185999399) (lf 8486511165991677591580) (lf 8560172056890246201400) (lf 57728185999399)) (node (lf 42336231399437) (lf 7896125303430559924288) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857723322594) (lf 666607512983797768) (lf 130857723322594) (lf 130857723322594)) (node (lf 3277145) (lf 720658405899059222) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630814725) (lf 13690830888) (lf 1071947978161569818) (lf 4630814725)) (node (lf 1387137825643986964) (lf 1117015860944044072) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8191327264458147414166) (lf 8855446079352376918102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986667575) (lf 792708306174345224) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805764245) (lf 126456722931776) (lf 6789149506826970382372) (lf 10805764245)) (node (lf 1414162721943142426) (lf 8855256909476329340980) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321431) (lf 134700106727444) (lf 15101321431) (lf 15101321431)) (node (lf 3260685) (lf 87963749056524) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293661) (lf 8486276978811053899804) (lf 8560145025396877279270) (lf 53330676293661)) (node (lf 15369674949) (lf 9150539923744552026166) (lf 15369674949) (lf 15369674949)) (node (lf 131407277777123) (lf 134706147213354) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359031) (lf 792714901499101204) (lf 3359031) (lf 3359031))) (node (node (lf 58827831877675) (lf 981879282806915112) (lf 8781695118660283990078) (lf 58827831877675)) (node (lf 6375989323) (lf 8265105220901695832128) (lf 6375989323) (lf 6375989323)) (node (lf 1957999) (lf 7231790284410349322248) (lf 1957999) (lf 1957999)) (node (lf 3391845) (lf 747680004334469142) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9887652997286160605188) (lf 117659287601196) (lf 101160036270106) (lf 9887652997286160605188)) (node (lf 34638307581975) (lf 8264952087519248678956) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384981) (lf 9150612001129799385178) (lf 14564384981) (lf 14564384981)) (node (lf 13872496543862660726840) (lf 1044909887320571912) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12416458889) (lf 125358553464916) (lf 7010555471708161441828) (lf 12416458889)) (node (lf 12684992669) (lf 8633941016587685855284) (lf 12684992669) (lf 12684992669)) (node (lf 123710025179345) (lf 1103489670912180246) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293463) (lf 1044925280483049484) (lf 3293463) (lf 3293463))) (node (node (lf 29140078370853) (lf 8264961085922410414108) (lf 1044936275599491114) (lf 29140078370853)) (node (lf 15638077639) (lf 9150639002936354357302) (lf 15638077639) (lf 15638077639)) (node (lf 9076843046387410583718) (lf 1103500668310323256) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3547567) (lf 7231844334202947633172) (lf 3547567) (lf 3547567))) (node (node (lf 1351106279510409228) (lf 1053941275965161512) (lf 1071984262045827146) (lf 1351106279510409228)) (node (lf 5839167571) (lf 9150593972437638709312) (lf 5839167571) (lf 5839167571)) (node (lf 7584210993) (lf 8781325793804024987656) (lf 7584210993) (lf 7584210993)) (node (lf 3285391) (lf 8560081966206000955414) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2214731785) (lf 126455917625396) (lf 1044953867785797658) (lf 2214731785)) (node (lf 9076653869361651925142) (lf 8486367059599694495788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950553) (lf 9150621013826612281444) (lf 16711950553) (lf 16711950553)) (node (lf 16577847487) (lf 81368826675212) (lf 16577847487) (lf 16577847487))) (node (node (lf 10404224882845128286226) (lf 136354072559706) (lf 7969876235535350530084) (lf 10404224882845128286226)) (node (lf 1581121) (lf 8855419039062914973748) (lf 1581121) (lf 1581121)) (node (lf 15772475619) (lf 134700912427040) (lf 15772475619) (lf 15772475619)) (node (lf 3277089) (lf 972874282441244684) (lf 3277089) (lf 3277089))) (node (node (lf 88858040197222780681601030) (lf 8855355975473992138780) (lf 8560118009296671146032) (lf 88858040197222780681601030)) (node (lf 972891882010476680) (lf 8486466146488078221370) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15638257893) (lf 1103500669249847366) (lf 15638257893) (lf 15638257893)) (node (lf 3490125) (lf 828743699055067156) (lf 3490125) (lf 3490125))) (node (node (lf 4228243495) (lf 963875879145439272) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522515988) (lf 8855446073854818779212) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1085498367919587504) (lf 720650709988802568) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 3506553) (lf 8191327228716233981974) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286739) (lf 119857237147676) (lf 90164919828506) (lf 286739)) (node (lf 3959857203) (lf 1008923970718318632) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 9150593983432754987092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1728691) (lf 7674593206973476683784) (lf 1728691) (lf 1728691))) (node (node (lf 14295474325) (lf 125356808634426) (lf 8191183119025716002848) (lf 14295474325)) (node (lf 136901614297269) (lf 8855464070661142249516) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101304989) (lf 134699301814280) (lf 15101304989) (lf 15101304989)) (node (lf 3514795) (lf 96760244682764) (lf 3514795) (lf 3514795))) (node (node (lf 2214846487) (lf 864776894657396764) (lf 8781442903887011250214) (lf 2214846487)) (node (lf 5033730115) (lf 7896071254737473241142) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 1103490771497566246) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522861) (lf 675621309711040532) (lf 3522861) (lf 3522861))) (node (node (lf 57727649128485) (lf 8855464061865049227292) (lf 8560181064089500958776) (lf 57727649128485)) (node (lf 1495237412451287052) (lf 8486421113790339317824) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15973834978) (lf 747672307484426248) (lf 15973834978) (lf 15973834978)) (node (lf 3440987) (lf 82468338352150) (lf 3440987) (lf 3440987)))) (node (node (node (lf 581639) (lf 15033172008) (lf 4966400026) (lf 581639)) (node (lf 103916265447573) (lf 1117018059967332392) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 9150611998930776129622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 7305739390291907379208) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805764233) (lf 136352327729216) (lf 747687703063347236) (lf 10805764233)) (node (lf 12752224443) (lf 8043618184630142189620) (lf 12752224443) (lf 12752224443)) (node (lf 53332690018385) (lf 1103483073708097556) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211535) (lf 891800691847462924) (lf 3211535) (lf 3211535))) (node (node (lf 10625756967207516209168) (lf 7527082315773431414812) (lf 828759092217905194) (lf 10625756967207516209168)) (node (lf 56630687948871) (lf 9150548930943806783542) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777095) (lf 1103490772168654896) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277113) (lf 891794094777647124) (lf 3277113) (lf 3277113))) (node (node (lf 10994520702001000833058) (lf 1080958476085461032) (lf 936857579513528390) (lf 10994520702001000833058)) (node (lf 7449862223) (lf 8855401031261475225664) (lf 7449862223) (lf 7449862223)) (node (lf 61030076833871) (lf 8781316786604770230280) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539301) (lf 747680006481952790) (lf 3539301) (lf 3539301)))) (node (node (node (lf 9887797121271134789636) (lf 126455380754476) (lf 1071957873766367258) (lf 9887797121271134789636)) (node (lf 93696104730988573316399126) (lf 7084369473998944649260) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136904298930391) (lf 9150639022727563657306) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531563521933496) (lf 8560289124092278980616) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 828750302433935496) (lf 136353669906516) (lf 7674638258362913259556) (lf 828750302433935496)) (node (lf 35738356244527) (lf 8412634130898297126964) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709622460577) (lf 1103500666028621846) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244315) (lf 855775192826560524) (lf 3244315) (lf 3244315))) (node (node (lf 55528894341157) (lf 8412553052910864777244) (lf 1044942872669356074) (lf 55528894341157)) (node (lf 15637995657) (lf 8265006138411358617658) (lf 15637995657) (lf 15637995657)) (node (lf 62129454243941) (lf 1103489673596534846) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342661) (lf 7969714097152671875092) (lf 3342661) (lf 3342661))) (node (node (lf 1062952877965025444) (lf 954863182198259752) (lf 8560289168072744091736) (lf 1062952877965025444)) (node (lf 6107619411) (lf 9150620994035402981440) (lf 6107619411) (lf 6107619411)) (node (lf 7583965233) (lf 74769609474056) (lf 7583965233) (lf 7583965233)) (node (lf 3482023) (lf 8191210135125922136086) (lf 3482023) (lf 3482023)))) (node (node (node (lf 5436088337) (lf 102266795671606) (lf 6125057710773940551712) (lf 5436088337)) (node (lf 1515577) (lf 7896161321232462676012) (lf 1515577) (lf 1515577)) (node (lf 1558297154224275530) (lf 8855491124144743727206) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 16510730430) (lf 1044916484389896204) (lf 16510730430) (lf 16510730430))) (node (node (lf 18143888236565) (lf 1080987063388209159) (lf 999889283538567204) (lf 18143888236565)) (node (lf 35737953509409) (lf 8634085131775761973300) (lf 35737953509409) (lf 35737953509409)) (node (lf 55531981545509) (lf 1103473179177041956) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162407) (lf 101160036270092) (lf 3162407) (lf 3162407))) (node (node (lf 1884327) (lf 8265096193911231774748) (lf 972874282441457712) (lf 1884327)) (node (lf 1044953874766004360) (lf 9150566947541339553850) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16175145189) (lf 134704133701706) (lf 16175145189) (lf 16175145189)) (node (lf 3260753) (lf 7010591491709087449108) (lf 3260753) (lf 3260753))) (node (node (lf 35737416622121) (lf 1035933474257109032) (lf 35737416622121) (lf 35737416622121)) (node (lf 117112149942421) (lf 8855473095452583051340) (lf 117112149942421) (lf 117112149942421)) (node (lf 974947) (lf 6125057697579801018376) (lf 974947) (lf 974947)) (node (lf 3416479) (lf 738678302235164698) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 872488965) (lf 128653330300956) (lf 828753594659684378) (lf 872488965)) (node (lf 12550840499) (lf 1008926169741606952) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881943) (lf 9150621005030519259220) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007253) (lf 8781397851398063046664) (lf 2007253) (lf 2007253))) (node (node (lf 1237015) (lf 136351925076026) (lf 936836688792600608) (lf 1237015)) (node (lf 12953526453) (lf 9150638997438796218412) (lf 12953526453) (lf 12953526453)) (node (lf 8265136760400524181660) (lf 1103509461182251016) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211529) (lf 108856348983308) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 1035913683047612444) (lf 828753595867791398) (lf 4228112411)) (node (lf 55531042086981) (lf 8486367065097252634678) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616135) (lf 1103503965637296166) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309873) (lf 675621312932266004) (lf 3309873) (lf 3309873))) (node (node (lf 31339370061833) (lf 9150638988642703196188) (lf 8560226100085774745656) (lf 31339370061833)) (node (lf 129757137731789) (lf 8043735284817523802176) (lf 129757137731789) (lf 129757137731789)) (node (lf 15906726061) (lf 891787497707765768) (lf 15906726061) (lf 15906726061)) (node (lf 3162463) (lf 8191075027137100775446) (lf 3162463) (lf 3162463)))) (node (node (node (lf 9740061023700435124228) (lf 16107044904) (lf 130849266024474) (lf 9740061023700435124228)) (node (lf 9002857885867424759956) (lf 1117021358502264872) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769431) (lf 8855491115348650704982) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 8560117987306438590472) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563860617) (lf 125358016593996) (lf 792723697592254500) (lf 14563860617)) (node (lf 12685107381) (lf 9150422829054728552500) (lf 12685107381) (lf 12685107381)) (node (lf 53332689952801) (lf 1103500665894404116) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326223) (lf 1044923081459761164) (lf 3326223) (lf 3326223))) (node (node (lf 15101075617) (lf 8264952078723155656732) (lf 96761989693482) (lf 15101075617)) (node (lf 12027736550504854511622) (lf 8412724203990356328502) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131407143526567) (lf 1103503966308384816) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440955) (lf 1044916484389945364) (lf 3440955) (lf 3440955))) (node (node (lf 1417261) (lf 864790088797028392) (lf 8560262136579375169606) (lf 1417261)) (node (lf 12396716465226540220432) (lf 8486484164185122619456) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 13503516619794991923246) (lf 675614713715015688) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3359083) (lf 882787994900447254) (lf 3359083) (lf 3359083)))) (node (node (node (lf 385055) (lf 136350985551916) (lf 972886377069330458) (lf 385055)) (node (lf 101717107859607) (lf 9150404810258172526636) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885015) (lf 9150612004428334268512) (lf 16711885015) (lf 16711885015)) (node (lf 2007277) (lf 738671705165299724) (lf 2007277) (lf 2007277))) (node (node (lf 972878685320429704) (lf 1080981565829988359) (lf 7010591500505180471332) (lf 972878685320429704)) (node (lf 34638576148511) (lf 8265096207105371308084) (lf 34638576148511) (lf 34638576148511)) (node (lf 1013431976446263456) (lf 16442015770) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375389) (lf 96760244813836) (lf 3375389) (lf 3375389))) (node (node (lf 125356406571173) (lf 8043645193033766928412) (lf 127550328750122) (lf 125356406571173)) (node (lf 15638143173) (lf 9150449853951027707962) (lf 15638143173) (lf 15638143173)) (node (lf 62129454243881) (lf 1103490773510832196) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260743) (lf 7969732111551181389844) (lf 3260743) (lf 3260743))) (node (node (lf 1062952877965025444) (lf 1080963973643681832) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14698586323) (lf 7896161338824648720460) (lf 14698586323) (lf 14698586323)) (node (lf 132507192107185) (lf 882780298318921736) (lf 132507192107185) (lf 132507192107185)) (node (lf 3473779) (lf 8781532967083465801750) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1812127763) (lf 119858981978166) (lf 6494001599448057430048) (lf 1812127763)) (node (lf 35737953558569) (lf 9150539918246993887276) (lf 35737953558569) (lf 35737953558569)) (node (lf 122610379350227) (lf 134699301306376) (lf 122610379350227) (lf 122610379350227)) (node (lf 991329) (lf 82466190835724) (lf 991329) (lf 991329))) (node (node (lf 1279039888305635348) (lf 126459138850916) (lf 828753594659717158) (lf 1279039888305635348)) (node (lf 106115691389089) (lf 8855464075059188760628) (lf 106115691389089) (lf 106115691389089)) (node (lf 13134550210374361710628) (lf 1103489671851704356) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3326247) (lf 1044939574134423564) (lf 3326247) (lf 3326247))) (node (node (lf 26940786663461) (lf 9150539909450900865052) (lf 8560262124484747264048) (lf 26940786663461)) (node (lf 58829979639883) (lf 9150593969139103825978) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 1103503968455868496) (lf 1925227) (lf 1925227)) (node (lf 3424597) (lf 7674728321559367811092) (lf 3424597) (lf 3424597))) (node (node (lf 62126769446953) (lf 954875276826345512) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002018649834406084) (lf 9150666036628746534988) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 811059) (lf 7010501413119470108680) (lf 811059) (lf 811059)) (node (lf 12885426183) (lf 855771894291628058) (lf 12885426183) (lf 12885426183))))) (node (node (node (node (lf 1409392645) (lf 12080021544) (lf 91264431472666) (lf 1409392645)) (node (lf 31339638464533) (lf 1026943867054456872) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976631447) (lf 8855419057754612645974) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147479) (lf 891787497708011528) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777044239291965446) (lf 119859653066816) (lf 8560289137286418513952) (lf 10256777044239291965446)) (node (lf 1531963) (lf 7822239241346715402292) (lf 1531963) (lf 1531963)) (node (lf 12913153249393488019486) (lf 134702522892300) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326217) (lf 127550328356876) (lf 3326217) (lf 3326217))) (node (node (lf 6375858207) (lf 6715389547731715719196) (lf 8560118003799113007142) (lf 6375858207)) (node (lf 11953940561512599404548) (lf 8855355989767643299894) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61029808136231) (lf 134703328297002) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424565) (lf 720657306387431444) (lf 3424565) (lf 3424565))) (node (node (lf 89464347826477860678582308) (lf 864785690750451752) (lf 8560181067388035842110) (lf 89464347826477860678582308)) (node (lf 5436465223) (lf 8634031095177303195712) (lf 5436465223) (lf 5436465223)) (node (lf 15906676941) (lf 5903624711100845686792) (lf 15906676941) (lf 15906676941)) (node (lf 3318163) (lf 6493992586751244533782) (lf 3318163) (lf 3318163)))) (node (node (node (lf 42334217707533) (lf 102266124582956) (lf 1044931877552914458) (lf 42334217707533)) (node (lf 1499191) (lf 7084360466799689891884) (lf 1499191) (lf 1499191)) (node (lf 1549304248486510676) (lf 8634085152666482901082) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 8121032793) (lf 7305793433487435923464) (lf 8121032793) (lf 8121032793))) (node (node (lf 14563942549) (lf 136353133035596) (lf 972867685371428900) (lf 14563942549)) (node (lf 12953559213) (lf 8043645206227906461748) (lf 12953559213) (lf 12953559213)) (node (lf 6510288929) (lf 1103472078725873686) (lf 6510288929) (lf 6510288929)) (node (lf 3162391) (lf 855774093314916364) (lf 3162391) (lf 3162391))) (node (node (lf 2886000675) (lf 6863008536317934354460) (lf 855785088431357994) (lf 2886000675)) (node (lf 14564253893) (lf 8855464076158700388406) (lf 14564253893) (lf 14564253893)) (node (lf 135805189808295) (lf 1103489673193881656) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211583) (lf 720657307058569236) (lf 3211583) (lf 3211583))) (node (node (lf 26941055082509) (lf 981883680853491752) (lf 999913472794427466) (lf 26941055082509)) (node (lf 132506252353741) (lf 8412724209487914467392) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040943847) (lf 675614715862499336) (lf 16040943847) (lf 16040943847)) (node (lf 3506539) (lf 1044917583901704214) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1140957193) (lf 112162266251316) (lf 127550328750106) (lf 1140957193)) (node (lf 105015642742935) (lf 7822284272944942678060) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777877) (lf 8855491120846208843872) (lf 1777877) (lf 1777877)) (node (lf 1941693) (lf 828743699054886924) (lf 1941693) (lf 1941693))) (node (node (lf 32437539397651) (lf 125358956118106) (lf 8560118002699601379364) (lf 32437539397651)) (node (lf 12953575611) (lf 8412679166894570913844) (lf 12953575611) (lf 12953575611)) (node (lf 7181475939) (lf 1103478676466827296) (lf 7181475939) (lf 7181475939)) (node (lf 3522845) (lf 4966400012) (lf 3522845) (lf 3522845))) (node (node (lf 1368103) (lf 8633941003393546321948) (lf 1044957166320730154) (lf 1368103)) (node (lf 14564335753) (lf 8412670162993851039802) (lf 14564335753) (lf 14564335753)) (node (lf 66527500738601) (lf 1103503967650562116) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195211) (lf 7305658332095684329492) (lf 3195211) (lf 3195211))) (node (node (lf 7449485359) (lf 1080966172666970152) (lf 7449485359) (lf 7449485359)) (node (lf 48933972369477) (lf 8855419052257054507084) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507057856689) (lf 972852292208508936) (lf 132507057856689) (lf 132507057856689)) (node (lf 3375481) (lf 1044917583901966358) (lf 3375481) (lf 3375481)))) (node (node (node (lf 46732801122323) (lf 131953610063926) (lf 8560036935707285307424) (lf 46732801122323)) (node (lf 66524816023605) (lf 8855401020266358947884) (lf 66524816023605) (lf 66524816023605)) (node (lf 14765744338) (lf 1103472077786349576) (lf 14765744338) (lf 14765744338)) (node (lf 794689) (lf 936831191234035724) (lf 794689) (lf 794689))) (node (node (lf 121506840682645) (lf 128658296356966) (lf 936839987327221798) (lf 121506840682645)) (node (lf 106115557105825) (lf 9150639001836842729524) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108474425509) (lf 1103500666968145956) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162411) (lf 118753161986060) (lf 3162411) (lf 3162411))) (node (node (lf 31339370061863) (lf 9150548916650155622428) (lf 7969849224932702535736) (lf 31339370061863)) (node (lf 12175328519692063694914) (lf 8855491099955487916090) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1630363545429098570) (lf 1103509466550960216) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359063) (lf 8191327227616722354196) (lf 3359063) (lf 3359063))) (node (node (lf 132504104607917) (lf 1117004865827602472) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002018649834291348) (lf 9150548947436481200212) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007267) (lf 8191093033839028895752) (lf 2007267) (lf 2007267)) (node (lf 10469310492) (lf 936836688792256538) (lf 10469310492) (lf 10469310492)))))) (node (node (node (node (node (lf 548869) (lf 105563585773596) (lf 792723697592205338) (lf 548869)) (node (lf 131954281685164) (lf 1053958868151468072) (lf 131954281685164) (lf 131954281685164)) (node (lf 48934106488855) (lf 8486511196778003169364) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 7010510420318724866056) (lf 2023603) (lf 2023603))) (node (node (lf 10182981046450943836164) (lf 117660227125306) (lf 828750297332908064) (lf 10182981046450943836164)) (node (lf 11511308769138242388008) (lf 8634085127377715462188) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 14832853149) (lf 1103486371437723656) (lf 14832853149) (lf 14832853149)) (node (lf 3285391) (lf 90162369609740) (lf 3285391) (lf 3285391))) (node (node (lf 120958896808084) (lf 136355548954736) (lf 792724798848761894) (lf 120958896808084)) (node (lf 869299194036617376) (lf 8855274924974350483510) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9003074085041039229124) (lf 1103478676869480486) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375405) (lf 1044953867785797644) (lf 3375405) (lf 3375405))) (node (node (lf 57727112241161) (lf 8634085118581622439964) (lf 891813886255743032) (lf 57727112241161)) (node (lf 44535388872717) (lf 8043699256020504772672) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857723322594) (lf 74768535617544) (lf 130857723322594) (lf 130857723322594)) (node (lf 3342681) (lf 738672804676976662) (lf 3342681) (lf 3342681)))) (node (node (node (lf 73735) (lf 14227767336) (lf 96760244813850) (lf 73735)) (node (lf 1387139475112755220) (lf 1035953265466703912) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9076798002144061571222) (lf 9150593984532266614870) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2040055) (lf 7969786148149640167432) (lf 2040055) (lf 2040055))) (node (node (lf 10134659209) (lf 128655746220096) (lf 7010510435711887654948) (lf 10134659209)) (node (lf 105016045559987) (lf 9150404814656219037748) (lf 105016045559987) (lf 105016045559987)) (node (lf 14967070935) (lf 1103469879568367636) (lf 14967070935) (lf 14967070935)) (node (lf 3293453) (lf 828750296124751884) (lf 3293453) (lf 3293453))) (node (node (lf 10625612834976808796176) (lf 9150359765465805717532) (lf 8560181054193896308774) (lf 10625612834976808796176)) (node (lf 125908377247941) (lf 8265105215404137693238) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608643271) (lf 1103483075587145776) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408183) (lf 828743699054936084) (lf 3408183) (lf 3408183))) (node (node (lf 32438747488291) (lf 1008900880973791272) (lf 999906875724611652) (lf 32438747488291)) (node (lf 7449731147) (lf 8412679173491640680512) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929895) (lf 666607516607741960) (lf 62129856929895) (lf 62129856929895)) (node (lf 3424613) (lf 6494001593950499291158) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9887797112474236461060) (lf 119858310889516) (lf 936849882931986458) (lf 9887797112474236461060)) (node (lf 93696104730989123407855654) (lf 8412526040109193527340) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136903762043093) (lf 8855473103149164445786) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905775456441) (lf 8560226073697495678984) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14563942537) (lf 126458065109076) (lf 7231916400593078714404) (lf 14563942537)) (node (lf 7084401006900703232156) (lf 8855301945472603127860) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 123710025179297) (lf 1103490770423824406) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326231) (lf 91262283989004) (lf 3326231) (lf 3326231))) (node (node (lf 24741763391493) (lf 9150404801462079504412) (lf 104458571202602) (lf 24741763391493)) (node (lf 14027382921) (lf 9150666024534118629430) (lf 14027382921) (lf 14027382921)) (node (lf 9076870068535266164902) (lf 1103503966845255736) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178821) (lf 7305631310497920057364) (lf 3178821) (lf 3178821))) (node (node (lf 103915728511141) (lf 1080962874132037672) (lf 8560262142076933308496) (lf 103915728511141)) (node (lf 6107603027) (lf 8855464081656258527296) (lf 6107603027) (lf 6107603027)) (node (lf 62129856716849) (lf 720650709317664776) (lf 62129856716849) (lf 62129856716849)) (node (lf 3309935) (lf 828744799774769174) (lf 3309935) (lf 3309935)))) (node (node (node (lf 3288473609) (lf 128654940913716) (lf 1071975465952673818) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 8855301941074556616748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2040025) (lf 8855491123045232099428) (lf 2040025) (lf 2040025)) (node (lf 16577716415) (lf 936830091722391564) (lf 16577716415) (lf 16577716415))) (node (node (lf 10404368998033204142098) (lf 125359358771296) (lf 7674737337554715590692) (lf 10404368998033204142098)) (node (lf 35738356228129) (lf 9150566944242804670516) (lf 35738356228129) (lf 35738356228129)) (node (lf 128658297356515) (lf 1103500666699710496) (lf 128658297356515) (lf 128658297356515)) (node (lf 3326241) (lf 1044931877552914444) (lf 3326241) (lf 3326241))) (node (node (lf 88859811084653856798556166) (lf 9150503880653881835548) (lf 8781478938181588418608) (lf 88859811084653856798556166)) (node (lf 1044949476048404616) (lf 8855401027962940342330) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16175145191) (lf 1103503967784779846) (lf 16175145191) (lf 16175145191)) (node (lf 3178833) (lf 855765297221943316) (lf 3178833) (lf 3178833))) (node (node (lf 7449468967) (lf 981890277923356712) (lf 7449468967) (lf 7449468967)) (node (lf 12544182333624451366932) (lf 9150593979034708475980) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1085498367919390896) (lf 6493974564656153624584) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 3539321) (lf 8560262110191096102934) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548883) (lf 123155772080156) (lf 1044925280483049498) (lf 548883)) (node (lf 3557187619) (lf 1035945568885194792) (lf 3557187619) (lf 3557187619)) (node (lf 103366625961301253300994070) (lf 8855464092651374805076) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1108019663920054450) (lf 7969741112153366380552) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14295670933) (lf 126456320278586) (lf 8560118000500578123808) (lf 14295670933)) (node (lf 12953526455) (lf 9150611975841031946284) (lf 12953526455) (lf 12953526455)) (node (lf 14832804045) (lf 1103496267042521096) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 101158828064780) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 918820090991149084) (lf 7010591501604692099110) (lf 4228128799)) (node (lf 6644342851) (lf 8043645207327418089526) (lf 6644342851) (lf 6644342851)) (node (lf 9003074085041038983332) (lf 134701315080230) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178801) (lf 6051207677487115059220) (lf 3178801) (lf 3178801))) (node (node (lf 31338833158153) (lf 9150611967044938924060) (lf 8781541992974418231352) (lf 31338833158153)) (node (lf 1062970472298815684) (lf 8855355995265201438784) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16175177963) (lf 74769609359368) (lf 16175177963) (lf 16175177963)) (node (lf 3473755) (lf 972859988789903382) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122313) (lf 15301640232) (lf 114354578341914) (lf 1122313)) (node (lf 101716973625493) (lf 1080990361923141672) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 8634112172065223917654) (lf 1777753) (lf 1777753)) (node (lf 2023655) (lf 828737103193374728) (lf 2023655) (lf 2023655))) (node (node (lf 12416458903) (lf 116561923440716) (lf 7674593222366639472676) (lf 12416458903)) (node (lf 12617998514) (lf 8264979113515059462196) (lf 12617998514) (lf 12617998514)) (node (lf 6510338137) (lf 1103489670777962516) (lf 6510338137) (lf 6510338137)) (node (lf 3244303) (lf 87965896540172) (lf 3244303) (lf 3244303))) (node (node (lf 12953329821) (lf 7822230220953321111580) (lf 855780690384781354) (lf 12953329821)) (node (lf 12027664488512300269574) (lf 8265123229802647207990) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407277777063) (lf 134701986168880) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309881) (lf 81368826724372) (lf 3309881) (lf 3309881))) (node (node (lf 10994736874783114616866) (lf 1116987273641295912) (lf 999907975236239430) (lf 10994736874783114616866)) (node (lf 1712209) (lf 9150548936441364922432) (lf 1712209) (lf 1712209)) (node (lf 61030076833839) (lf 675614712641273864) (lf 61030076833839) (lf 61030076833839)) (node (lf 3359079) (lf 8560036930209727168534) (lf 3359079) (lf 3359079)))) (node (node (node (lf 253969) (lf 128654404042796) (lf 104458571202586) (lf 253969)) (node (lf 101717107957927) (lf 8264961094718503436332) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272279) (lf 9150666044325327929434) (lf 15101272279) (lf 15101272279)) (node (lf 1121531563521802424) (lf 675621309442588684) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 972865490509791368) (lf 123159664394326) (lf 7969786163542802956324) (lf 972865490509791368)) (node (lf 35738356244511) (lf 8855355988668131672116) (lf 35738356244511) (lf 35738356244511)) (node (lf 1013431976714764496) (lf 1103503964563554326) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277083) (lf 891803990382395404) (lf 3277083) (lf 3277083))) (node (node (lf 88255274378863047984037892) (lf 9150422815860589019164) (lf 1044943972181000234) (lf 88255274378863047984037892)) (node (lf 14564335813) (lf 8412580091001303466042) (lf 14564335813) (lf 14564335813)) (node (lf 66527500755045) (lf 1103490773108179006) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162439) (lf 8560009907512451268628) (lf 3162439) (lf 3162439))) (node (node (lf 129754184655012) (lf 963870381587218472) (lf 8781695132953935151192) (lf 129754184655012)) (node (lf 6107586627) (lf 8855491103254022799424) (lf 6107586627) (lf 6107586627)) (node (lf 13577312605488242360368) (lf 792708304429334536) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3359091) (lf 882787995303313430) (lf 3359091) (lf 3359091)))) (node (node (node (lf 5436219409) (lf 105565330604086) (lf 738678302637850656) (lf 5436219409)) (node (lf 35737953558581) (lf 8265096202707324796972) (lf 35737953558581) (lf 35737953558581)) (node (lf 1558297154224275482) (lf 9150639029324633423974) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 16510599358) (lf 1071938082556772364) (lf 16510599358) (lf 16510599358))) (node (node (lf 18143888236557) (lf 131956428636256) (lf 7969930278730879074340) (lf 18143888236557)) (node (lf 106115691421881) (lf 8855446060660679245876) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731139018789) (lf 134701180600356) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211559) (lf 936849882931986444) (lf 3211559) (lf 3211559))) (node (node (lf 15436529831) (lf 8486457122796149047324) (lf 1044931877553127472) (lf 15436529831)) (node (lf 58829174317131) (lf 8412724206189379584058) (lf 58829174317131) (lf 58829174317131)) (node (lf 16712016101) (lf 134704670638154) (lf 16712016101) (lf 16712016101)) (node (lf 3342673) (lf 7969822183543728963604) (lf 3342673) (lf 3342673))) (node (node (lf 35737416605737) (lf 1053947873035026472) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510599237781) (lf 9150621000632472748108) (lf 121510599237781) (lf 121510599237781)) (node (lf 974931) (lf 738665108498317320) (lf 974931) (lf 974931)) (node (lf 3383707) (lf 747685501624123418) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1409359877) (lf 131951865233436) (lf 855775192826560538) (lf 1409359877)) (node (lf 12550856883) (lf 1026940568519524392) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 8855491114249139077204) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007221) (lf 792708304429465608) (lf 2007221) (lf 2007221))) (node (node (lf 10256632915856606773254) (lf 112163071557696) (lf 1044923081460105248) (lf 10256632915856606773254)) (node (lf 16711622837) (lf 9150666019036560490540) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 1103512759717183496) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 4966268940) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 1080949679992406044) (lf 7674674288259443916838) (lf 6375596059)) (node (lf 46734412128261) (lf 8855301946572114755638) (lf 46734412128261) (lf 46734412128261)) (node (lf 61029942616103) (lf 1103509463195516966) (lf 61029942616103) (lf 61029942616103)) (node (lf 3326257) (lf 7969669061156398088212) (lf 3326257) (lf 3326257))) (node (node (lf 57728186064937) (lf 9150666010240467468316) (lf 8560262128882793775160) (lf 57728186064937)) (node (lf 129757137707204) (lf 8265096213702441074752) (lf 129757137707204) (lf 129757137707204)) (node (lf 16175177957) (lf 1044909887320064008) (lf 16175177957) (lf 16175177957)) (node (lf 3211615) (lf 8560009908611962896406) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1188972292462395396) (lf 16643981352) (lf 828759092217905178) (lf 1188972292462395396)) (node (lf 9002839869819446395028) (lf 1117024657037197352) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769429) (lf 9150639020528540401750) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781943) (lf 8781478916191355863048) (lf 16577781943) (lf 16577781943))) (node (node (lf 14564139159) (lf 126457528238156) (lf 828752495148089380) (lf 14564139159)) (node (lf 12685107373) (lf 7527136372163099492404) (lf 12685107373) (lf 12685107373)) (node (lf 6510338081) (lf 1103503964429336596) (lf 6510338081) (lf 6510338081)) (node (lf 3490067) (lf 747687700647411724) (lf 3490067) (lf 3490067))) (node (node (lf 123158188531868) (lf 8412526031313100505116) (lf 936845484885409834) (lf 123158188531868)) (node (lf 15503909063) (lf 8634085132875273601078) (lf 15503909063) (lf 15503909063)) (node (lf 127008828350631) (lf 1103509463866605616) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473723) (lf 1071938082556821524) (lf 3473723) (lf 3473723))) (node (node (lf 26941055131685) (lf 918833285130780712) (lf 8560289158177139441734) (lf 26941055131685)) (node (lf 12396716473473078771728) (lf 8634058116775067467840) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507192090855) (lf 6493929528659879837704) (lf 132507192090855) (lf 132507192090855)) (node (lf 3391851) (lf 82468338483222) (lf 3391851) (lf 3391851)))) (node (node (node (lf 647199) (lf 100067638165556) (lf 1044943972181000218) (lf 647199)) (node (lf 105015642841255) (lf 8264979109117012951084) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272277) (lf 8634112177562782056544) (lf 15101272277) (lf 15101272277)) (node (lf 2007261) (lf 747678904554258444) (lf 2007261) (lf 2007261))) (node (node (lf 972878685320413320) (lf 131955757547606) (lf 7231952429390097743908) (lf 972878685320413320)) (node (lf 11732417495893667069982) (lf 8855392017465150701620) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1013430876934635680) (lf 134702522892314) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3440925) (lf 101158828195852) (lf 3440925) (lf 3440925))) (node (node (lf 15302230181) (lf 8265006121918684200988) (lf 1044949469739221034) (lf 15302230181)) (node (lf 14564237449) (lf 8855355991966666555450) (lf 14564237449) (lf 14564237449)) (node (lf 66527500754985) (lf 134703328346180) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293511) (lf 747678904822841364) (lf 3293511) (lf 3293511))) (node (node (lf 3288719403) (lf 1116992771199516712) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 8855392030659290234956) (lf 14698602707) (lf 14698602707)) (node (lf 132507192074449) (lf 891787497707880456) (lf 132507192074449) (lf 132507192074449)) (node (lf 3506547) (lf 8560181045397803286550) (lf 3506547) (lf 3506547)))) (node (node (node (lf 82814444134824463330082835) (lf 123157516910646) (lf 6789149504627947126816) (lf 82814444134824463330082835)) (node (lf 66524816023607) (lf 8265105209906579554348) (lf 66524816023607) (lf 66524816023607)) (node (lf 122060556427474) (lf 1103463281693196296) (lf 122060556427474) (lf 122060556427474)) (node (lf 991297) (lf 792716001010696204) (lf 991297) (lf 991297))) (node (node (lf 1279039888305635340) (lf 128658162139236) (lf 855775192826593318) (lf 1279039888305635340)) (node (lf 106115691323553) (lf 9150611980239078457396) (lf 106115691323553) (lf 106115691323553)) (node (lf 1603336999258325028) (lf 1103490771363348516) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408169) (lf 1044942872669356044) (lf 3408169) (lf 3408169))) (node (node (lf 31338833174565) (lf 8043744272225569259548) (lf 8781695110963702595632) (lf 31338833174565)) (node (lf 12175256455500821782594) (lf 8855464078357723643962) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 61030076801099) (lf 1103509466014089296) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473749) (lf 8560181044298291658772) (lf 3473749) (lf 3473749))) (node (node (lf 91880723694654925561987088) (lf 1008918473160097832) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002018649834406036) (lf 8265105231896812109908) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 679987) (lf 7305649318299359805448) (lf 679987) (lf 679987)) (node (lf 14630469639) (lf 882793492458504218) (lf 14630469639) (lf 14630469639))))) (node (node (node (node (lf 2483134469) (lf 12214255656) (lf 936839987327189018) (lf 2483134469)) (node (lf 1387139475112869924) (lf 1035951066443415592) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 135804653068487) (lf 9150566962934502342742) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147447) (lf 6789194527430081380360) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279781031942) (lf 1008911876090232839) (lf 8781695102167609573408) (lf 84023517546408279781031942)) (node (lf 34638576050203) (lf 7896026217641687826484) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913148743045081579550) (lf 134703328296972) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178765) (lf 130849265893388) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 7527046286976412385308) (lf 8781478932684030279718) (lf 1318945)) (node (lf 11953940565910645915652) (lf 9150503894947532996662) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108203214782563847118798918) (lf 134703462531114) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473717) (lf 738671705165348884) (lf 3473717) (lf 3473717))) (node (node (lf 89464347826474012186542088) (lf 918828887084204072) (lf 972881979022852158) (lf 89464347826474012186542088)) (node (lf 6376005711) (lf 8855392024062220468288) (lf 6376005711) (lf 6376005711)) (node (lf 15906676909) (lf 6124985639985762959368) (lf 15906676909) (lf 15906676909)) (node (lf 3342687) (lf 7231862349700968775702) (lf 3342687) (lf 3342687)))) (node (node (node (lf 42333143932933) (lf 105564659515436) (lf 1071953475719790618) (lf 42333143932933)) (node (lf 34638441930791) (lf 7527082324569524437036) (lf 34638441930791) (lf 34638441930791)) (node (lf 1549304248956297302) (lf 8855446081551400173658) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8121032761) (lf 891787497976676360) (lf 8121032761) (lf 8121032761))) (node (node (lf 12416360585) (lf 117661971955796) (lf 1044925280483098660) (lf 12416360585)) (node (lf 12953559197) (lf 8265006135112823734324) (lf 12953559197) (lf 12953559197)) (node (lf 123710025212121) (lf 1103473178237517846) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211543) (lf 90164919828492) (lf 3211543) (lf 3211543))) (node (node (lf 87650737709102135901454371) (lf 7084369465202851627036) (lf 891813885987192874) (lf 87650737709102135901454371)) (node (lf 15637995717) (lf 9150611981338590085174) (lf 15637995717) (lf 15637995717)) (node (lf 9076870068535266394310) (lf 1103490772705525816) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244351) (lf 6493974571253223391252) (lf 3244351) (lf 3244351))) (node (node (lf 1351106279510458404) (lf 1008905279020367912) (lf 1044949469739221066) (lf 1351106279510458404)) (node (lf 16175079633) (lf 8486511185782886891584) (lf 16175079633) (lf 16175079633)) (node (lf 131957436268774) (lf 7674521149379438624776) (lf 131957436268774) (lf 131957436268774)) (node (lf 3539307) (lf 1071939182068580374) (lf 3539307) (lf 3539307)))) (node (node (node (lf 2214731789) (lf 119858847760436) (lf 1044949469739221018) (lf 2214731789)) (node (lf 135802505322647) (lf 7896071249239915102252) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885013) (lf 9150639026026098540640) (lf 16711885013) (lf 16711885013)) (node (lf 1810621) (lf 855765297221763084) (lf 1810621) (lf 1810621))) (node (node (lf 50029725442067) (lf 126458467762266) (lf 8781478931584518651940) (lf 50029725442067)) (node (lf 12953575607) (lf 8486466143189543338036) (lf 12953575607) (lf 12953575607)) (node (lf 7181492323) (lf 1103483074513403936) (lf 7181492323) (lf 7181492323)) (node (lf 3178785) (lf 118753161723916) (lf 3178785) (lf 3178785))) (node (node (lf 30239321546787) (lf 8855301932278463594524) (lf 1071984262045827114) (lf 30239321546787)) (node (lf 15638077577) (lf 8855392020763685584954) (lf 15638077577) (lf 15638077577)) (node (lf 66528037642281) (lf 1103509465208782916) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244363) (lf 747678906970325012) (lf 3244363) (lf 3244363))) (node (node (lf 3154468903) (lf 1116994970222805032) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 9150566957436944203852) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057660081) (lf 1044909887320178696) (lf 132507057660081) (lf 132507057660081)) (node (lf 3408249) (lf 1071939182068842518) (lf 3408249) (lf 3408249)))) (node (node (node (lf 29139004465157) (lf 136351656640566) (lf 1044923081459843104) (lf 29139004465157)) (node (lf 66524279119913) (lf 9150548925446248644652) (lf 66524279119913) (lf 66524279119913)) (node (lf 14899962066) (lf 1103473177297993736) (lf 14899962066) (lf 14899962066)) (node (lf 3162371) (lf 972859988789870604) (lf 3162371) (lf 3162371))) (node (node (lf 103364831715476) (lf 131956831289446) (lf 1044926379994726438) (lf 103364831715476)) (node (lf 106115288670369) (lf 9150666023434607001652) (lf 106115288670369) (lf 106115288670369)) (node (lf 125909316706469) (lf 1103503965503078436) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195179) (lf 122052099522572) (lf 3195179) (lf 3195179))) (node (node (lf 26940786663433) (lf 8265123215508996046876) (lf 8560145035292481929272) (lf 26940786663433)) (node (lf 1679437) (lf 9150639005135377612858) (lf 1679437) (lf 1679437)) (node (lf 1630363545429098538) (lf 1103512765085892696) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3424599) (lf 8560262109091584475156) (lf 3424599) (lf 3424599))) (node (node (lf 12886352044) (lf 963886874261880872) (lf 12886352044) (lf 12886352044)) (node (lf 1761367) (lf 8265123246295321624660) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 8560027915313891016712) (lf 2007251) (lf 2007251)) (node (lf 94568469331996) (lf 972865486348091418) (lf 94568469331996) (lf 94568469331996)))))))
set_option maxRecDepth 524288 in
private def p37596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d0c3cf47878e861e1a3b7c7430edd1d363a1874c8f3b1e743e3472f8f3a1cba375c79d0dd51e6e3e2879a8f0b1f143c2472d8f8a1cb2372c7c50dc91a0e3f586828e931fac3a445f98fb217e2374c7d70bf11ade3ea85f88d0b1f3c2fc413f8dd204fa03bc6b700ed004e34280128d071a0c009467f8cfe004a959c065004e4aca927c02b249d49b603a802924d94be608592f8a48718a492152458c564912916c2b52459194630886508a13184c28442378c2e08da11cc6170471192e308864a87ef18541fb45078c26141a287c6130a1d142e309850a8a1b184c28643fd8c2a0ff21fcc61507f10fd630a83f487f718541fd42358c2e08d211dc617047508ce30b82328c9b1844326464f8c22193a959d2b3006141ee0da907aa5f301cc07680e4a5ef164c33052f583864bce38f870b8f9a1c2a935c06724d504062ce866081ff040432f80fe9e931144315864a9d5f3abc07780ed1cc93abe75780f11e914aa69548126a5e31324254507b8436054a7afc0ef01e241ec05d8f5ea5d705fc97552ef856e0ab2976c5b90ce11d063ce8740a5d7019c379473f82fa4baa378c6f10fb61cfa975c1831c491d863a18760a5d30eec1c752e78d3e1b263f486c8a5cb01840de801f0089025e03880968dff0cdc21446b18dfe06ca02dc6b100b54b8e059826aa5c3118c26b46ed8706018c37646898d12012296fc74f0d254b76013868125994b6e3e887b0a5b34aa409552c786224b1a96bc02725ad00e60138038a5af1a4c01c524f83be493a3aec7eb0eb949ce02d927301314b5609a8304a5a74a2409552d1802a0122967c26b015e098a966c39b004e0c4419852cb804e0cc2964c76707691ad635a805aa58f15e41be47ed8d2e1daa355c6ab00b51f463f687d10bf14b162f08204a5871a5c38852c1a49600e295fc06502fe076437952bd804e006c019527b85d207ea92ec4b5076d1bce013927b0f3a1bcc0b2800d000a497293dc0270d361b1493d52bb8bc2080295cc1b503fd4ade36086cca4cb004c02d92650d051c0e3ce87028e971f6c3a551eb8bb247aa3acc7430eb14ad62ec8204a47b48f494a46898d12016a356c6ad00b5499e14f805b24ce0392959d289024d4ac6013805d008a00cc957c6970d454ab614f81aca5570f3424c846e8e371fb438d47338fda1cca954c6c10dc54a9e3b787430d514a96381879d0d4d4a8e09a84d6a5431c7c37cc7cd0df14a7e054929d814a0c0a346c68d0ef14a16106814525091e2e3f6878aa537029413246b38d66016a3b9c7ed0ee54a661068220a52f08341515295841a087a949c0e1251d4a461178152a51f083494246ff80b6499437f46fd8fd21bf2946c13d0a3a05a2945c7db0de14a2637186978fb61a5a935c02b02fe49aa943c02900b649cc04f5285843e48bc15147318fde1cc238dc71b043d1a863f586a0a49b49340fc528389e649562fc92550f451bbe377927d8fd61bfa938c02b24f91bb608580ef0d17016c02386898d561fa434f46818eb2016c34586b4806b1bb437986810d121a4c3ab80348d5f1abc02d4035a4e200d2940c05b06621abc3a9c7db0ea549fe379879d0ead49f609e81668d0f00a4343527b8062000c04b527980ea1a1a93bc11b24eb00a404b46878d0e016a360c7db0d8149ce36087db0d5d1a1e34386b08e2b1a2438a5271800e0cc235ec7e90d7949be018924b80b6492c34946cf84a205aa361c7c50d9d1a1e34386c3012d496692c86eca4db044c04b526b802e00c2934c7e90dd91b2e3f586ca8e9f1fa43a752678d9649963f586aca4c7075c176806b24c3049c92fc05b24961b7a92ec0970062496e35e92598fd21a4a92bc127010a1b8435cc7eb0d7149563f787cea4a703bc3ff52518d121bca3dbc7ed0f6d493e09e8164a49b016c387924b8fd21aaa924c17d0a41491e2dd866c8e571854190848f07e91a3e347872aa45f48bc39852458c2a111c32752438c22116c2b4864a8d1b1a343f252418142099a91fc0e101e948f63ef923b8fda1c6a91cc617042608d291bc62d0c220a44327523583ea2a32919c2b9011648ca392c7ef0e4948ce3088215052e08d2918c61507a61124248808d07ed48be3f78718a45b185410a808f046948ae1e383e4a453082c0b182468fa71f4c2fc522787ca1b5c3bac7e10ee94896313866c8f1304d418446918d221e24236522388de0a8c910c7910f421ce290fc771243b1fbc3c4521b8c2215c432552198266135a90bc46f242b17e43c687e10fa5484e20687710efb1fbc3be52118dae1c763f0871ca41f0f3423745d18ba21982906c2bf0cc1482e30985070cb60fd2904c3c507c5481e15b82aea40b18c42145203857a19828fec4a923fa10a2000c007000600041ce8407065e0264900c75523ff1f1436151fd8c6212a28fdc64b0c5218ac19c51f989160e528fbc6030c12109a328c6290ca11e563f48794a3eb122c1cc51f394d20adc5aa465388c2194a8f8c6110ca547be62a91ed8c22189c32751eb85fe0812215c3b30e9e1fa43b344258856181421251e9898219828f3c493058a19828f2c4930cc116061b985808f4b1fb43d251e3891619828f0c37308e5477e304860523bb05ac2a251dba3b6302c2198c24a3b710d421b8bfaa3b3084416582a0a3af12648eac3cd08d9474e13b828113a947460b182750339) (ReplayFast.packedGroup 6 0x418615382f50cd2182c2c680bb019204c40838493280e416481793fb20c1501e10a86070782486c14d51fb80ba00541ff811300ea47eaa02c069073649ca981c0232605500e0338032a3f747ec04c4e83894a04da3f7ce8305ea18340648607015e109c05d87eea803121c0834e9f87c210ea3f7c23d0cd2182c1ff82e3094a0a7409b858d01d61fbc03880751ca11fbe3f78e8b1d3e4fec74b53ff894a109a741c60d0192181c05784270cd2182c74153fd861a1a0e34186949d070bd42528e831cea163473d93fb8af21c06453867d11d51a9e00e81d703724fec0d887010e061a5c3538033008a03c46d753fb83724fec6e285791b794fee00e80330d2a1a849688045070603c47c64f119e2636640eb81b9002a00cc34986fd035a04f40b58f10a56f005c0195273805249ca81ac07101e21fbe08980e5256e026202ac01d00e200cc349869b0d3a1bf435e87150ede026402a81130fde05ac9fd47ef82fe1fbc81a81b9027a06b23f7c5c70fde07e41c181b920594fee81287ef070640729fcc50302b140fe3ad86bd0dfa01c404c805500ae044c81f93f9036616d409e851102e6404a9fcc57920714fde09d81bb03591bc631b860e85af078409e824502d21bc416b53f583ae04ec0db81aea7e7084c161823485b70b6c10b82a8a7e3118c26853ef89b613ca9f6c3c508620f92941c4db25054fae0458234a7d3023c14a8234a7cf122433053e589120fd29f1c62d0ad619329f0c6090a0d4f7e1ea872aa7bb0f541fa53db8b1e19829ecc2990c9d4f5e27887a10f714f562cb85eaa7a7192c3018508a7a31c8c10f53cf89060f541fb53cd842a0aba9e5c7730f4a13c42f983e2a79315b428353c7852a08ea9e2c32527870f4c1fc53c1864a0ff29dfc3bf09ad4ef61e983f6a7770aec33053b9842608da9dbc2bb04694ed69179298a76718e40508264a763138c2c253af890a11da9d6c63901421124213520b864a482a9d5c3d508ed4ea615b8660a74f116426753a5810603e29d1c1fd06094e860fe85e6a73f0834152539d88b6486a9cdc12501ed4e6626e8582a72f166c9015395878e11ca9c9c3a70d554b6e2499053857e04127e6c48508f9097e96d8520824f049c12f804485b30a7c16c4f91845e05627c5cf8b02263f327c5cf911f16046c8294f918232045408e8f909f9b045c08a8fcca7231a843a8538f86224e36198938ba5be00c29c4c01d0052017c9c28097270f1af434f538581e601129c1c6170c2605629c0c01b00ce0664018537f80c20e140108688a6fb1234084537b80360cc496f8032a6f30bcc96253778bb616fa9bac3d708ed4dce2d08396a6e318c4336536f848249d29b6c46309a94ace174810f256512861eb8481094211da9b5c59126314afe350927d257d46be00c8030a35b46bc1cf83a9235946be8de839d235d4da62ed820489cf139c30753678cba178a9b2c4910cc14d8e3348422a6c318cc335535f894a133a933c1e124cd1ac60f0829f0d614d760bc80369f4302bc7d0535b85fa19829acc7a70f1a11b29abc35d01a14d5617b81fea6a70f1c2365351836a4ac29a7c01525614d361098232a69719e448353498c6212943375347802a0e1c9a2c03326874abc02353418b26162a99fc24320894cf6179825305c54cee2c793398b7216223a0c74105ad4cde2ec8200a12304540859090a66b177c330533380ba0054019533183c61aba997c4c9026d4cb6162932b8b36074a994c1c9038e162c30584e3046a0562993c4e50b154c9622283d30e554c8e25d83b2a6430c2c197531f8b32198298ec59503a54c6e094804704bf1a84370425984be0964307531989c6162a98bc045010a4c5635d86a2a627163c2c55311841a0a82987c387008d4c3625d8128a61714b419c4013a3fe004a984c6ab0d6a1a4c3ac8031000e0cba983c6110cc14c1639d85f8a6070f840435301827a49a437e8165036608f497fc29d05c54bf692c924e8fdf019c3f752fb8d0a1c6296ec30b06614b2e318866a839f0efc2f541cb839e19740e552c98d564b223c0c6970065103620687810dd14afe0228005035d4a3603a810b0d461a7c35286c10d921b9493a80e5024e08f414e82e505c549fe34b8038a4f7140c0aa525d8d1e17e28fdd1ff0d3200ca7a4c03124b649b23f7c5c707420ed23f5c631094a19aa3f4c7250e311f8603381d7003206dc09d81af0e021f6e34b80308e7b494434d803884d349f439e426184c2181c13447d9a4fe0cc23ebc3a325b900d601680348fab01a41d947d3873e49723e7c1db24f51f36016928c8f9318448fd4097821a025a3e3c10d257d1f161ce92ca8ca718443294031804e00c201bc027006d00ce013803282cb00ac0b24333805a0cca198c02d06610cbe016832e866b00b419a4169805605a20b3c02b02cd027e014809e813300a404c409b8052026a04ec02901391f063088f488f4f1f843e9477f8fc21dfa394c7e10e511e863f087a68d771f6c35d46ab8fd21aaa33fc7e90cfd1d6e3f487c08e8b1fa43ad473b8e8a1cea391c7450e451c363a2870c8df71d1437d46dd8e8a1b7203bc7a100ed1e463d087908f031e843c047798f421de23b2c7a10ec91b6e3d086da8f771f343dd47638f9a1d8a3d4c7cd0f511a163f78684827f1fbc09f47b58fde1ed23d7c7ef0f5d1d0e3a187c88f3f)) (q (ReplayFast.packedGroup 6 0x2282830c6170c2a024a7f1c3d708f93f0621b8ee89bab00cc95792d0862f36fc0518dd51f820c5c8308fe3062e36fc04a82c905c60afc097901901fe01e40459153a2a645f633a8876a2a743548a1c67510c1435630f821104e608843f48248a11722cc21b88ae9fc73f8c842c2bf210704bc18150618cb619740829035814a041a7f1d2311fc6185c161808b046a198480c860b0926121c2c58677206a225c44e88a706e6454c8cf829f20b540fe439843710ed40d644c843711414066246813102093f8e7ed8ee924623f7e33b8899086e4d244504fdb9fb621bc13e88569fb709dc139885a9fab228416588769dd341248a1829f22f90c5e7e08dd51b7e028c18b82c5057e0b0c1718ee89f8302bc05480fe9dd33ec443f88ad10aa21ac165826f227a3ba40dd815321a90c5e6ea80a31b7e0c5c09780af02623ec47dfc8ad1f7319f447943179baa028c91880eb01fe041403c808b0152029c24984871f6222f4472887f119a21ac18b8f1184e220da18bc3c725321c843bc83e9062a0c5c47d936b120a0dcc7768e2f228206949584dbf814636fc4028dd51f7202a47888fb111293c466df88051f7202947888105091a3a0a788cdbf100a0afc7884fb99b7e201407f812f026222047dac67d11153ec6315864e9bab02ac05880fe9b7f028c6df8de9112a37542278e829e3703cc0768e989bab028c6df8dd51e3637a444a8f3f1bd222547418f6f8fd6129426a84d10bb6197c1844ef1a0923bc4077908a9e37028c6df8dd51bd23c6c44a4f6d8b72179a79fc67311253c6e09a8e838cea222a6dfcdbf112a0a641718e83110136fe78d8859015202cc05780b7014620840b58f6d1ede36fc04180f1110a371c7f793c302f2061c7f693f9200136fe6ce8f3b02fe36fc79f4f6f904221647298d891d46020c0bc8187110a3a8475a93f927853db64108f6d01da03bc6c28e5702fe36fc72d4f6d904221647b6808301e622147448d87278605e40c38e8727f23a727b6cd9b1e4205fc7928dbfa67a19d46df4f1b852e0a5478888949e2b3ca40798e909e2703b40778e5e9e2319dc4404eb381e23aca741c0a9015e02dc43680a30c220a5c315882102d6086491293490cde192c445841d024a183c292888f02c63a8c7f780f11e7537560518dd5112a37a631584550c9d3756440886d01460b8c6ea82d11bb70f5c253847e9bab03ac05182e3269204da6e2d0411dd203c47b642d184ee37143f982cb05a222223f9cee901de420a168c2771b8a036c3f983ff05a24d2444581251d4e421c078846b1e82423405384211bd2421402e831107461a041974dc59fe6410409282cb1b7f4d244454dbd9ede41240788ef085fb05b40b5863703fe054c17b82fd04264a6c11a4dbb805604e433f4dad85fe07fa6d4c07524e5369e80e8385203136960f2811d0d5d368603380692199366617b82e28f031e04714818322151fbe779801d1ee11e060cb817d032a384a382c4dd09ed1a9e1c183811cc10dee1ce938b06690a9e1c1804680ab06e402a41b38e861c1202ac045254a06b2026c53b02e5002e303860d047a031406480af08521fbc02a800b1bb240fc1c183851bb60cec6ea400b818a032405d80af0c1a181c21384290cd21fbc02a800b07fe08f417a8669054e06cc0268da6836708f4026811300ea026435f875d24fa36846d681e30af20e9c1bc801125fe06ca153c04d1b4e0e0c1c28da906763692026d2ff2069002e17a8dbd1b8236646e28db51b5e007403980f1001636fc1bd804d070a0a9a026c047009a01840da81ff1b6d0dee35186bb010e0f84153c33b1b75002e1d3857903c6018c1c180470d3e1bf43a2837906f6002c008939301c606ca02ac6070c1a0324057823d05ea109c33480bb0fde031400a805d00aa3a0c15386a71e220e0c3c080329e2300547e08f1501e24d423c0c69d0ede1a54350805d002a011c07580f1026e3c6c25583a107651a9e02e80150c0e183421386690d4e3efc7db83a10b8e0e0c01987ed07691a9e02e823d0d4d1c0602e801501e24fec01946a78c1a181c213866905c60a743538f10854f08f43f7805505ea18340648607015e109c21480bb05c612941538137020e196c38081eb03a21e040dc883f0cfa21223c0c1370f023eda380c2f50c1a032430380af084e08f421480bb00aa129409b92310cd21c047dd8fbf1f663c4c7dc9379066e0cec7de81731f6a3f8c7d2470185ea18340648607015e109c11e87ef0176015474184a5026e48c4334860b0b1a3f543808fb10af205ac7d64fb182d63ec27eac05d002a0bd43808fd51e3615e478a4fd5827a181c306842900e63f547e08fdf1fb63f649bc833706763f747e78fe38a2e0f844634fd5804e15e47f1833b00664ff47ea478180ba005407590610f021a8a830c05d002a011c022838503723ed419d8fb89d07181c30680c9015e0bd42138e83015e3e341c1903e80ab1fbc02e80150c0e183406480af084e08f417a80bb20c201541c1839b00661a5434e86a10ede011c075813709560eca81fc2f5017618340648607015e109c17184a5054e04dc0838493116619f444b4055a3f6017400a82f50cd20ffc797902d00661a4c17184a5053a04dc02a903f01d64d469a881fea0c308f4064860d0c0e02bc21387ef23f60bd4741ce8320c20b8a9fdd2af0089) (q (ReplayFast.packedGroup 6 0x2cc054829702d6086430785251fde00ac82a886f10ae049403d8f1ca0ab0b2c411816311493fbe7f78f2101e63a2274cc87f059622b220cc2c9014610646df80a300fe3c5414183171fe203841648e990c624d2433688f320aa4d2a1d8c90711e622f41e083b0a5370af49019153a706074a82ac5a510fe084492385b902e6240448284df20aa44f442a82bd2293166c0e8513d834a0a942bf90d58f761cda82ac5d503fa20dc82a81632021419e9a588f2a0b33c4c9a5505590aa08040d2933912093fc640188190596115474c88069e2b376c0514e9985323ec2141c8e510ea11541658fb10532227203fc28300fe3c521d8c3b100863a627efc7a909e101fe03f82830cbe3fc47ef503f82924fba81bc55702c6408a7f8c0a30c620b243378415084219b47f880ad015e0c042ed85d906d53fc618283030bb61764059836a9e473a2c7f880f31e453f7e6df80a305060b249a486751fa93f0616588709edf416c7fd84bb20b13c5616480a326923bc2754c4dd1d51202e1d1938e850701fc32d83171b7e028c141880b100619d4339880f102e04d422787eb094a3c4c99c85bb09aa1ffc40a81731026175c0d287fd0aae058c87f4f138cbe196c0fe81d090170a0c03f8dbf0146025440580790152029432f83091bb6196c33a86731e263bc443e88e30912084430f80e111960a8c1e387350e521dd4124864107c93c4e6ed933903fa3dbc43b88db109223ac77bc82d01c2069413c90289017028c6df807f0506202c32d80951e263bdc99e82f71fbe06d433a820126723f043938f6f10ee3c544164ff581c223827efcddb1fea19cc7ef4ff583fa0b547b7c44f1edd3f7e43e88e301c220d413c93fa9def028c6ed86311016197c32d81d11fbe4dac2c584e50b124ce430486690ce63bdc4284f1384220834789829510ad3bde3398ef111f223fc09a844f0912122c2a7842309aa232c45d8329068a010c18a8ef69fbf196c32f81d101463f7c43a883b10f603840d2902d06e621c433a848b10ed3f7e04a82110c3e3f04393824904da0c24058813505aa3ba407086750c8223ac0d290309f831ccc15182a10cea03847b481a511d612844704f69908e1284424480b90163d0e32f929e9017196c32f880b010202bc6de8dc490170a541818301016204d405282350476182c2c5880b02ae07f47784f158c3e09e41244ea989e63a162ae85591069202e0a882d51016228633a88ea901706948a4864122790b5633a884885074a9418b929b05c601fc18b8dbf01460a0c6ed82d08103202c04042838c3e0844051809501c23a4482782a30e6a1ca43ba824904ee3f6c141844f0912122c16a8899112e01e41e3838507d10a0e748813711423fd40798f290156023c8a9889880ff028c03f828305c6106620c84150cdd0a0e03f80a3089e0c5c9588dbf00fe02ac05b8283014610640588449089e105474282c90cd63aa47784f138412084410693b710ad3bc633a867311dd3aa607085b90b7645f4108861f05461cd433a88c311d623a41e384df0f4d3a1607093fb06060aec6ded35125a2215a141c07f0146113c7f18ee880ff028c7f1807f05a20a0c7744873853e3b7c0788f6890173c4c7a180f11d510b4633b889c82471ccc393407f81460b449de83171b7e01fc17182d5269204dc09142d581463f7c94d80e11de240c482880ad015e078416a880a80ff028c03f8283826a4132040cf151fe901fe17280a305a24ef418b8dbf00fe02b405792b101c23a14439903f1b7a3ccc74d8ddd0106020402e8fc1050600c4397869a9f83060c0b590209d0b02b405193bd015e4ac4070867527f2185c15d823b1d0a19046e8816b105a40540c3816302fe412c47490370ace4d6c0e482009d0b4e2c6de480b9b7a3ccc82d8e9b1bba09e411f801d004e017401890210d2605cc9c986ab20ce0e8c29d905480ff028c16893bd062e36fc03f8123900640fc0708ef080ff0b9405193bd012a202c05982952562038433a88c310c2020c7288d9b21aa3c7400a805d00660b54969407b80fe01ec9dd8e851d2e3a246c38e8b1d2a048c7e053bb81e63fc47fd8dc71fde3fe402e8fc1806604f418886829de33bc4799480ba7760b2418182bb27f24ff440592af1f814ff6070935127f73fcc74780f31e4d4fe640788c310c2038404182731e4d4eee30f82110cea203c07082a30e6a1ca4124938b84f220b2957c2790ff947ee30b93baa2a70f1c21b83e51de33ffc0798e9a85a3028c7f183171b7e025403c80a9014a0b4416482e3209a3ba4778808f22a53bc6830809305760c243308ef1207e084430f8675101e038415187350e5219041244ef1a5620384778863f0cea19cc83285dd11dd413625284d085a3028c7f182d126923ba633a88da85a34abc05483171b7e028c168880301c23ba48fd82bb0126215c1e983f5209a4b4613f881ea09b20ec7479029008606ec9c588709dd30af495242d1814636fc18b92d101c247ec0518fe3015202941688dbf255e029c15e82bb060e4d447748ff3208a3a3c8148dd12082043c02f81e1004e18f433a904b02561b7c9c9933720994e2e804832702b54d46139827910394bfe3398868a5a34d24958c675101d4abe05280a9060647ee05180a501520c5c8fd92a58cee21ba8fdd1fb253719dc40351fb9fc60b449a4919f8cea) (ReplayFast.packedGroup 6 0x10c8538e868fe7207c0b581b50b3a164c2cc887904023fd2187c549062e02fc0da929121161fcc45b830f0b1e4b4c4048825116203840a4872ca5a74b4440688e31056010c0f881491d754b4681b929f8ce6205a81bc0e100861cb474681b71d150c3e7fa87fd1056209441980e1061d22de3f981b5252202fc2a4831721160bcc10085dd0baa163c336862f253e202441288b1116e038481b529fa50a06946e78f29029220aa942c81510663fc4912c04302923a1a3f9c1b5252202fc2a48317211601e43f982f30402165c2c788b511ba373c47b47f3a1160c1416487f326d6163c45a8811105e237447c804301c207c474647f38fe6069440a883311723fc4021872d214f3a240bc8d868fe7084415087390db61fcc2cb8673214d1fce40887f311b9429e40b88e30fe7038407c87f30e59422e0da859d0b26166410090551fea416633988f8a0ab19cc41a4ff582921cb47f881a5216a37bc0bf90a09fe33fd440a4fd5891a04cc0824f87852a0afc0da826d02a604bc80c80ff020a4b6c03c808d0cb6121c8a192990e421de47c2908b115e48ac4584f858cea3bc441688db2672051478688ea9e870dcc2be4df5828a1cb4794829f214e37d40bf90c49e5342e47cd824521413c462ad84f29bb313740d2857e8af70dcc2364317890615ea143d34905ea413203dc26d00ee225443f807b062e206407088e51bb2120424188f3119a0a1c108808304421c843bc93ed1bb623626ecc89500ee01ec18b881901c2239443f821104da3f8c23d847d11b20f54466829510d6020c11087210ef24fb425188f28a930a54049431790fe0c5c0b58549091a23cc6ec905910a9376624388e5092622f40da929102ae03fc9b582f5120a373e0d283731b9e451a18bc87f062e21540b588370a92196c2488493090e123446688bd11ca23cc6ec8f1100f23c4e09780fe9e230f1c1f4831511f60a549b5886b120a0514786c1a506e642ea6ecc2110ee21cc433c8907267224140d283730542373e7db824521f5371633c89070b2e16642c788fb117a24146dfc4dd034a0dcc2c14dbb87ca08846d7c7230ef521be74587f3837a409a396ce87200a06e4803457b87aa11f22a4c2bf083304bc0824317857e072c0e982ff0cb60412187c1a506e640b2141c1a5205501ee141807b04da20dc14a928510d50a0e03d887f050605ac41b821d028a0a1e14a886a850706d4126c29502a501ee43f821104da215415e807b05920a540b5883710d609340a08159043e4dac2cf8719120a4a6c90e8f13120e19e447984812692122c47288d9117a0f348f0424d83a6167c47d814b043b400c1228f8682bb09146d781791f0d03de7f782451e1a3e140798e7080ff156c41b407b857a09b414a883710d64a3c0a0814b03a6167c47d4077814636fc18b807f00f610641418ddb00ee09b414a933d053220dc435881911ca03849478141028a072c42a4077883236fc18b807f00f6028c6ed86311bd2206443f88e50422038415187390f2201dc2f685ef0c4611cc2378901092e19ac2d285bd0b762414483913d06e6215445e85a10cf24a6c24588f280ef36fc03d831700fe028c20c8de9103221fc10882831bb6239407082a30e721b6c39b870b0e6a1ca43d080950492093403b80f91d2e03dc7458079023e05740f582f1043a3a1c0e28855265220dc482818504e215ec279886b02a223ea10ec0790282087411d886a82bb3a2c1848e8d057a0aec42a81b702a63a1a03bcdbf00fe028c20c8de910fe084404a807b062e20641418ddb11ca038415187350e52093412487390db601dc07a8f11014637a44358837057601e411a860d014637a40c2817d0306057418480ad1b9d057603c82f71b8e400405a83591ffe0fe47fb83e1119901de6df807f014610646f4887f0422025403d831710320a0c6ed88e501c20a8c39a8729049a092407980771e2221ac41b81831b3602d40ae8631057608d4306860b106e06140b18f3512020d349b1854880ef017c18b807f014637a440c80f31b7e21fc108809500f6376c47280e105461cd4394824d04921ce43c887750e761fec05382871b9a37640ef813d1e2221ac04788cd078e0fa42fc807708de0c3c0108111074a4992143c31720c2017c03f881901e636fc43f8211012a01ec05184191bb6239407082a30e6a1ca412682490e3a18c41728015030600c434986990e5a0a1c10d82250432024c1e9860f09b21e9c1e783d11b750a0e0518095050637a440c887f04221fcc43782a30e6a1ce439487911b8a029c7a18dd31fc62394794824d030620da794c5ef0c323c762378f15892e19ba6e2c87f05ca028c1ff809501023ca405880ad20a2374c6e2824d0bde18646ed866f11ca3a6624b846e9b8b3a4402e801d030600c434c872d0f0a0a1c041843c90df028c0708ddb11c91fce6e29041014a1fca141c2990506206220cc07b00fe0c5c6df80a3012a0b8c20c821110de09b405b8283103218ac14b87fd0432200474c82490e4e48ec10f81410296051440887ff039608142b5864a9d3318ac308862310264894337864b083a1496292860e90df37a4456867d10af4d2447944198146200c43f84551f620a0e05780a9010101ee03f83171b7e028c1648f1505063fc407084190c624d2409b8fd51d32184422a92250cde192c7d8841d0842)))) (q (q (ReplayFast.packedGroup 6 0x20c78782451ea515de41081b50c2a0c5c2448889061e198415d82ef05f2054c42c81450fe6334c3398893116a220c0218e73048a3ada187c821036a19cc449858f0b2e1664448888d02ae220c0a4804306e63afa126c48908864ef20afc3a70b661e7435941479e7203bc72a4041853201ec03b8f8700820c3c2bb81470ffa057c64d8549062e123c415882501c2010c745415f8ffa05ac17f82f5018a3734070882b090612042a48827105a0324437843710e5051e0da824d028e05ac0da900521421bb485a817f030237bc85f80c50ada057a376d00502d60bcc6d6929e828f05ac0da8147028a1cb4409881f1f4a380487d8ec70052064c0c590ff21e64cdc1798dad0402178488090f720e643f41d381e90dd9207e0bc8eb91b6a363c1798dad1c36379412280ef1005204e06280bf052a326c400472d836a3a2c80881bd02f6409c819856d040115de187804100ee0a6403d8f8702d606d40ab872d0aee204440988788aef06d40ab816b0aee1ff440f8813a50a1fce80288b705ea3ca22bbc65b0b1205ac2ae8149200a42ec85090bf21821fc42bb84f30f5a1c340df81eb02fe37bc062835f0bce057a396c30f008201dc14c807b1f0e169439687f3114206d40ab816b04da3a440a490052172428417982f5116e057c40185bb02c6204a748c8790c3e084415087350e5219cc12388f902c616ec47a48a1836a055c164928502d6401479490bf10064cdc45b80c51d491fce0da815702d6207c10887f305420b249428f288fe7196c39b87bb0cea19cc41688350902122c99c882b104a1604419472d8e5a37d42af855d0b7623e2396c82f0ab2153c41a85bb10610c3e020865b00ee0a6403d8f8702d606d40d2830f05e636b4100872d26d616240ab93370b6e1fcc14f88a11d1b37d4417854f106137d62ab855d11e9228677a81bb21c11fce0da815702d61fcc40f88790aba052480747f38fe606ec10e900a8fe739c474482451d211cb643d88150fe203dc2a48489114103de07b8080861f0694020865b053201ec7c3816b036a0c3c3f98e8d0e5a055c948936b10f620cc40a8fef02c623f433989030ac216ec2f247f38cbe3e1c1878305034a196c0da824d0fe24dac2c4858b267219a4304847f214e43142458ef08fe33fc424088a0861f06d417a830f053e1fcc1268cd2861f06d479e404180ee0a6403d81b500820bfc17a80c5061e37340d28e8d0e5a4e0c3f84dcd82d63e248089027205637341228df4861f3e1c09a830e9d7305e40ba8e169d4b05ac85090b51e5237bc6fac17f103d335676a80f11ec521be7b3912f21ee3b6470d80f102fe1ff23f9c1bb036e3b8a3f8c2fb0cc2055c9b585970ce6240a187c2fb05ea0bfc0b581b5052a054c6fa917d061e0a7c912936b20aa334a187c1b502a63ca482a86130cc2167475280431d8e39d41228ed8808301dc14c807b1f0e06d4187886f19aa3af4020929119364ac2020c0411de10dc633988e282bf42d445b87fd03e2205a020d2d110de335481b8ebd02d61fcc2cc859711424a1485a88b721763ae4850906f1f36076440187f10ffa20241b78371007a0104086807502be4992968c86f19aa3af40b581b505e608043f98597250a4a7e79488b710054a1614a9054a06f06d481b4ebd836a069475e9225206f4a141009036a44b06944505037a06e4894942c58f0fe548969b590a7218a164c3f950c59012038445850a7a5a24b4c46e503788fa11ec304858d0cd20c1275ec15726d6228266ac86f036a33540d28ebd1e7b3a34126872c9d7b06d410087f30b32163c2cb88b9102a20cc0ab922511ed3356437816b036a33547458f89202240b41269005037a409c1798201266a1fcc8158599205e09141c1887090df0be479e8ebd10de3a360dd81b71d193af615d82ef05f237d407090371d7a326a79ec2bb05de0be46fa81b502a61cb407088b7206e3af614f80809beb06d40a9816b10061ff440081450e5a3ca414f8cd39d7a06e4862430f80ee0a6403d8f8702d606d418782bb05de0be40a98cd310061ff44008df501964efc94f4cd3836a0c3c15d815305f20bbc32e8077053201ec7c38f3d206e326c0408cd3053e4dac82a872ca06f06d415d815305f20bbc0b58549017e0c5c43a882b1bea217a79ec1b502a640dc070872d1d4a22d479e5055a0aa05140a6882ea0ab20740a488629e7b4bfc0a290549d4b20940a2885c916b0ef41ca430f80ee0a6403d8f87036a1fcc1878ea508d23cf464d81a5116a19cc48185970b32055c47b9285117122d607081b526d6163c2c98157040240dc3968825029222d279ec16b036a200c79e881526d6163c2c9815704024b444044f3d84221ff40d28f3d05920a8439a87a10ce6205c2cb88110aba422e0a48ff589ba13ca79ec1b5060a373c100859910113a9603b829900f63e1c3f9830f1d4a329479e4cd3993606946694f3d901a2384791c1a519353a9614c807b1f0e1fcc0da936b0b1e164c0ab8201194a237496988b099a72384652c4a308f5326e7918c9b01de03c479e4c9b9e4639640768ea4916f3ae4077906e8fe719842ff86170bfa41849c1847d0b16326c3f9885f11c222dc4154c9ba706185c40087fd102a22de0a281a519dd1fce0708c9b194a03cc669430f8a920c5c05f81b5252205ac1878803103e21d407087f310e2) (q (ReplayFast.packedGroup 6 0x1dc2ef8cd31cf207ac0df816b0e121c1c3ba873105420b246e78f290ce219b44728153094e181c15d88d9046a01e49f64e798bca19742cb830111f60b2418a84dd054213dc3d0873499a7069402085a50bb639e40e1804310320afc18082c90cd20a84669873711ca1eec2c045df81ee177c748d33b1209177e07b88bd119a2154427804100ee069474885970bbe23ec1948315226206f476d4e91828221540b588371ce20514284886b0c1639f615d8232843b01dc02080f7109e21dc42a88f302d619e448388371ce24dac2b68597120a178c2f581a503d639e410e81bf032205ec87a4e798b4a1c1c3da857f09be16ec4804e71906e22f4466885511f60ca40ab8315029239c207ec0fd26b539c686b8f9f048642a26dec5bf0cd536d6100830099a7121c23d48b7916e39f41c08e78916f0e0c1c28fd0915f0c449324877808221c2427c0f7008221fc42788770cf221f443cc6270ae21932438c62710b3119c327484f81ee21fc422c0410a93189c0aec4650c9d03de07b86750a9205744018877108a1bb443a484581c219cc43e933b10f60694745804310e21fc6245887882bb01dc02080f70cea1fc40ae4839826a03423f9c3d3094a18c421347f18a921fcc40784890fe11fce18b86150a9221143f98489091e2164778933b10711fce2a487f30cc121163398317108a3bc447180e1109e069448185931176010c747864108b23a6a427cef12052190422c9030908b163c2cc884e90733fc466988b88fe7197415d87f310723bc499d88ea907319cc42288af10f222dc02188391b7a3a3a45bd339117122be471886901c209cc0a98e8f03764022422c673108a238c43480e104e640a2422c879108a09cc99d8866908b40a476b804321891fce33981a5108a1fcc457827320520384862887911c522be434887910b91fce77b88da82bb01dc02080f70cea15240ae88b7115e36d4778933b11d606943f980e111b611f42ff8e710cc20aec0498861010609cc7b24e718b2e1664473832911660c540218eda9b6b010403b8ca51b6a19cc43c88a111c6240c07081a5205209e441a4db58ce636d445d88e3008603847458843034a05cc4818de58b7a3736272858c9b6b4cec427c84f19a63fc40d28844909f431442788b9034a40a2669c04319a522be33988c3119621e465288af1182010c0708cd382d6210a45bc0410fe2203a450c59310e51fc6339881710f23294404880d0fe24cec40a47f1834a22820aec04101ee19d42a487f10902122c0ae81a510b2203440488a186e64abc8a04859834a21148629029109f09e4412484580863b7476b837304f220aa0aec0f70cea15243f8848b0902196c0ae48439d1e39c41218e8882bb19cc0ae88171206232c47188bb26d60384021832911f20c54749415d82ba20e699c8ff082bb010499c88b902ba09e441947f18cb6010440787f1090a236c07087f311d64ce477847f3834a4e2c81447f180824e2c40788b30086230c76b8e8f034a1fc49b588e706520c547754549857e1acc097810501fe4b6c32d8487011622cc43081531f09106618a83ef8dd20bee3bc83e285f31de437442ef8b2e198216ac2bf0922106210ed14521fe05f40bb81be81ef20ec02080f704f2206a07bc2d50ffe19d407b821c850f3d0479380ef1cb9087633a8849108219cc428815d01c21bb4423415d9d1e41141c183bf208d03de424848b10f201ee3398850808301dc14c807b00821fcc07b883b042209b40b5881b05f20b543ff8859050e0aec17782fb02a620e40408079017e152411083170e32211c39880e1054608740ae90130316372a143c81b0cea212414388430c2a0c5c330884701c219cc42888790b1e165c420884f02ae0dcc80e900d02ea40e2143c8490422187c339885110f2210445088b701c20a1c1f78771243a1a148f084d92626213a143c42f08660a1c42248b79092329442348a187860f1c23e884690f3166445a487387720e5242cc61f10e6216442148738ffe206c1ed854910e610dc2198849108a0a5409a8f6902a620e407080831fde3c940ba8f1e90e7196c13683ef0ef21f94339864510a2152c33a85eb077e21221f7c2951072020c1f283c5078e211433a8f6885f303dc1008dad05f20bcc40d816b10760b543ff808120c2152418b884701c20fbc33088598cea122442443ef8bba163c2cb8599109e212c42083730aba417216ac6b305a903de42c867302d60bfc179872d057a21f407b887326d6167c48183ef0c26198440b848d1de10fbe07590610a920c5c47180e10cc20fbc244848f078223bc45d83731edd21ce39682f305fe03dc15e88f91f2221cc0e940f781fe205c040cc9b01020a7c07b48738e5a20d4108861f05e6196c2ca890310e6052c14a886890e7137475487a31de21a14652934911c60f3446b4859857a07440e5859f10b121be22b83f490b30a540ac481f89e6204e3d4871e8fe7010414c807b107a3cfc396c2bd03fa4522187c20b0441010614c807b00ee0104436816b061e3a0c359c2bf1fa90c3e1878e828aef18d437f430f900a15dc2a488850d660c3c44486ed89023292187c6ed104206d418786610916220c021829502a621640a28e871d7e395423580ed1d86130c75046ed8c2e184c9c1885920aa020c65446b3904206d415d82ef05f6054c42c8081028a) (ReplayFast.packedGroup 6 0x123416292d2a81b005ca05c06700615026a048b9708662f12a04c431086a2e82a03c07502264992804c51d20114ff62ff85fb08594fee2528f66a7f30f1c1f153f7a4a2059a9f9c4690951049e02f8126a7af1f0c2d953d187b2183a9ddc0f301da3a6a9c8c11b081602629c7c48507294e363508044a71705e4864537b81e6017c02353638c7209aa805c02320153a5600e805f1d294d460de8048a67b126c3cf86c6a3b306948ec53378ef61c8c11353358d8e4ca63cf849ca0f33e1c3224f5d9eba02ec83c531583be4fda973c81309f149c60ef9270a5a7166c33052d185c638e2957c6270c954a7e086812aa50b16f433652618d0a1f72346c68d0c89067e38f86f9033d491e2708508a42f182430184289c5338a4709502f8c2e40ba2a3d23b044d150e2a386030a853fe624793bc9d5b16849014e9581e6485a6e3cdc71ff203c47564dc781e603b474a4da98b420e626cec31106ed366e0898da89b13361c6ce8d8501de366a6c3cd871b1203c46e34d8781e603b46c35225829a13e290bc047262a021a002c011000a4e328fdc66904d547961bf8328a2fb006c019831d0e921a528a9c4db09e1449e24291faa24b4e44023510d876619e41da42918c5a0a4432651058b3e198287fc26d23d943f614c91eca1f718b4149864ea1c3101c7cc50d786164dea862d0ab03164412860d21b040942e697d821ea15305d40bc8e26a14f220c9f7507da58607e2830c20b0296136c9f790478c464952822c29910e140e614b81589c5305d471450378a32367a817c2c323c940ae6f181811bcd40a60c3819920e93dae24386609b473dac6d181871eb1408e2708544a01b19648a94035806a059a805c063022e03c4235930f25ce0392804c1e702cd3fc6198805902cd1f6e3ed876a9fab14cc0b64703a10205fc83e46d1821e0b9c93040e580e603c407340558c6619b2001c29f03721b440728003001a0152368c6d10d861c0c35292ad000a01127e8c2b923c901560eb80549f6f044c03a809e9f5f0464038936e9f4b077c0b447f38886093482680a50fe53e463dd878e9f131ed438c4f878c3a187c33a86730cee23bc7c388d685b70acc16d4f87894a22ac787887c89d71c6439186850fce13ac3224f858422038490b4f69856619827b3c5bb1ecb18bc3354f6387a618e43074f5386720da279fc45b0e553cf62fa82229e53137427845ef8bde17c46dd4f27891a134a792c28b27e53c3e31982df0cdd177e27085de9def13749eb857c9dc713743d187b50af93b6e2d384df0af93b0e0a481ef03893aa622c93ce8813010420488590c4e10260b580f70e5a0af402084090ae64dac43685bf1d5221f441a88ff120e240c13c81631d7343d488a8579223d3aa60b58673120221fc41b890510d6058c2d38271223d1026754816b01ee1cb4020840910fa20d447f85dd120d102633984088bbb09e40b1911c88133aa40b585dd01ee0af40208077120221fc41b862302c6084488e90ff20463ebc138829f10d6449443688fb09b610246ed88e501c220642c4c08b1e251026480833911b2449c20584092256097c33485a7120a16542c44ea981ee1cb4020854b1d523ae43268ec31d7a3b664808555106d3b0e41a88ff0aae241a75ccea90a9603dc39680411d7220d447f855710ee241a75ccea91d723af62af855310613ae67548eb90c4e20da75cc54b0082155443b89009d5318bc2a5816b01ee1cb415e80410c9a3aa448388350aba23e4309859f10da138410c85070a8a183c192833707b24a6c2408ef09d5319cc020854b0c9a05ac07b82bd106e156c47d86130b3e21b427082190a0e15143078325066e0f6494d84811ce319e44794dc589ba32962798883a7a21eb243bc46723e121b62cf815103a5211622f864e8bbb03dc39688930ce622544228679111503de07b8877112a177479f483d864a0da22eec0f710ee225474180f710ee2254436882104f21774020883d0d661fc4402888300863bcc2ab855d111e2234427c3bf0b2e1cde2dd85e28bbb010407b8877112a21b40b5882104f217740b18567111d177641e90f51d9644540dc81bb220642942ee85e102ae140c1c9911722220e04441421d8af2443207bc041043a152410e86b3109e03dc020807710aa206439b848b1b8a32944724dc590aa1acc40c80e1114224140d290291f12090c0b590109143122c4504843877247e239bc077117a010c39b81a5120a1bb447280e1108637940b947379d160ec607086ed11c90876427821101ee010403b887710aa23cc10e8615062e239473888bd076224140d283731f6e3b748a0824100860a8440c8737057e124433087bb1b890ec607b8877043a39c418b88e510aa0ec4752c2d510310ec6070933b076139c6479848f1ce224142c98e7986420e5a738c855034a123c18b88e50c2a215433c89070b3219841cb82bf05760c9c40c886b02b623ec070814d2009087607b887711e608749a545df8aca141a10ec0f710ee233410e85df11e62154427804100ee16641dd8395090a124c472881901c23a4410881a5205e40a47c484b30482488a6e7c62f248d334e164866c8ce321ac04188188bbf0f0c1e38fcd11c9087607b8877109e010403b821d0782177c2b3856d02e639c22efc0f710ee2154427821d07824cec48281a5117a23cc46682110082))) (q (ReplayFast.packedGroup 6 0x142aa4ac337292952962cb94a4aac3165c28747e585724fe43bd87790e461f94a6f8221043e191403c81410a96041c32d8508aabf0ae4154555d878e11ba9b1c0a126c5556e1e391e08de3184c27086f0a6eb129c9ba55598c3e186c58a5557957e09dc5505555964a09c4505555384fe09cc4e655518416187c123554f84e62742aa6c2b9055954c662083c7181952bea98826f295d552e13e827f04e6272aaa4c27d04fe278aaa2c27d04f62892a8fd5352a3d1406aa2846c87e3137c2d3857e85570aac15c84910c2655243308501255e0fc40835545892e5512aa4c2b909220bbc0469487057253eaaa3c3d329215516a4f953eaa870b74181553193ae09ec58c551f967609bc5e242ab8922547c15c849105de0aac16e9531290d550659c867b16212c9e30e861f164d0aae30682aaaa7f0b7433742ef8c260bbaa98c4912a6149e60149278aa7b1244046845d07f954ee0a2821eaa73537c283553787a6111c1fa553584e609f458854758b3a51d2a99c6130b3a3f42a98c45f2a610aa610b82e1055154c604683fcaa5f166c9d4552d90264fbaa38d47117a153160a694c4a9b7536c5e2552b93e654a633e8a24aa4f310433e8bbaaa4b0a044dd552384e609fc4e955218c2a16642478f68aa3f02341fd49a5829a2692a8ec67d1315546e2cb84e10ac2141a395c3d50e55546640f8226aa2f11741fb5515885e0fdaa11d4230339544e3038544aa230f345364a05829a051450253a18b364e82a87c67d1819543610b82b0aa17082c85c42fb9e520bec3d55509862a52d2a83c3c7183f0f1460f550584da152c43b5503829a052c4ce550198aa19f45e454ff8cea19dc2198ba4a9fb19d433b8bbca9f704bc08454f985ee0332a7bc271043d4f2e18a93ca9b530eec6d454f584fa27aaa6bc48b29ad53ce9dd8813299d53c61df936ca8a7196ca2954ef878a1a12a5ac083296a1c12a58d4b10f5553b631394c8a9d710bc95754e984164beca2e54e78e32137ca72c20b0c461a12a71c20b043d53864098226a9bf182c15754dd8c6e099a9f1c29327c5536e59d94cd1515536631c80a1084d535e1de84cea9ab0a4c32654d38776159c2f154d18c4e19aaa67c20b04de087aa66c20b04de053410f54cb8c4e118490d54c988ce486aa63c20b04e6087aa62c14b134d308621984371841530e1df85e2a983082c11254bf8ada1422a5ed4ad297719d433b8956a973091c3f4830ea96f052c4f954b58f561eb43918779044a52ce2fb83e8a9631de41f554af84e227caa42d485289b19d4a2654ad931652ae33e8960a9532e4433e8be69ea309f413f89ee9e6f3cdc7a880ef1cdd529e13f89e0a94b13842b08508a9470a044db54a182964fbaa4fc607271551660419458a93b0b84a4dc6330cdd526662a84311859525e18a9208a92b18d429f53a3857a4e8aa49c5d70cd55246318860ea91f09cc13f89d48e571174395548da4420a92a45d48b0cf219cc606548b981619d460d5489a88e513aa43d4870cf619dc33e8c60a90f521c33a86731785521e5e98679178952165e8867d18bd520ea4186750cee2afaa41caf10cfa2b22a40c27d04e62c4a5e7c677179d51fe2fb821ea8fb48bc988547b87d251e63bc87aaa8ef3e4423954758646177aa39c7df24761dcc11085f707c9487e1e39395243e0f8aa38c27b04fa28d2a37c43707d551b605180d4a8d74e7c9179294a8d3137c98254678f4e1ee42c15465a8c2518e33d867d15dd518655f8679158d517ea2f867d0cf63172a2fcbc10cf22f3aa2ec26f061d516e139830ea8b31c8c1875457877615b41918366a8ab265c0418c1aa8a71194267545186461432a27cc0d0cee2e5aa26c6771781512e068835701994cde99b83eaa893049407a54478cfa19d45d054458c4e19ba673cce7095a12ec67454438c261982a20cce71ae550fe21b843115c1339e67384b51af5499e2a690a68007076c0015029822a499a358c1150d6102260118088a01b19548064703a0521c0a2eec5570bb936960158da4a87b019409442d782320b5a1bdc06906f50b660f082d8a5d7076497547d780d21f5a9a8c60b0561007e00f93509ec718547b1530f80c64c3a9c2c01d27094d1e0319346a55b078495647d380da1f4a3e7c06b0f9d4b1e1d192c68f9b078c3e6486f891221ba9d5c4832755504e1cd9412a7d70b0c9f5537b803a4dea6d4c4931b514fa615d93e8a87715349f75375890e4dd204bc029012d4ec62c893b0a87314a40b6486d858221b2792c08b1e4950de0aa8ebe9c4b14740024df99c4a37e40bf90ca9c4b05d40bc8e24a85b119ca165435826a4b82a19c607055150c60a681c29e4f04cc793542f88c250b62b792ae9e23052c788542b826a1342a14c44507e9509e16f8054a84b0b2402a503f8aa240faa11c7a50ded02261f08088a8430bfc09b541f8c161512a0ec4e30b221422a0dc0670009506630682668667005c959403586160cca002c00500693e9609e8fa4a7770c543824eb3a7763acc7ff541789120fdaa0ac63709c214fa954c4bb076d248603a80ef00be4aa248fc91f12460c544905413861a0e041bb538b85660aba862d0c502fe4e2a9b7c52f02e14aa608682e725524dba9b0d36105c55046a0894131236052c4915413828a052449b54119212244c0a6890aa81f07fc2cd8204a5a7) (q (ReplayFast.packedGroup 6 0x56f6a8582aaab7719ec5e8550b891a542aab7c3cd2add56e6232864aab6f0b749a455b5972219ec5fa55b388964d7aad8ca97029a2bfaaccc46306d90716acc81c4ab5f18a423085690c954f6623293d8ab474954a1d4e99a43a3a62ac7c465255d55be26e94cd8c4a568ca665511891a118409884d6aa1704c4a68c3b925c13e461e39510987b0f1c1e68bfc895f12441fb42ab895e0aacab788e691df3e448f047e5886a2fe2257c8ef11d61f942574b27987a087a257d4d10cee563cad78b2709ba23bc257950aab1f23bcac7821510c153463f288ef095e56bcac7821515e2534459355afab5e2c9a477c67511de12bc48248ef8cea23ba8ebc57d1f2211c2477cb2724621f9459384dd2b1e085c3008209095e19f4a438baf1632475ca5495af11de549aad7d58f0c1a124423e555f825e0c12a85ca61029a48c433b8bb12abe2e941e6950aa9a348c462084dd184e557c1e694d0a5d3166419092e889d7187c27555ad8ee20f92a04d409174956ae21a843714d954d624b9534ab5311149de557d862654f2ab9c5672b5553bea7787a2aae30c54a5893baa7333e449cc4b27857255a459382ab29fa2c9c15c9569055612bca804b27857255a4ab8956f2b5255bcab9957d2ae22c9c9ba84af0572521433b948309ba2ec40a683c70552542e588951f0c3e542aad4c67714c1569695383b2aafb55bc4615571aade12bc479556f8cea55baa2fc59928bd55be3f2867d095e22b2aa0c679189d541633e82dd115953ce2a889f2a9d74874aae54dbaade1e8aa27c67d14d12c9e15c9569164d13ae10582730d0a0fbc27587dd043e13bc32253078a9e157450f50b9841609cc85c4b27895e55cc9839485289e520c26e955f2a3e536c33b8b2714c22e94588814d078a542aa6dcc27078a534659d95a529b54c1eab984af260e521433a867d290613745d78a69078a0534aaf8b19041618942fc8723295e087aa2fc5bb29a54c1e2579446a467475c300958ea4371e943b98ff524360f928ebc5991fa1302e6d783e8981355c438c46e98c4a082c3744aed878a13741f748ef86e62e1a257c7e5095d220ea3c93ba895f12bc44182ab177a19eca768c5291070aac257867d0cf253b45e344af91064dd491988ef095e557c9188c0b150e2f045768c08981748c48eb867b181611445444c0ba4624c1c8eb945f029a114433d8c0b29e65502a2fc45128c94c1e228957ca3af13745308b89157e2e5c5888bb1029a0c5410593bb0c9e1eac217877927f1220e47782ab0c220ae4441849123ae1982652c45f255d30f64098704910748cc47784af2abe220c5438bc1181256bc576cbe315da2cdc61e8315029a533c38f87210f521de491294eb27f1220e6529233095e557c26e88830cf653b4ad48a88994b184447795ac9107298455f8ba5172e2c440a6888291df0ae42499307095e329433d88ee994b0ae42499307095e557caa0923328ca082ca2f84dd14c2053432784550572124c983923328ca12bc530814d2abe5504a2f8ba51106564c5cb464f8c4e4abc327854b04da3292441c20b09ba0f1431285f90d6e1c8c3d4821f2a0a3fd2257c611057212bc24886610556220c8ebc5a30c4e4e725c3c625079a475a441c4af092219f433c82b9260e22aa257d2332b6656c4a6886272abe56d422a92af0c9e152c13695b70cfa19e444183c7170e0c541b995811e5212bc348c6910f452e1ea648b8e91072e1c5878abd134a4eec1058882ab6b189cada95b7a992517aadac4dd2b6a189c33e86792992119c5338b8f175a5194957814d0862152cac155b58cfa2e1c5878ba3157a0c5410584310c4a55eaad9d4d12b5d56c633e86270cf253245cf55af8c2256b6155848705721984a7685a2ab570cdc2a155a9967230fc5778c252b4f053410583cd0c4a4beca6755a58c4a568e10592faa9d7152ca7549a582962692ad0c20b0c4a1e9aacfc5690f81475e90a91d6a43701e40a0823888a318ac228921aab3b023422f83f6a60f1664983559b89ba15faaccc70d0f5956460a68dc4a9a3119c95785690c4e193c24982b92b225342acbc4df0c46169cacac1630a415346aca958f0c1a53442148345067e0e42a68c6111fa2166425485bf29a1565605480af0205564e190953cab23563c3068fccab1f0ae4157558da72a562e7c8857cab130fa4a3c8f28aadb55b4aae5587829a538aac2d21d0f45560e18a93f928f213e2ac0c31505f555fe33b8b888b9f07c42e74dbb84160f1c6dd557d97ca19ec5c4557b878a0fba155d573285a0aaaabcc78d2ab555de2b787c0aaeb18bc336557385724f321c7c313071d55c690e846eaadf4874aad556d8f1a1dd49fc54f784160514a7b5539aa7229840fa89a6aa7307cc0f889e885570ae415595392ad2521aab5c5650a8155a616e82acaa73121c15c82ee85570aac3f29482aa6b169433553c98b2e4f22155c2ab1dd22392155c2ab11e61f94a99c67d11590aae15587e585ba5532155c2ab0c8218f433a88eb2abe54cc33b9487171215b41b9829b23250aae33a867311d6557ca9982ab078e1f9445983730a021e3438e877527f20c4ca9a8b391512082c139821f028a288aa9ac2b90b2e15b4a9c47e58cee19d415c9487162254d42cb856d0416187ca9c83130fc90aae33a82ab1185559e90a91e0aacb0cdc1b5556389c2) (ReplayFast.packedGroup 6 0x442e0b18211048d38a68858e291bfd442e885817f02f2434a885d0b30316442ab68c45706515b3e08981171fd13e56089810b022e3e52b66c02700ce075c02d56b58cb6197408256b3ad66062cb5a56cb8c72028421456c98c2a120c33056c78cb6197c0e856c581524ef29d6c3d327591a461e384dd062a13c41b98690a42748241e29212ab3b0f342bd517989ca5672747d1791d1e03c47f956c38b3a143ab60c49107f550a61e99428a3eb0ef48fa517981e63a3a887d1790a32443ab27c25d02d538961d58e249fef0bfc9b44f4d80ba00c27a3c62302c6593a0c4c1891e9a3d1c8b2817522393d367a6818d02f6440a7a6d0c3030242920c4c189032e06440c290a283133d1c0bb818922153d1e86990b302fa4372755c48f07f93a4e74980f101da3aaa749ce9301e63fda796cf2d1cc53c867908e569e8b0b7c1814f3b9cd23ccc0778f4c9e573cac0778f449e5b3d1c0778f2c9e433c840778f3a9d1f3a9c0768e8e94a30c2c09e83ab2c71289e5138a50ad7f03cc078900094a35afc5168a370a9a28c2517c6731455289eb608a2f1456154c5134a3994722a8c0a28a509473052c0a48a38945f153c2ac8a2ead83155c2ae855f18c55afeb5f8c6b0aaa3192b5fc5510ab631c2b5ec8fb10aa05344354ed382fe3b4ab59c0192d655aee3728712ad73005402256b780ea0262719c46b1c653906720846b1c7d5ad696181f6ad67062c01856b186220e8c19856af849a116406b80cf051e028a151c21105455ab612e8255060d5aae08692d924e95aa61a984d6ad4f509c07b533fa67e4072b52c74d0d515a8e0ac81532d43167c283530d80da4c32b4fc9451222058c4c2401384965a2c014801288f31204251847895375a7c585827d15355a7e13b8273156d5a76041830ead37028406a569980ce41f401856978b7614fab4ac39b07695a4e223864aad23152cb2447e98fd2533a9d3c489077e4e9ab47c079282d1cde1df8736a53b0a2c319821305765a0416f929d04c956661df9598ad1b023c22e83f8ad17091c125811901315a263068607084d5a1e8b58ef90372453ab42c65f07ed4e6e15d939aad0714ec1b45681851248e29cdc28926991b56108939b05961b5439882a2acff0a2cb03567da44211baafec02f1c3e57f2b3dc51d0a2e4632a0dc1d928351ab618883a3005a044c35a86ad0ec249f43508377035a03840255679804e49bab3bc1cb10351c5e03781f9076a1dbc38b56758486060c927567382361014b08567187524c82a1ec39d080e4c829c3c3a306220cba9a2c38526894dee25881112879025e9bd9387012d161e2dc8586acdf117c8f6566dacd24a62b35c30f2cd336bc9f6566785923c52b32c14b24cd598e192859f0bbd59162729644acc30e74343565f8eaa47fc04c565d85964a5ab2dc14d28754aae07092aaacb354bc155551789220234a8b565788ba4f3ab2ac3252791590e22e9642aca70834342565184121a12341c6830061593e10882cb048d59362dc93b0ac97166c0fe85e4a46f119c91b564988ce4abab23c26d10e159162ca8586ac870c949805641864a177ab1fc53b02d958f60ac81572c770b041099615851608d216cc11505b14bae12192ea889b18ac22651ad892e46b2acec58f2c294f76248959ca5d3123c974401f80c2007a9c2c05f2709085615a8214a603120c9ee47f389121fca0aec62d05260572340c1df26010e4e014868087230e4c32d8390ac7314743ec9008ac6f0434b085635a97e0aaa226c44d0c954136227904cac67020c94c563185821982b17d23f24224a62b16c459282d50ae22c942aaa870accaa1562b85e60ab2001c0610005555ea8f9556ac5314e43074133857e04cc9be5627878e0fa2b12c6370a89588e16294438b2e124ca215621815e109295fd2bf0d59587e046961d826203fab0dcad104f627f2a53d4a7156d58660d281beac2f437477981bb22893e267c4857ea97f0ae4af050bd8e461f9c3224ee58b2e52fa76fcedf22723b940dd90ce9dbf42f40db81bd1dbd42f676081b9217958562db8586ac270694150530f80424c3a10ac215046958460388098ac1f07f40ea51ad874a46b2b06c579035d582e046916388b20ff2718ce3122c605fc88c560984c602dc135560782da4902b02d03b05d23ffa199c17f0665580e84d8e4b22ea3f9c3e39128983f30f460f8c02a8e32b84509827b175d2bf6a388afcaa4b549455d827f13c95526aa48ab9050226e2b00c145033957c60a29294aa4b09f4a925545aa8a57c2affce352bfb45940bf911cabf357e45d052418c724902afdc0a104c157e6505827b15b11e063c0819b032e061470155f788ce192aaf5c5950cc1387eaf59103030e387aafac62d29a957ce1498262960b08341058b04aa8b55145e2827f13d157c657889bf05022afaaf7ca2502c6316aaf6ca3704f62f4aaf5c18103323812af4cfdb295d579e27195e58b2a162aaf1c595058a5782a57d4af154e2b2413a89c8abc3123433055df8c76521aaeec67323b54b9e973821eabb7153c2ac8af8979f19cc5e755d981720d92aebc14d029626baaead0db09de4602ae9c3bf06d557463ef8644ab9f0f1c1e28c1cab9b1acc15555cb8cee2262ae4c20b2b21571e33b867314cd57161e383c51745570e3398677173d570623193beab7f123422781312099))))) (q (q (q (ReplayFast.packedGroup 6 0x14c0698d492e420d7c1a683e11a8610a45fb4053a7fe04b403c942127fe184430a861700a61e1cb8f8ad280fb4ffc096807d17aa04bc4bc84372df12f569ff807d0c222f54b8c8c2697ab4ffca7f407d8c2218546aa405397aa1e1cb93812d018a511c1a2835100fa1afc36391ff0d721d6434c8c7500e2014c644930301d65b92029c0170066014c0338d2d264234aa63acc791982005ca01407dae4e0d443c3807c97ab1e1cb93812d018a2f5400b972b00661a4c35e8c75067e01f263ac0172e5600cc34e876f0d261af43a79727288e184c308865518ea3264663839d066a14442b985c10bce0edc93584ad2e5219a46674c99a7fe04b4308861700e259ccb7f809b047a0a6c17a96e91aa131d66b193871ad901f6a2393ff0c2218546aa812d0c22185c1f0807d198a026cb7f823d2e4a35325fbc61517ed2f5632b86150caa323c63a891519120e641f0838717a92fde25c8bf68f0f5c9c09680c5288e23d421786130bf6184432a85ff0852109c19b83450ae6179c64c970118f2323c1f08669190e5bfc3638787097210ea64cc6110c2610bca2385ff0bf610a419b97270ae6170432a83450bce0cfc21380172e5600cc34986bd2e5a49ac11e972904a25bf432a8657073218546658cbf198a32640bf83e1070e27d2b94c5fb0c0205b4135526b825a184430b829b02e20b9417a972924d55cb666096ff0cd234a2b95c06900ce34c2b94c6930d361af438a96ff199632fc660806902fe07640fd526b9a523424033817f24d6076496181faae4f04b4062944711ea184430b8c9519a234dc00b807100ce5c9aa10c6570cb2041ca10572780661a4c35e96ff0136354c11e972585ea0a6ab7ec0710135511e0969447025e32f4b72d3ff12f219d4b7c5447825a02bc0568c8511ea3524a2383511a7a0f84b72805d1939511e30a93ff0c22270c050812d015e02b4642801711ea350c03480330d261d3cb7e83e1288e2fdab7ed6fd1a7e4e1c6a056e5825a02bc0568c85002e184430a80330d321e14a23843aa7ff4ffc65e96e4a7ff10bc2fd85ff27fe5b92b91cc110296282ab72c12d026a04c4b72572181a634f41ac8d48ae3f50fc56d571d937e2ba40a48a44ae370d4426b57158cee2aea096c42f00f204b4067971513855316a628a83028a2872b8ac079085e04b406b80cf01420a3cb8a96e5adca19dcb7c57198cfa2ebab8ac0790cb2195c08457138cee2e9ab88d4ff184d47962fa821e9c4b05fc7124a05940a184c30a971113412816309861514091c6e38d87268f671a3c3d94d5597fa19d45fb4bf980ca00ca096c42f00f22fe413680d1025a32f430886150c2e27fc5fe827f15a532f605089c2825b0f8447a812d06a60d7c6af412d91ea32f45fc842f0cae184c30886150c2e135cb898d551abe35dc1a084bb00da35a4aa2839d05ca04b4373876f23ca0eca6aac6130c22185c1a683591aaa35641ce84bb00da5514172812d0dc61b9c3a9876f066a0edc28885c10ae55c4e079971306b2327ab89c8f519412fe647a842f0cae17ec2ff8bf907c232f4b898d491abe02cc1a98cd109ae35dcb1b810d09761b04371930d01d625e41a08428ae2723d45fc83e1197a10bc32b85fb0c2e17fc1a6835906be34f46ac84d7016612ec66284292c6e043456d86c101061b8c9864cbd99d60d646714bf991ea10bc2fd85ff197a2fe4b898cdf19d602cc1a68428ae275c4c65e970f11ea12ecb8a80b31a920d7c6a15715ae1e12ec5fc88f5085e17ec2ff8429069a0d1c6bb4bf98c26185430b89ff17f2052c5694cbd91ea5c549c18d0119e602cc65e96370d8e1e1c1af843b097633eab8bc74f0f055c56309861702b2336ab89c42f0cae135c25588f52e2623d41af843b1a921e0c05986bd2c6e3342b89c35f19d55c460a58a70ae1f184c30a8617180a280c0a58ad4ae1b4b7c9c3570b89b6495692a84f0a7ef1d5c09c81d927ed5c263398b9e82cf04e40ec8166ae0f4b7c01b443d887619d421e57058e9e1d1ab81c33b068a357a892c063270e0e0c8925701992a0cfc64456ff82325842b7ecd49067e34f2b7dc06925795be6308861715c2184430a8bfd010625f2b7bc98b01063032b7ac3470bc55bce33e8c5aaddf2cecb75c67d163137d633d8bc88ce301e432b86590c22185430b81070ce223324e1c6010cb2244a48ac6570c26185432a83950651244e157807691eb23d4414861111b2184c2ae88d091eb10bc47a96ef2de65bac2a586130c2e244c04189c11bea153c4e149138a96184c489854f1bea2452b79c0792de3195c32c8106addf23d43088836addb19f44f948f5885e23d42a585510aba18444808df58bfa17ec2ff833708525bb42a248f58c26184447d855711ea184c19b8df491eb17fc2fd842f0852152c30985fd0bf65bb42a288f4addb02840b556eb8c261854b7588c50c2218542ae88ccadd7185441356e98cae17fcb73c47d095125e630a861712f22b6c0418bf6adcb185430b8b931576020c4a956e3880e10146b35477a3ae0dcc2c085f328ed475e1b991d6adc30834b00c1a5054956563119594a5434a84b00553b8416188c0b182712a7614843d78718a6cb18541629364adbf052c138820b1b89334e2d28cd2adbb16f429f56db8b7a509ab6cc59f02a2491ab6bc59f0a115b56247832707e95b4e31785bd0a81) (ReplayFast.packedGroup 6 0x152cafa9475120a20dc45e8e0d1c36241c13488951c3a21542cf96c7253638f270ec1f1034a3b5489a8385070644c41a991369c37546c70ac35327a938362a595f50b76363a700c2fd0605363e1008205120e0af414782df060604d473846ad81d2152c70a86ad01d2152c6c782f09baf387428c8e0085e308040ff85971c8610241789039055e374e0a9860b0a11363e6c784091b8f0b749774d8f81d2167c43696910fd321fc4808837053621aca5788ad0c46058c6c7820b25de0adc16481d3048e05043f44d939db2241a6c7c2e302e621fc456886b112a240413782cb221d1ab6074854b0d5a363c6c94db99b8e3cb26c9cd931b7240e40b9815305ba50b441b829b031136e62cf8e0c9b2b388c28c8e029b2710241714d8f81d2152c70a4d8b8cf6214242bcd8f10ae362c0db8d9090af06e40dd8df08d5b03a49b5854b26a240a4b4887fb10fe241445688571b2a01dc44a8dd70596374c70d8d931c7638846dc81a9034a06ac03083a30622044c03a86ad00b649941b986c3007e039a6cac16b1b29215e074936b120a22b443f854b120205cc26f9315112a40e415882ad10d61834305865d0cbe11f428488e50282533c38c94e5079a19f442b88d8a62b375c16585191c0d375e70e93151bad40a62a586cd26a240a445653519ba203dc2cf92d1857a0742814c83710fe152c17292d1112a0b2c81452d182d640e4977829b02a60622814c87f106e09d4172816b26d624142a58e151202058c88790f70536069443688549c2b05ac3ccc4e10ddf18bc2a240e981d21bbc3cc4e0d856e07423ccc79911f65bc47064e1181ee0b8a706c9010a9605ac41b85430ab616ec4834dcb8c0e507a6cac2b126a2544a3ccc54b0d991bbe074854b0d9a23ec37788370aa2156c4808dcf120d1bbe2a586cd11f65be4480854b0d9a0b7c45688370ab6241c2dd85e9077e3ee22f4c5e9281e178a366d2af019621da134c2e12a1903a60748d950dde1b3413496f8893f1cb4a9942d99c020a7c6e542698a2a146411e854b10ee0a340b681591bda38046e58d8d1c2a04ec0dd849f1c0e0b6413492ac893f094c3348db3093e3842366c6330a96240414888a52b720df633e88e881d3365437796dd02e603a41be8e011c16576c70a83a3062214540f185b525a21f0a074c0e906fb1464b48890081d305cc6e5854b01d236cc03b903906fa01cc6cf80ab015202949579543295e38121bec17301d236cc05183ff00ee0a746e58e0b06fa19a4708846b022e1b321bec17301d236cc03b9039055a0ac4977865d0c16056c2c58ded0b7e5324b5e40e982e6382c18883a31b1a372c700802d00ea044c24f8e110cd2381c0f0829f0f320ffc2038e0f205212a423480e90da61b0c3b0805b06fa018403185751c064ddc7065029898a131c7068de300c603bc81447999b96044c03a8e0b2cbe4e1a366ce0b06220e8c6e580e92e021b3224fcdcb0226382c18883a3081611ac24f87992e031d4c19756dd82e6189c31889010146236428c85151b66385420586631c21576e70085791c294f360778128a5a31d4c1984e439ba204b271cd39b1bdf1cb40ab4d959b2a373c71f807e9ba30acc156407f80fe23ea6cac54b1bde21dc6ca886b2072374472182e29ba3152c43b88fb05be22b403f96731f7136566ca854b1bde21dc6e8887f1c720b7c2dd91f1915a19ec4834e39a84e38ce456827b106d37466ca854b1bde21dc11e826f1c8622b26cac54b1c7237bc43b89051c3238bc6ca85791c6d36566f78e2f1ba2152c43b86690b76365471988e4a0730ad49e64e438a9637bc43b88fb05ba03dc396807e9bdf37bc71fc62f1c7d39064288903034a224a71fc54b2bed37be2a588fb1bde16ec03fc07f120d38f633d88ac9b2b365423d4def8d9e150a6c7cd8f1bde06f470b4e398c5e1394b6e4d9589020c5c24283c106520d9a377c54b1c7e38746eb91f10dde23ec71c865b0cbe4c9c81c89050af2390c3348e4111ca0c5c2428d95119938e66eb8e1d19164b443178e3d0cd216ec71c9039120e0a7c32e88951ed24ea4456820310aa07cc7115315853e38e2968d5db1bad40e66eb8e1d1c720ab414f88949c7b387471f8e430a7e15e427289049b2b22f4b728e3c90871bb44728373108622f2377c54b0c52193414986290a22152c0b585450c161bbc9c580408ddf05ac70490391c3a05ec6ca86ef24e1365670e813d1bae36540dd9315255a0a7496851f18a9647c4b2496f991f65bc62a88836adcb22f41948373062e2392b39c3bf0fe20dacb6883669c7b0c5471e55db88f6390447251f18a96240423391f102da20c4704817b207340e46fb419f833e088aaaac3bb0cbe19741ccc3230731554e1e683732b421ee42be54ff894e4b2aa23c4cf0cb6178aa10c6750ce62ce29ffc673175949ae33a8b109aab19f459d4cc7862a3ca2485c279121523d616e88f4997f12d4088812a993331ec1768c8298eb19ec5644bf78cf22bc25eac673158d2bce30086590caa0abc0e880f68f0f0b7416f812d8e5a03da03ed5db15e6154c57a4053825a4ffc029878700f92a7630886150c2e2a74aaa8ad8953b1854aa986150c2e2a7413c89b8954309fc13c8aa08f0f01e4b78813704da1e1c4bcc6010cb20abc47ad00d01ed1e1e30082df2765014e9ff88f5085e01e42fd85ff288e)) (q (ReplayFast.packedGroup 6 0x239424b88d9117a1c24070959d079a40b4827901d23ae1e3416b85ed0efe104241ec595264d0a0e17891f101ba0a0c16486b310320b6c44a94270dda3c3c9a485a50b7a239424b88d9120a03841e681a5205a11bca3b88430f1e22f42ce87bb2b3623ea141d1f10d66206417882db112a0374a1386ed05be16f4472890501c20a0a3fdc07f091616849b9833b23f11e662d091e685e303746f2890505e2236405191f10d66206437688e50f320b246e8816b01ee1c243fd47998d6620641e6887f0f320b7444a80f701c20a8c384922108e51c2642183730e111fee43f88950082038499f8f8c8f33374441b816b112a01040709041030a405a2a0c16b0a811c262d088bc85e3037419b807e81bb01fc19c89010e121fc445e87fb10fe05cc03f833909422394480854b106e03742a88163120a1e6447d837305e221b439694af053644523fdc07f0672128447289010a9620dc6c980dd0aa21fc41df890511f622f426f83730b2e178c13495b30fe6169444a848d119a56343f4c0e110311e661df844b039e196c9af4709920e153447d936b0e0f16fc3f546ad857a0acc07b44bf89be0f34a72407fad2201fa1d8c0e903a1051e0a38f1e85133a847f680f11e7103a62cf8159039503660c381990326428a03fc54b106e037406c807f0d660afc074889505560aa4903872d02d6372c6c940e981b201fc35988f301d21cb49a540e9851205b40748837030e066c06e890500fe0ec406c86b311e6064c0cc854b10aa5864384871d252a21ac9cd8157051a5052144c0e9106e061c0cd80dd120a01fc1d88193097e1cb442a81a5214243d41448152897f20dc2a58d93120e18dc2ad902311f50ec614e802702d601dc02091151d96405488990f5097e3ea203fc83701ba24140748187004e22b403f816b10fe0ec444a807705c60b2c87b90171d9a448c7d59121097f06ac0d4805d002a044c03a849f874622ba1d8c54b01d220dc0c3819903360374482807f076205ac81c92070536372cafe940f0fd10ec60b5883703fe2154afe90f30536069481c889480ff22b406c883701ba24140748199030e009c1d8950d112a01fc0ff8855034a43cc89a91331daa44bc0b683a30622017416782cd0a224a021d8c0d901d220dc0c38199033603744828269112a0ec403fc2c5201a22b403f940f1c7501fe0e8859f0b3601fa1d8c1ff10aa069487982512259036607488370336064c0cc818701b2225481c82610762543410b81ff02a6428c12890c2876303a441b81870326066c06c8895207209842a5816b053657f4852940f03fe05643cc87e884c30b746e840d9903220dc06e890501d2066c0c98199030e00bc2a580d902da05ac31b8261282a169416c83b1093e21540d296190e121c1c38e87310f6a4a542bf886b0bea4e6c14482bb054244b41648e00893f184c2cf82bd24063c3c8f484bf06d50ec624f886d10d64a5438c921d0e620ec494b82c926921bb433788d911ca125c907449f83fe21540d290b5225a409c9488cd485b323cc146c5bb269509860b5883701ba2414074819b03260664017854b11f6156c483967311e619f4456872d1c7221544358189abe24bccb0c40dda6d623ec2a8855b120245e448340d9853a206407480270312098414683a306220b640d481ab01ba21fc02082e3115a0b2c766901700ba005406c42d9a0223b1c07780f120e602ec7ab428d9da23d7c80e42619d9e406c07780f11eb903760d2885501d206242a580dd1d923adc74481c9053e3b3417988ad10863ee206ec311074615e40d581a50352009c02e801501b2409480990031baa15d41bf83831b4e407cb7284ff2c4a4dda06cc0d901ba49920c4c027222a3b2c80a911321ea017400a80d901ba0e8c18881a903564992074c54b01d24dac356828d0ff605b46c5859704d24f8c4828901106e22540e782d91c42062424f886d04264fac42a8819034a363c41e82610cca099a6c7c0a7015a326a24fc8f3093e054a16cc0e90d5a0a343fd8d8b27c6240441b936b04d22254482816d1bae3654a2b81a5030222f442a8e0b05b20dccb6395db1c0e2394334847a9b170a343568d930a9657d26c3c889034a238241ec83d0a2e145487c483da2a2146488047fb8d5a152cafa86ad051a362c6c781ff0ff6225410bc217240d1fee41e80e926d6241441b86ad051a362c6c788ad03fe21b4435827b1c1a06a448087fb0b2e17040b68d87230e410c2bc829f231e443c9bb86692312210c8c584b311e5361e28a85191d96445480a911f07460a7c9bb910f222e19a403183832236045c964483d8d5a0a346c58d8f01d207fc43689010b2e05b4309854b1c4238f46c380c3107a024a71ec8ad058a38eeaf08fb89b0f0a34480854b1032361c06495d3026d361e6c390371b71388606280bf01fe20646dc85191c373fbc79080ed01e23a8a706c28d120205b46eb8e0d018a02fc64d80ff1031383687a8519227d363e14680e926d624140b686ad05b61cb444a8855034a0a3c94e8855106e054c4358145216e06148504d8b8a9608141488d92851b1ab4074854b282a0a346c582050522363a6c5c0e90d5a152c2dd9414851b16ec706936b0a9609a470d828d120a20dc483889510aa07c40d28e16851b152c1488877051a054c42b8d8b107d386e2cf96c7253657d48f84e0da6d6) (q (ReplayFast.packedGroup 6 0x203c42483c50106489c4164eb38dda01fc7898e849c4319dc7104eaf8e5a04dc16294009d4b01fc7788135083522fe45f8433086e233a45fc8bf086a230a285d6a30a1536d603f8ea11b6a21349c74db59d423f34242865d0b42041c376860d055e04dc07b828f05be36d2750c59907764e3a6cdc6090c0a5a5a6cac07f1dd2203403f88e9826a0b421b8c37100fd20b6021808301f5204646e855d1055203607f8811101a01fc31e86751baa118c46d481180fe3a84408882d118f19d43768860905b03fc03f882d0cea1bb4407482d9936362c18b8d951b3615e403f8675118e3cdc2dd807f0dda23a42ab882c9b37366c03f48c78e5a020c22688c69b2b1c1403f86ed233d231e03f88270aae231a408c0ff00fe204418b807f1b2a3a9404188c50aba209a752c07f10c6157440e4d959d4201fc6ca8d9b8cea1bb46cd4d959b16326c2bc8f3700fe19d437685bb1b293a8e1e2843307c93a8603f8e978dda3bc2158c2ad0562197c306847c9d2301fc81c88930abe2082746c0ff0ffa206c7918dca9d1321447208e0711750c9e2ce83269d0b19dc8cf4e7185765a042074e3d9c7a201a71fc40f02ae4e6a71ec8a7113a225c71c88809c7701fc39688230aba228a71cc1a51c0d388603f8e0d9146153c4524e0780863b74745837301c2224242ec85f1002217443383731b15375e1dd82d89bab3acc79d4dcb90664dac4174da78cee4cec4534d9b80fe23ac9b591791b2b4c1c4734d8b9d5e362c7fd80f31d2d115e22b93be902320442ae87fc9b27225c1b9889c9b173abc7974cd5864a4f8443748af8cb6215e19283270782177c19c8362864f123c1938396909b0ee4778455980fe238c2ac88dc90870c94a14478f8912115c9e0428d851a23e23bfc67300fd1df603f881b0aba155c42594a510991c1633b807e8ba719dc41145418cee228a289ce8d00fd11360a994a4883f01fc20dc6770ce622aa1f1c3e300fd103e81c807f01ee0f8e396886d051a20bc2af88f8851b3a1403f40dd81b2215a03fc0dd089a01fc146831707c61504482841f0782106c2078338883701fc2268541120a107c06e83e307820a3418b88e5117a0dcc20d84911032197c47983371202137c28984970ba6225407091d70e0a169439696a68e0b206447988ad026e04947fd45d3aa0a0ab2289c44d00fe0cdc4808541120a107c19d828d07a65a3422e841b0cbe196c30a854b275a144c157860b0a0e5be2289c21900ee47dca48441f851a1174226841b0922206432f865b07c622f406e88f3062e23942a58373083e144c189832511f613742e9857d0b4a178c9a545d38f721ef43d087650e0a0e340a0804303a62152289c31711ca23cc9e188d9095212648d391bd070e3bfa20fc28d08ba113420d84911032197c32d831711ca0374479854b011e0fcc435836d017e02e441b8f6f01c2225415482af10fe182c13885072d46575447d441b889a0a342a5807f01ba0f8c20d88bd11e64d2c748845d062e239447983730cfa22b43968855083e010c752441f9dfa12e477d441b862e0f0419d8343068e50a47a9840f89523d9a1f1c28d08360c841c8428d889a037403f854b119a150414683e3081e2394242847a881f1134466841b081e113403f82d9066e23ecb788900881f106c1c88313078e037422688f300fe0cac46c8339067a0b641a08431093248249098f6711f63924ab68f050ee21894483855b002a01743be8f49081d106e22680dd11e60eec9a543e3920a23cc45e841b0b4a107c19c89010b7e114c3188ddb09be239433783c706e61cdc2be87b90f7a1dd43b283e30712144c18983150ba623ec283860923ee536403b82dd1f7d0f8e2568efd070e0f8a289c38923760c4c25883e106da425405c8f78883f23cc7b3934a88373d949658338851b11342a08905119a01fc2a58497051a0ce4480841f0836376c21084df11ca0f1c3bf8843117a0dcc39b846d0a26145c2d385ad0b5e1e343c789070f4e1d8c10488af0caa165c27348af86720ffc2f183af068e0e2c0b6901d1c163eb402e8d9a9087037422688f3119a0a3403f83391bb623941e3877f0a964d2c3fdc3bb0b32178a3bfc44d00fe0ce46ed88e50a82241448084df092e16942df8737117a0eec16c96f88e6f0dccac5846c85b30c8c1c8428d889a0374479807f0a960b6414688f3269618a6a8d8597081b0cec2f142d9892e11342a08905119a0374479807f065623ec26e82d9066e23642068431078a18a444a440d8656236421883c5081a21fca1395328e131664a69440d8c4a08442064629a07209a4435887f0416189420642d9889a037416c4541889a4dac99d88fb120e15346f28900889b01fc2a58e3f0f820ce2208c1e10d0d0b5e0c381991eb10a0e23386290c95037603f854b01ba1134ad7833881bb152c06e828305ae215420887090a822394240847d0c1a0efc9b382ae8a83152c06e828305ae215420885410e1222b481c886b22f2241439b87eb04d2165c46c887f2ade23ea384c7f1117a45e44828895034a1bb447283731ece1cdc3f584970b2e2364ace939911f51506b5382db2716181c305854088230a0c2dd80dc85e3020c73242d7850603742a5859b0e6d0a0e06e851100fe0cac17891f105ca0b6c359889510320a0c42a883d120a509c3768f0f05be4d243fd85a50a76) (ReplayFast.packedGroup 6 0x20c56448118c72109a406c3cd0e6d1fe65ca8b832b3a2e4a3fbc6a71ee91f6e3ed8f79070a399a3edc387070239923ecc0690fb618fa3e6c1e30af20e9c3fc92be8f03018c1c1839b033601123bfc03d19291df69c18c7c8e1f0434382c40701391c0e1ce92a88ddf19d450e46438ed21d741bc463f87025a5231ec3ab0f9a14743ec46298c26196430b85d38b3615660ac81d28aaf01a41db87ed0065154e02983938c22185430b8553072610c421a8ad88727154c308861707265c3a2a9c6130c22154cb87843318aa052c51245538c26184430a8431086a5c8a1dac6110c2e0a6caf48c84872710cc578419ba54e0ed20c8d2730726061e007832e82f705ec86e911d02f238d20bdc191030e05ec6f94191a14a064c702418f831e42cc0cd8dec831f063c0c88e128a27144c2a98d91030236322a9c18703323b22289cee71da6365a16bc7811c3e57fa0dfc703205637aa06ecda301ba36ac0bf8f6081bb0b5c0c08d9e81b338a40df80d901ba38a40df80d91be1142e4da950313d506fe714818d032605ec70140dd830237b203fc0e1244500f62a5807f007a03740df850b0cee0bc4452450b807a03742cb854b0e5a144c07b929d007a1cb42a580dd0b2e144c07b828f037e4dac03f8153294a1df441888fd10ca223c0a2827f034a42da0dfc03d01ba165c2a5850b0e5a06fc289d0391ba64e2a0dfc0dd00fe155c01e850b0e5a206c2748dcb037e375c4128373104203dc0d2828f0c7e4502285c07f0aae174a1f3c4df1e850f8e32f82ae85e313842dd862f0c5214fa101c33b0a0d03f6070913c81bb01fc06e855d01fa206c382803d00fe037407e855d0406086c0a6815b0a26208c8bc883305e20dc416d8821034a18fc85b43719c860b7407b42f1851e010416e8e4285b3187c85c42038e0a01fc06e855d1046080c40e428d891a04c4ae040fd8e0a03f2048c09107cd03f671d803c81bb03f4431803d00fe0564417851304fe45e447b80dd0e5a212c82a8261111a03dc0d2828f216d080e1f18e3e81fb0dc406ec54100fd00f603f8673051a06fc03f936b007a037407e837f0efe240c428837305b23a2472088171dba142c43482f1037a44d410186b31de1142e16190191de10bc606e877f26d600f407e81bf12060dcc16c889306fe3a2440b88cb00fe083417880791e26106a178c1bf078e01fc11287210ef218f41f242d990a2232c81c82d910d2024c40b804305e10b6615c9019055503f63bf88bb00fe213416c40dd80fe106c2cf803d037e11a42a580dd0a1651d407e450b8bbe138419e846308a61bbc2548f0f02d503f62cf82bd03a2103c2ef84e110da184c23480fd1e1e0b7c94d8303210a130c24a40fd82d61bbc1a083370146034c06a80fd0125103e15e828f059b58ac02040dd80fe3af441a855711fd00f62a58327007a03742cf840f19aa117419282cd0782215c1b6850b0bbe02fc30592072c0e102206ec07f08361dfc01e832726d606fc03f854b10d2214419282cd2a7a205c744855305b6374405f82f302d6054c06e88348aa7240c45d837310a23a2402182db291e3bb2207c54b0b3e335422e832510ae50a410296c6859b11749e2878f115e4f0201ec32726d606fc234903910da023c738840f04060b8c03b82cd1d220f9c20f803d108220ec3ff837305960384827441f9c7a20fa1f3c2c30922041a166d36b00fe240c2af83e6807b069401e88bb10fa0dcc1659146837f06fc16687050dda22721b7c28b27710b3603f8e85037f0dc40df403d834a07cc01e8fc1225d00f60d29135204e3ecc76a912f06de044c03a803d059a0b2c343440f90da080c9b5903900fe0a2c792840f117622ac40b8e4110a2010c76b82811069103e145807f0abe208c1f3840f03e6107c0d29135225a209476a8643070a0e0c89c9131069e44da20fd0391041103e436881a87cf4dac4194371a53a103a0dfc80d11d2204404981bf090e414c20f8093090e11f43048105058a414cb5a807f0a963a841f383710b7607fc2f243e78126121c08282b908fa18241e18fe320a65ad403c8313065214240a083e7085e4efc45f43e7918e154c390877907ce572a2a9c227044a09f4106888086e301fc2a585071c4106fe4068811012623a403c807f10be06fc0a088750e421de41b8855302b2546c46f85571055154e46080790ab106fe42f880d00f201fc46d887511b623a4406881101265ad42a988c100fe1c7c3d481bf11ba153c46f917911c23ba49dd87f1116106fe38c87310e3e1eec38588db10be2034408809311d25ad42a9932d108e17043fb807f0a96184c9b592470a122384b1a8d8711be1364444900520de070c0df90bb0aae15fc98881150f9e017c0f493930e1d236e42f880d1022024c47496b50aa64cb442388c100f201fc2a5814d1b2a2374390850f0ef21566189946f11b61234ae0455380fe152c2ac88e3248e154c46f4d959022217c474880d01265ad403c807f265a211c0a688dd0c264dacb1a88890c7e4a62408c07f062e204418b8d9500fe3a9433b889d0e5a054a43ad45b1b6a21d2752c5970a960c942874db5844e089413e820d113a0b6c4444d95862e0dc2474c8e9026204bc742807e91d32034049831700fe23a4774480d901a36546ed807f023e0c5c6da86ed1d4a3abc75988bf0cea218446188cf1166)))) (q (q (ReplayFast.packedGroup 6 0xf47368e6301c600347378379053e395c1a88e610616026c6c283511cc2006c1d5833103ce1d640c1869d029d0a7e1bc803d01c600347378e6d013605b40b58dcd05b639647288e650af2224414f8e5f26f20974a7c4379807a39b496280e283cf0eacb1c813d1cb1038e72c8e630056026c6c28e671cca4b343ab925106f2038c72b81df24e2079c3eb81831c9e140e4448e5c81c70de4731802b013636147338e65259a1d443ae803d1cda50e40b588db0b1a0b6c73781e30af24b1c72887d701c622421bcce651cc6399c01e8e6d06f2395c0b6856704090de6015809b1b0a4b343a8927d007a39b409e92b51cde4ae447f41e7873a026c6c288dd004e077c00281831cba0bcc72f8865048a16ac9458fa4805716c472b803d1cda00ac95a8e6f0a3a398c01e8e6d00564ad47378345067e398472c8e670742237404d8d851cca1f6c186857906f223a43af402b8b62395c01e8e6d0136361401585d90bc239bc73381e70a3a398c1a4833f1cd2398400d8e590a06190c17b84bb1ca500ae01582008a0700f4736809b1b0a0d1473388dd074236546cf814f97f2397417f8e52805716c472b8511007a39b404d8d85004e21d473388dd0056398c19f8e61003639640ef813d029e39ac72883391cca10841cd830d280e393a0a7c33f1cc2026c6c28d8711f900ae01e85b11cae21d47338511073a1ac4735802b1b463964735809b1b0a009c375402b9cce0e7419588dd036a00f4736809b1b0a009c274814f1caa140c73083651cb20c2c0ef87411cbe36546d28d9f0ea63974015832e8dd7077c3a09444829f05e409c8019118e053c375869a90eb39b40068e6f0a3a23823b4c0190ed11cf639e927083f306dc0fc4191873a04340c8475b873a4b72340c17f11be49fa29ec7c50a790bd6271850c801b39b4006888e8057102c05b8e4e801b39b46c8875b1cb60bd41af8d8503b200ac0068e5311be0d44730801b10ea372c93742f591b6395c0bf8cbf1b0900360068d8505ea05fc44742f591be175c3408e590d260bd4447c8db1cad1a06006888e85eb49a4938924f0a2202bc72782451cbe0bd42df85750d0136463ad8e5b11be39b472e835f068a0d446c28e631cc2065401c830b0d261d3c93488db1cae39649279675047a393c05183ff1b960cba3adce6d0eb614b4731852f1cae0d7c6c2851106a2398400d8dd31cba47ac7298d9117f1374e00d830b030600dc349874f1b960cc23adce6d02da395c3ad8e5d23d6394c1af83511b0a3984032801b1b2200ca3adce6d06b639b413685d723da4ddc9b58da28b6b39641d385790eb605b428885b49b9700f47328e6d0746238229ec33f1cd914de29b853d0c1d027e04f9201270d14d629a96289b6b001c5fc4d87822e394247ec027073e237447e464387420ebc73287db1b0e15e418686429b4715cc5138e6c9b3f23740c180389b2b00ac72c8e5f0d2649a435588651cba060c11f924e90cb397c08c8e4f021e21926c8ce59027a39649bc8e5f0d261bf495d81b5255a39426c6c17f2815361e46e83af1cca1f6c1cd83b2997f06041af8e6c8e830b9446e82f71ca6044492f8740970715e42da48ff83c65832358c5110d6205b472b46b18a220e7446e802d0a3a39bc2df86690aea397c72c813d0d62394204dc00d0136394a0c8c407032123f635788e98d2e4af246ec06900da2372470c3451cc5237e035806711bb394c0068d84914b01b438787030ede1b1a3a0c069197d07961888330801b00340b4c03d1cd900361a68e6302d222947378e5f001a396c8f585d91cba031c1028e6905ca236c72b81e5047e02b472781190e0a06ce3a086c4801b06cc00648a582d239bc0d988dd1cb6003600688a491bb176417b8204911b19a47354769a4b200c204dc03d1cca39b41af8e67069a026c73145af821e076c35545ab83c21aba121c39b1cc9059639e81648137026c1218e5a813721d404d8e6b06b21a9c730806d023e0c44016839b0b5e0cc43a887530eba1dac3578379264618fc73485c10b56032c10082051cde0af433483028b5f0d6435385af06c239a22d7c06d062200b41cd84bb26461da43b3876d0eba1aac3728379025616bc17292b51cdd026e1ac86a700da0e6c25a83b301361daa121c875048600b41cd806d0d561d9c1b0806d073639a499183590d4d090e0eb8e5881371d4c9c3840b0806393c05a8e68801b237472b80c706b239a4730888d03b205f4121835f1cce50f43aa875723fe494404d800d02c923760b48e6f11b714bc0b64169815a393c0d983ab06b2398499087550eae47fc92880c51cba236c72b81e70a3a090c0b4800d0135236e46d823d02d5236e7db8e508367229420381b2918f01a4018488d818a39723e2c06f0b960eda0d9c0c71cd100460088e570f861d4c0d985b18a2205b20d9c88d0f8906be0f181af036616c2008c51d075601bc2e388b11b0a00440be8e5d019603147348e530e061dac3a9888d066100462e381e70a3a0eac9eb851d07561d4c945833100224022458c06f03ce3892457c3a31cc922960568e4e911f00e46c2488d86223992444c86510eb042c7284865815e394a295d3b5252d1496295852490af41c425d90cc909b53f4a80484ba89e2a2a143ce8f050d211e42381bb036e39da423ce7303723e7241dcc8305d2321a415cba112c2) (q (ReplayFast.packedGroup 6 0x399a24dc46b074a126a77fc06b03ee5aec09547cd81de042c02f87cc9dfb0e9c9434efb87a64f92344c05f0d113b86415929915913b7602f80489db30b2c1514ed78cbe3f8a6f4c26d1bd11636106858c9dab08346e24ed384fa528a767c26d1f6137ae3158deb24893b361a7833b242d3b266d782249d8b0d7c2f34ebd8b7253fa612c6750ce63092734c67917e9394e0858e688e8732fc72946eb8c6a1baa381c01b0e85064603681908ac301b438142f18ac20bc2427c561109d3ace13a8f469d5f04d4b574003822a000a6cec3a31b393aae1ce932083f316840fc4ea58a7616fa6d3cda708353a462cc91f49d1f1394b694e7d802a3d3273bc4032ce139d622293c49ce3166c7384e738912458a738c2bd2c1d39be24594d09cdb09ccaa84e6ba67a5842734c05f2799399e08996b69ccb122c26b4e6383725ae2730c60528310e66245859d07720e622b1c4db0a9e10cc2b14e5f811e56a272ec45d2781231e26d88c70a9a51e43214e5b890e596272cc62b2d25395e2cd93649ca7394c1554e559e7e18149ce4e538b423f42728c6232215393e2dd94268ac7158c9044e4186720daa71fc45b27bd38f61ea951690630afc4184e3b84121f42714c15d0145389624692189c430cdc31a83d30845387e2d093a89c27136caca4e03862a158ca4b4dff891250aa6f9c61527cd37aeb6284288ac73f7c3bb42918ac60a421f5c08307d52bf604180f4819f135c1a980ce958b13cc4098da4938b2bf47a889c505022b126f3cde7158e2bfc13b8aa49bcf379c58b827d168d379e137827317a5378e31a84289bc305140a48af490eb0c8c9e4484790ea211c73a4dd38aaa565a6e5c56b1b21369610682249b475384a1d4d9f829653847884d9582961544a9682269b23165c28448b18d1e22c26c3c37311de15f26c2c0e1054532fe2c98fd085eb164417a4b8384221f421ebc4a707ae4eba47fc16d2bf523f6195842891d3008418d96a5008d23860a687a52476237e8f284f291bb0a4c6f448c78862525a369c7c1053505ee0bd86d28253043409445d58baa1982458c4db0c4217e2457c20d25cd22462719340911f0c8cb61488d8a9e429a444c8b71f9d21d64238f9b037a3eca432c083266d20c614790828fb316e4a1347d78ada50723e1c2951cf91ece1d484b108060cbcb8b843a8ec318bc337475f85c619ba3a1d37b25122fe21f8c1a507e11d0618a95888dff442c3d99594854315fc86a82a08dfb052c2ae95188dd7114c37f418f8b724dc20c2d5570dd505ee0bd8185031d1baea8f8af08da705ec0c7818302ee37fa361c14b09ea089a35ac6b50d86379c0bc90748d87062c0ba8de28d6b41c46f0817f20d907160e284f28d631e9491d8f3d09e51a9e2cc91e28d4b16e4336468d8b3607f42f546818c4a15742198ea304f21a32321c31509e116d615d93c68b6319dc5d844f5902613d22d4c213051649022c6c14b1b8914f619b90228a4f122426b450385be4d2204dc09b1dce3b140db8ee0882f197418043798cbe0c0a167c6050c1a099214fc6132209090e106814d2dc20694a1880f1044908fe1e996d483f312140ddc6172c6106be1908eaa835b0c941fc8609279105a62cf850c82cb44a41228fe6829f10cca4b413b8c16180c1314007873e018c1c1846b01ce1b4c36187610d4a0ddc00380468137026c89d81bb21a5026e0de81b9217d00ae0b581ff02a6004615d9680801b0a6c32480ce800b053c00680050056004472b809b1b0a05fc051823d02761a4c934924f1cb104ee04d8d850056004472b817f11be00e2002c14f000a003672781131ca100160068e670276001473180111cae00ac46f809b1b0a105c2108e691cd612b43408e650ed60ecc29e86a6829f04ec01580111cae076404d8d8511be009c357809b1b0a00ac00886811cad00360a7803d0019053e73780051cc604ec01580111cae076404d8d85068a1a0473687c30b86145c2d9413b8486372c7334005915e004472b813b1cce053c01581d9013636140bf88df0009053e28e8519001a39ba09dce590022395c04d8d85005622c4737813b1cbe053c72881171119053e0088e57073a026c6c2802b03b205fc46f8027258104ee0088e57027a0e7404d8d85005607640bf88df004e4b0404d8d850056004472b81d902fe237c0b281191c9e004472b823f0a05038e0138019031606dc09d80310d261a6c37e871527ea06b402b81f7059e16a435540118056237c04d8d85004e00447338e65029e398c07183a3062206640ca800d1cba39bc0b686cf02d609540ee85111cbe393c08c9280829f0044733803d068a39b2071c0111cce00ac46f803d001a39bc0ee809b1b0a16d496b401182d200ac04d8d851faa398c1ce816d0a2214bc73781dd0b8e00442d9405783ae07e2015ce5b007a39b4071802b1faa395a015c14f1cce090c02b8e5903be026c6c2829f030639740a78e6711ba396c015803d1cda009c357928b1f4a08f40d78e6f256a01041798dd0835f399472d802b1cb2077c0a78e6711ba026c6c2802700ae1ad43a18b8280af396409e809b1b0a0a7c0c18e5d1cb600ac01e8e6d00ae219417992b5040a07fc73785c1036a39942bc81ae853f396c071802b007a39b472c88311cca149c296858d1cde15e441941e780361f620a7ce5b007a39b41a280e38056) (ReplayFast.packedGroup 6 0x25b62028e6692ab48f4322494ba35645342bc91a891bb3f9c25d8fe09183466cb3d911c916b455c78181b922e1217e00e8061037201cc07893168f3f0eac86b4795880e4e1a389c3a90e251dd60eb86ae8e5327444eb843713991c4e990801b2e0d1bce24588b48dbb07bc0a481c4896f0c54a588642893b0f340708d8688df0b1440c41af8c66128c33741978c0a19aa090c45d035d0276162809d0f3e065c090951d013a1e7c76b8121032e1c4c16082b7057a11bc5ba95450cbe127425b8079153112de62082eb81c24a6438c87210e621b6c94b82eb247d127662080e107b6020cb198dc10e321c8459d921d0e621b6c31c8b0088df19f40cb4121832e19f476b809d058a197c15b8ddd1bd6065c38981b5024230ec5b58a1512fe2ffc13d96330e321c9475988dd165d048632f8deb0242252c5ad8b71010637a44ed846f2aee2dba237c4db1b3e11445b94121824225b44c283c7041a23744a2862312223acc393923b0fa2533c26c84db0282260c6e5885e824303840908c0711ba2c84b2e873514061ca4759412181c20ffc1e380831bd2039cb1981210e321c8490e86db0ef24e5423793a507d20e941c280211dba12743ca869e832f1c4c6ee879f013a0b1415b82bd0cbe065c5a68957178a2efc6f58b97010612dcabb8bbc896f136c36e89e8832f3b5c15e82c50e2637743cf82b70cbe065c5dd8955176a2d2c6f58b95010612dc5d989e709b61b760a58551158912de0cb8ed7057a1e7c5dd87c10ad623020cbc79f096e0af40cb8ba10cbe210c25b879f057a2f2425b879f057a065c5d0865f1bba2f34ad4807929e6377415e879f179a136c0da91f30e2652dc56244b78cf2197c15e81971bd62e7c15e865f056e37746f5871316922e6c4f1820d0f8211542b584b71731065e3898ddd0f3e0b1416082b7057a06d433c86f3032e256c4b0894912be08343e084550ad624344ac84b789b6052c32741978cbe020c91587710ef6487436e84b7032e47ca25bc0e1247e12dcaae46f38cf21c4c16282b7057a10bc379862b1f62192c1368afd0eea15c45a94afd8ae2257a3bac0e101ce58cc25894eb0e311bce1ed87130f3e0b1416082bd036a47cc4b0882b01c21dd494b82c90de618e478a955d0f1a1e4c38e86dd1dc22bf4136811f01a11bce15e879f036a47cc38982c512c203841ed82c110561dd494b82c90c623c54aae878d0e3a57a4770419791ba115476789490de6065c6d7cdaf24551c4e04e82c1057a1c4ca3082c10e260274a314deb9cb211541e99537067e37aa73fc0e11db1392655e892b01c22aa2389c4510e25048e76c81231d651dd639a87390eea1b6c3c8922b15fa12c4aae4ddd857a1e7cacf88ad013a1e7cacf8fb89b8351749178ed8960719f45ba4b01a52e51241648c412a623c7254cd5a91819230633c8bb890bf19ec4c447c78cf2257a068c45301a11e7e04e82bd1d091e6e0a589e88f2f19dc5a64713813a0b0415e94828e23159492346f380f2252455480832b522d22365c631094a1d7a24dc2cb03610dd60ec806f2df605fc83e41b386a65a6a068c0a101260342073c0e12c66484457e409d856e0274252842f01ce06ca101c345040506ce32f84cf077e197421291f7066e1fac2c585be836303841e3967d0545065e580969d1551027632f844f013a4d7a072ca99127a020c581409d858a113c16082bd0cbe1fcc072809d1f624124af4844f032e413204ec09d0cbe41347fb87ea832f02849978425068e0dd204ec0e50fe60b1422784ab07fe0af481d81b1047a02847c781b30936065c1768fff265e418c08d809d20b61b1c1d293288937075c818419784da02847c7823d07fe0b1416081b5093637740cb86cb00c23a6a365c6cb03ed065e0cb835f20c91b2e38887130d821b94b7e929f1e6602e47ff449b814200bc1bac09301a506ce15b844f01ca06c40508f8f047a40ec25583ff05820af40da904909360dd43658ddd00ce5acc379811903660272379d04920a20944810817f13b24a3c4da46cb818a02fc7ff8f3300d601c4b55449b83b60764828825120410dd622780e5036202847c7823d036a0dd46ee80c5017e3ffc79993891d350dd6162844f01ca06c40508f8f047a40ec15e806706ea414412890210f8e05fc7ff86f3265e046c8314375858a113c07281b101423e3c014823d07fe0af408c9605013a4cbc360906320b640c41d285aa8363113c15b82c501ca40ec25583ff057a0b8c82881db036241241ba9605265e02ec05780c520c63e2c7998f8f1bba5844014806720b61b041d286ae86eb0ffc16082bd036a0dd4369849b06be377224dc2bd05820a6c0bf90210ad205ba1bac1db06ea3ffc05d80af018a3ccc7c78ddd281a496cb7f41b184da06c21bac10f1dfd06c67d882bd058257a482440e581ca113c25284ab07fe0adc15e80e703624da43f541b1a2e645b47828fc281cb113c32f84a509a21fcc25582b701ce1094072803d068a4702073c0a100ed03961ff8f1301ce3f9408b846b074a126c3cb879b0d965b346e080b91e2e039473f40e787fe109478981d70cba47dc2c58ed7058a0b040da81131cce1afc36391ff24fa1e7c24d80e703625b341a38e4883630dd40d880e11029039e73386bf0d96044c03a80e71182217c04980831ef93c4e8ac8fbb1e0b045c23583a5267a))) (q (ReplayFast.packedGroup 6 0x3e5c7ee8fbd0f9a3e4a074c46900220bb410a80e90a7614e41b1816b04260a2c132808901720bfc2ef94750cb60f0433484d085ff14e4132853b02ae0bfc0da803d1f263f4c7e28e811fae3f747de86691f2a00b41d181d726fd11a600882ed042a030406583238112084c0b540e9802203a4060816d2a360b9a074c01105da0c8c1a380e883c718dc132415f87c21eca074c16d0b821444a8d8dcf0b7605ac12b80e9007a3ef47c98feb1d023e5c7eb8fdd03c6042c02f802d02bd0c8e176801106c658fc0b6951b02ae4e842f442ed85da05b2132c2130516099217ec3cd17290bb60b582ed0aca0564298963d0172055c29785690ace0d841af82fd284e521a17ec28b0426099417e82ff85be081217ed6c709ad0bb62b280a705cf58f40b542a7854e2cfc4e9828116250a9e1538a2d04ea2f22153c27904ee27aa12dcb4717a60b2c5c0421582b21384b5141e5916e222473d83871fb1022604482350cba177a008c359007a00420f0d5ed15fd06e6b0d8b90824f10cc21b8a0c81d3031405c808982ae0564160823480b71944afa816e809728dc4d781f313e500461a9804b011200447f0905f06a602b484c964f2342043c059919505ce3dec78180ed00e6017c00e925720f6049a008c04b02d60044b1e402b803a03c41534011864a00440b6851100560d041ab804b0112016c1ce80e91e323f747e28fbd1f263a040f2806f003a06e4078938d0ea103a60b5816d0a224e0c056964f0166028412d96ad01fe14d41ec846905da0854840916f22d201b40f080e885db41fc6c7914522960b9c403421580de0e7401681d701d2425c8c9905d2122362c93140e9873a00b40f287510ea61d743578d9d07063bd408a8e9c802305ac008816c80570d5c044821505da05ac025963d064a0c8c01581b502da57d41a082fd0b82081407482ff026a0bdc05682cf1d023f746f18383082322fc45e42fd85fa02b478c8e811fba00747c980f10f010bf67a78eb5212e0074b5f878085db426c0568fe6842b05ac025816d0022047c2dd80e982d600ac0e38205051e512cb27830280b70d4c8d991b51eee3f5c056964f0166424c8ce918d00da12ec08782e702561b8437286a100b600ac0da93851df1016e849806d02d6043cb56916b03b646c43fa839b00b502260b5804b06ae0d041a9823d01d23dec8e391b3080e0224b7e40e982da0d5c288821505da1b1c3ac80e885db08f4025835724da3cd4b7e840720c908560088511047a012c1ab83411eee415c089926d0d8e1d648d8839b00e246d4176840504290bb603891b523620bb410ad1b70cd208540318ef885db11ac2568e6a842b03a48a7919d23620e6c20840e9873a1aaa008c63700960d5c1a09415002214fc0ab865b0b4218241fb832881131b1c3ac9387237d012e10a816b047a02241ab834106a605b428880e9009646cc8df805987461ae2025c059017e08540b5823d01120d5c1a0806d05da0bf40da918d1df246c482b8921009501660b68511042a05ac11e808906ae0d041a9805100b21ae48d98687036a0bb235cc6ab0eaa47fc387926d20c91aae19a81e5080e4702343c051229e3be48d8905703c2012e1c180ef233a4a3402542ed82da08540b5823d01120d5c1a0815702a607fc100947501160b942e082ed114a12ec82b80752d550bb678391c120ca0e0c142c0ef101103a60b5816d017e022410a810d047a0d5c1a0835301d208c4045808f050a055ca3a831f0d0e01b417e82ed03ae45d48b7903d080e01d404f42ed85da44ea343d6871df246c41c1884085db01ac819915b228a01d425d82ed2d550c7e45a8f0324a6417a17ec10d073a0644343807520c90a160a881d10b420ca2074c15302b20ec40749641058a024a10ac08906ae0d041a980a71fc23f5c46e839d02da14447408fdd03ca3e4c3aa86e51ca502260b583570172426c1a09093014e3e5c203835321320e740b6823d0a220cd43aa91ff1f6e4002008d63d282a0d042ef400980121b3c10a82e50021002604480b90012427a044c15301120906145816a80134694948919b001246e412080a71fd50906948919b05ce043c120828523560d4c1ab91cb239e01b425d92d90e090a160a9821b02ae13a418580c1239e1c1478586bf0d8a1b0402f87490e5e1b8c142929f086e008418f4009a34a0b9c08783470696472c8e7806d142a12ec09586df014e3fac12096ab00121aac1cd91c4811346948cd82fd213e0b9c08781530436055c2748f830d720d1c1a0834b239646ac8e7806d004612ec1f0812b0dc61aec3a58089001e0c7a35cd1b902a6457c0f08f8305fa427c8cd821b0d7246ac0118f0b05ce043c02f80f324ae01cc83546b9805a0d4c8e5806d073a3c2c07986d085fb466c0a9821b05fa02b405c91771fd6031c7c181db048204648e780711f5e1afc35c808923560d4c1a091cb23723c2c0319660842b054c0ab816b02da50542708215213e02e41a092390cba141a10ac16b2336054c0ff906b1e1645dc0778f2505da201a008c15302ae0854b27816b02da3fac11e8011282a02e484f906b1e16030403a805f068e473cb5584bb239508560a982bb15320c1c05c8215247203da54cc1530576380250ac1e122bd0fb61f683d893a34efc1df95d8908b0a4c3168844939b476c6308c390862306a4bfc5652829) (q (ReplayFast.packedGroup 6 0x80c29f82bb2046477c29a4c0f981e10cc6154f8b8c3a187c5954f7d82d614f27bcc20b160d3dde22293c29eeb0764b4c4f6f81de4d3a3fcc7f917393d8626f83731b813d7e108913c9843129c3af47e598421f92594c61b165115ee1e3857a96e30f1c5b84f5d811e595a4a2c67512893d6633b926a9eaf1174980453d8c6a14f27a9c2dd1b9d37061088dc09653187430f8b289ea319d44c24f4da43a14027a5c67517793d26309859d23c53d1e2ce91269e8704c49be45438bc60cec2a14e81841a3a02490d633010624843904f3d846a197c72e4f3b8c3a186c56f4f398cee2ea279bc6770cea2982799c67716a53a763398e9c9e0b3c148114f2d8c660a3c1314f23864a5582790c63317fd3c7e246920c9dd7084c0479614824f049c7754f1d89be1272269d35b09a53c66192953c9e2f19d4aa24f158cea2442789c1530a1108fe224823e9e13137c39b4f0580120da277fc4dd10193bee24086609df353d44e040cda6ae033277bc1352b81149e22c81350a4d3bd6241847c8a6f0f6429b4eefa5c6098a602c0c90162099a3f2c7e518093bae4ff843514053b9e32e85e49dc302740e94edd8caa17aa767c65b0982178a764c53b08493ad633a8c589d6319dc5634ea98cea262274ec67712bd301e60392989d3719cc33b8bc69d3319cc1734e81878a020c76483e49cf70f1c60592988887110c77d43bd877a3992735c599205d387e0478ea88377122c0dd4e1d842232fe0d28cbe9c0312647c24a9988be2a626fcc2e31b9d37ae1e686be9bd350cc3524ddd89320f347c24b8784222e1a6e6c78d23c1372e3ee86449b830694a3348ef81c20f344774d8f894637fa6c3c20b111932fe1b983cd01c252342394c5187865a3a477c8ef1b7d302631884a70cdd301e0708c0897ff16fc3364b958f461ed4acd476185921d825b8c0e123c1027e8cc8f71231a027c8c94b5b96b62dae5b5838307023baa5b5d181070e3bb25adceef23220e148c14b4b85be3842597c2050395027e08d8071013d2c061e288f695fb12a4a9f4ac589b61bee02186dc88d3052481f81ef0f5a1bec2344a99852e47b253bc315292e51e435c47b78f6e1ec2537c11f01f528561709348941b0a5c2a441bb8b4206ea4bfce1f197e56f24a5c5512b0124863bc8ea290630b7c41848f789b61884ad148dda7965742464d3051db122e607081229083210439a82a4916f182c98948b589be0be2044c0891fe922ae74c866e914b16840e94889a07e05240f7808981121eb2420c2110c3e1e9a404c6310fe9201603c95ac8fff0f1417d47fd8c4e4f623fac373062a1a44a9a8ef68f9b038402180f88f03190c10890468ebb18bc94247518c42136c982472f829a499a23bc4810946182423b470f894619aa386c4a309a11c16185831a8dc704d418146e1841a2232368c20b04451b3e1e28b8285a705d463f41618422058416982468d8f37e485691070316382a362c4db2af51afe2a890608d7315448a946ab826a115a343c60d282d144e0bc8fa6837f06fc07985128ca349a43498d8c8c9752cc11046498b4e219a31bc20b0c9d177e2b492ae809f013c01945b3a1b2147486f45638b3606ea2afc3bf0bcd14e618a85628a63122426744d98316383a22bc48908ad090e3d187ad0e621c34391824280ff0f3403f43f98ce619d451142bb8c16181c8ee40d388ba4fa430586070c1a0aec0478295247248b41fc807702d6102406983590682151225bc679170111ae8618649219d116e2b7845b0c9511a62a891d087d7180c302845b241506b622e81ac87430b843524323ab5629dc2198a6e861331440d28b6e85135314b8e41478512051a076c0ed01e203bc7a540ed800a03b475842ed8af24582144c28901e603b4743400381de000a10ad0991e064e247bd41e38cae133a074c65906110226386961880b73fa484e8f0927123e0202cc3eb01063b22008c28108d10026176816d01d202e40048157017e078c2cd8011042a023c288832300b601e40448095007a20f40b5823d0c6e16ec3fd85e3068e0efc29f84d9242e11ac1d091b9238a016484f446b807a241446488f7117222fc25b43a1807a252c1d088bf11f622f418a88cc874300f48ad85792381078e0088215011202540b581e305be0e82234c55f03ea45921d0c0e9017e0c8c02d8335883647c218fcbc90cf631aa173c67518a500260b580112a3608540a8820101d202fc05c82310bbe0c2404594750b220c8c044809503c60cd4b1f8347007a40e400483a108d20b9c455883503de2142173c03d0b8e0c7c1734469a1023b9c077903c87431ffc40a88170ffa201470e8808866b177c32d951b28ea0d8c4bf83c10cd24fc2191c0c101d10bfe1d5833483bb0e840ee85c70b6503a6074816c85cf170c2e39098850b1ebc291409f8816027a13bc1ef03ea2a5a024c39b07060ecc953804884cb19cc4e6424189120ff2074c01104ca085412080e884cb03a429785310d9e19b2074c0e90aca0b9a0f2c1e504ca2ebc13c89e484cb09dc13a8a1284af19cc4f841e5939e2cb41408b0c81d30044074408980220bb404480a7016605b4074c323042902260b6801105da085404481e302d50226074801105da0854367816b04ae022479280b904ca0d1c01e839103ca3a047cb82851f2509964bf8157007a37340da8feb1d02) (ReplayFast.packedGroup 6 0x19d4a5d94fd14c22d3426e8211034a19841f1c48517620e2e1e380e11081092681c80da847f036c04582c31e8618eca4380db1cd6002a0d1c0f50016036c742841b013a185c353411f8c8a1f7c26e8e3b2435037e2478e5e81b7106c0058dd701b6002c2cc803d0de6177206dc00b01ea027406d86130d4e18ec06d95e901ea002c06f823f013a510c178863b1fae19d4a5d948317622efcb4e83c729cd037e06d80f5013a002c24282ee81b72ae407a400b8cee036c07a8e8513c2002cadf811e81b703d42508e84801719dc4f08a5b001603d474283e307fe187c31d87eb2692169437682c90ce6571c6f38b9f171e2b1c5dc895f04160f1c1b980432d3a1c7c38c87210ec61eec90e87250db60e2c2c0955b08da0924416839f0346036c06f806d24e50f8e0058fb301e9002e33b80f51d0a12844f0803d14de3f6c3189349094a113c1df8b8b26be135400583e30ebd29be451883f10b6552cae44a5b9d0a56fc07a49e18cee03d4742803d14b629bc436803d01ea3a1452d8a6f0b3e184c339809d0c762e6c5638de7173e5784376895f2d3a1c647be89e0973703d4742863b09423f6c14d803d01ea3a1452d8a6f171715b46c9919295b7184caf04a6f94de2b5631884a520721d7a537c63b2b7e19cc55c8ac71bce2e7c537895f15a751643d64ab98b362aa604e855894df2e7c5e38cc7171d27865cf8ac7177227845e54a5b9d0a03d431d8fb10b3602746f949e189be0f1ca7247f98b3e184c7b5476584f223722eec63b0cea53f4a418a61030a572207ac67701e913ae1dc8390886b38bc71b85791c310e360348032856b2b6c569843515a903ee31784790c1d03d620d80f51d0a03ec2cb856d10da0ad207dc63b2bd203d4742803d01f50bee2cb856d056b07fc0e740fb8c760a6c153856d01f605ac15a843313ca17741788ba8856b278c17885dd17350a9e2cb8cd481f7118c2b6919681eb03ec07a863b054d03ee07a867313e203d413c8e850c7603ec0f28641007a0f14ac082fb06263a444f040fb81f603d413c89e281eb228c07d80f50c3e00f426e8673071a2e7c5d68fff078a10cc3ef87dd17060ad47dd438d95723a1407a80fb09d6187c01e88990ff21f7c322843312a6297c4f2838d0fe22e121c6c1491fea1eac3b2831500860e341b986ed17451fe626e87a51fea190c3f88b850866296a275c6730c3e00f416084eb173e2eb47ff84331f7913ae30f803d113213ac3ef86450866226a275ca5d05fa0b0426e803d0f4a1f447fa8209028208e403c846305821e2c3b984dd007a0efc52e82fd0fa2082411980bb077a4db424b87f90e823fba17ed5c505f903ee07a8e85157203ec0478e1f0242047e81c841e81f712242b1841a81eb18ecaf480f51572047c5608959173203ec04187210ef23eaa08fc0f5007a216c26e820b1b8a052c4f184eb13c903ee56089592d3a2e6207ac63b2bd22ae474286730912116430f803d01ea03eca0b83fd07860c4c804820b10b503ee244845900f229bc4ac8bc714c63c649df89d10e42047c19086db01f6010c5c54a6f80f2122422c84dd200a40043d587ad06421b6c391830f125628f45638ab7277e010c53740f58ce6122422c861f01ea505c1fe83c306262aa4804c8a3169f137492a4aa9891218541058aa92a5e2b1a07ac6730912116430a861f00f203d48028ac112b22f1c9df93a72a5e047c2518b4f2c5e2eca802c4dd1e520c4c80040f5891218543d587ad0db61c8c187892b158e4efc9d3952f023e128c72480f4a00301e4244845907ea0f0c4e88ac704164bec18749d1891211649df89d101720ce42b395989ff705046e24f19861e2b0255cd19f0262123455c808b1ff52ae67ed919f15722f56045848d02623fea55cc03d233e2ae45ea848d0262187cae0961d1ffe01e43ef923b0ee60c3c7518aba97ab123409895c11e325c2255ccab9233e587403c808b051a187c01e8fff17aa1f7a7ffc64508664ffa5ead23b061e2f527fdc2c302052ae601e919f2c3a02340458b9915725b7c4f14ff785de521a7f7cea317093fb61ee8f2899ab15b466a4aa984162aa27f3c14b29c53f9610f85f10c893f8e0f78a7c9fbf07c452f4f7d8aca3df27bac17f1ee92976240856294b73f7c0a48a5d11ba296a7efc9e311ba27827eed5030a16052451e4fd98cee19cc58b4aa984222aa27ebc63b29112eae33b8baa8b5b19d4574432d89be16b4196851e8b5f01742d74e2588b238925a5c2dd169525fe249897e8057018c0154e6380ba398a7e9c06d1fa53c8e2b68f228a7b159429e43eb8ade0faa7eac02d26111bfe31186fe8d07009c341449f805a127a37ec27f0df9038e0eb80e28b5f00849a2406b80d616ba003c117000d23d616f88f49fa70e749914fd1842659fa7e7c17f28353f0e33b8673178e2384ae34eb18ce63ac27e0c677156d3ef63ef87dd1f7713741e2965124353ee62cd8df29f6718ec7d844798c1a11e27d8c7f3290d3ebe1e68b8285fb0bf45c94fad85ba2ffa7d5cba71d462e627d3c2112c0138960468e251d5f0d4c7574fa5978e153c5e54e21888a38824f8d1d313e209e458b42b5856a2d4a7cdc0b909ad13ae21983c509d53e5609a8e6e9f27070c0d2826116e53e3e33982ba9d5319cc7544f8d81063a8a56dc43708662b6a15dc67515dd080e309862f09c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c1c46e40c983622f6c3768295204652b40d886ed062e20cc0d88bdb187a03246ea81b10dda0a5409b40c9852a0324065856d02e207fc06e50419676316c0918b74a077002ca954c3d8dda0a54811952a97b706c43768295290d2a4e2188bda83630a545498c3d20761b54477800b024206c4a449507205e2eec4b08b19179a2ebc5aa8bc50c4640f626d8e00a05f002c817488998b6222462a48ef8b7212a49b092ec8dab4cec0058fbb0daa19f4477503b95261fc481d50018aa2400237dc4dd029207bc04486fb16b140ee14a8a93206f4cec819c00b1c7130f65498dd7187940be817951d160619f46208b3b1172316a626cc4d16fd40be50d8a251426126424d4e1d943628d448c8a1313ae277c70e89fc989b31345a24c6f989a2dfa24dca1b141624644eb849b13bd30f654990232c9a38e24c0c98112ce25f44a78991128e265461e83730c42407a626cc4d117231ba768cb7b16122db45ac8b7f02c60dcc0218ed0a05b2a044d75023852a59340054a93852a2a4ca4348f797762f244f98a6916322f345d78b5517a60f3447b4a93852a2a4c8118573019e1d4418f902d13e629a458c8bcd175e2d5417e88f7829223da816c2951526408c2b980cf0ebf19ec3a840cfac5a1164244860507fa1d7c05180cf018a4cbc7204a93852a521c14a800b204609b45a98a9302ae08e25a9ce3716a52a4e32e962d0c12162a540ca551526296449388b9150140ae218897ca053300c5928c15141622e45b05023852a521c1cc9022a04b19ec4f95023a6d63f6e0058fdaa043265c33c898a9cd339a45f3501f89be370280ecc1706e62f5a477ca8b184e2dd46208c5f131623bc5f3501b981a0c545f344e58b86586212cc4e507b20962576cc1b104a08443128aeca02f084492e4b0198b62c046135013aa1e2e825f5cbc916f231946088b3f17d631a4a838623042251a2795c1731e553ffe7ff8bc88363311461681b109323152808c991186631249558c5a9b0b2d5433d8b808ea331c461c8b81183631ac5a3825b078a1d4212dc9971702096c5a38d85189d402690e91d483632f247ff81b0a00b19ec33e8988a0032dec4c88c3318922d0c5f78e1d15251a9617186a49cff2dec4c88c491cfe2d0a412c82517e923de10888f69fff2de41658b3e977b2ef433d867d18a52fae7ff8b3e951f2fac6348b79131e2cfc6228a8f1c3a30b27ffcc6916f2476454747c78f8e255a5decbbd0cf22f1a7f7cc33182a10c462d46d597d62de44c78b3f18aa311454780430da938e64828819112a215445e8e3911c93f6e7dd8fa58cf63e927ebc707290d3cae03b8e1110322254040887e9d273a4c79580048ea308443a84f6194d22c645e68b9116aa0bf45dd8bd10c463d827e4d4a9062a52227dec4db08330f1420c4fbb94d2258458c8b91175e2d545dd8e1d17a13ece263875e9f5719ec5e64fa598e62fd45a38c39152e265c6278e1d17013dce2d3849c9e975bcc5e64f4389521d7a799c3c70c853c6633d8a689dc719ec5c845858cc6161275cc3d30892023c75c4ed7868e10a275cd68524713a465f68c31029e304a6dec4a91b79397e8fb858a9c77187430d8c288a43136c2904e378ce619dc5cf8433175938c633b86731fb22e3c5dc8b9f179608441e38e2f862a5c2a715c6731e65389e2de862f05c619b25a9ce9b0cee389c3398b529c4f2ca43398b1717722f2c7d28bad04220f3426d926120f1387e33a8b4c9c33164c8f14e178b6e1394a4a4643862a51ec3214e0f8cee2c2a705c3c52e151b5607086d49bf70f1c92a468788b2023c3434ddf8c064c4a6c9c855034a2252343c6870469362627c93ef062a2fb24f0c679184e2dd459d8c551882316c10883cd11ed06c60d88c10906722fc46688f308622362412c315183510b633c8c40843b109c1a4842c832b209441788332ae2209a0bec17d043a3ae40ca89e0848b3f248bd8245222d2c6e33989ac950f19d458d47f78cea2a1a0dfcdab1c8e365c6ef8d891c8a001e039800681bb06fc06e47db8fb61fdc7b94165a3460594b014cd596762e9e33c8b469737122490145158a2a145c28c918e8a2b444c28a911e8e7f16f49d844d989b242a46fd817f219d136688484d9216110d60ec8b9a85db137424e41838cea269a0bec18302fa05fc21a4183830644b417691668307060c39f4ba39c622e8c0be81831c4d2e8e707819522112e6e033817f173307ec9618030972f19cc33a8c5c971719cc58e4b89946e2ae633c8a2494df2a5c33c8a8a94c33b8c7fa473f8e7e38ac2bc8e1694b7005c00a8004843b43cc10e910693c3576c70548b580ca04aa420c9fd06e6286a0d8c98f16f22cfc0d88c44905b4fb41e28625042222d2386cc730cf2317a379c6f703411a9e3538b9889d70c8427546a788662e9a2eec6330e1d0e3e3d2838f1e5112864c680e118850f8e30d861d17510e2e5c48315172d002e00592a48493137cb29423f840a0742005c6770015068e240870c81eb17cc1f4400b8016229a06dc43311b9002e33b841b01ea002c06d81a3047e092456a838b01be3f5c33a94bb14c22d341788211034a2efc26f955507c60bba1c5c0f501b62b5411f81a301ea002c06d80df0c2e18ec12494871e96128476b838a89431664250438b8c76137433a94bb291229845a68bb1042206941c544a19fae) (ReplayFast.packedGroup 6 0x19e462d8c2709b6058c7c284030a4520167d28b2c847712dc47b8c1f150209b48108cd507f608444f08c6118b62c0426d81410d0a201411d4a81a0421e2c39387b119aa0fec51389f7150227864f08a8f8cf230e24f0c3fb13ee038424c8f852ada136c27689e118e12a061088a2518b6309c0b184db0a46092c2058f8493ef5504620478b87f61e2c80884db17062cb459992ab167523de1fd8c1f182a30344ba8b2517fa40f460144b7896e2dd2477c797024611e4aee80c9024611e43cb886d144e23bc74c823711ed260613c83f891ef2ca432287df291623dc7a884db12ee2e0c4a24977878e0f144bb48f7965219143ef878b0ce6573c47b8b8316722cc49558b2a91ef136c75a479781921cb43cb48ef88f220e6339867516e51d463398b5e88f3102441c84790c2e03241608e19024623bc3cb8a27045e1ccc1fd8c1f0ea223dc4abc67b163123de1088ee3062a495426d8faa845f08bc5d048ef90721e5c6c2483988121e5c47b88390c2e03241608e19024623bc5948e3091ef11e43cb8a2691df11e43cb8e9a916f19cc5bb48b18c0e1a9241cce2b0f2f377c352447981920b040a8931c8247034c064859505825b240918209019221b430b859505824f9c23c83fb0aba16c4399875f165a2ccc5a18947079a4aac26d92148ebf1e5ca93883907f61d7a3cbc3fb13ae1e5c50d4733988a28b44c78c65167e22e45e445b18cfa2d522aec73316e911e606486170b2a0b049f3855d08f1048e064859505825b24064886d0c2e165416093e70b62048c069882d8d1e1cccb75873307f60844a938797105a20e64b0897d13220f344588eb2905b0fec39995270ebf19f45e6875f175d1e5e5188a1312321d7e26d8ddc8e672f146208a2513160384820468f96062d52091cc45145a2de44c78c65167e03849f48123179116c6064847901a6185c2ca82c127ce15767ac860d0cea09e4594855d0f2e08442d88677177e255c5d284db02c60f342fc8f850d1e1b56202824a8abb09e42ae86450fbe1f7439987250f2e1b543af8bbf174a136c7d7475f9db23acc07089848dab2ec47598c3a8c1b19d433b89e888f3032443686170b2a0b049f384091099032607b80c887f70fec596862116850fee3118625186508ae59d862318b508a61e28b4e836315443fa40c9819218340d88fcd0192181c7a181b10fe2032423c822b0452002c47b875f019208ac005808f0c0e1834a0b8fb31e5508ae06481b10c164d020d8c229019206c4115800b07f6408c3068ef487f70fec0d882290da90fee0d89486845726040d8c229019211e40d8800b151e3eec5ed902d0f8607bc8008149011227da0d8c0c908f208a430688b7040e15cc51381b111ee40b411583fb0ebd08ae115809a836320b411480c9116e11e40d8482d8452032445b8a270ae6081c30683fb0456026cae343fb8912505cb6883fa845303dc114458588c620e2114c0c90b0a20b41148f491bae521a416c59d0c1651422c2c0c902de161441688ef0016028c1158e1110fe206444a81370101260606488b7290d23be06488b70b0a521a416c5850192182c77294868b0b03242c284792065161630585910b15032607b80c8846f08dc1fc449b984a3a8ca45423784f25082064c585019208dc81b849a819b2f244f98f5d174103262c28237019a032403c94872c9a20b46eb88ee905b002c5e28b19179a2ebc5aa8ba1105a2f42477c00b20763554005903b2a3a23bca54867d00862cec62d816302e23b2a477c00b10951f0e0058b4517a231bc4ca4585811e032224dd487046f03dc376823702ae03240478237019a08cc32f849b077e118cae080b91c82152c3f8933b00162fac7dd8bdb205a07bc0a489f713020224626449b819a0324047823708c6028c5138573040e06c447b8751205a07cc18f91651f8a434c8ba81e5080a052424d423781ee0e649b586ed206508be8148974845b2a0453440dda04a28da066c0c9045e033411b87c3045a09b430b808f01ba521c2cc8661090a23bc81740dda90e0ef4425948701ba4cec2c249f796f6253c5ac8ac516a91bee62a898f024a2f222c2d489109a27dc61e43bda676002a11bc0cd019208bc3e1826d0176030c05f808f034608dc1de933b00163d845f58bdb205a0efc4c08c4d1c82152c37d4237811e2d4c3a8867b11ed0336064822f0f860324066808f1066032411780cd290e1f5c0b7903b017e030c0ff84d8819b032411787c3019208b47a480bb0186068c066964d20650336064822d1e9202ec06181a3011e08bc7ed81a30c2e138c2c882f5283a4f441a8858509a9032606493b7046e033470e9487206f4cec005902293ef002c4fb884aa05f002ca44903b109a40bc7aecc3d14d13876a4381211eba1b526aac2751aa9033606482371c3a4edc2b680a303fe4f5409b80cc9f4b10c459d4e1d81924edc11b948693e310c45924237819208dc4f8815690e7197c32e8872836306c45a949f181924edc4f883990dda40da5edce1d135d27c606493b707324dac3c786ed00163e947b041b18ce627c2064c29503621bb45ed80c92676002c7ae9023a912212c426903b13ee30f658c8bcd175e2d54108862309b653bc81f4a1d8cfa22264448a8a93ef19f45ba88899112317a06ec0dd11bb049c5128a130862282a06ed52b165219d450e89f71406)) (q (ReplayFast.packedGroup 6 0x387c42695590cea52245df8b1117620e2c26d82111bf508ae06f8df9010208b400580df1cd608a4117825f109a096c5e68bbb16aa2c645c88ba114d22f4426d822a84bf020406f8e6b045a002c11782292462096c5e68bbb16aa2c645c88bc9178a2f445d784db06e62e1a12dd5290cfa22245ba422f81020a3406f422da676037a114c86d0102037c16182ef09220bc4735933b001608a45e68bbb16aa2c645c88ba114d22f4426f822b878e0dcc3118dc08453020430b80df1cd60b0c2cb95e12676002c177849105e25224a4294a92a4e19f41e3837316762dd462d822b203e2a2a08fd4872a16020206fd48701bb2f5404040c9943a20b2040c0c90c6203740968c2101ba37e406e80c915aa0a94005855d0102037c11782290f86375c39994ab0b625bac26e82112a4e19f41e38bcd0c46058c2a885f90f4e097c39d878d023d08a60058a3113ae286c31183c704b5020606e80c915aa0a94005855d010212542b1903b085a002c11687c302e208a40d296eb0d8a010c7458ec701c20a12216c00b29591096070947681030a9400580c915aa023c0b78077026e225443f881905c60202173c58f1ed90a9606e80c9054718c43524229801629644ef8ed1129d037606480dd066e08a414acef120cd0a160b18c48845312940f2c44b00ee109206ec40901b9033e1b980ce824716fca7f411f81c20a942bc939481f707c453440dda90e1b2c064c0c901ba373c09682e281bb047c07d812303ca0374064828503f220f45c482950e1a08a44e68c6b168e2bb461c42298e1a1e5c2ad948b0cf22cec613901b04221894114429596d22dd45b08b79052a2dfc45c8b5883cb032406e811f01f6048c25b8c1f050a23ec41e870d09ba07946278b47132e30e463086251c01079660f883d0e1a1374216867913162cec61380e1042218942fc8f850e76125c3b082a282471b3c07dc6ed007a03ec08f80c901ba20f4091890503ca18bc46687f511c90a564ef8b810ab62de20f2c1bb1179048e06480dd050a047c47d40fb81ba047c43688fb112a034c48380dd0376185c06480fb107a19ec0918b1881f70f5423b80fa824708447718961175e2f445dd862509ba03841e69566823f048c0f295dd01920374142811f03f20794091803d0ce63e2c33a83f92842522c629876517c9047e06480dd050a079409182c1052a577433982e71f16508401e83f9172e522c13c95cf023d0a5606e883d0191079637680c901ba0794142812308f20a5403b858500f219cc60788cb10fa235c340883488f3032406e883d03760a1401e81230ce6232c48188f91176573cac042cb92ee25a41e6896a850b1594b6c41e5907a002a091c0dd019220f423c40dd81ee032406e8e111b9d0376a4380c90dda081c713800b0246037454b8b81132e31cc5e98c4f034a03840f7902681bb002c78c800b0246081c0f8867b12c22d545e880dd1775048e10389af146a277c48c804b143603760d280e1204d032620480c8819f3b6c3db8dd28193033c09180c901ba0a140f2800b2ddd07960648123019e0374142903b001607940fc855d059623ec34782110ebd0b2e43680c883cb002c436882d03ca0b2c7ff8ba117222f145e68baf100a2f4245cc3c508625602416cb7b16d22dfc5bc8b7516c22d64402c3c50862252a142c00b07f606ec52e822f183e096c3e1886d0e660a145a18b09128e2c7c599855101c2536c663428589ba0fec3628285042220143d38bcd0e6a39fa142c31509ba2dec5b48b6d02c6154435c95810d221e8c2018284900b084426f8b830f4e1c9c3c68eb317762dc44b046c596b2259c5f78b9111722f7a12dc00b146a28c44eb89df123227cc50d84df0422038446440dda90e033c09180c903761bb400583fb183e03743e1880509be096c5968b09128e2d1c58f8f731665096e26f8d8504221b143d3855504b520167d58c708d8b058c26f825f0f4e169c12dc73504b5037600580dc819f034c06480cf0ac6120c2cd82c11be61b14436882d0e671ccc5bc40cf819e1b3e0699486819f034c064886d0ae6033a343c957168d033e06482c1011e033c34346c5824611e6069800a82474cec09141e587f60844426847920261b1436783151fde136c35c87a30e4a39442a881e524a91b3e5498be68d8b0fec10884790d8a15447a546c587f6084423c901329523f249e587271e96084426d8e5107de07961e281e488f328c45098a0b11ba3ef44fe423b8cea2c82091c61701920b042ca823b1df6048c4368a2708f20fec36786c5107223bc4028b2491df185c16085951df607e410889cd291619e47348c5b184e0c547054839a9323042362c6cf08f20fec30b80c90582165411d8efb024621b466a86170582165477d81f90422522c3cb883918e230e441286c4907319e47348c5b1f7a309a3cbcc550f1719e463546cf8c2e0324160859504763bec25b84798246032411d86170582165477d95dd019208ec30b82c10b2a3beca1080c90476185c16085951df6260423c8b290192048c11d86170582165477d886d144e1e2c0fc86450fbe1dcc3398e9927963a445ec84db0d9d1e2e30b82c10b2a3beca4544798c2e0324160859504763bec41c423b8246032416084790f2e21b451388ef096e23ec47b823b11ba1e2c815898a8f1723dc40289cd07f6307c3c587b113ee) (q (ReplayFast.packedGroup 6 0xb249b88c24851707e414583ed857a167c0e942359e4608d2145cf2302d205f401e942107f219d43398a8905162bba1ecc5652ac50dbe33a82c19542553c4df42a38cea293a145c61f217a53da142c6751489099e15982dd1bd1098e33a89be846b0fe40b4c1f9064a3c8c437860902d2143432e8201026a08d212fc2bd053d096ea4789c684b30834583423596960c120d1c42f026a068a119d5b701ed08c633a8673284209cc57741f9a6d6002a0ddc28b269905f631d801081bb0c5453c40d78b1e16dc2b394c2819b15b4ab0401181023c94008404b81ba012a008d03901020a2c00880cd1d72035c7b393fb0b76129c0be82350ac505f6118817c81af02047e880cd8102004494e80d705e206ecb1d803d011e45e4119825903f220cc742953301990966040801101ae06ecb1d808f0466158c2dd82358e121252119c5630b763d9c2b38ece8377004406b81bb04630bc40ab41bb8022035c040817d85164a749a685670859035e040801104260a2c31980d72c760b042b1808f046605440b68267067202ac053933b02fa06ec0fc832906d20d942f09148837702043198213051605b413380a70156023c30b849504b60fb4273417d83760ca415140d781ae055c0be41958c1a54aa06bc081253a00441458633042605b41318267032a08c412c825f03fe20cc06b80a71746208c33b883681af020494e8213026e07fc008825f0516165c10d82350cbe11ec14280d70cd23b1212cc0810c66084c1458267253a02ac2b681ff0d1d08c60ca8081002205f40b686170b2e4a7412c825f06de08c43308dd709290dbe10d856d03fe0a1212fc08f0359096604086330022084c145929d04ce02ac60280b50ada07fc2c241958102004494e82fa82fb05f40b6808106de023c145929d0c66084c13380ab014e07fc41984d9090d05f60b6808105164d3432f821306de00443198267014a5702008c081253a13ec00885a90142521c3f584a5089e3b22008c081253a1a94040929d290e185c040821309f6004412f963b011e05f40ca8537001205440dd846306520da20cac0812c760b04145929d0426537474780a70b620204145963b011e01e40a88141253a065410282d682fb020412f963b011e13ec27e80810bf2004412f80810c66084c14582630c2e58ec04784fb29ba096405380ab02a201e40a0929d03760f641028195174605f471b8904832b20dc4148827086606521ecc3d90a49097e00884fb0102097c04783d904261bc40ab425f81020a2c319801109f6084c30b82350cba097c294815709c21574283452981020a2c10982350cbe004472e963c84bf020400884fb0aca58f2008c0810d020204145934d0582097c27d836f011e4a7410384fd007a026c40d885110aa004441f44fd810218cc10986170a524f4212fc6170102084c14584fb06de023c9a682c1253a18cc13194dd014a0964a438e6f04bd13ee27d8fd1010113ee0b6808105164a74319821304ce14d404780ab014e13ec2b984fd0462055c19c8369065216c62d0823e89fb15cc040863304260a2c13380a7253a4d34160820701b113ee27d86ed0bf2020227dc081051618cc10982670a6a029c055808f0c2e13ec2ae833906d2185c29a80810c66084c27d808f09f913ee040929d051621b410386330426099c29a80a7011e185c9a6865d0cbe4f4427180d909f616c2352c6ed290d14d6040963b06de14d40ab4285807a20cc142468f810218cc109828b04ce301405a85848a6b020429a86818dda17e694e94868b6b4ac440c45358c2e0204109863306de4dac29a929d0aba0a2c10982350cbe1974b1d85b1872e097a27ec4fd27a11616274963b05160b5c74688208abb13fc9e845358a6a0204b1e836e8a6b020414582131e79104e336866f082614d2243cedf2ced036601e80d888f33a147df4425834a109223bc52f2d0510b62dd81ff1dcd0fee242931e85872d641b98b6c81b3026c06c9676854b1674a2842a3877e0d92142d1751efe456c832885f1e0d09de2cb856d039d08be2dd8567045d097e20d8e3884b70eec1b242398cf62672116c0c52d5106c61c383811d7d047e48c89fd008626ba07dc67317c9037e8628e0902ea388a040d0390101037613b8bd304ee03ea064cb951fe9022e5c88bd106e62eea040c0c9036207e406481b10102022c06e85b51e8e055a06ec081019239ac08f40c9810206c49ba80810b1206c424380c90ac6037a064c0dd045a08e412d94871bf2002c064425b81ba06c404082c3090e3fda11cc1b11c7a0202066cc0d18aa317c613901b0ffd0326a9580c9019906c60408589036108be7b29495095108ae4ff8a0713ea567450042298cea2a220d8c0810c2e037c735822904564b4c72b822f001637e40d88bcd17762d5458c89f317222f245d0855109b60f1c3c041b1aa5206c442694a929125bcc18a86b90f4619f43928eb3167506c64168b5916f62d845b68b7916fe18c40d8422f81be08ac0408e570c2e4b4c1148e6b01160b0c41e88b10472050411782a304be2ebc5e68bbb13e62e445e48bc504b62e8212fc3fb183e54a412f884d050a2fbc58f84db202e3aca142c3fb183e522418a867d1676316c10885512e15097e5ac8b7b16ea2d845b68b7916d2096e2a884312b0508be040822b01be39ac41e82291cae185c96986771c1a) (ReplayFast.packedGroup 6 0x1022184c07b20b20a1673882638c7600441848563284e157413182851f1e0fe40a586730cea2a245b9820d2b2222345cb85bd18b10a1616d856284c718ec00887d91c9e098414282630306053433a89db041a17ba142c7d91c9e509c2d2863b00220a140a586750b6e17bc106888a8bdf56444468c568b6f295c3708a84850b219c1428149019219d40d28aae8abb158ca1385a505be0c2428181af0b6e0b6c2ae85ef163605343398a1913ba245c4fd80e100863a1a2f7c56305be06bc2db82db0ce617bc40b8e8911c517be2db83090ac60b7ca1385a50a0606bc16d855d00f6052c31d875d0ae60a3c86e455d8c76004403d85ef0eba15cc2fc8417029215722fcd00f0ce62b9449c80e1156516de2b182df035e140c7878497284e1694184863b002201ec3ec82610bde16dc0a6814b134a267c4d18eff135516de16f85b7284d17be43384dd0bde17e4a088149136e26ec4de849d136517e60648a61034a2aac1b98aac8bdf28fc48d8a411486127451d45dd8c7600447c745b1966e361c62b45a996ce10cc5af455d8ce62922212c14d1b0d105e33989c6861301ec21284170612128603d8e9886130b6c31d80110fb21bbc2d6867515060a245f0898316de0c24af8441780f610941308e9900f618ec008933b0cea2a0c1448be11306105c184c3090b51109603d84a1084a15742d885030dda0b6c45b820d0ce62a346338be9131a30ac65f8c428b6301ec212855d094218ec0088261145e22dc3398a8d18ce2fa44c68b3d1bc253dc0d285a980864bd2212c6ab084914d626f880c884b01ec31d8011094209842b186ed284e169478784970b62140c16f85350b5216dca08814513f228a42128a168b6f0a3c18385d921b916a62d489228b63291c566893710ce2ac42128ae28b5329e44908a708b0b0b7415992d4894301ec99d8a2f04c201ec99d855d0c76158c16f81af0eba15cc45b8673151a12840a2900e8ac7098407b455d8c7600443398af48a6b25345ae8b630866070a294cc911a66062c67e45258c2a16545cd447b8296292220bc28915d2538c59a42f59026489215dc31509f105a605f83fc82470afcaaf407b82460aec09194a5082e00f42b28207013601ea091c41702fa09f431d84170246521c0b4932d0246105c31d82f5019a521a17ac123082e18eca4384170ada05b40ff8e1501b1048e0b4961f05ea149438384171c6e0bd42928123082e05f401e90790fba1c1c23d83230ce62f3c33b8f871c560bf4563824917951496146816888f716fc2ee404980c6012217ac2f5283a05a4246813108f5141e76994a684fb141c140827d1039141e42d827f104505a620b816908350f8e30e861b11a50c8e1708f2082d33c8c0b442fb8cea55fa0b4c417024605f417d83230a4a14d40b483e30c76085c3399487179e3a7433b8e2b0dda2b1c5c78bcb1772083426f80e12b86573c3d3957882d305f420b83230a6a0f8c29282fb024618ecaa489c52a4a141c1e282170cea551433b86ed0a521dc40b44529a43a14a413f89d9049227b2294cab71c92556c55e452582fa105c19187d70a490c8e19184172b950c8e29a841702fa00f419184170a6a14a42198677113514a60be84170a6a00f4294861d0c8a1f7c3b981688a5319dc2944537878a594a294cabb0386254a17dc17d082e00f429a82fb0646149633982578cee2b1c13f8256864738dc3398e9d0cee2e7c0e18ac685f7105c0be82fb0a52105c29a82fb0ada05f401e8525064607fc04d4535a6d6105c091863b1fae028422986330b2e15b477280cd0c1647dc76685e302da47ea294c63b1e2d149631d94832976070ca4443e38c3a186c1f1827d15bd141eaa484332a4913f6041864a89f7431406f8df6882f048c16f936b02460a3c27d84e1294a159438896d70402105a27dd427051e16fc09dcee502da04ea068c28f026a034224dc2df17fd0c1e09a828f060d121e15f8f6a88f70d54b8d413380f204ca091c47b00160fb4091447babce048a227c59f058a2b6a1b8c2c50ff1048e9b5800b024603da114c6730451048e091936b2b9a002a16cc673159d05a616c92088247048c0be8401024607e40be867502d20b020e1c08303850b6618980cc838717bca39864482d30efc2b6868d06e1048e09181f91ce20dc2091c67310fa05a4339936b03f205f401e86130c76048c5048ad717ae522c0e182bd0b3e3bec600901d05b21c4460942d98416305c30f816309be113c5fd83cd05b253946e5444fab6e1fac9a487510b4a0b2437f42d9879a1f449ac82338e4e1b520e1c973182e29cca7b8043028a1c7c38581c3034a09845af412382fa19cc434936b0ce6240c0fc936b0ce6048c40b803d07da187cb4e87230fce191404187210ef23a8c11981a30e0e284453e95cf1862051426f82d884670f64189828b0dda08ca216c4a526d90aee2cf8710824719cc9b5816903f205f475482bb0c765a7404186750e3e1c845118be518ba1c2c3bc849b02462a2402181451f25048e309859f24063df40918494880319cc12dc25b291e09e4552428b8106302cb4e42338466573a11aca092d3a245a0b4c17d02d23c8c1188f2302d2508411a832505160f6417a8f2302d207e40be803d0cea19cc5cb8aef18b2137c20083ed151110060b1820b0c3e0514a9d871b05b21694736824b0802)))) (q (q (ReplayFast.packedGroup 6 0x1c6439083d7243a1c9436d8c3f14460f1c07380e11cf6301c0b0811108e64e9418c83a50d1108a606d872d029e3e3a06dc0db0576053c20b8b9701ae123c30a85931ed208a42c9814d0cea0b642f74417829e3e3c15dc0d701b6548407b40db81b6053c15d80d70c762e5c33a8ea92916164c0e182d9a64e17e215dc14f01b63e3a0a7cf9501ad036e07b80db029e099c3fb814d0cea3d4c2d8414f84ce219a06dc7f101af13a431d8011007a036c06b814f01f719d407d414f81b6053c06b81c502820aec1058273267619d46e28be28577036c06b8a8681b700f406b80db1536002c0a781c50282383c1058677111a0aec5c640db829e035c06d82d9082e07140a08b8b041619cc6e28bf085b3036c0a780d705b2105c0e281410ce625942de862f0eba1c3c16482dd17ba4a4c5ab42d981b6053c06b82d9082f09cc5c542d9838a05045c5820b111a19cc5f641a384863fd20a7c0d71f82035c16c80db8346071206bc677007a141c06b81c502aa1cb420040d781ae07140a080db0cea19cc0a78155034650841fc820b2dbe105a0d1c72d02a9053e0e281410ce6053c30a848902aa14940d187f3240607242c28d8f09fa22346e2821f18da30d46258b7d0aba1c6431783cd01c20b2445544fd841a3de20a7c1c5028219cc0aa872d029e13f443e820b29c6371438f87a909f20c5441e8c1689fb304c5a08ad31b11053e339888d27de082c3d587ad16461de4391831509f9036e0e2867302aa1cb443440d7807a036c0a780db038a050406b893f041622344ad800b057720f40aa40d781b6035c0e2814105762514105868f1b8a19d44c3468f838a050406d80d705762514105888d0cea3aa48bc8984857707140a088030d1e082c6e2881481af035c0a7c2731005035e0e2814101ae002c15d814f12890aee10594e31b8a1c7c4b887a90575035e0e2814125621a9406b893e8d4b053c06bc20b111a538c339871f0f5213e418a896f01ae25ca0a7c941062a22bc27c893d0f5656dc3bc814f1285036e01e89291256242c06d45ad8ef2053a06dc9290c3e07140a085ad10ce3fd43d486750ce61f8c49a89390c8a036c0d1c61509124e5c0aa40db925e068c06d8933101224c22d6c9290c3e16b4347867512691a3e0e2852502a916b6497867501b624d433989310d1a24e20e2c677038a01ec2d688a28d1b16e43f545ad8b5a071431d801104f91a0644d843311310fa618a83e88b5b16b40e28677112d0e8631983a08c97010c76145ad8c76004432582690b59192e33b868d0d02192c01e81c50cea229c3478b4d041a1e6c6e2468f838a229c26e803d09121fcc440820d1b8a052c3478f290f461eb43d487230fc64a6403c86a50d63187444d46a5aca619141e195148d1f1fcc1898e7310de01e41e192990e32594c30e89e48d1b19dc340864b007a071431d868d041a1a3c6e2814b121a1a9479487ad0e4658cc4f146a5862a278a347d485173a25743768315010639ec5db468d96a225245a484dd062a020c36189d88d0319dc0e2885a8c9715d40e28da68b5b0714283c00b09e315d46d341c5838a01ec07284f12736141c325827f0b59192e03d81c50a0e1bba0e2c0e50a0e13c49cd864b04fe07147c7464b8a0e0fe40e2c1c51c9e13c2306c63b010107160e282bd09e21cb4a13931d0b7d0716072850700f618ec008803d09e2071433a827f04c2183448889a713b6090c51087d907f10716a1385a5007a19d4144860d137e2bac5228acb126a1e8c30d84db00861ebc92481c48c1b0a249f78a1f04fe2baa2fcc6410ce65084544842518b117be3398b731f0e08c44aa450789e2039413681350a0e16a616f830706060af410041b388b206cc2214507826a039413684f105be509c18383030bb6197ca1a44a1aa461282278c63b0102039422d84008943270413c8aa288b7098409643eb8aa2384a196cb970e190ca61388fe68613188419641b982fe06e2176c6152a8d0b562b38e16850b2834008426387d6116a101c565040509662b28f04848b0b7c7964235822649e20dcc39d2835048e28381b881c7019c07140e5807a0394418823505ba048c01e80e5048a366415f96b503a5091601e80e502460afc31d8011076108d611a807b007a03943598dd105aa0f04339816b008201dc45d887d06522dac1224123969608d401e80e50402048a11ac03d01ca20c4396803d01ca08d499d82ab01ed08d601e86b301c906be2dc858f29850396142825907f20a1403d825901ca509c2d282df04c6140c0d79059046a085c33989dd122e27ec5198a1105da286212cc30901ca0a14131863b0022085c3398869029608d44498ed5120508d615e931c81cb0a1407283f901ca0a1413184a1046a09640a586730cea5084b6f8b05082f3174446883d18b1096614280e50bb908d66e3826281cb0a14131807b01ca28bc12c82610ce627544ee891713f608d429287f31b1e28cc5088a1909ba0f3407095a11b9908d648b8a09046a0c5438f828b0f5217cc27842598c76004420b40e5850a0c2413085ef0ce60394481814b2dbe09646e2455d93262df49498c4a81cb098c142830904c217bc339814b0c76004429280e50fbe41e42ae85250fd616a41069295111a1c843bc96451d2103960a5923b0d624a547f380e48bdf0a142dbc6730c760044434455d8b7a) (q (ReplayFast.packedGroup 6 0xa9e26780490cbe196c0e94187826a12ac1958403087e1e0c3a78187270e0a9c0ea85d906d60314056865305223f1a153c13503fe09dc0e7857105225af47d090da83431354267848d29ae012432f865b0a6206820d7c4030eb906860e281d3026a07fc0e78571103222f443588cd0126020c3ed4049835e0684267848d0bb214c426a84ab054e194c0628dad00920daa153c4d5026a06bc0d084cf091a14c425585d903fe06d4024836b018a02e4148803d045501260da85c1068200f40498049000a3c047818d9707360a9a024c36d00923dec82f87011c8d012602491c31c8a1e042ab436d802a00746d5422ba32a1fbc8c980491de506be0d085d909aa0db406280b9026a194c01e82911ee24664825919523263bcc8059184834309dc0ac409f851a0a143f881c502b20efc23181a1051a53c47b393a7050a1704255856d035e05b401e800b047a0324049809f07fe02844088e61018a08ac895915d20d247248e18f811fd239340ef80732d9e5012115c781045636ac7bd879794b6155a3c0c39f074a46fa115c22b1b863f84153c0170aad08ae038811b266a49d204fc463077e53c47208339015a031404f8fca83430a343f881c502820a1423183bf092e128c25287810c2615b49ea859705e20a9c72085e3035e07ac0b6802f0cc619a401e800b04fa07fc1f18eef038e024c10486610986217410f871f0e321c8c37c921d0fce0684322822b086620a23c0c28d0fe2071414281588ecb09fc54f476184e209e4570475f942609cc4dd475d9cee1d543c2843e85b30b6457b4751814e03fa399c0ef1de51ca60aa96bd1a011c6e5688ad915ce560c57b4101857e0402388d47d253109be13794f703de4a82387c55503e2058c95094f68e1b15acac74709834a3e2494c418983e205140c446cb8d961c222c2c58502611c265e389eb03e2298a382c07124ed1bfe52d80328d5f1f4c7cb450b805a0e8c35741318262142c560814514c51bc65e3898d024a314a377c67d15111b560c1800a8a3b14747e746cf98922ccc0b18a1a8b53481c30595e48a27154426d852288570e1c215875a84f70e6c1c087d4830f1af43a7840b0752061c9c840df84f6144c2d4817501be101c6d945a99bee101c6d84513a18a062c0bf90e084f709ec2038f9d0a2636da0faca5f0cf629f20f9c1f5134627940f98a1083eb07d47ef8bac852b058c492427b81be43220fac1f51fc506ce013802d1c590326064826d10e2004209dcd9312090326064813b04f606cc148c27d1c6621aa13dc863105e09ec451413b8d9e04ec14a826d052204d42d442958e5a1132148c6cf02760a4414a413b8daa1cb40a986cf04da0b7c09d46d58d9e4dac2df94268d9f0324431882f04fe48dc47d405990c2230c02c880e8d971b2c0f792348d9726a40f98a2a8d130a0434441018c260402362d52528e1095eaa495f883c3095c0f040ed81da3ff40768f1b1e611ae615e82f703a1085610a8fe08d4b3a6c6fa40d1826a1acc068468f8cf62b02344ca2d15ee09ec5e442819df20a0413f8ac08b1357ec9d9816d0c1614bc78941bb8c3a186c61141b38ade57d20bbc14702ee386a080c493020103262c480110b1206ec274826d106e21ac0ac814b04f622b416d889501921acc09a8819028e01e40498da5062e149c6ff871911ca06cc24b921d01c2483c46c40c98b1206ec435883704f622b416d8895029600f406481bb0b12419a064c72d10aa1f6406489048c53289c2b990d281a303440d985268c3f24642a889908193422c0d287a30192183639885a5284a4c422fcc995010630622f7c083141516f653a8083124d16c65fb8afe8b1309b4316885888f7162423d89ac8b1305240a689c68b0b19f4144455d81c22b9a283c0e1252d11ce33d8ac2882f19ec55f437f91060fa20d1c14d03450b6657f854d15f50a8e578943f15b106ee16c84e902ae0a8c0dd827d0d6610020ddcf25037621cc0e242a384da3a1420b847305be0a8c47f8e4f1de10a8e16c84e902ae4e6c151837e88e720c474244179d0a09b418b83d708920b3a1bfc2db0cea2124430888b101e233c1bf88c288033e540e242cf8142509c16f95fb059e58fcb6543d789523c3a1bfc14d1d0104c62748fdc821304c4046810886df5c1438242d982fa0b620e4c5a10392071216cc2d9106209f216cc2bb04fa0af445281c4857713a40ac42a3824e09fc15a423b8c5254ba114c18300164cec11483b9047608a404081311cc908ee2318229abbe060e040858901cf0204359836f01cd053e2d0929a81cf0204097808125b613a40ac80e481af055407240818c1a039c06b80810fe20dba073c4010103039c040841a81cf0ef4040c03d0101036e2dc87fa810318ec04080d7029e18542478ead0306053c06d80d70452039ca9086730cea5084ae48a8881cf036c114818301cd08a60c1814f01ae03dca908f8e8307035c275814f81b6053c0c18229047619d4b6f8a030416187c26e969d03861c7c38c87a91fda1a1211dd6df1e2908a60c1814f01b6251411d84dd0c76020c0e186fd0e51060e0a7914281cf039c15196df0305039eac886751609036e06b80db0b42039c30a848f2405039e06d80e7045105862d0848b2535039e6e380d70e5a06d41bf863b029e19cc33a94211d52522c7c388ed16e6070c041963323b6) (ReplayFast.packedGroup 6 0xf495d911c801f003c765406d80da446a007c0011eb603cc007406d80da444c88a80011eb610ec231808507fe10549c380711f510216042808786b61f6a042d111222a445c3ed83611c0a5bec349874527e6504a036d11500023d6c19e911100460c341a1911700da0e6c1c0834b0692381488e96fb22fa1a4c34e86c90ede18fc80a855b00e6042c97c96790d06069c87a4071a40258da023c2c52bd500b60568e04801f00047ad800f004301cc80a400f8042445c03180011eb6007488a8383008e1a8c35d8087001e00047ad801d222e446488a83830546381403180470d521dbc1cd83b3086244943804021a22e00047ad801d00420d5c007d11722224c3c35186bb268e38140008f5b003a03bc88c800f07be01c4042871b261e1a8c3a587530d3e0e1c016809906163aac3ad831d0cfe18840a1854d041e4a0a038c0011eb601c405a400fa61e1a8c35d8063003a1e04007808681df4c3c35186bb00c60f84981800f0f0102661ce83870335008670286df0545000604c911100023ea4010911706de029c2b0402186ee1fd2000c095202a044c26081291c0a41dc1bb91130132444400084ab068e445c1b7806d1d960084077931a825304a43a344c18132444400084c12236132488b836f0172158670285611d95130680a8129223225b48ff86990fae1b9a1c6c01b17f10dde04c91111d9644541bb8fa9014e38142d780a50c5a41da1bbd1150746026488881292232101c99082b5856a1d5204cc38d2226445476580010252446425583a306ee38140538fa9017241dc02f862d01310dde1d183771d9604a488c800126661edc34e84030ede446c3cb84c1222d0dde0949119000212ac2de911306ee445c76591150ca6381499987b70d32100c372911b09921d3483b465386ee0d4c88b43778b7a444c1bb876b0ca644521bbc5bd22260e741bb8e050f2e44521bbc129075e0dda3cbc001095601a43cac7ff0765194e09491190ea61a5c9c3865304f516f62de87950676445a3cacecb0ac21b7e1c191148ac34ccc34e876f00ba0004255879686ef3e6c000412988c60002086c3531c0902660868129080e026436f42b5a3fe399c80a42a3a66601749a140c1856a0a8a000c561000202ac88c40018fb615840538e050182444488a830d00020d1488983a31d964ccc1c287b70d260ffc201874522364fcc1bb4561a22a00047d487db06b60d141af91192226381420387f884f71f5c70240c18fee000688b80c12232000425d9077014a09ec88880c122323ea401e8ecb222a44741ac833f1c0a1f0c8894001a22e15840528fa90f2a09ec88880c122320004203838d222500063e291130002044c80a47ff87063b2a3e2c27b0ecf44441c6c33f0fb500060609119222e000404c86930ece0e3470247678172158613d91110182446488b907700da200c1a08359014e444c88e8fa9080e0e7408680990dbe1d9c94f85610f8a0b942e087fe81331d3c35e832f001e0262401ce0520ee3b2c99986990dca1d323ffc20522051f5e9998eca8dcf02e4702427b8dce41dc05c827b01821b9c83b80a51f52446488b8e052df61a4c35e90151cce0ffc3ead1ed10651b9e80a86e7222e030488c84bb1ca63b2a373d11706de030488c84bb00da1b9c3b7879787661e561cd91148e8f00bc06a40c18182444c2dfc3490fb50306060843b86aa1f6a060c0bd20ee445c0608e0500da4444b7d869d0ede16fc765436f870e3b2a195c39d1fa61dac3a986971b6a0cba13dc45d22321d1c88b87db06de1e54888930104f6444c1b28653065509ee1a68e052df61a743b7879704f64452195c45d0f2a4c04888836f0fb644643a3911707b60cac889834d1c0a5bec34c878508761e5e25687d486571e54888845d22321d1c88b83db06563aac1b287550f0a10ec25d87968f2b1f6c22e91190e8e445c1ac833f1c0a444c76593330d321b943ca84071f52029483b84bb0e9b394c80a436f8e8e1f6c3a6911307fe445c1ed8ecb06de44441ac8e050f2b1edc88a436f9d5600841c3836e8e9b445c1ed834d067e3814888801b2df61a5488a8b5b0e921f5a3a3c7f72222445418683db08ba44647658021070a0c6c3a3874d0e9e1a749998e05068e029c88987951f511fe63db8eca8fef0d443ed47f5a2261fbe1a287db807a44723ebc30d06351f56254911a8f87101c3dbd70d26651e5e05c90768337018c0cd80468f030e1c474475d870e5694987471b8696444a380c3412225194e20380a71f5118b607790148b7f0e741c3910c8b7b0d0470240b5816a3ea22abccb90cc114c640992948943032407384a0887f508c81f408983e205242ad808886db18b4af9436b8cf626d2153c67b18710a16a2a8afe84ef4dac2df41cf878e020ca7441a189ee03d63bc80f4830f0a14024411f928e020c59240df81be1362024c11f030e535c26781a1091a01240e2865f0cb614c42e084ab054e09dc0e781d50ae20cfc1ac80932d7a37f487690eb21e2296c1d18556854f135409a82a703fd047e26a84cf091a535c09a80490902197c32d8531023e074c0ff411f838a09dc0e781d50a9615c404996bd0e363b047aa90cf023e20ac0f785bc830f535c26781a109aa123409a8049038a197c32d8531030e0a9c0e285c1095607fc13b81cf0ae20cfc1ac80932d7a46b46fb879721cd))) (q (ReplayFast.packedGroup 6 0x511a17dc2fb29510e9e064948084fb128413e43a381922a721c3c62f08250e0622189d084b309641ec437781060f1c0708c072cce14aa1b7c48d1c4a582a1a3c28f232d0be61e382f92c4d0b06af78b3a83d341140d5c41715de53b4a4141a98ad659220c2c0c9058100fe0648183030900ee1b980e12c5e14ac94c810f0e3e1c6439087bb243a1cc436d91e108e24e7c07c85f3079e0f440d481ab007e00ec2be83ad24c903c60b880008047053426e820d034a4a54a358b270e3e1c64011870b0f761cc4a1896190afe160c988806101e20e140f483a7022a1a2a19ec1a501924a64384860d0e310cce19494f718d6097c54b431da9ee28da18dcdd919a6584a079c0c904e22d1a04bcf7f22ea44a47258f072346426c0798332801f3e0c785909f1fd6003c04b430d829607bc47086f285b315c495742d780c61d72161c01105350ad62ed820083d70c1437181eb04da0672151c64915fd0a7e00885b084f70f5c096423585b6060a0e7c625039d027e0648a35046a219a024c09f09020124ae0425b8762054a0cdd04b0e66423a04fc09f009253c204fc4a504b61c34008884f04f61fc49b584970092184c0cd866902a64e8c97792d3013e240447288bd11b2241444a8f1d103109ee2d2825b8b2e15b4a61423584e22d1208fc11f154d01262b68048836709b404dc0c9013501262cb81b3099a17ac26584c70092184c11a84d303fd08d60e3829e836701242cb86130366132426185eb0bc64d6c2ea81c703fd06ce2cb83bf0365083e4408807113a4a4c42d41b3830e178a0d3c2c316fd01262cb80490ad611949e9404980220efc2cb8049092e1294251819b0ada178a0cdd4a526d616943f8807b1202241445e88e50a6a2362024c3bf033619ac23180488337180c7724003a2fe412c847914522ca000c779417b8a2a23020bbca391362266c0a689d282bf24ec4ca898f128e5b7c48c4151ad7a33ca0a1d41105120494098412984da193414841138cb21804157410d9952014c67e410b8922210a07fcaa502c6271a07ec10100f5034614780d081cf18ec06480e71bcd03be064825a818f19f446140b5abca056a03ec07d05b1026e8f680112bd102661ce842a810f10740514085937605245204075a192101c7ce405d9b92400c0bf9006805b00b40648001047a00841ff803d1de638d48a29193209601740ef808705ae02840428fcb2336044c03a8efc810f4bf473e4085819200f48c98ef326d600b429e802b0f8209dc9bb8dd7002246540a983830e5a225c33b88bc805b00841ff816d0a220cdc7be823d019206cc01e8ef31c6a45148c9918d20960174b5883a30eaa1d4c8ff8fb71f9609748bf81150b5500ae0158597111e01eca0e87c1005a00f448288bd1bb623941348ee106e604ec8aa402d810a008401594a51dca05b40bd87c10022182c01686d2810b1f04447807b106d014625280488057223c03d87c100a100863e08021111e01ec0158051808a167c7704045807a080404d88548057008406683571dca0d0490b80ad0b2e5294447807b0f8200f441b8ee102da029c42a87510166585c0bb881880431f04004804500a200f46eb936b005600446ed872d013a0ec414f82910bb601c411e80a10042031405f842d1cea03fc24a4021804246548c98ef3228a412c7e5839b00c6077c11a4071852200f414d800b232623944828373117901b65788a2504e22cea032c20d01f9014602285970f8200ac04e96f508a6165c2f183532792182430592172d96244a022c0090a7a1f04022850526d600ac13b809d047e18c4a138fad08110116004853d0f820024015809d02a2167c1d8823f2d46103c3059241005b4e2c204402b8022054a007d1ab1e160e148e24001801e1d9c01080010d2a09ea000c0011eb600ac88c83e10042381488a830d002e1d24042402b8b7e003a010c00f069a1f6a007c02b001e41dc0109115222602b43fc8e048057003c83b911300020ffc02291190806446c016802b222e4bc49e787d4805700840079077015a38140008f5b002e01a401986950d423b2c88a80011eb600ac80a402da226011488c84032236003c83b8021222a0e8c25584c9222e00b488a80011eb6005c03480330d3a1dbc3ca4045801e41dc0588021a226003c83b8fa90042011420380c7223101167d4911522260ad49c340219f52444c88a80011eb6381400b8021008a4e1a010ce0500423ea488983ff0816101c88d9119001e41dc26380011eb6005c88a9113010e445c03480330d261d149f98d9c8043445401080712221013e0119321008b1d543ac91ff0d3a013cb0840219f52008488b91131d96043488a834f0f864462010c7ff2229003e0078021022244540008f5b008a4444011805100da0d741a18e052226019401986970a1501b688c9115008a444401083a5022201440368e0500023d6c1f0830d068e1ecc889405180a200843f791130806021c88c405180a2026470280011eb601148888023222a00841d280330d261a643a787852642444c1a1911909623a7a04cd115008a4444186802100023d6c1a3835d2226057c88c4085863601c61c28eca80db009c032924b071900860008f5b00da4464038911107c24454765838500423a52038c00f008b043403280011eb6005c00790f517f21a543508ecb01e6011473181b52206) (q (ReplayFast.packedGroup 6 0x1ddc3b184b307110ef6472833510324fe43b8921d078e487c070850111290e864368091062e40e4193885510324dac47288bd0276381a19ec4e50e110b362a894a0855b2b4449d80431495068e36a81830c76068c99c9486846b05f479b41a383061b540be858f0b2a571a01fc63b052e19d401f417d8cea08d40c181a3052e18ec01f8861007a053447087df055a0b343ec817d085e0b3e14782ce859b20c475442358c76521c1de829710c2053431d803f034619dca5d82350b1e0e84445820d111a4c9c5df4235913e0a5c43081b505562f0444584dd00460cf20d1c1b509d218ec0758081019200f433b8675052e2184144815511c207143ef82ad085e068c19a89e926762f040be84dd0dfa01e40418ff91185068e33a84e9036a0a5c14488610ce603ac04080c9059a068c11a96db11161b8462c41a38ce603ac04082cd0cea0a5c430803d18ba068c16d888a859b03ac0408675052e218401e87d904d223ac0d1888a855b00f406486451fca17b440f428780120002109c4a310c104964b38b91024a2f9a003c2871e8242248468ea71fe6001c84341fd98b2058c59c40b58aba2ad2050c09d016a50a432d81d1055a0cdc1e98445016a5a3422180a102d6084c87e81fd059a3bc4050849b92020bb641b887f06f221aa166c21301420274166421387a64c9405a94290cb6028404e816b05da0ab419b82132d1a002c24d862b273a08fa24dc291053624045ad89fd15a20de458f42ed855a0cdc10980b507a65a347ab8443264a02841a283c126ee592c72c8070855b0ab49928445016a3ddc22182ed014e0da42f083c085db0f4c2229204855b0f4c22280b51eee0d940539204842702d404e83d328525a34068d36b070d02d61e98445014202d406882130912120c156849b05da47f419f92af1f61126e2d4807685db11148fb968905d90ab699d80b48427130c05a40d181a602d42ca8325155102d604e80a1016a0c9422283d3055a01dc2bb863107a618542738297043102d6192829702b248c499284450fe60a5c192809d038a02d419f92af0ba6419a05ac297064a027405a82dd0ba6116a05ac63107a611142148077014302d41e980a10dd6185431c80d109ce0f4c192886f0041081610f886881a3084c04e820501a20ec4a078df288b70564597420588b6084c05a8639013a0f4c05086eb0762126c102445b80420274995821302b10e1e32d8558816b02742ca81d308b6182c1c3936b0169132e10f88608987027430a95ea88b70e1c7b184e30b2a2aa21c3c09d1dd5093e0d5802da52a222a010d57700420b7c23c4021804255dc23c402b84d2222c33a889480430a5ca13802104ee15b439681530055008630985650a7a0084016824f070d00862b2853d28ea0084016956504a2373c1e043c3995a198217ac3390ad21f22111c2f52b0d03fe07f8af88343052c18a82230e3e1c843d481a0810b0f0c0428adc8787052c26543818416188c39287af29ca092c29183c3012a23f20f4c67903d10de60b1827100010dbe097946c85fb09c436842b584820ad4147804104c2090215ac17d048204d4aa182b504f605f4120836f057a1e240e48df2856b090413d817d05fa149ca1382df056a0c1a17ec0f7048318ec008827b02fa10bc33b885b09d6002c33b82fd2c3e07140a086ed019200f4106821f0e3e1ea4120807906f201241c0854106263ca445343798ce619dc00580c9179e2e3c4548bb900763a72120c241062619dc00580c9007a13ac3c782fd2c3e07140a088af0a810bf6134888084f709ec33b868084f70bf413d8379086623121bcc17d026a0bf436a828f0ce60b7c22d83791ded0bf631d801102fa0bf409a827b085e234436a828f284e0b7c1bc83072546176c33988d685fb09ec0be803d17560bf4260c6770d4d0bf6b8a86ed0cee38dc5c982fd0fe20a345c2895301061d0213dc27b02fa012433986411c6e3e540e28141052e1bb4434845b17f625ec46a8c3517b23074ae7808306e6089c01d87191e9a2d9a22dc433119509ee0be80490d6638da0bec17d117d06b62b695dc82fb05f4005845b1de105f6217863b02fa4f7c97483d7290d05f633a88eb02fa19d443080c9035a01e404681c50282089c38c921d04f61304467427b8cea05f443080c9035a01e404688b30ce60c5c44584c304f63a12261c989187e23b401d44c18cee19d418b88b3293a0b6c24b959d176106b6217863b279e06b416d86750cee0b84a429487174a2ec402a949b1b9e04841e685a5092e2efc78482fa835b130433a888b02fa218410681ad085e4f3c1eb41ad82fa19d443080c9007a18eca429487035a04844268ffb03891306064863b0982521c72b84c28997051453c44c382fa00f431d8675290a521ca418f37111606b410695911099130624882bf29f5128e94c888a8873136427d80df08721e0c3a793870d8d0a5e008829710e1128633d89ea85b319ec589429988ce47b42338299162219ec16c8b38890319e4430447190ce00f47fa443f81921d94596443b841652e2215c4db0652052c2a8881e883b15440f78149087d03d60a582270d8603d4390426784ce0aaa20bc67910691056105872e88270f1490484df0ef21ba2207c14100f50f660c587e087a309c438743cf8b821a9207dc0fb1cd10ece7158d8487030e0473943ad830e) (ReplayFast.packedGroup 6 0xa6c005816f0935003e7b3800380e215b439680490006008400586d302d60b8c43b8dcf0935000e17880030b3e074c024800f0952000c17780590e5a012430984750c1e18cc3138208801f167c038856d000607440a0816d00b21cb4024860309fe04a4254803d062e0dc40498137001e01dcafa88330056025c40c880107c6255204bc19b016e3752007c049026e024c19c809726ee19b4171823d001e50b42da8c9b1b16386c27183110c7905960028dab1e6a3dbc7a74097809217a4334826b0431000e2b680032dae012432f809d0c125b9a001c049013a15b42cf81c70bca19a439682c50bd64cbc038865f00b200f425485bb0cc6115418b847d02da000c04986092d420d4c04b800b00ee0a6c1ab846702c9025e01e826b06da02dc419809684335924104c00b09cd0166396856d0c16181c094859f00e25a841898509028208240248219004212a418b837100920084a16883300b219d443588cd10ca20620bdc72d052101c615b94df0ada5a842cf80490e5a085c00582c125de05ec6eb95f700e105ee0bd866508190b062098ddb0581104e15b94de8583085c2cf856d02d65a8416085bb0a850b062b696a10626167c10b816b056e5b2439680492c92002c148829b12020d5c0008413058213941bc96ea89cf2404148816f0536139c000402d805a2182273c2c12dd6058cb7644e5954e058c4e444e3826e36e2230c7df24764a5474143819cae0e0216dc2db1752118427182db175219f4a658c2289c7240416d8f3888c319ec61842dba08a0b6c14b8ade85b7118461484e312021184614818303761f7c91d80c905b51186230890085b74a5416d8b6489c7052c50744618ce630c402484e4889b082cb3243e9813648a2138c271089a09141f44357852e10bc957829b11ba0d5c00044139202284c4eb8a0b146a104c4e4435792020b040b189f1165909c62b18245a7c6091413843299e6e212a138c2690ada0124010838126d609c4024802101924dac14b803d056a06ec15287df2476375c03d8141065109c601e88330276456a122c56d089a165c14b815302da143c6c883570c160914138444d852e11321f4c56d2c9205c49b5800b052e0a6c24d4329865217c410f8f3a82f718bc31389010c6618c414b8291053605bc0bd80010cc6139c2714381864a10040664329a286255474143079f863ac2152c30704360ca4270815305490ca618380c903761f7c91d84e1054a050494a85650ee6598cb50831326d60ad410b888724122212183c2972286090602485b6837709040dd8e8484830c1c0dd8677007a032419482410d621912120d33b04810ca60288307883606ee0dd8ef1065206ec16f8201060d0ca609a82bd051e3d120ddc675007a032414b87d91c9e1cb419482b50c8a17c430e861b1e7606ec53d8c2f0092564471d43298e5a3c3c33a84a5004209fe424817d11cd09e6297866c84eb13f46a2427183fe03620f4c88b0cea12da0d0c3150296026c0d085f50bee13dca3c83e8825b020c6d782248137026c138829704fe0a5c138812d013609d45638279159207a404d827504e209e487f8ac884ff09e4822886a825b0a5c04d827904ea09c4136812d10f22b22096c45505ba0324096409b852e09c4064826d04fe2a9c8228467013509fe13892ff04e209f4024914284e309fcb238271019221fa168c2970a620b442a08ae5189e1564ad78461285e311c62184db1432052c1948c01108a18dc59843298ab20a5c572862708c256bc62395b90a961524136942f18862864194815d16610ca626d832902c61afc38c83812b9d15668228c3f0cfa2ee22a0c53105a253b447245238c065952200c29702a50b4647182d108023ba2225c6750fbe48ec2914401851a10040248dee80a30efc14b87eb0896014229ac39900f514c6298867311c914c614b85310cf62af487e81e988c207a2298c67b208a279c233942d23da177c5d98293176a052c26d8637161d14360298cb089fb014c65644958bb2081a1dec4fd12310cce961803884b7096c06c424784fa275a079c62f0c4e24043198297106a2d1c079829b02d60de2079c627132e18cc5a3820b0c5e240441a816301e618c430c84a305920b74333824708762e0439383bd28aa48ec6308333090612520f5c50d0df205040f544958c4e12ac2988141092a1e2c0a584168a634a5438c921d2a824aac547452b9426246450580832cda4fb458494590ef5148e4308b050995146641a85a7146913f62f789c8840b13f410245158ce63ad2285c901167e275c5538b09029614c416644e792021b3c160849909cd1416b34822689cf2cb457083791425139633a8c22854b0a9403d44a38c5e18cc25144e3a33214648c544958c06097c2cf850d064a0a9424a4455852e032422a84cd01de110c259829708aa09b414880c90d5a1b8a077c4cd052e19cc07744cd852e115414880c91c851156a22826d23da13342a4845509511336136887101920a5c1488e430999134e0648ad113fa09c458f4443888621a2266c2970dda130e26184cd04f209c414f44cd819220d433984b289870324a1080c9174e01b2259c67900d910fe21f87610ebd10fe064843f139d128e6e88408888703cc41a43bd9bfe51521c4c8e527f21dc490e9353092e1ddc3b18389075e0cd41de8f2711e64fe43b8921d26a6))))) (q (q (q (ReplayFast.packedGroup 6 0x17e26f86ed00be082c3e886b70f621eec6e988411db5017e3768b3300be2c7a032c4df04161adc3dd8edb0cf6022a02dc0070dda189c3188c1f0c5e240402482970c661864303805b154e2b9c151886709be019456883731b822ad49c58c7480cb137c37682971e9219ec5648101056624ec05a8f5f1569016e00386ed0c4e18c460f862f120218cc30c805b10f62ccc2d3805f163e3d244ab86270c5e240426f863302020acc4a380651611017e2d384df07ce0dcc3dc87bd0f4e1e4433d820d16321404584405b800e1bb43138631183e18bc48086190c0e0f44105805b146a137c35b867b0f763b6c1f8808b2716069a02dc6270c5e24041e880070cf63e544f94059800e0164024805b0056570a02dc6271199016600386ed052e189c319862f0c62003c4808c1f15b22c9460886bf1415003e01595ca800f18cc00381a3001e189c42680070c66003c0fc404189b6137c634400780820a5c313800715b20164434805b052e189c4e4809b0c6618bc48084e502e2000439682c280b718c4313829715c20f144e4862f1202016c568827114ee2bda02dc2970c4e292c31789011392180c02d87a1207e21d457b405b852e189c5258633154e18bc48086190c0a1cd402d886709be520ca4f8ab504223e9c34287a31f9a40fc05a8af7020224ea02dc5990c06161a02cc2970902001e003862711e5001e33c80070c4e241a003c00704e218cc313829726760162003c0070c4e23ea003c6270c5e240402086310c320a5c26d805b00be082c003809b0522110c22a843f0e5a282c33296bd078a0fbc18a928309a6152c3fd40078416189c317890109b6010431986310c3217ec0348a251426282c1e280770a56277c00383ef0e320c5410f89fd0f32575a03bc627141618c45098a25041601042fd829700ee27f44bf83bd2cd501de313862f1202136c30c841880d3189c317842b1201017e313862f1202136c02086330c6217ec14b89d7164a2cec596809b029615447018b1f00be1d0c285405f964a047c282405b8c4e18bc48084db008218cc31885fb052e017c02d89d7164a2cec596850b1e22231c1e287ab163e1de44bf811f07c9017e14b86270c6612ca02dc6270c5e24042268627157101063188627106500ae01582bd00b655a4020405b80d2034402f802b0e5a18cc16f82a517fd0106020807700be00ac02d82bd02d60c0c333866908121384ab5407780b6003c9b6805f0056167c101840880d30344007802b0e5a56dc28180690e0d016e09a800f801e017c015814107d9003e02d803d001e098404b802b0e5a0a5c118846120f1016e015872d0bb9003e02f936b056a017c01583ed001e098404b805f001214f4204400f84c2025c00780cd05e60bdc02d842f00ee035202dc02b01fa025c39680ef04c2050402d40fd80561cb404b823681df017c1f6802a80e748ec33a84ca80b700f402d400f80e619bc00784a9005601cc336805f012e1cb47be8276819b00ac15e805f0b3e0742015c05f052e0334015856305be509c2ce828f0b1100ae02f80cd020203442008327007a375c29a802a81a34dac02f40cd80be100403d407380be4dac31786310c32017c0078297007a0ad403985230cea2184130888b01a22554066814101f9034614b8184819b230c15a803d0c8a070c3ee82cb130a09244c340738c660a5c1188297001e18c43178633056a00f430c86450fba18ec33a86731f1e0cb4a108515184a12fc61f405f80be033406880ef055601cc07b40ef80e6017c15f80ef092625e497b40ef81a20a5c13e80d681a3017c14b80d1025e017a068c2bf070e0412066c6b300bd01ce418805f819a01cc066805f1f2a003c1eb405f852e071402f8154819b098407b8183019a1cb474c40cd852e3e540104097801e0f5c039c453059d00b6144802c80d3129419b81e480bf0af414b83870762072494d405b852e41e43ef86732476017a007ce970e5a1bb4007867504fd00860ac81c4803b19d4473400f801e0b74158400f801e1cb4138400f804201cc03d81410dda003c2178297007a0072010c0692c861bb414b82df10620a94010872d057a097c068805a804306ec3ef8773052e09140108ea880e7590c37680690202375c01e8891005501a6229800f9bb6003a02fc20510d1016e2518bfe80570ad414b802b20f21f7c02f8ea8801f1bb4309805b090e003c2b6802b1d52003c2b682970dda590c0d6854b20f21f7c02fc773004318ec612948b1f1a3e3a007c6ed2c8618ec007827b26760992007c03d04c2003c396802100b61bb431d829700be4b4417984c3232d017e0778041232d003e13086ed001e223c03d400f8042003c8cb8271046d003e0a08297004209b4138800e80b70a5c2cf859d02a601ea015c09b07f100860648346803b08c414b800f889641e2003c6210a6d000e010800f067215b40b680490e5a04dc01e8059047a05ec00180710b8206d46eb8007019a5a84304860b0c0611fc01583630cd6176cb6383f51066024c00e402b88ba050409b809310ba5824164820f0056150494786770fd1001e01e83251066024c00e834f00b646541158007096a466202dc0cb016e059402d8215037e01a437f86930d3a1af43b787050d5d007689491b51e0e456c83291cd213647047bf805f003a077c09e811700e6127a02cc72d001e) (ReplayFast.packedGroup 6 0x180496740ad815a0d341b080b9198634fc6a2840704e9027e30986110c2a185c06088dd0726052c3f28c2c812f0e5c072408b8c26184430b815502a101ee03d8cf280fb0ffc2ff86eb08a602cc053827480f70ffc2ff86eb08a602a4086407788a65b2a034c6130c22185c39440658c2a003a030c69d0ede1f4a02fc00f2d79007603081bd03ed003e31d802b001e0194a42800f00ca007400581bb0fbe1e9401e802b0c760a5c7fa94830cea19dc3cd401d803a019431d800f0056017ca438003801618ec14b800304890076007801c80bf003c02f81a3001600ac9b594fc80bf017c032d33b005618ec007948680bf017c0dd87df0f4a00f4007802b0c7619d433b9485290e0194a7e8f29062636a41c540658c7600aca43867503761f7c91d80c9052e085cb11840f049d017e007802b0c76521c12280599e6e05f4a7e404183761f7c91d80c900f60504045400f8082003c376802b009201640dd87e30f76016c33b87f104d2369c44088a3107e225c6df889c80b7012414b82c50ba5016699d800a801f003c3f880418056106a007c297005618ec00780c901020a040248068801f0a5c015800f0082003c14b802b038a05040dd87df04821e94758933b0cee016a007c05904d20a5c01586ed00ca003c02f804900f9017e04081c502820a5c01586ed0c7619dc02f86a700ed0196005802b0d1a106a02cc06500b24d240e281410056022c39187e703760b8a02cc06500560164376868d0cee107a032c1c500b20a5c032804902a9019601e806480fb18ec02f95c280cb00ac03287df1c6e41e2032c1c5028248ec045405980fa2284015829700b2085c03281bb0fbe48ec06481c502823ac4045d2951c5501f6032805903761f7c91d803d019200ac31d82972b863ac474e81c32c660ad450a83b280cb0a5c02480218fe2008202dc47115810166005933b0102416414b802b001620f4024816f0c760a6c33986771d623f6441a83791795010604086771d6201245604007800e00ac02d82971d62377c020400780ca016c0208059000e1bb4319862f0c62189c30c82971202307c0458097013e4cec03e409f852e2b4457b8aa71c5e08441308ab4812f4dac020408b80b6189c3178633052e022a032c0411142001a02dc00700ca542c02d40698ce6078202dc2970c4e18c431980070dda016402d802b00d2012402f406980ca016c01586330c6208a4b89805b00b218cc0038065045219dc219802b074e1bb45d98b131b76020ca85895880cb016c0158059000e1bb4319862f0c621864032806908660b4416d83c70982153c33b8b0d170a082c717406980ca016c015804100b2001c319862f0c6217ec03495e3010207140a080971d3501a6032805b0056016400386330c5e18c414b80690cee04c404bc677005601dc04b8b0b161a14e458a40978cee09cc10594c7111a1c845c685ad05b501de01586ed17662c4c105812d051a2562034c06500b600ac14b86330c5e3a6c33986772b8e3f6407384251795019602d802b0082001c14b86270c3217ec024859100f6050403294bf00d219cc71581e1007a2552034c05b0056001c02486311c6d019602d8007009200ac02c86ed052e189c319863100bf3a7433986771c6e3f6404181e11b762ee202dc04126d6010430193130c4e18cc02d868700b6016400386ed05a2189c3188c1f0c5e240402086330c3217ec14b88a1041656d418f84db1c5e0c542a682f900d2578c142405b800e1bb43138631183e18bc48080590c323e54513805b041623ec35f8e2f13f9016e313862f0c66181c14b89d701364e2c2854041808218cc3178409293e0106319800b00b6001c37686270c62307c3178059052e18642fd805f18ea0f3c005890100821bb42a680770416539492a92830e320c540a68f19012e01945f9409780160a5c3cc809680ef002c4ab405f8c4e18cc005862f1202016c02080070dda18c460f80590c3217ec14b80770916027c06685a12752478c2378083019e0b4402f86bf29d227ca067cb3f185a31140e78bc8819b001c37680770c4e18c4319800b183e016c31789010082027c03487f1000d027e14b87f110d101de3138633001618bc14b80770117240414d829109ca03c203bc0070c66002c31386ed0c5e240402d80410c62307c02c82970c32022c03b8c7318d62d1c61c8c4f03c22fd4412820b06e6554c1c48b4f0fa24d6428b823280ef189c319800b00b6027c59f80770296275a04fc0070bf64b4c313863300161bb4317890100b601043188c1f00b20a5ca728719012f0a44b4e898f0c3e057a045c6270c66002c317890100b6010400386ed0c62307c14b80692d7a0a4403b94e50e32538a03bc6270c66002c00386ed00b618c460f8059052e21ec59f8b1f06fe0a3408f406998d62d1c61c8bd3299a2a5a005c02b0015016e00380490c4e18bc480805b18e6137c313800700921bb4318829710d218bc4808c1f0c662d1ca72871900d20c7454b4069852e0124434844f01e5016e02d8399000d017e58c829105d62c2202dc62700be56ec313863100be001c37680590c6621ec14b886700b62a5422789950bf2167c60f862f1202186430182bd026a28d404f855502c60a2cb4e843b06261c7c16481ea80bf189c00386ed0c62307c3178901052e18cc30c805f154e2b9c56880cf1391)) (q (ReplayFast.packedGroup 6 0x14443098611006e007c0458617106a015c67886732d79015e28885c700ae31f46768d03037214b467b40578c26184430a861700bd00de00f801d0116323c6888d3119f65cac0bf876902cd00d600f801d0116184c3088573144e325469b8d771a2e05fc2e68834803f022c30986590c22185432a8617003e15cc5139383006a340200fc037003e00743098617201a055402b8c95191e31f42978c970b8e21a441a847b028a2a3202bc01f012e403401b801d00ae1854035852f00d101ae30886130c2e0cd40aa85110bfa17ec29f835500d601ec2e38d031afe062c00c96bd01aa35ac219837a81ab185430b8a05137101ee41a809b031633f403d86570c221854a1a89cc80d7358c67d801902021a4c3a796b11ad9015e3098617012e40340aa80370a2200741b3852f00d6015c6b1406b804a14440358d6b1ac2340c3ad92df020101ae2e38835031633dc0358cf4812f00dc00f801d0a6614ec64a8d771b06171c41a818b27063402035c75b0eae1e740ee405781165cac6bc879f1ab100de045938319e2184c32c86110c2a195430b803583aa017a00fc08b0c26196432a861701e200d4045801f190633c40c98834806b022c00f801d0b9234c200fc511003a007c01a85c30b9635e429d8d6327060664045972b19f600644058d6c806b007c0cc8834803f007464785cb106a06343be401d807a4e0c045801d003e0d0c1a7835b004a357c64a8d371a0235a408086930e9e00d41ff932107520eac6c086691b0500d600f835b192a4e0c1a78025011634dc68081010d261d3c01a84c52dd100d61a1835b1ad20d3c6af830b0cae196430a86551b020ea4197840b19a202ac2ab800f0ce1007e9c186130c22007c6be8cfd068a03742b9401f80d600749c1808b01aa035c0758351004a00dc04b801f0d2600d46788d8d19d900d6045810126ba341a00fc08b0cb219540e6874f24d2038c00f86110316019c0808167020a1a6c6858d050e2a00d473b83d9036e015c1ff8d150aea19e426482b51515038e0458cf119da33bc0bf9270812f025c349874f24d203f404580e3003f34b46838d2b061605e400f40e38316059c0828d0b061639dc1988d15075603ca01bd383003a01ac06a80d701d60d440128036812f022c5fc8cdd0202336a01bc3510116196432a81cd01de1a4c07186570c26184432a8617006e026cb5e8097066904060c5940a81df0d443a780fd01de347468f8e770616348419883ab0cd2349207eccf719ea0c2c73b833119fe0eac3348d0281df1d3c04580ef1a5a34ac01a83ff080e330412e80a281df18440c5806703ae06dc018869b0e2a07dc172833481d7022c69b8d0101d635a206bc0d500d64e0c0458345067634dc68080250316019c018869324d2059c68b8d2307b215d47528d830af235c206ac0d50a22022c32c861702da096a06ac51101a901ae3088613192a01ac288857280d732541a28c8b270631f40458c8300d631fc080817527ed01ae64a835119124e0c63e801d0116184c32c86110caa185c03583b901de321412881cd0536035cb5e40ef84da03ba035c6110c2632542b9938318fa32442ff809f197a15da00ec01d00d60d6c64a406b803a03f4288808b00d60d0c1ad8d691a6e03ae0c5806701d646ba082c08b1a5a059c686406b803a4e0c1ad8d00803b03f42889383003a01ac63e8d0119ee0d4401280e30d261d3cb588cf881c7022ca018cf080d703f404585fb00d6320c64a80e302ea09e463f40e380d6325407e801d1916022c641851101c631fc0b386f50eb20406b588c8c81c717ec13c406b803a03f4288808b003201ac6968d691a9e062c03380310d2649a40b38d0d0a5e35ac0718d1e80d7006407e8511011601ac1a88d370316019c01880eb8d261d3cb588d7080d7006401380fd003a0374288808b06d203ac6a68d2b03b6062c03380310d261d3c93481011aba059c685852f1ac20eac17f806b072613246714101823a0402075c0190a22022c18580eb020a026c0bc8d271a0e14bc69c83ab06621d6434e8bf919ba02ec655855300a613242018d34820b0064288808b006e1a4c3a792690662007c1d58d070a5e34e2075c30b003214442fd818b00ce00c4349874f24d25ac400f82791a1d0376288808b1afa32446998d6506a200640c580671ab600c418586930e9e49a419883ab1afe14bc689801f82723fc200ec0fd27060d1464a8d011afa0cecb818337013e340400c808b1a6e019c0c580310d361c5434c87850dca1a5435086570cb2195425583b9003e00742ab83e10882071407592e51941007603c801d099202946c0840519a1007600c808b1a6e062c6a98659060a0074675401f9a02022c69b86130cb2185432a81d5194206f400f80dd14d904061d4967881fb17f42fd86550b162ffa00ec0670c26184430a81db021e0ba4959812b1132007407584ab086e327c37d812507ba13b432140d58c22184c2b9402581aa32240128c7c81e719a468c40f183a20552077c08b0cb2039c3c483c081cf184c30886150c2e1a2412b83150245035600d801919e901a600780688117196430082af201a07fc07b828f201a196430082af03fe03dc06482010c2e184c0ac803d0cae19546a4808b0bc20e5407240d18c26184430a8617013609f403688dd2881033e3f28838819b19dcb5e40b98bf6) (q (ReplayFast.packedGroup 6 0x1c543e780af19d101ee12989c280bf006400b801d009a0efc02f807b015e338203dc019002e007402683bf00be01ec00b8345009a02540578cea812b0074045804d012a02bc66e409580360474033819903b659e41d280af19c901ee19d80af19c5017e1a2805f00d700f4b81405f80be00f46be405f8cae196430a86550c2e12c438188c310c2020c054803d0aad013600b801900be351c035804d19be0efc03d8d45096202541a2806e812b18544618d451a8e17ec30885ff1a7e108c201971080f70d6c037c03d1a91013600c8017009a01ac32b8659077e40d409b406b8116196432a830101d21ae45a5405f80c2013600b85fb0bfe013402f842680a7019c5cc404d802e01340298d7b06b601a601e8d8080a7005c0298018809b005c00c804d00a7184430a83bf106501360268017199a0d6c01e8cd0809b007400b80190116195408d8053080a102c03480c900d634cc6b292eb1a2601341a285e480d70d6c1a1803d1ad101a66a283431a7d014e00e805300d2327499986930d7a25b466b40698c22185c21f4053802e00743088617087e022c6a28d2706b60d0c1a78d491a7e34f40cc8712803b005c2fd85ff1926007463c80691922109c202805318ee006430986110c2a185c1df83bb019e0304208806b017631ec25888c3184e0684093406b8c22185c21f8c8480d3324c00e8c790236005c00c808b07760d0c1a78c8b1912102c1d493210eaa47fcb088c77017a030c64280e901cd017e1a193fc803b007464980170cae185405b80af0152324463d84d118ee12c402988c308060f84645833b1911007664986570c22185c642805f192201a41ff805318ee00740528c7b09a212c4aa24069990a032405140618192270a02fcc850192022c32b86130cb2184430a8617015602c463b80e919321a240818081105500e60bf8fd4803f022c684817f1a51005e04580191dba005c65e85fb0bfe087200bc01f002e00640458edd0b8200e4b95805f199633341aa8cc52df61a743b7863f1991017e01c801901163b742e086110c2e017c1aa80b7016203a41488d3d1a8e350c66f80612df5017e04580392e56006400b85c10cae184c3088617099e35cc02f8d450192026c148827d07460344052836f139224640418cb480bf35ec1cf80af0152339c65a83b70fda4ada01cc01f002e31e4648808b0c22185c05b80b1190a03a41484029803217040458d311906079c697401f812a00640458edd0bf617fc10e8019011619542f38edd0a96184430b801f087e00a403285b90c22184c616861715c230dc2c6811316d100a6308861500d1007e04580191dba19542f386170c2600e49858155036a236c00b854b0b82184430a801f1aea324c69a8d671a2a07641ce817f03721c5c032851b00de380c505401f8052046c20580190b82022c6b18d2d1916343400f839f03b205fc9264039802e006404586550bce184c32c86110c2a185c01c806b00ae58fc0e6805f19fe102c67b406b811619542f385a51dba152c2e086570c22185430b806b00de019450589c91202188426d8e0313fa0b9c51a838f0f62148428f8309081635d469a8cff03b2053438b406f8c26184430a800f145901ae04586550b76179a01cc6110c2a00e4034c00f142500e604580191dba00a400b86550bce196402b963f039a00dc1aa803918fa33ec67f8cf119de33dc67a972b02360e7c3ba87531d5500e63098617010900de0458528802f10bc2fd85ff002e025421386150cae133c308801901163b7446e809b0ace185c0608613019e152c19c83652dc60c4c16d805309b61b0a00fc08b006d005e045801f002e00deb95806f1905007e00c808b1dba332c6ba801f1966014c1ff84031ac6159c19c401f8c22185c00e80a90522350a00bc657085e133c04580191dba005c649801f18f201a43b686e500d600dc00e8c76806f014c1f0840319120cfc645401d811602a405280e8802f00dc00c8017095a01a43b5876d0d2e1b9401c9333256e026c64e801d00f602ec0548cba80f7329c0578ca2803b044445a4017999e022c76e85670cae10bc26786130c22185c03d80171a8e03a4064827d07460294036801d196d005e0458d350b8202a41478cb702e2005c21a8d1480f710bc30086110c2a185c1488d47053602bc129825526c6339ca0440378116184430b82e5006e34d466782911a8e0a6c057825319d20ba46a8406b8c2a12b446186110c2e55140d58c79190a02bc0548c7b18ee0444041930c80d312b41cf80190b820eda01bc61705ca195c21784cf095a1844aa2808b006e31e464280af18f620ec12983b4806f185432b842f099e12b446186110c2e551400c81ab073e022c76e854b0b820edc3b586970c26184401c96fb256e03d442640358cae4b8200fcc91191e185464981e3095a230a00ec43100a5006600f801d011600d428880370032320c68d8d072e561cf200cc08b0c26196432a861701e2006201bc01f0c26185c0ac80568033007c02b8835003a022c32c86550032323c2e580371929006600f8057106a007404586590caa006468885cb1a2e00de0ea8036803300d400f8057106a01a400c85110ca2059a034c511003e007463e8ced19f606e42e585c719ee34042968d0280af015c0348c7d02fe33b2034c18b05a5015e0458c8319e205e46834037806a) (ReplayFast.packedGroup 6 0x524a1d847280fb47b413690fd052e01f407f8af915ea1074563407d852e378487e8207255e152c31d807d167a2c745a08b1709b60b340f786dd0c9e1e8c86383850bee48740d7846c80fb0a5c6f090fd255e152ca7b871f0df201f43658bc723a2318a03ed4f70e32487438f870b0f52082c957854b23da09b487e863b244a40fc32781af17da2f2c2f9864b061a3b0c2d7846c80c7018c5248a9114a610ac54640638cf628f45328a63089a2932017c8350cf6208a002d2af069a47b406292af06be0a5c8f684d7091202fc26a84a521fa4abc714848d00de399401780710a9609b425585710ade177c03e8dd501da3a4c0a38db9026205740b981771c36018c00283e1118a19ec23d406380c602640b1867b106901f6103941100fa025c04590cd21ce02547d14097840e431c8718f9f012b101c0f9408ba822247c0d88963121e2544186892c80fb439476090e921de0e7416b407780ee07bc0f8895e80ef0a5448e406f80de01c614b942f02b101be0e5862708ca43f4860400da1fa38a4049800c80d700c400740698dda0b42000c0012bc5019600083fa808f000402340618002174202fc001263d015e0008f6a80a7000497b404f80023c7a026c0011cb500e600091e2806f00049ed403180623cfc30486051c7e395499284eb24864d046de403189d6564c018872b05a211740908079006e16742d085930b323bc45379021096e0a7c196820d01c20694b7090310e6a1ce438e86db0442369491f826d029a12f48f74037891e39e201ac0010cc100c6275872b0642123c992845d07ea18149748afd290d00a636b80f901c212da012c4dd25321c7c385820d029a0cf4ac8401f8142055a00ec48505a1006e14b863b00560a4200cc5b90cd5005e00087988013579c0384001a706019433880090032000406580168033002400085fb0bfe10bc00c835f069a031405980bf006a10a404f8ca8803310bc03280090002022c32b86130bf6196430886550bfe02cc05f8ca91956155c0c68a2d09de32bc1a0822d0852027a00bc0bf19690026004809b0c26184430b827d106d0026000808b1a4e005c00c8d4900360d741a58edd1a86172c6a4808b1a4e000430985fd0bf6184451388350a8a06340048cf2803700646a4808b1a4e000430886151a8a006c46e809f03020a1c679401b8002352404586130bf6184432a85ff07fe01f413a8a27014e3b5c2f5401980020d6469e83611a8a0d3469f835f1a86022c69386570bf6196430886150caa17fc0568cdf01d212ec46183e10786029c2148cc311ba064420381ed1749005e00b80010cae00f46a48361015a135a00bc00106be01ba000c04d003e007400d8019011617ec30886550c2e17fc00b85e706b610a4000825311ea0a6a000c5fb003a006c2ff804d0032022c32a85e706b610a4012800100c2349a012c019011619542f3804d06a2009400d8c8b18fe32046428c89192e026c52840018bf6007400d85ff009a006404586550bce0d6c21483ff004a00c4014803700c20002014c0611a95005e00b8669003f00e400e80250c02184430b801f26c60a44014401f811600e469480251a1207646438067003e00642e082e5066607ea01cc01d003617fc01c807712f100e600e8019009a4dc42eb84cd07fe009400d808b0c02184430b9363076a0a6cb958d431a4e335c0008d3f1a820e6c0ed81150071013604580250c26185c0ac80d8803b006400b801d009a195c2ff847d002e0064ae084a8809b195c2ff847d002e006c25484c7122a0d9201bc3ab0a3900c600d8d650a1a02a40308d3e804b006401883bf002e5ba4012801900620efc00b85fd094e08bc0b94025803200c41df80172dd2006c2ff8076803700640458655004a0d142f388db003600941a48c91068a323c04586570c0219643088615006e31ec26b84bb009a0c1441d83b526c65022026c025068a022c00c86550bce19a400b40378032022c32a8025068a179c00b86690172006c0458af3076900963bf801b804a01ac00d8025068a022c01e8d36803700941a2801b0032022c32a83450bca0cec1a1847702d9006e00d803d1a2d006e00d80190b82022c30986171eea06d40ad80d880530a6c69d4025803217040458edd06920cfc0128d5b1ae6006c014803703ce35ba014c08b1a66006476e85670b82184c30b815502da06d47ba8d12804b013c1ff801901163b7419f804d0062022cb9580290ed61a5c0199383004900c604580191dba195446d85e680534e0c045972b004a014c014805700621a4c35e8cc91cce3362029c08b2e5600642e08d591aae0e6c25c83b6809f022c00c8edd0caa013a014c08b2e56015c018869d0ede00642e086130c22185c014863f1a2233ec0ec8f7500a606d4066404d802e006404586550842013476e804fa616179a026c0170842006400ec6570bfe0efcb734017809a007400b805f06b601a41ad834f068602dc061803d0cae196432a8d691abe33442ab83a90816013a02fc5fb00be005c00c80950626524c1b440958bfe17ec02f84230c2a006400b83bf0c2200f44198d5b06a235f202fc0170032017c03585fb0bfe109c1a283bb077e184c3088615007a35f46c08cd1019e1044202831500f7003c5fe405f8032022c00b83450676013400e85c100f6017c69a8d5d1b0235440cc93810d36)))) (q (q (ReplayFast.packedGroup 6 0x3a849d5812b297900660a8815702260a5ca418149003204ec14881408033041c19a815101b6003c1dd801929120a5ca418149246652f4a5a83130721036e0838151003252241e381570226136c14b9483066a052406d818f0a960a449f781410f461eb409d94e50e460b84919811f044d041e0a880192912055c08984db0c620cd40a482fb020e13dc3d187b5025a04f699d800e825b054ca9a83e6803305443188335029200c409e80190cd6003c2d2803d025904f619a933b02a2125c01882fb052e055c08994830292003c1b9813d27de1e8c3d6921d0e460a44a3f846c827b13a40ab81130aa204f20abc151066a052416a8567066e16ec7b38dcf28be003c6cd94ff2ae6125c17d82d102a6522422e964f1bc5054e9dd95850af50546028833482930cd402882972906052c0ca40d1819e19ec068414189b6144427492950e3e1ea427982cd027b289c01f867d00a202ca09dcfb501b904e602482b7052e174a09ac13500130a5c15b80090ba504de14b80fc826b1cb41718297019204bc024933b026304a4007803d01fa02342c680b0825f1cb423c400990da0022096ca6106e60bea095c107296a5222000c0012ded04a600088fa80c700040314029800200a2093c0012041049600082ac824700041d0412180020a9a08fc001023d047600085188237000417640b5800202d208bc001053d0116000804480db000403641158002057a089c00112010446000813a821f0004537410d800256c2084c0012bad041e0008fc8820b000460f404b8002012a081c00108dd040600096bc81ff000445e40fd800221aa07cc00110fd03d6000881881e7000442940f1800223c2077c00111e503b600088d881d7000446640e98002241a073c001088103960008b6881c7000457040dd80022d5206bc00114d503560008ad081a300045c840cf80022fd2066c0011231032e00089268187000456440c180022ad205ec001154d02e60008ad8816f000459240b380022892058c001106d02b60008a748157000454b40a780022a2a052c00114d1028e0008854813f000459d409980022d6204bc001161102460008b60811b000444a40818002295203ec001168d01ce000896080e300044fe406f800229fa035c0011425017e0008a4a80b300044d74047800224ea020c001139100fe00089f2806f00044eb402d800225f2015c001128d00860008a0a803700044ba400f80022412001c3d505a10006001936b000600ac000933b1d35002e0f78b168007006c14b800f001606ec3ef923b0cea000c01080371cae00fc155802c807f003cb0f8020806f000c01580368043000c015800100423a6a01bc0011d35008600182970042000c015800129f9000e00780370092000a01bc06b00560a5caef8eb10016003c3f982a50056002c191804080070e040014001806e011c064803f00021b52023c037008e1824af28059007a06ec3ef87a500d6017c0e2814109e617d491d8297043e11c202fc05903761f7c3d2800f008e00dc162849100be01bc04884710a8e01e4083406f828201bc0398047006e01c42cd805f179d01ce02c81bb0fbe1e9401e800f2afa3ca2038c03726ca003a037c06b01c9017e30495e480b3011c30480372bca1b52023c03700b20a5c007806b05760714046804700de003c03582bb038a017c0dd87df0f4a00f4b6083131e52219c0a5867713dd011e007806b057607142488047006d01be01e81bb0fbe1e9427c8313001e21bc7fa944d00bf003c069806b001e039401e81bb0fbe1e940a084f9062621bc27985f500e5016636a81a30003000404040398b4200e201bc02b006e13a402c961f001d00de11a8037091601bc14b82c7010206ec3ef803d019213a402f8306806f01bc14b82c7010206ec3ef923b0f4a00f406481c502823fd427985f5043e219c00784e9091200dc183406f89e20a5c037808103761f7c91d87a5007a032403881c50282237c238407180de02040dd87df007a032427482350fe20c1a037c06f09d20ae402c8677091a042444c406f87b6003a031cdcf0cde19b448084970b4a3c22017c00f183500162328004801b0534113400580fa018c00292af23da0d4400684a52c4210b2006c00d21fa001487d92af06b215c49b7806f092a018c038863b09560f6c3f98e29087200ba03ec063000a43ec03891ed04da4abc87e806f052e18ec25587eb0ae215bc2ef8359040e05c400683db1c5210e404a400d80de0a5c87e800521f64abc1a895110bbe05c42b8820706b215bc031831300e247b413686ed05a20034057807d1f2207d406f89991336242414589a080fb0a5c0b890fd040e47b4136809501be226c16d867b165611a46154005800a018e2ef8339255e0d142ef857123da1294216870728a602bc72f400582ba177c0b8806f21fa4abc2b882070ade001403891ed04da1bb4168829709560d941dc80630b4a1fac04a84d909f6025c33d807d14fa29245488a531bd62a3204bc06f21fa4abc2b8820702ba177c0b880050dda0d9425580710ade0ee403185a50fd60a5c8f6826d012a226c71480de80c747b413690fd05a20a5c0318095906a022e11c836b094219ec4e5841513d9018e1b283af02e243f410392af0a9647b4136829709b213ec031807d0b9e1f2c91d808b028a2384a7182d88117173c3e587a50d1e) (q (ReplayFast.packedGroup 6 0xda021c227044a026c10580368053011403c801f014200c438e8479012e03ec2da8261008600a202ec129012e045c0a6805d044a19e4105809e80bb04a40868869298201f2022c0a1003e39d402e807702aa011203bc01f0021017622293bd0cb6007c1e984af27860c4c73a8129049a0284037854b0ae60a5c99383350202003c130811509f207a404b8243022d007e03783d307fe111c87e862b04c62a6402e824d1cb249149e184af04da02842288569067e0d441ac801f02de10a40578585040e051c04580771d6e42bc83690ad1bda42ac8588383065501deb4f8077082d022e23590a310ae5a7a02eca9904c618ac22390fd00de0f4c1ed83ff014211449ee8207000a59bcb2481b3015202ec05f959f085205c419f83450146022c0aa84d90d6a10f43c187850d7a1a640a1805d1cce3e7c1c68db081470554103883509b21ad421e86f10f0611ec35e805d1cce3e7c7d18f991f3a211c1ba8db0813b40143e3409980122ef2037c84500dd025e004810e80df002422482cf0669012e03485a50fd6083414b804b00fe025c0898f652aea1cfc24b82c9001e0dcc037809b087e01648ea92212c2501be10687110442069438c900900dd012e0348099001e0dcc103804b0cf644d40d280a4813316949d840978b4a169c9d8800e81130224020407181ae033c03880d500aa0262036c121113501ae33d80a480cb0f1c075402f805e0ae480c402faa9a0b7423c4021a6d60036010816100190086089812909b601fc513800d004200bc067829700ca03f2017c129144e00340108113005e034c04d807f1b2a03f2017c129144e0034010811309b601fc09b81a100ca00ba010c11309b601fc038806900d63ccc010406b852e03f403485250fe6003c08e806b101a554c24b8f0f006d003614b807f0252044c26d8a2702024fbc3d68723001a026c04b815500da017c0f882010c5101b626d8da3012d0036080812900b201040068225041601b204bc0ab10d200360a6881f0019020e1f8800e80ff01fc3fe80eb0ffa04dc04187fd026603d2048c007169619ba03fc0791ce63abc293400380060fdc03dc48305a101b6064824680cb026c6cf406381361632030c62307d1015e064806c80ab026c0c4404d81360672016c263024500ae04d819e803319ec0614009a9da018c026800900321cb4133802b019218cc12287d900590136026933b00ca0914004854b00320a5c2b8800f0252040402a800900ca0a5c02b806100f609a4163407ba67600242b88065048a015c030863301920acc0164057a676019412286330192002432f8571055200b202ac0c9052e0154a1382e100ad019699d804d052e085ca7680090ada03240984063803211e2004c04d003200240d4812f0489016e14b80d7013200f406a405782763b54a41402d852e003c09480a3011a00f407e400980120134319933b01920a5ca6a8130801309a4016801904c2002402b86cd08f1015e13081ff00320a5c06c815b035211e2015c5710055014633e889a809b53b4015403d829a4a5438f87190f761cc4106831a805700ac0b8803d0e5a0b0c0158113052e046a01ec29701fa00f40584049894e0b4201ec0f90056044c2158271025100b60b8802b8c5e53246e780190f0e11e200cc0050fe203fc99d86ed05a200140078373003201440828007005a19ac24b846d0f1a1e840248129052e00f43488ff5005602e2016c0050dda0b440078019000e014408280630cd20efc231809c8057052c01040198dda0b44002804902521fcc00c85a50b7616e4089800f09b64e9c24b880d01d9006601586ab0b1e1164002800f009204a43768019009900ae002813d005a1cb4015402d8dda0b441b9802d000a18bc08986330c0a012414b8457274e530cb16886f0cce05540b88101067e02ec22a85b3215900b6336845726aa157a015c005005604d4336402b800a0a5c319862f022605c4161811a8033012409480190dda0b4426e8057005600b402d810500fe04e4048405b805a00ac024812900321bb42ba82d100ca1374244823b012d00b6015804902521bb41688373052e028c024814d008650da015c04902520064376857505a2015c03284dd0056041403d8899016e006ca66805b015900ae024812900321bb42ba82d100ca137405a961f00e600b401595a7019502d60818fb8812f0a5c04b889b0d8a03941758c5100fd025e1b983cd00fe037404b820b0c4a554ca7493590b4a01e424b8197282d01fe10680e123c21e343c987a70e76186494b82c900c5013600c804d05a21fc407f8065001e0a5c26e80b9017a038c31283cd2c3e011c03f80c1016a0844ab3407f8032003c168804d0fe203fc1b98065052e02e4b0f84890476049416182911dd90196168807f052e003c07e806501d901fe319800f05a20dcc03f8063079a03b203fc4e905c203d414b805b020204440ac90ba80cb18cc1e6806305921374032820d093a54d403f406585c20232026c04d05a2003c19a80ff00af0f6c00383bf00ae019424b809d830e19aa032c3c709ba1a4439b854b0b4a3b3c1d64057899e125c01e8690809b1fc419a401982920cd40a882972906055c08984db00320b4475e94ff094e302400785a50592013409d820d05420694194859b01420274a44806500ae0beca8494bc809b003c14b9483009a) (ReplayFast.packedGroup 5 0x1edc6f84019800243f400c401b8002123c2b885df0912005c05f80c500022a64131800f0ae243f42488489003316140aa81470139003e0008571001d005e00883c106720d92007c0010cb6197c87e823e801b098c0004007800a000600080310019000614b80fd004617040008021006e07a2000c0190002086c02b800d0002026c1068017005a01a40b080650122125c22a82c92446038406640018036009400c829d002e086c01185c1005a00340038029024e000410980a706ee1c7c38c801d0f521eec398801f0cba003c09494752632020c089400f841a596c18d8113264e003a00fc00d006a014c2ce801e80533e54006401b804a005c01185c1005a522c00d807f00d201940488497180d009601185c1005a0af4012948b00720032012c02d057a005c01185c1001a001c014803906ee049a00bc02d001a00bc00b883101ed008e00480e8804300347ca802c803f007c094400d801a0066004867901d1003600480e9052e0084007800d00460af400c859f01de1acc6f9809301fe01a41b9807f008600940708f2e804b1acc07a401980860a5c07e8021001e04a400c80b08047003401084790086003c0118129052e19ec0618019007d008e00480d1089e01a414b8043001e008c089862f052203f433d807306ee598c44c4023808601a41b98edb0f7e1cec26f85a700120a5c33d80fd00e6141c24e82c9269201b200cc55b00c50036010800d00d6003c021801900aa011200cc297003100360108297001a008c04d802500820a5c034809b001e010c14e8009041a01c402c845500960694164858121aa584a012c29700ae008e010800f00860a5c0118861014e0154059402380860a5c007806900fe008c0d2802501aa1acc02381250f9a1b6438587bb038217142c040258086069403f8069053a0a5c00492990e221c7c16487bb07e2044caba85a50b0201c2011c07f00d2010c14b805f01ae03cc01d86b301950036021829d052e008400780090252168c024802300d201fc006804f0c5e016c012805f01e600ec0654025852e00f4044402390c203c405380230049012614b802100ae026c00780690252010c14e8009052e01c402080590212055478640458cf600fa010c02d01de00246f280208087023401bc261005b002419a4029803a053a00fc03d001d004600487f3088a004431a8337003e0c9412c401f80de00440228e21011e48c4050801f00f20124014805c8023011403c801f0142044c0168129144e136c008801f025201bc08084f30f5a1c8c02e402d803e044c0228079014201bc016810b108601ec08b8029008605bc01b830f04da046a01bc081028a))) (q (ReplayFast.packedGroup 4 0xc4010800700020d4400b400187b6002c000800700ba00ec0108297001a055414490cf01ce1e1434c8df11b4200cc00a8eba801719e4000c023052e001401b88350052001c02b854b000200bc59c826f007e07f2000c00100f2015c01b88350cfa013c00e8145044e1c7c3d48043059a000e01f8040800300dc41a8011052e00140288023003a051414b802900ae008400783fd24f60fdc18980030a96004401d84990002002c111804f00a9000600e90d100a6021c0008074806f00dc00386ee805b001c00488350cf219ec01c401b807e00b2005c01b0015017600d953880a3006c028405b8036116a000c2f50001016614c800080af3294000405580361b2a029c46b0001013ea168000809753240004049a55e0002023c6470001011600d8bbe8087006c5e3404180362f2a01fc569000100f600d8b168077006c1034039803627a201bc01b14cd00d600d8b10805f006c5e1402d85060002014c2930001009600d8098804721c4000402188be0002002c01b000200240029464803f006c0008899000a031a00ed6470001006e82280008033119c000400b83e2002a007c001255e00048f680011532124487e800f04c615c442285df09120044136801b07e60cfc1ac816f003202bc04a800102aa43f410384fb01be07cc04290cb1d76) (q (ReplayFast.packedGroup 3 0xdf2000c2970001000e00080090022000c0088007000200fc33c80448003013c0118001000a002c00380590012003433e8020800b001401684db0aa2052c00b86bf078a0f241e5816302961544311820b09b60c641ef82fd0056007438c80270dee1c9c3d8804d00c20054007801307d6144c03386c1023204fc1d5933080230064024400d8016001c33d80248003007c02b800d052e0044025805b0001009633c80348047001c0124021801600f200bc4f5002d007600e8546802f0074a714013803a004a00ac01d2d1500460238022801f0074125400b8052008a000c0570002008c010800f06b205a2000c057007e) (ReplayFast.packedGroup 0 0x52e000c00d8001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37596 : (runProg 6 (evenMask 217) (s37596,get4 s37596 0) p37596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h64 h69 h76 h84 h100 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37596 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u69 Z4060 69),(R Z7305 u77 77),(R u1 Z3 1)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R Z5149 u84 84),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨Z2193,Z5765,Z2193,Z2193⟩,⟨(R u121 Z2953 121),(R Z6806 u85 85),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z458,(R u69 Z4372 69),Z7442,Z458⟩,⟨Z1412,Z5290,Z1412,Z1412⟩,⟨(R u126 Z2377 126),(R Z5982 u85 85),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3318,(R Z6915 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R (R Z700 u70 70) u77 77),(R u69 Z4704 69),(R Z7577 u85 85),(R (R Z700 u70 70) u77 77)⟩,⟨(R Z1654 u128 128),Z5418,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2598,Z6394,Z2598,Z2598⟩,⟨Z3521,(R (R Z7025 u70 70) u101 101),Z3521,Z3521⟩⟩,⟨⟨Z977,Z5034,(R Z7742 u101 101),Z977⟩,⟨Z1925,Z5584,Z1925,Z1925⟩,⟨(R (R Z2743 u54 54) u61 61),Z6702,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3722,Z7170,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R u69 Z4136 69) u84 84),(R Z7328 u77 77),(R u1 Z42 1)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5174 u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2233,Z5796,Z2233,Z2233⟩,⟨(R u57 Z3032 57),Z6830,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z529 76),(R u69 Z4444 69),(R Z7489 u85 85),(R u76 Z529 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5320,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2428,(R Z6094 u70 70),Z2428,Z2428⟩,⟨Z3373,(R Z6932 u70 70),Z3373,Z3373⟩⟩,⟨⟨Z761,Z4927,Z7598,Z761⟩,⟨(R u100 Z1749 100),Z5466,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2635,(R Z6482 u85 85),Z2635,Z2635⟩,⟨Z3569,(R Z7055 u77 77),Z3569,Z3569⟩⟩,⟨⟨Z996,(R Z5063 u84 84),Z7789,Z996⟩,⟨(R u7 Z1987 7),Z5615,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2818 126),(R Z6736 u85 85),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3763,(R Z7209 u101 101),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z266,(R u69 Z4212 69),(R Z7353 u77 77),Z266⟩,⟨Z1347,Z5199,Z1347,Z1347⟩,⟨(R (R Z2268 u12 12) u36 36),Z5821,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u64 Z3090 64),Z6866,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u76 Z587 76),(R u69 Z4560 69),(R Z7511 u85 85),(R u76 Z587 76)⟩,⟨(R u126 Z1544 126),Z5346,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2482,Z6190,Z2482,Z2482⟩,⟨Z3425,(R Z6955 u70 70),Z3425,Z3425⟩⟩,⟨⟨Z864,Z4956,(R (R Z7646 u85 85) u101 101),Z864⟩,⟨(R u100 Z1848 100),Z5500,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2661,(R Z6546 u101 101),Z2661,Z2661⟩,⟨Z3611,Z7072,Z3611,Z3611⟩⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5082 u84 84),(R Z7838 u101 101),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5634,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2878,Z6760,Z2878,Z2878⟩,⟨Z3818,(R Z7242 u101 101),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 Z337 7),(R u69 Z4288 69),(R Z7391 u77 77),(R u7 Z337 7)⟩,⟨Z1388,Z5240,Z1388,Z1388⟩,⟨(R u100 Z2285 100),Z5850,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z6893 u70 70),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z609,(R u69 Z4636 69),Z7537,Z609⟩,⟨(R u127 Z1592 127),Z5388,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u121 Z2535 121),Z6314,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3470,(R (R Z6980 u70 70) u85 85),Z3470,Z3470⟩⟩,⟨⟨Z922,Z4989,(R Z7691 u101 101),Z922⟩,⟨(R u100 Z1864 100),Z5549,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2693,Z6626,Z2693,Z2693⟩,⟨Z3670,Z7105,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z1143 7),(R Z5116 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,Z5732,Z2151,Z2151⟩,⟨Z2923,Z6779,Z2923,Z2923⟩,⟨Z3861,Z7285,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u69 Z4080 69),(R Z7310 u77 77),(R u1 Z9 1)⟩,⟨Z1235,(R Z5154 u84 84),Z1235,Z1235⟩,⟨Z2204,Z5770,Z2204,Z2204⟩,⟨(R u121 Z2961 121),Z6811,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z464 u12 12),(R u69 Z4392 69),Z7448,(R Z464 u12 12)⟩,⟨Z1421,Z5295,Z1421,Z1421⟩,⟨(R u126 Z2386 126),Z5998,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3326,(R (R Z6919 u70 70) u77 77),Z3326,Z3326⟩⟩,⟨⟨(R Z704 u70 70),(R Z4904 u84 84),Z7584,(R Z704 u70 70)⟩,⟨(R Z1658 u128 128),Z5429,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2608,Z6414,Z2608,Z2608⟩,⟨Z3530,(R Z7034 u70 70),Z3530,Z3530⟩⟩,⟨⟨Z981,Z5039,Z7749,Z981⟩,⟨(R (R Z1945 u46 46) u54 54),Z5601,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z2769 u85 85) u101 101) u125 125),(R Z6716 u70 70),(R (R (R Z2769 u85 85) u101 101) u125 125),(R (R (R Z2769 u85 85) u101 101) u125 125)⟩,⟨Z3733,(R (R Z7176 u77 77) u85 85),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u69 Z4156 69) u84 84),(R (R Z7333 u77 77) u85 85),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1319,(R Z5179 u84 84),Z1319,Z1319⟩,⟨Z2239,Z5802,Z2239,Z2239⟩,⟨(R u121 Z3046 121),Z6837,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4457,Z7493,(R u76 Z575 76)⟩,⟨(R (R Z1495 u85 85) u125 125),Z5327,(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6114,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3380,(R Z6937 u70 70),Z3380,Z3380⟩⟩,⟨⟨(R Z780 u12 12),Z4937,Z7628,(R Z780 u12 12)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5476,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2643,Z6498,Z2643,Z2643⟩,⟨Z3575,(R Z7059 u77 77),Z3575,Z3575⟩⟩,⟨⟨Z1038,(R Z5067 u84 84),(R Z7806 u101 101),Z1038⟩,⟨(R u7 Z1995 7),Z5620,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2828,Z6743,Z2828,Z2828⟩,⟨Z3780,Z7217,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),(R u69 Z4228 69),(R Z7358 u77 77),(R Z270 u5 5)⟩,⟨Z1364,Z5205,Z1364,Z1364⟩,⟨(R u76 Z2272 76),Z5830,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3117,Z6878,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z591 76),(R u69 Z4576 69),Z7515,(R u76 Z591 76)⟩,⟨Z1553,Z5350,Z1553,Z1553⟩,⟨Z2489,(R Z6210 u101 101),Z2489,Z2489⟩,⟨Z3441,(R Z6960 u70 70),Z3441,Z3441⟩⟩,⟨⟨Z877,Z4966,(R Z7656 u85 85),Z877⟩,⟨(R u100 Z1852 100),Z5511,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2665,Z6562,Z2665,Z2665⟩,⟨Z3633,(R Z7076 u101 101),Z3633,Z3633⟩⟩,⟨⟨Z1115,(R Z5086 u84 84),Z7846,Z1115⟩,⟨(R u57 Z2091 57),Z5641,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u64 Z2895 64),(R Z6765 u77 77),(R u64 Z2895 64),(R u64 Z2895 64)⟩,⟨Z3825,Z7252,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 Z341 7),(R u69 Z4304 69),(R Z7395 u77 77),(R u7 Z341 7)⟩,⟨Z1392,Z5245,Z1392,Z1392⟩,⟨Z2295,Z5858,Z2295,Z2295⟩,⟨(R u127 Z3257 127),(R Z6897 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z625 u5 5),(R u69 Z4656 69),Z7548,(R Z625 u5 5)⟩,⟨Z1614,Z5397,Z1614,Z1614⟩,⟨Z2560,Z6338,Z2560,Z2560⟩,⟨Z3477,(R Z6992 u70 70),Z3477,Z3477⟩⟩,⟨⟨Z943,Z5012,Z7703,Z943⟩,⟨(R u100 Z1868 100),Z5557,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u100 Z2700 100),Z6646,(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3690,(R Z7114 u85 85),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z1149 7),(R Z5120 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5740,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z2929 u128 128),Z6783,(R Z2929 u128 128),(R Z2929 u128 128)⟩,⟨Z3866,Z7290,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u69 Z4100 69),(R (R Z7320 u77 77) u85 85),(R u1 Z17 1)⟩,⟨(R u57 Z1248 57),(R Z5162 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2215,Z5777,Z2215,Z2215⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6815,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z485,(R u69 Z4408 69),(R Z7455 u101 101),Z485⟩,⟨Z1427,Z5304,Z1427,Z1427⟩,⟨(R u126 Z2393 126),Z6014,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3341,(R (R Z6923 u70 70) u77 77),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z714 7),(R Z4914 u84 84),Z7589,(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),Z5436,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z6430,Z2613,Z2613⟩,⟨Z3547,Z7040,Z3547,Z3547⟩⟩,⟨⟨Z985,Z5049,(R Z7754 u101 101),Z985⟩,⟨(R (R Z1972 u70 70) u101 101),Z5606,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R u126 Z2803 126),(R Z6720 u70 70),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3739,(R Z7185 u77 77),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R u69 Z4172 69) u84 84),(R (R Z7339 u77 77) u85 85),(R Z162 u12 12)⟩,⟨Z1331,(R Z5185 u84 84),Z1331,Z1331⟩,⟨Z2243,Z5808,Z2243,Z2243⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6844,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u76 Z579 76),(R u69 Z4524 69),Z7497,(R u76 Z579 76)⟩,⟨(R (R (R Z1499 u77 77) u85 85) u125 125),Z5334,(R (R (R Z1499 u77 77) u85 85) u125 125),(R (R (R Z1499 u77 77) u85 85) u125 125)⟩,⟨Z2461,Z6142,Z2461,Z2461⟩,⟨Z3386,(R Z6941 u70 70),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z797 76),Z4943,(R Z7635 u85 85),(R u76 Z797 76)⟩,⟨(R Z1788 u36 36),Z5485,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2648,Z6514,Z2648,Z2648⟩,⟨Z3589,(R Z7063 u77 77),Z3589,Z3589⟩⟩,⟨⟨(R Z1047 u5 5),(R Z5073 u84 84),(R Z7821 u101 101),(R Z1047 u5 5)⟩,⟨Z2044,Z5625,Z2044,Z2044⟩,⟨Z2848,Z6750,Z2848,Z2848⟩,⟨Z3786,Z7226,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),(R u69 Z4244 69),(R Z7366 u77 77),(R u7 Z305 7)⟩,⟨Z1372,Z5216,Z1372,Z1372⟩,⟨(R u100 Z2276 100),Z5839,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3121,(R (R Z6885 u70 70) u77 77),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z595 76),(R u69 Z4600 69),Z7519,(R u76 Z595 76)⟩,⟨Z1558,Z5371,Z1558,Z1558⟩,⟨(R Z2503 u128 128),Z6226,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3447,(R (R Z6965 u70 70) u101 101),Z3447,Z3447⟩⟩,⟨⟨Z908,Z4980,(R Z7672 u85 85),Z908⟩,⟨(R u100 Z1856 100),Z5517,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2670,Z6590,Z2670,Z2670⟩,⟨Z3644,Z7081,Z3644,Z3644⟩⟩,⟨⟨(R (R Z1126 u70 70) u85 85),(R Z5095 u84 84),(R (R Z1126 u70 70) u85 85),(R (R Z1126 u70 70) u85 85)⟩,⟨(R u57 Z2102 57),Z5648,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2905,(R Z6769 u77 77),Z2905,Z2905⟩,⟨Z3835,Z7267,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z389 1),(R u69 Z4328 69),Z7400,(R u1 Z389 1)⟩,⟨Z1396,Z5271,Z1396,Z1396⟩,⟨(R (R Z2319 u46 46) u61 61),Z5866,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z6901 u70 70) u77 77),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z657,Z4665,Z7558,Z657⟩,⟨Z1634,Z5401,Z1634,Z1634⟩,⟨(R (R Z2581 u54 54) u58 58),Z6358,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3501,(R Z6997 u70 70),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5017,Z7725,(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1877,Z5567,Z1877,Z1877⟩,⟨(R u100 Z2709 100),(R Z6666 u101 101),(R u100 Z2709 100),(R u100 Z2709 100)⟩,⟨Z3707,Z7135,Z3707,Z3707⟩⟩,⟨⟨Z1195,(R Z5124 u84 84),Z1195,Z1195⟩,⟨Z2177,Z5747,Z2177,Z2177⟩,⟨(R u57 Z2941 57),Z6795,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R u69 Z3898 69),(R (R Z7295 u77 77) u85 85),(R u69 Z3898 69),(R u69 Z3898 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u69 Z4116 69),(R Z7324 u77 77),(R u1 Z38 1)⟩,⟨(R (R Z1282 u73 73) u81 81),(R Z5169 u84 84),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z2225,Z5784,Z2225,Z2225⟩,⟨Z3018,(R Z6819 u85 85),Z3018,Z3018⟩⟩,⟨⟨(R Z515 u12 12),(R u69 Z4432 69),Z7481,(R Z515 u12 12)⟩,⟨(R u76 Z1439 76),Z5313,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2402,(R Z6034 u70 70),Z2402,Z2402⟩,⟨Z3355,(R (R Z6927 u70 70) u77 77),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z722 7),(R Z4919 u84 84),Z7593,(R u7 Z722 7)⟩,⟨Z1732,Z5441,Z1732,Z1732⟩,⟨Z2623,Z6446,Z2623,Z2623⟩,⟨Z3563,Z7051,Z3563,Z3563⟩⟩,⟨⟨Z989,(R Z5057 u84 84),Z7766,Z989⟩,⟨(R Z1976 u70 70),Z5611,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R u126 Z2812 126),Z6731,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3753,Z7202,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R u69 Z4192 69),(R (R Z7347 u77 77) u101 101),(R (R Z166 u12 12) u36 36)⟩,⟨Z1339,Z5193,Z1339,Z1339⟩,⟨(R Z2263 u36 36),Z5814,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u121 Z3060 121),Z6849,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z583 76),(R u69 Z4540 69),(R Z7503 u85 85),(R u76 Z583 76)⟩,⟨(R u126 Z1536 126),Z5342,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u64 Z2471 64),Z6162,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3413,(R (R Z6947 u70 70) u85 85),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z814 1),Z4949,(R Z7639 u85 85),(R u1 Z814 1)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z5491,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨Z2657,Z6530,Z2657,Z2657⟩,⟨Z3595,Z7068,Z3595,Z3595⟩⟩,⟨⟨Z1079,(R Z5078 u84 84),Z7832,Z1079⟩,⟨(R u100 Z2067 100),Z5629,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u127 Z2853 127),Z6755,(R u127 Z2853 127),(R u127 Z2853 127)⟩,⟨Z3805,(R Z7233 u85 85),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),(R u69 Z4260 69),(R (R Z7383 u77 77) u101 101),(R u7 Z316 7)⟩,⟨Z1379,Z5233,Z1379,Z1379⟩,⟨(R u76 Z2281 76),Z5844,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3206 126),(R (R Z6889 u70 70) u85 85),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z602,(R u69 Z4616 69),Z7524,Z602⟩,⟨(R Z1579 u63 63),Z5380,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2507,(R (R Z6270 u77 77) u101 101),Z2507,Z2507⟩,⟨Z3455,(R (R Z6973 u70 70) u85 85),Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z914 u66 66) u81 81) u84 84),Z4985,(R Z7682 u85 85),(R (R (R Z914 u66 66) u81 81) u84 84)⟩,⟨(R u100 Z1860 100),Z5540,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2677,Z6610,Z2677,Z2677⟩,⟨Z3651,Z7096,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z1135 7),(R Z5102 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5722,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2911,(R (R Z6773 u77 77) u101 101),Z2911,Z2911⟩,⟨Z3841,(R Z7278 u101 101),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z440,(R u69 Z4348 69),Z7416,Z440⟩,⟨Z1403,Z5279,Z1403,Z1403⟩,⟨(R (R Z2344 u77 77) u125 125),Z5962,(R (R Z2344 u77 77) u125 125),(R (R Z2344 u77 77) u125 125)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6909 u70 70),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R u69 Z4684 69),(R Z7571 u85 85),(R (R Z677 u30 30) u46 46)⟩,⟨Z1643,Z5409,Z1643,Z1643⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6378 u101 101),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3512,(R Z7020 u70 70),Z3512,Z3512⟩⟩,⟨⟨Z973,Z5022,Z7734,Z973⟩,⟨(R Z1894 u5 5),Z5575,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2735,Z6686,Z2735,Z2735⟩,⟨Z3713,(R Z7158 u101 101),Z3713,Z3713⟩⟩,⟨⟨Z1205,(R Z5142 u84 84),Z1205,Z1205⟩,⟨Z2186,Z5755,Z2186,Z2186⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6800 u101 101),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R u69 Z3958 69),(R Z7300 u77 77),(R u69 Z3958 69),(R u69 Z3958 69)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u69 Z4064 69),(R Z7307 u77 77),(R u1 Z5 1)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5150 u84 84),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2194,Z5766,Z2194,Z2194⟩,⟨(R u121 Z2955 121),Z6807,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z459,(R u69 Z4380 69),Z7444,Z459⟩,⟨(R Z1415 u12 12),Z5292,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u126 Z2380 126),Z5986,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3319,(R Z6916 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R Z701 u77 77),(R u69 Z4712 69),Z7578,(R Z701 u77 77)⟩,⟨(R Z1655 u128 128),Z5421,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2602,Z6398,Z2602,Z2602⟩,⟨Z3524,(R Z7029 u70 70),Z3524,Z3524⟩⟩,⟨⟨Z978,Z5036,Z7743,Z978⟩,⟨Z1928,Z5598,Z1928,Z1928⟩,⟨(R (R Z2744 u54 54) u61 61),Z6710,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3725,Z7172,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R u69 Z4140 69) u84 84),(R Z7330 u77 77),(R u1 Z44 1)⟩,⟨(R Z1312 u58 58),(R Z5175 u84 84),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2236,Z5797,Z2236,Z2236⟩,⟨(R u57 Z3033 57),Z6832,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R u69 Z4448 69),Z7490,(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5321,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u127 Z2430 127),Z6102,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3375,(R Z6933 u70 70),Z3375,Z3375⟩⟩,⟨⟨Z773,Z4931,(R Z7599 u101 101),Z773⟩,⟨(R u100 Z1750 100),Z5470,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2637,(R Z6486 u85 85),Z2637,Z2637⟩,⟨Z3570,(R (R Z7056 u77 77) u85 85),Z3570,Z3570⟩⟩,⟨⟨Z1027,(R Z5064 u84 84),Z7792,Z1027⟩,⟨(R u7 Z1990 7),Z5617,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2821,Z6737,Z2821,Z2821⟩,⟨Z3775,Z7210,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z267,(R u69 Z4216 69),(R Z7355 u77 77),Z267⟩,⟨Z1349,Z5200,Z1349,Z1349⟩,⟨Z2269,Z5825,Z2269,Z2269⟩,⟨Z3091,Z6868,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z588 76),(R u69 Z4564 69),Z7512,(R u76 Z588 76)⟩,⟨(R u126 Z1545 126),Z5347,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2484,Z6194,Z2484,Z2484⟩,⟨Z3427,(R Z6956 u70 70),Z3427,Z3427⟩⟩,⟨⟨Z873,Z4957,(R Z7648 u85 85),Z873⟩,⟨(R u100 Z1849 100),Z5501,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2662,Z6550,Z2662,Z2662⟩,⟨Z3613,Z7073,Z3613,Z3613⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5083 u84 84),(R Z7840 u101 101),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2083,Z5635,Z2083,Z2083⟩,⟨Z2885,Z6762,Z2885,Z2885⟩,⟨Z3821,Z7244,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 Z338 7),(R u69 Z4292 69),(R Z7392 u77 77),(R u7 Z338 7)⟩,⟨Z1389,Z5241,Z1389,Z1389⟩,⟨(R u100 (R u76 Z2286 76) 100),Z5854,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u127 Z3254 127),(R Z6894 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z615,(R u69 Z4640 69),Z7539,Z615⟩,⟨(R (R Z1600 u79 79) u87 87),Z5391,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u121 Z2538 121),Z6318,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3471,(R Z6983 u70 70),Z3471,Z3471⟩⟩,⟨⟨Z926,Z5006,Z7693,Z926⟩,⟨(R u100 Z1865 100),Z5553,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2694,Z6634,Z2694,Z2694⟩,⟨Z3675,(R Z7107 u85 85),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z1145 7),(R Z5117 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5734,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z2925 u128 128),Z6780,(R Z2925 u128 128),(R Z2925 u128 128)⟩,⟨Z3862,Z7286,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u69 Z4084 69),(R Z7311 u77 77),(R u1 Z11 1)⟩,⟨(R u57 Z1239 57),(R Z5155 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z5771,Z2207,Z2207⟩,⟨(R u121 Z2962 121),(R Z6812 u101 101),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z478 76),(R u69 Z4396 69),Z7449,(R u76 Z478 76)⟩,⟨(R u76 Z1423 76),Z5296,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 Z2388 126),Z6002,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3328,(R (R (R Z6920 u70 70) u77 77) u85 85),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z707 7),(R Z4905 u84 84),Z7586,(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z5432,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,Z6418,Z2610,Z2610⟩,⟨Z3531,(R Z7036 u70 70),Z3531,Z3531⟩⟩,⟨⟨Z982,Z5040,Z7751,Z982⟩,⟨(R (R Z1948 u46 46) u54 54),Z5602,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z2770 u85 85) u101 101) u125 125),(R Z6717 u70 70),(R (R (R Z2770 u85 85) u101 101) u125 125),(R (R (R Z2770 u85 85) u101 101) u125 125)⟩,⟨Z3735,(R Z7179 u77 77),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R u69 Z4160 69) u84 84),(R (R Z7334 u77 77) u85 85),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1322,(R Z5180 u84 84),Z1322,Z1322⟩,⟨Z2240,Z5804,Z2240,Z2240⟩,⟨(R u121 Z3047 121),Z6838,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z576 76),(R u69 Z4460 69),Z7494,(R u76 Z576 76)⟩,⟨(R (R Z1496 u77 77) u125 125),Z5329,(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨Z2454,Z6126,Z2454,Z2454⟩,⟨Z3382,(R Z6938 u70 70),Z3382,Z3382⟩⟩,⟨⟨(R Z783 u12 12),Z4939,Z7630,(R Z783 u12 12)⟩,⟨Z1765,Z5478,Z1765,Z1765⟩,⟨Z2644,Z6502,Z2644,Z2644⟩,⟨Z3579,(R Z7060 u77 77),Z3579,Z3579⟩⟩,⟨⟨Z1041,(R Z5069 u84 84),Z7817,Z1041⟩,⟨(R u7 Z1996 7),Z5621,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2829,Z6746,Z2829,Z2829⟩,⟨Z3782,Z7218,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),(R u69 Z4232 69),(R Z7360 u77 77),(R Z271 u5 5)⟩,⟨Z1365,Z5206,Z1365,Z1365⟩,⟨(R u100 Z2273 100),Z5832,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R Z3118 u128 128),Z6879,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u76 Z592 76),(R u69 Z4580 69),(R Z7516 u101 101),(R u76 Z592 76)⟩,⟨Z1554,Z5366,Z1554,Z1554⟩,⟨Z2493,Z6214,Z2493,Z2493⟩,⟨Z3443,(R Z6961 u70 70),Z3443,Z3443⟩⟩,⟨⟨Z879,Z4972,(R Z7658 u85 85),Z879⟩,⟨(R u100 Z1853 100),Z5513,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2666,Z6566,Z2666,Z2666⟩,⟨Z3635,Z7077,Z3635,Z3635⟩⟩,⟨⟨(R (R Z1123 u70 70) u85 85),(R Z5089 u84 84),Z7848,(R (R Z1123 u70 70) u85 85)⟩,⟨(R u57 Z2093 57),Z5644,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2897,(R Z6766 u77 77),Z2897,Z2897⟩,⟨Z3827,Z7255,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 Z342 7),(R u69 Z4308 69),(R Z7397 u77 77),(R u7 Z342 7)⟩,⟨Z1393,Z5266,Z1393,Z1393⟩,⟨Z2310,Z5860,Z2310,Z2310⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z6898 u70 70),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z652,(R u69 Z4660 69),Z7549,Z652⟩,⟨(R u64 Z1616 64),Z5398,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2563,Z6342,Z2563,Z2563⟩,⟨Z3495,(R Z6993 u70 70),Z3495,Z3495⟩⟩,⟨⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),Z5013,Z7716,(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87)⟩,⟨(R u100 Z1869 100),Z5559,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2703,Z6650,Z2703,Z2703⟩,⟨Z3691,Z7126,Z3691,Z3691⟩⟩,⟨⟨Z1182,(R Z5121 u84 84),Z1182,Z1182⟩,⟨(R (R Z2162 u46 46) u58 58),Z5741,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z2930 u128 128),Z6791,(R Z2930 u128 128),(R Z2930 u128 128)⟩,⟨Z3868,Z7292,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u69 Z4104 69),(R Z7321 u77 77),(R (R u1 Z18 1) u5 5)⟩,⟨(R u121 Z1265 121),(R Z5163 u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2216,Z5780,Z2216,Z2216⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6816,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R u69 Z4412 69),Z7472,(R (R Z491 u66 66) u73 73)⟩,⟨(R u76 Z1430 76),Z5305,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2394 126),Z6018,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3351,(R (R Z6924 u70 70) u77 77),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),(R Z4915 u84 84),Z7590,(R u7 Z716 7)⟩,⟨Z1712,Z5437,Z1712,Z1712⟩,⟨Z2618,Z6434,Z2618,Z2618⟩,⟨Z3548,(R Z7041 u85 85),Z3548,Z3548⟩⟩,⟨⟨Z986,Z5051,(R Z7757 u101 101),Z986⟩,⟨(R (R Z1973 u70 70) u101 101),Z5608,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R u126 Z2806 126),(R Z6722 u70 70),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3741,(R Z7186 u77 77),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R u69 Z4176 69) u84 84),(R (R Z7341 u77 77) u85 85),(R (R Z163 u12 12) u36 36)⟩,⟨Z1336,(R Z5187 u84 84),Z1336,Z1336⟩,⟨Z2245,Z5809,Z2245,Z2245⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6845,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u76 Z580 76),(R u69 Z4528 69),Z7499,(R u76 Z580 76)⟩,⟨(R u126 Z1530 126),Z5337,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u64 Z2462 64),Z6150,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3388,(R Z6942 u70 70),Z3388,Z3388⟩⟩,⟨⟨Z800,Z4944,(R Z7636 u85 85),Z800⟩,⟨(R Z1789 u36 36),Z5486,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2649,Z6518,Z2649,Z2649⟩,⟨Z3591,(R Z7064 u77 77),Z3591,Z3591⟩⟩,⟨⟨(R Z1049 u5 5),(R Z5074 u84 84),Z7825,(R Z1049 u5 5)⟩,⟨(R Z2052 u36 36),Z5626,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2850 u63 63),Z6751,(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z3792,(R Z7227 u85 85),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4245,(R Z7367 u77 77),(R u7 Z306 7)⟩,⟨Z1373,Z5219,Z1373,Z1373⟩,⟨(R u100 (R u76 Z2277 76) 100),Z5840,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R Z3123 u128 128),(R Z6886 u70 70),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u76 Z596 76),(R u69 Z4604 69),Z7520,(R u76 Z596 76)⟩,⟨Z1564,Z5373,Z1564,Z1564⟩,⟨(R Z2504 u128 128),(R Z6234 u77 77),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3449,(R Z6969 u70 70),Z3449,Z3449⟩⟩,⟨⟨(R (R (R Z911 u66 66) u81 81) u84 84),Z4982,(R (R Z7674 u85 85) u101 101),(R (R (R Z911 u66 66) u81 81) u84 84)⟩,⟨(R u100 Z1857 100),Z5518,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2671,Z6594,Z2671,Z2671⟩,⟨Z3645,Z7082,Z3645,Z3645⟩⟩,⟨⟨(R (R Z1127 u70 70) u85 85),(R Z5096 u84 84),(R (R Z1127 u70 70) u85 85),(R (R Z1127 u70 70) u85 85)⟩,⟨(R u121 Z2112 121),Z5650,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2907,(R Z6770 u77 77),Z2907,Z2907⟩,⟨Z3837,Z7270,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z392 1),(R u69 Z4332 69),(R Z7411 u85 85),(R u1 Z392 1)⟩,⟨Z1398,Z5274,Z1398,Z1398⟩,⟨(R (R Z2320 u46 46) u61 61),Z5869,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6903 u70 70),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z663,(R u69 Z4668 69),(R Z7567 u85 85),Z663⟩,⟨Z1637,Z5403,Z1637,Z1637⟩,⟨(R (R Z2582 u54 54) u58 58),Z6362,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3505,(R Z6999 u70 70),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),Z5018,Z7727,(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨Z1879,Z5569,Z1879,Z1879⟩,⟨(R Z2714 u84 84),Z6674,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3708,(R Z7146 u101 101),Z3708,Z3708⟩⟩,⟨⟨Z1197,(R Z5125 u84 84),Z1197,Z1197⟩,⟨Z2180,Z5748,Z2180,Z2180⟩,⟨(R u57 Z2945 57),Z6796,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R u69 Z3918 69),(R Z7297 u77 77),(R u69 Z3918 69),(R u69 Z3918 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R u69 Z4124 69) u84 84),(R Z7325 u77 77),(R u1 Z39 1)⟩,⟨Z1288,(R Z5170 u84 84),Z1288,Z1288⟩,⟨Z2226,Z5786,Z2226,Z2226⟩,⟨(R u57 Z3020 57),(R Z6820 u85 85),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z517 u12 12),(R u69 Z4436 69),Z7484,(R Z517 u12 12)⟩,⟨(R Z1442 u84 84),Z5316,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2423,(R (R Z6038 u70 70) u77 77),Z2423,Z2423⟩,⟨Z3357,(R (R Z6928 u70 70) u77 77),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),Z4921,Z7594,(R u7 Z723 7)⟩,⟨(R Z1734 u36 36),Z5457,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2629,(R Z6450 u85 85),Z2629,Z2629⟩,⟨Z3564,Z7052,Z3564,Z3564⟩⟩,⟨⟨Z990,(R Z5058 u84 84),Z7768,Z990⟩,⟨(R u7 Z1981 7),Z5612,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2813 126),(R Z6732 u77 77),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3754,(R Z7203 u85 85),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z262,(R u69 Z4196 69),(R Z7349 u77 77),Z262⟩,⟨Z1340,Z5194,Z1340,Z1340⟩,⟨(R (R Z2264 u12 12) u36 36),Z5818,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3071,(R Z6850 u101 101),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z584 76),(R u69 Z4544 69),(R (R Z7506 u85 85) u101 101),(R u76 Z584 76)⟩,⟨(R u126 Z1539 126),Z5343,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2472,Z6174,Z2472,Z2472⟩,⟨Z3415,(R Z6948 u70 70),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z817 1),Z4950,(R Z7641 u85 85),(R u1 Z817 1)⟩,⟨(R u100 Z1845 100),Z5492,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2658,Z6534,Z2658,Z2658⟩,⟨Z3596,Z7069,Z3596,Z3596⟩⟩,⟨⟨Z1082,(R Z5079 u84 84),(R Z7833 u101 101),Z1082⟩,⟨(R u100 Z2068 100),Z5630,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u127 Z2856 127),Z6756,(R u127 Z2856 127),(R u127 Z2856 127)⟩,⟨Z3806,(R Z7234 u85 85),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R u69 Z4264 69),(R (R Z7384 u77 77) u101 101),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1381,Z5236,Z1381,Z1381⟩,⟨(R u100 Z2282 100),Z5845,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 Z3207 126),(R Z6890 u70 70),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z603,(R u69 Z4624 69),(R Z7525 u101 101),Z603⟩,⟨Z1580,Z5383,Z1580,Z1580⟩,⟨(R u57 Z2509 57),Z6294,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3456,(R (R Z6974 u70 70) u85 85),Z3456,Z3456⟩⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z4986,(R Z7683 u85 85),(R (R Z915 u66 66) u81 81)⟩,⟨(R u100 Z1861 100),Z5544,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2679,Z6614,Z2679,Z2679⟩,⟨Z3661,Z7097,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z1137 7),(R Z5108 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,Z5723,Z2136,Z2136⟩,⟨Z2914,(R Z6774 u77 77),Z2914,Z2914⟩,⟨Z3854,(R Z7279 u101 101),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z446,(R u69 Z4356 69),(R Z7417 u101 101),Z446⟩,⟨Z1405,Z5280,Z1405,Z1405⟩,⟨(R (R (R Z2345 u77 77) u101 101) u125 125),Z5970,(R (R (R Z2345 u77 77) u101 101) u125 125),(R (R (R Z2345 u77 77) u101 101) u125 125)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R (R Z6911 u70 70) u101 101),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R u69 Z4688 69),(R (R Z7572 u85 85) u101 101),(R (R Z678 u30 30) u46 46)⟩,⟨Z1644,Z5410,Z1644,Z1644⟩,⟨Z2589,Z6382,Z2589,Z2589⟩,⟨Z3515,(R (R Z7022 u70 70) u101 101),Z3515,Z3515⟩⟩,⟨⟨Z974,Z5026,Z7736,Z974⟩,⟨(R Z1895 u5 5),Z5579,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z2738,Z6690,Z2738,Z2738⟩,⟨Z3715,Z7165,Z3715,Z3715⟩⟩,⟨⟨Z1207,(R Z5145 u84 84),Z1207,Z1207⟩,⟨Z2187,Z5758,Z2187,Z2187⟩,⟨(R u121 Z2949 121),Z6802,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R u69 Z3966 69),(R (R Z7301 u77 77) u101 101),(R u69 Z3966 69),(R u69 Z3966 69)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u69 Z4068 69),(R (R Z7308 u77 77) u85 85),(R u1 Z6 1)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u87 87),(R Z5151 u84 84),(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,⟨Z2196,Z5768,Z2196,Z2196⟩,⟨(R u121 Z2956 121),Z6808,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z461 u12 12),(R u69 Z4384 69),Z7446,(R Z461 u12 12)⟩,⟨(R Z1417 u12 12),Z5293,(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R u126 Z2382 126),Z5990,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3323,(R (R Z6917 u70 70) u77 77),Z3323,Z3323⟩⟩,⟨⟨(R (R Z702 u70 70) u77 77),(R u69 Z4716 69),Z7581,(R (R Z702 u70 70) u77 77)⟩,⟨(R Z1656 u128 128),Z5424,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2605,(R Z6402 u85 85),Z2605,Z2605⟩,⟨Z3525,(R Z7031 u70 70),Z3525,Z3525⟩⟩,⟨⟨Z979,Z5037,Z7746,Z979⟩,⟨Z1931,Z5599,Z1931,Z1931⟩,⟨(R (R Z2766 u101 101) u125 125),(R Z6713 u70 70),(R (R Z2766 u101 101) u125 125),(R (R Z2766 u101 101) u125 125)⟩,⟨Z3729,(R Z7173 u77 77),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u69 Z4148 69) u84 84),(R Z7331 u77 77),(R u1 Z45 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5176 u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2237,Z5799,Z2237,Z2237⟩,⟨(R u57 Z3034 57),(R Z6833 u101 101),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z573 76),(R u69 Z4452 69),Z7491,(R u76 Z573 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5324,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u127 Z2433 127),(R Z6106 u77 77),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3376,(R (R Z6934 u70 70) u85 85),Z3376,Z3376⟩⟩,⟨⟨Z774,Z4932,Z7603,Z774⟩,⟨(R u100 Z1752 100),Z5471,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2640,(R Z6490 u85 85),Z2640,Z2640⟩,⟨Z3572,(R Z7057 u77 77),Z3572,Z3572⟩⟩,⟨⟨Z1032,(R Z5065 u84 84),Z7796,Z1032⟩,⟨(R u7 Z1992 7),Z5618,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2825,Z6740,Z2825,Z2825⟩,⟨Z3776,(R Z7215 u85 85),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),(R u69 Z4220 69),(R (R Z7356 u77 77) u101 101),(R Z268 u5 5)⟩,⟨Z1358,Z5201,Z1358,Z1358⟩,⟨(R u100 Z2270 100),Z5826,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R Z3095 u58 58),(R Z6872 u101 101),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u76 Z589 76),(R u69 Z4568 69),Z7513,(R u76 Z589 76)⟩,⟨(R u126 Z1546 126),Z5348,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2485,Z6202,Z2485,Z2485⟩,⟨Z3428,(R Z6957 u70 70),Z3428,Z3428⟩⟩,⟨⟨Z875,Z4959,(R Z7650 u85 85),Z875⟩,⟨(R u100 Z1850 100),Z5504,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2663,Z6554,Z2663,Z2663⟩,⟨Z3620,Z7074,Z3620,Z3620⟩⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5084 u84 84),(R Z7842 u101 101),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),Z5636,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z2887 64),Z6763,(R u64 Z2887 64),(R u64 Z2887 64)⟩,⟨Z3823,Z7246,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 Z339 7),(R u69 Z4296 69),(R Z7393 u77 77),(R u7 Z339 7)⟩,⟨Z1390,Z5242,Z1390,Z1390⟩,⟨(R u76 Z2287 76),Z5855,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3255 127),(R (R Z6895 u70 70) u101 101),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z620 u5 5),(R u69 Z4644 69),Z7542,(R Z620 u5 5)⟩,⟨Z1606,Z5394,Z1606,Z1606⟩,⟨(R u121 Z2544 121),(R Z6326 u101 101),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3472,(R Z6988 u70 70),Z3472,Z3472⟩⟩,⟨⟨Z938,Z5009,Z7695,Z938⟩,⟨(R u100 Z1866 100),Z5554,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u100 Z2695 100),Z6638,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3677,(R Z7108 u85 85),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z1146 7),(R Z5118 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5735,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z2926 u128 128),(R Z6781 u85 85),(R Z2926 u128 128),(R Z2926 u128 128)⟩,⟨Z3863,Z7287,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u69 Z4092 69),(R (R Z7314 u77 77) u101 101),(R u1 Z15 1)⟩,⟨(R u57 Z1242 57),(R Z5158 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,Z5772,Z2210,Z2210⟩,⟨(R u121 Z2963 121),Z6813,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z479 76),(R u69 Z4400 69),Z7450,(R u76 Z479 76)⟩,⟨Z1424,Z5300,Z1424,Z1424⟩,⟨(R u126 Z2390 126),(R Z6006 u101 101),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3337,(R (R Z6921 u70 70) u77 77),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z710 7),(R Z4908 u84 84),Z7587,(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z5434,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,Z6422,Z2611,Z2611⟩,⟨Z3534,(R Z7037 u77 77),Z3534,Z3534⟩⟩,⟨⟨Z983,Z5044,Z7752,Z983⟩,⟨(R (R Z1949 u46 46) u54 54),Z5603,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2771 u85 85) u101 101) u125 125),(R Z6718 u70 70),(R (R (R Z2771 u85 85) u101 101) u125 125),(R (R (R Z2771 u85 85) u101 101) u125 125)⟩,⟨Z3737,(R (R Z7182 u77 77) u101 101),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u69 Z4164 69) u84 84),(R (R (R Z7337 u77 77) u85 85) u101 101),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1326,(R Z5181 u84 84),Z1326,Z1326⟩,⟨Z2241,Z5805,Z2241,Z2241⟩,⟨(R u121 Z3048 121),Z6841,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z577 76),(R u69 Z4464 69),(R Z7495 u101 101),(R u76 Z577 76)⟩,⟨(R (R (R Z1497 u77 77) u85 85) u125 125),Z5332,(R (R (R Z1497 u77 77) u85 85) u125 125),(R (R (R Z1497 u77 77) u85 85) u125 125)⟩,⟨Z2459,Z6130,Z2459,Z2459⟩,⟨Z3384,(R Z6939 u70 70),Z3384,Z3384⟩⟩,⟨⟨(R Z784 u12 12),Z4941,(R Z7633 u85 85),(R Z784 u12 12)⟩,⟨Z1782,Z5479,Z1782,Z1782⟩,⟨Z2645,Z6506,Z2645,Z2645⟩,⟨Z3585,(R Z7061 u77 77),Z3585,Z3585⟩⟩,⟨⟨(R Z1044 u5 5),(R Z5070 u84 84),(R Z7818 u101 101),(R Z1044 u5 5)⟩,⟨(R u7 Z1997 7),Z5622,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2837,Z6747,Z2837,Z2837⟩,⟨Z3783,(R Z7221 u101 101),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),(R u69 Z4236 69),(R Z7361 u77 77),(R Z272 u5 5)⟩,⟨Z1367,Z5209,Z1367,Z1367⟩,⟨Z2274,Z5833,Z2274,Z2274⟩,⟨(R Z3119 u128 128),Z6881,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u76 Z593 76),(R u69 Z4584 69),Z7517,(R u76 Z593 76)⟩,⟨Z1555,Z5367,Z1555,Z1555⟩,⟨Z2498,Z6218,Z2498,Z2498⟩,⟨Z3445,(R Z6962 u70 70),Z3445,Z3445⟩⟩,⟨⟨Z882,Z4973,(R Z7665 u85 85),Z882⟩,⟨(R u100 Z1854 100),Z5514,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2667,Z6570,Z2667,Z2667⟩,⟨Z3641,Z7078,Z3641,Z3641⟩⟩,⟨⟨(R Z1124 u85 85),(R Z5092 u84 84),Z7849,(R Z1124 u85 85)⟩,⟨(R u57 Z2095 57),Z5645,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z2898 64),(R (R Z6767 u77 77) u85 85),(R u64 Z2898 64),(R u64 Z2898 64)⟩,⟨Z3830,Z7262,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 Z343 7),(R u69 Z4316 69),Z7398,(R u7 Z343 7)⟩,⟨Z1394,Z5268,Z1394,Z1394⟩,⟨(R (R Z2316 u46 46) u61 61),Z5863,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z6899 u70 70),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z653,Z4661,(R Z7554 u101 101),Z653⟩,⟨Z1623,Z5399,Z1623,Z1623⟩,⟨Z2570,Z6350,Z2570,Z2570⟩,⟨Z3498,(R (R Z6995 u70 70) u101 101),Z3498,Z3498⟩⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),Z5014,(R Z7719 u101 101),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87)⟩,⟨(R u100 Z1870 100),Z5564,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u100 Z2704 100),(R Z6654 u101 101),(R u100 Z2704 100),(R u100 Z2704 100)⟩,⟨Z3692,Z7128,Z3692,Z3692⟩⟩,⟨⟨Z1187,(R Z5122 u84 84),Z1187,Z1187⟩,⟨Z2171,Z5744,Z2171,Z2171⟩,⟨(R u57 Z2939 57),Z6793,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3875,(R Z7293 u77 77),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u69 Z4108 69),(R Z7322 u77 77),(R u1 Z36 1)⟩,⟨(R u121 Z1268 121),(R Z5165 u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2222,Z5781,Z2222,Z2222⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6817,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z493,(R u69 Z4416 69),(R Z7474 u101 101),Z493⟩,⟨(R u76 Z1432 76),Z5308,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2396,Z6022,Z2396,Z2396⟩,⟨Z3352,(R (R Z6925 u70 70) u77 77),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z719 7),(R Z4916 u84 84),(R Z7591 u101 101),(R u7 Z719 7)⟩,⟨Z1729,Z5438,Z1729,Z1729⟩,⟨Z2619,Z6438,Z2619,Z2619⟩,⟨Z3550,(R Z7047 u101 101),Z3550,Z3550⟩⟩,⟨⟨Z987,Z5052,Z7761,Z987⟩,⟨(R (R Z1974 u70 70) u101 101),Z5609,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨(R u126 Z2807 126),(R Z6724 u70 70),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3750,Z7199,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R u69 Z4180 69) u84 84),(R (R Z7342 u77 77) u85 85),(R Z164 u36 36)⟩,⟨Z1337,(R Z5188 u84 84),Z1337,Z1337⟩,⟨Z2248,Z5811,Z2248,Z2248⟩,⟨(R u121 Z3058 121),Z6846,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z581 76),(R u69 Z4532 69),(R Z7501 u85 85),(R u76 Z581 76)⟩,⟨(R u126 Z1533 126),Z5338,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2463,Z6154,Z2463,Z2463⟩,⟨Z3390,(R Z6944 u70 70),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z803 76),Z4945,(R (R Z7637 u85 85) u101 101),(R u76 Z803 76)⟩,⟨(R Z1790 u36 36),Z5488,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2652,Z6522,Z2652,Z2652⟩,⟨Z3593,(R Z7066 u77 77),Z3593,Z3593⟩⟩,⟨⟨Z1076,(R Z5075 u84 84),Z7828,Z1076⟩,⟨(R Z2053 u36 36),Z5627,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2851 u63 63),(R Z6752 u85 85),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3801,(R Z7230 u85 85),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),(R u69 Z4248 69),(R Z7379 u77 77),(R u7 Z314 7)⟩,⟨Z1375,Z5220,Z1375,Z1375⟩,⟨(R u76 Z2278 76),Z5841,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3204 126),(R Z6887 u70 70),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z597 76),Z4609,Z7522,(R u76 Z597 76)⟩,⟨Z1565,Z5375,Z1565,Z1565⟩,⟨(R Z2505 u128 128),(R (R Z6246 u77 77) u85 85),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3451,(R (R Z6971 u70 70) u85 85),Z3451,Z3451⟩⟩,⟨⟨(R (R Z912 u81 81) u84 84),Z4983,(R (R Z7676 u85 85) u101 101),(R (R Z912 u81 81) u84 84)⟩,⟨(R u100 Z1858 100),Z5519,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2673,Z6602,Z2673,Z2673⟩,⟨Z3647,Z7091,Z3647,Z3647⟩⟩,⟨⟨(R Z1128 u70 70),(R Z5099 u84 84),(R Z1128 u70 70),(R Z1128 u70 70)⟩,⟨(R u121 Z2115 121),Z5708,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2908,(R Z6771 u77 77),Z2908,Z2908⟩,⟨Z3839,Z7271,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z398 1),(R u69 Z4340 69),Z7412,(R u1 Z398 1)⟩,⟨Z1399,Z5275,Z1399,Z1399⟩,⟨Z2322,(R Z5954 u70 70),Z2322,Z2322⟩,⟨(R u64 (R u62 Z3276 62) 64),(R (R Z6905 u70 70) u85 85),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R u69 Z4676 69),(R Z7568 u85 85),(R (R Z675 u30 30) u46 46)⟩,⟨Z1638,Z5405,Z1638,Z1638⟩,⟨(R Z2584 u58 58),Z6370,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3506,(R Z7007 u70 70),Z3506,Z3506⟩⟩,⟨⟨Z971,Z5019,Z7728,Z971⟩,⟨Z1885,Z5570,Z1885,Z1885⟩,⟨Z2719,Z6678,Z2719,Z2719⟩,⟨Z3710,Z7147,Z3710,Z3710⟩⟩,⟨⟨Z1200,(R Z5138 u84 84),Z1200,Z1200⟩,⟨Z2183,Z5750,Z2183,Z2183⟩,⟨(R u57 Z2946 57),Z6797,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R u69 Z3922 69),(R Z7298 u77 77),(R u69 Z3922 69),(R u69 Z3922 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R u69 Z4128 69) u84 84),(R (R Z7326 u77 77) u101 101),(R u1 Z40 1)⟩,⟨Z1302,(R Z5172 u84 84),Z1302,Z1302⟩,⟨Z2228,Z5793,Z2228,Z2228⟩,⟨(R u57 Z3021 57),(R Z6822 u85 85),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z518 u12 12),(R u69 Z4440 69),Z7486,(R Z518 u12 12)⟩,⟨Z1447,Z5317,Z1447,Z1447⟩,⟨(R Z2426 u63 63),(R Z6062 u70 70),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3359,(R (R Z6930 u70 70) u77 77),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z725 7),Z4922,Z7595,(R u7 Z725 7)⟩,⟨(R Z1735 u36 36),Z5461,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2632,(R Z6462 u85 85),Z2632,Z2632⟩,⟨Z3566,(R Z7053 u77 77),Z3566,Z3566⟩⟩,⟨⟨Z992,(R Z5060 u84 84),Z7780,Z992⟩,⟨(R u7 Z1984 7),Z5613,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2815 126),Z6733,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3756,Z7204,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z263,(R u69 Z4200 69),(R Z7351 u77 77),Z263⟩,⟨Z1341,Z5195,Z1341,Z1341⟩,⟨(R (R Z2266 u12 12) u36 36),Z5819,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u64 Z3088 64),Z6856,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u76 Z585 76),(R u69 Z4548 69),(R Z7508 u85 85),(R u76 Z585 76)⟩,⟨(R u126 Z1541 126),Z5344,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u64 Z2473 64),Z6178,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3422,(R Z6950 u70 70),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z823 1),Z4952,(R Z7643 u85 85),(R u1 Z823 1)⟩,⟨(R u100 Z1846 100),Z5496,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2659,Z6538,Z2659,Z2659⟩,⟨Z3608,(R Z7070 u85 85),Z3608,Z3608⟩⟩,⟨⟨Z1088,(R Z5080 u84 84),(R Z7834 u101 101),Z1088⟩,⟨Z2070,Z5632,Z2070,Z2070⟩,⟨(R u127 Z2862 127),(R Z6758 u101 101),(R u127 Z2862 127),(R u127 Z2862 127)⟩,⟨Z3808,(R Z7236 u85 85),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 Z335 7),(R u69 Z4272 69),(R (R Z7386 u77 77) u101 101),(R u7 Z335 7)⟩,⟨Z1384,Z5237,Z1384,Z1384⟩,⟨(R u100 (R u76 Z2283 76) 100),Z5847,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u126 Z3208 126),(R Z6891 u70 70),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z605,(R u69 Z4628 69),Z7529,Z605⟩,⟨(R u127 Z1583 127),Z5384,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u57 Z2512 57),Z6306,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3458,(R (R (R Z6976 u70 70) u85 85) u101 101),Z3458,Z3458⟩⟩,⟨⟨Z917,Z4987,(R Z7685 u85 85),Z917⟩,⟨(R u100 Z1862 100),Z5545,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2681,Z6618,Z2681,Z2681⟩,⟨Z3663,Z7100,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z1139 7),(R Z5112 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2138,Z5729,Z2138,Z2138⟩,⟨Z2917,(R Z6775 u77 77),Z2917,Z2917⟩,⟨Z3858,(R Z7281 u101 101),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z450,(R u69 Z4360 69),Z7421,Z450⟩,⟨Z1407,Z5282,Z1407,Z1407⟩,⟨(R (R (R Z2346 u77 77) u101 101) u125 125),Z5974,(R (R (R Z2346 u77 77) u101 101) u125 125),(R (R (R Z2346 u77 77) u101 101) u125 125)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6912 u70 70),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z691,(R u69 Z4696 69),(R Z7573 u85 85),Z691⟩,⟨Z1646,Z5413,Z1646,Z1646⟩,⟨Z2590,Z6386,Z2590,Z2590⟩,⟨Z3517,(R (R Z7023 u70 70) u101 101),Z3517,Z3517⟩⟩,⟨⟨Z975,Z5027,Z7737,Z975⟩,⟨(R Z1897 u5 5),Z5581,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6694,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3716,Z7167,Z3716,Z3716⟩⟩,⟨⟨Z1223,(R Z5146 u84 84),Z1223,Z1223⟩,⟨Z2188,Z5759,Z2188,Z2188⟩,⟨(R u121 Z2951 121),Z6803,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R u69 Z4052 69) u84 84),(R Z7302 u77 77),(R (R u69 Z4052 69) u84 84),(R (R u69 Z4052 69) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u69 Z4072 69),(R Z7309 u77 77),(R u1 Z7 1)⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z5153 u84 84),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2198,Z5769,Z2198,Z2198⟩,⟨(R u121 Z2957 121),Z6809,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z462 u12 12),(R u69 Z4388 69),(R Z7447 u101 101),(R Z462 u12 12)⟩,⟨(R Z1420 u12 12),Z5294,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u126 Z2384 126),Z5994,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3324,(R (R Z6918 u70 70) u77 77),Z3324,Z3324⟩⟩,⟨⟨(R (R Z703 u70 70) u77 77),(R u69 Z4724 69),(R Z7582 u101 101),(R (R Z703 u70 70) u77 77)⟩,⟨(R Z1657 u128 128),Z5428,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2607,Z6406,Z2607,Z2607⟩,⟨Z3527,(R Z7032 u70 70),Z3527,Z3527⟩⟩,⟨⟨Z980,Z5038,(R Z7748 u101 101),Z980⟩,⟨Z1937,Z5600,Z1937,Z1937⟩,⟨(R (R Z2767 u85 85) u125 125),(R (R Z6715 u70 70) u77 77),(R (R Z2767 u85 85) u125 125),(R (R Z2767 u85 85) u125 125)⟩,⟨Z3732,(R Z7174 u77 77),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u69 Z4152 69) u84 84),(R (R Z7332 u77 77) u85 85),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5178 u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2238,Z5800,Z2238,Z2238⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6835,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u76 Z574 76),(R u69 Z4456 69),Z7492,(R u76 Z574 76)⟩,⟨Z1474,Z5325,Z1474,Z1474⟩,⟨(R u127 Z2439 127),Z6110,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3378,(R Z6936 u70 70),Z3378,Z3378⟩⟩,⟨⟨(R Z779 u12 12),Z4935,Z7616,(R Z779 u12 12)⟩,⟨Z1755,Z5474,Z1755,Z1755⟩,⟨Z2642,Z6494,Z2642,Z2642⟩,⟨Z3574,(R Z7058 u77 77),Z3574,Z3574⟩⟩,⟨⟨Z1034,(R Z5066 u84 84),(R Z7805 u101 101),Z1034⟩,⟨(R u7 Z1993 7),Z5619,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2826,(R Z6742 u101 101),Z2826,Z2826⟩,⟨Z3778,Z7216,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),(R u69 Z4224 69),(R Z7357 u77 77),(R Z269 u5 5)⟩,⟨Z1363,Z5202,Z1363,Z1363⟩,⟨Z2271,Z5829,Z2271,Z2271⟩,⟨Z3106,Z6876,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z590 76),(R u69 Z4572 69),Z7514,(R u76 Z590 76)⟩,⟨Z1547,Z5349,Z1547,Z1547⟩,⟨Z2487,Z6206,Z2487,Z2487⟩,⟨Z3430,(R (R Z6959 u70 70) u85 85),Z3430,Z3430⟩⟩,⟨⟨Z876,Z4964,(R (R Z7654 u85 85) u101 101),Z876⟩,⟨(R u100 Z1851 100),Z5506,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2664,Z6558,Z2664,Z2664⟩,⟨Z3632,Z7075,Z3632,Z3632⟩⟩,⟨⟨Z1113,(R Z5085 u84 84),Z7844,Z1113⟩,⟨(R u57 Z2089 57),Z5640,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2888,(R Z6764 u77 77),Z2888,Z2888⟩,⟨Z3824,(R Z7251 u101 101),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 Z340 7),(R u69 Z4300 69),(R Z7394 u77 77),(R u7 Z340 7)⟩,⟨Z1391,Z5244,Z1391,Z1391⟩,⟨(R u100 (R u76 Z2288 76) 100),Z5857,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u127 Z3256 127),(R Z6896 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z621 u5 5),(R u69 Z4652 69),Z7547,(R Z621 u5 5)⟩,⟨Z1612,Z5395,Z1612,Z1612⟩,⟨(R (R Z2556 u81 81) u97 97),Z6334,(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,⟨Z3475,(R Z6990 u70 70),Z3475,Z3475⟩⟩,⟨⟨Z940,Z5010,Z7696,Z940⟩,⟨(R u100 Z1867 100),Z5556,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 Z2698 100),Z6642,(R u100 Z2698 100),(R u100 Z2698 100)⟩,⟨Z3689,(R Z7109 u85 85),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z1148 7),(R Z5119 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2160 u58 58),Z5736,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z2928 u128 128),Z6782,(R Z2928 u128 128),(R Z2928 u128 128)⟩,⟨Z3864,Z7288,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u69 Z4096 69),(R Z7318 u77 77),(R u1 Z16 1)⟩,⟨(R u57 Z1244 57),(R Z5160 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2211,Z5776,Z2211,Z2211⟩,⟨(R (R u121 Z2964 121) u125 125),Z6814,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z482 76),(R u69 Z4404 69),Z7451,(R u76 Z482 76)⟩,⟨(R u76 Z1426 76),Z5301,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2391 126),Z6010,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3339,(R (R Z6922 u70 70) u77 77),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z713 7),(R Z4910 u84 84),Z7588,(R u7 Z713 7)⟩,⟨(R u1 Z1669 1),Z5435,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2612,(R Z6426 u101 101),Z2612,Z2612⟩,⟨Z3545,Z7039,Z3545,Z3545⟩⟩,⟨⟨Z984,Z5045,Z7753,Z984⟩,⟨(R Z1971 u101 101),Z5605,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R u126 Z2800 126),(R (R Z6719 u70 70) u85 85),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3738,(R Z7184 u77 77),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z141,(R (R u69 Z4168 69) u84 84),(R (R Z7338 u77 77) u85 85),Z141⟩,⟨Z1328,(R Z5184 u84 84),Z1328,Z1328⟩,⟨Z2242,Z5807,Z2242,Z2242⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6842 u101 101),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u76 Z578 76),(R u69 Z4516 69),Z7496,(R u76 Z578 76)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u125 125),Z5333,(R (R (R Z1498 u77 77) u85 85) u125 125),(R (R (R Z1498 u77 77) u85 85) u125 125)⟩,⟨(R u64 Z2460 64),Z6138,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3385,(R (R Z6940 u70 70) u101 101),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z796 76),Z4942,(R Z7634 u85 85),(R u76 Z796 76)⟩,⟨(R Z1787 u36 36),Z5481,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2646,(R Z6510 u101 101),Z2646,Z2646⟩,⟨Z3586,(R (R Z7062 u77 77) u101 101),Z3586,Z3586⟩⟩,⟨⟨(R Z1046 u5 5),(R Z5071 u84 84),(R Z7820 u101 101),(R Z1046 u5 5)⟩,⟨Z2030,Z5623,Z2030,Z2030⟩,⟨Z2838,(R Z6748 u77 77),Z2838,Z2838⟩,⟨Z3784,Z7225,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),(R u69 Z4240 69),(R (R Z7364 u77 77) u101 101),(R u7 Z304 7)⟩,⟨Z1369,Z5215,Z1369,Z1369⟩,⟨(R u76 Z2275 76),Z5835,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3120 u128 128),(R Z6884 u70 70),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z594 76),(R u69 Z4596 69),Z7518,(R u76 Z594 76)⟩,⟨Z1556,Z5370,Z1556,Z1556⟩,⟨(R Z2501 u128 128),Z6222,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3446,(R Z6964 u70 70),Z3446,Z3446⟩⟩,⟨⟨Z887,Z4977,(R Z7671 u85 85),Z887⟩,⟨(R u100 Z1855 100),Z5515,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2668,Z6574,Z2668,Z2668⟩,⟨Z3642,Z7080,Z3642,Z3642⟩⟩,⟨⟨(R (R Z1125 u70 70) u85 85),(R Z5093 u84 84),Z7851,(R (R Z1125 u70 70) u85 85)⟩,⟨(R u57 Z2100 57),Z5647,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2901 u54 54),(R Z6768 u77 77),(R Z2901 u54 54),(R Z2901 u54 54)⟩,⟨Z3833,(R Z7266 u101 101),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 Z344 7),(R u69 Z4320 69),(R Z7399 u85 85),(R u7 Z344 7)⟩,⟨Z1395,Z5270,Z1395,Z1395⟩,⟨(R (R Z2318 u46 46) u61 61),Z5864,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z6900 u70 70),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z654,(R u69 Z4664 69),Z7557,Z654⟩,⟨Z1633,Z5400,Z1633,Z1633⟩,⟨Z2576,(R Z6354 u85 85),Z2576,Z2576⟩,⟨Z3500,(R Z6996 u70 70),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),Z5016,(R Z7721 u101 101),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨Z1874,Z5566,Z1874,Z1874⟩,⟨(R u100 Z2706 100),(R Z6658 u101 101),(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3696,Z7133,Z3696,Z3696⟩⟩,⟨⟨Z1193,(R Z5123 u84 84),Z1193,Z1193⟩,⟨Z2175,Z5745,Z2175,Z2175⟩,⟨(R u57 Z2940 57),(R Z6794 u85 85),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3881,(R Z7294 u77 77),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u69 Z4112 69),(R Z7323 u77 77),(R u1 Z37 1)⟩,⟨(R u121 Z1274 121),(R Z5166 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2224,Z5783,Z2224,Z2224⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6818 u85 85),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z514 u12 12),(R u69 Z4428 69),(R Z7477 u101 101),(R Z514 u12 12)⟩,⟨(R u76 Z1436 76),Z5310,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2401,Z6026,Z2401,Z2401⟩,⟨Z3353,(R (R (R Z6926 u70 70) u77 77) u101 101),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),(R Z4918 u84 84),Z7592,(R u7 Z720 7)⟩,⟨Z1730,Z5440,Z1730,Z1730⟩,⟨Z2620,Z6442,Z2620,Z2620⟩,⟨Z3551,Z7049,Z3551,Z3551⟩⟩,⟨⟨Z988,Z5054,Z7764,Z988⟩,⟨(R (R Z1975 u70 70) u101 101),Z5610,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨(R u126 Z2809 126),(R Z6729 u70 70),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3752,Z7200,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R u69 Z4184 69) u84 84),(R Z7343 u77 77),(R (R Z165 u12 12) u36 36)⟩,⟨Z1338,(R Z5190 u84 84),Z1338,Z1338⟩,⟨Z2254,Z5812,Z2254,Z2254⟩,⟨(R u121 Z3059 121),Z6847,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z582 76),(R u69 Z4536 69),(R Z7502 u85 85),(R u76 Z582 76)⟩,⟨(R u126 Z1535 126),Z5341,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u64 Z2464 64),Z6158,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3408,(R Z6946 u70 70),Z3408,Z3408⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z4946,(R Z7638 u85 85),(R (R Z808 u72 72) u79 79)⟩,⟨(R u100 Z1799 100),Z5490,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2655,Z6526,Z2655,Z2655⟩,⟨Z3594,(R Z7067 u77 77),Z3594,Z3594⟩⟩,⟨⟨Z1077,(R Z5077 u84 84),Z7830,Z1077⟩,⟨(R Z2055 u36 36),Z5628,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2852,Z6753,Z2852,Z2852⟩,⟨Z3803,(R (R Z7232 u85 85) u101 101),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),(R u69 Z4256 69),(R Z7381 u77 77),(R u7 Z315 7)⟩,⟨Z1378,Z5228,Z1378,Z1378⟩,⟨(R u100 Z2279 100),Z5843,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 Z3205 126),(R Z6888 u70 70),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z598 76),(R u69 Z4612 69),Z7523,(R u76 Z598 76)⟩,⟨(R Z1578 u63 63),Z5379,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2506 u128 128),(R Z6254 u77 77),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3454,(R (R Z6972 u70 70) u85 85),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z913 u66 66) u81 81) u84 84),Z4984,(R Z7680 u85 85),(R (R (R Z913 u66 66) u81 81) u84 84)⟩,⟨(R u100 Z1859 100),Z5539,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2675,(R Z6606 u101 101),Z2675,Z2675⟩,⟨Z3649,(R Z7095 u85 85),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z1132 7),(R Z5100 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),Z5714,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2910,(R Z6772 u77 77),Z2910,Z2910⟩,⟨Z3840,Z7276,Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z410,(R u69 Z4344 69),Z7413,Z410⟩,⟨Z1401,Z5278,Z1401,Z1401⟩,⟨(R (R Z2342 u101 101) u125 125),Z5958,(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6906 u70 70),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R u69 Z4680 69),(R Z7569 u85 85),(R (R Z676 u30 30) u46 46)⟩,⟨Z1640,Z5406,Z1640,Z1640⟩,⟨(R (R Z2585 u54 54) u58 58),Z6374,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3509,(R Z7014 u70 70),Z3509,Z3509⟩⟩,⟨⟨Z972,Z5021,Z7732,Z972⟩,⟨(R Z1893 u5 5),Z5574,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2731,Z6682,Z2731,Z2731⟩,⟨Z3712,Z7156,Z3712,Z3712⟩⟩,⟨⟨Z1203,(R Z5141 u84 84),Z1203,Z1203⟩,⟨Z2185,Z5754,Z2185,Z2185⟩,⟨(R u57 Z2947 57),Z6799,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R u69 Z3942 69),(R Z7299 u77 77),(R u69 Z3942 69),(R u69 Z3942 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R u69 Z4132 69) u84 84),(R Z7327 u77 77),(R u1 Z41 1)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5173 u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2232,Z5794,Z2232,Z2232⟩,⟨(R u57 Z3022 57),Z6829,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z519,Z4441,Z7488,Z519⟩,⟨Z1461,Z5318,Z1461,Z1461⟩,⟨(R Z2427 u63 63),(R Z6070 u70 70),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3372,(R (R Z6931 u70 70) u77 77),Z3372,Z3372⟩⟩,⟨⟨Z758,Z4926,Z7596,Z758⟩,⟨(R Z1736 u36 36),Z5462,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2634,(R Z6466 u85 85),Z2634,Z2634⟩,⟨Z3568,(R Z7054 u77 77),Z3568,Z3568⟩⟩,⟨⟨Z994,(R Z5062 u84 84),(R Z7783 u101 101),Z994⟩,⟨(R u7 Z1986 7),Z5614,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2816 126),Z6735,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3757,Z7207,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z265,(R u69 Z4204 69),(R Z7352 u77 77),Z265⟩,⟨Z1346,Z5197,Z1346,Z1346⟩,⟨(R (R Z2267 u12 12) u36 36),Z5820,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u64 Z3089 64),(R Z6863 u101 101),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u76 Z586 76),(R u69 Z4556 69),(R Z7510 u85 85),(R u76 Z586 76)⟩,⟨(R u126 Z1542 126),Z5345,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2481,Z6182,Z2481,Z2481⟩,⟨Z3424,(R (R Z6953 u70 70) u101 101),Z3424,Z3424⟩⟩,⟨⟨Z833,Z4953,(R Z7645 u85 85),Z833⟩,⟨(R u100 Z1847 100),Z5497,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2660,Z6542,Z2660,Z2660⟩,⟨Z3609,Z7071,Z3609,Z3609⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5081 u84 84),(R Z7835 u101 101),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u100 Z2073 100),Z5633,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R Z2874 u87 87) u103 103),Z6759,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,⟨Z3809,(R Z7237 u85 85),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 Z336 7),(R u69 Z4284 69),(R Z7390 u77 77),(R u7 Z336 7)⟩,⟨Z1386,Z5238,Z1386,Z1386⟩,⟨(R u76 Z2284 76),Z5848,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3209 126),(R Z6892 u70 70),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z606,(R u69 Z4632 69),Z7530,Z606⟩,⟨(R u127 Z1586 127),Z5385,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u57 Z2518 57),Z6310,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3469,(R (R Z6978 u70 70) u85 85),Z3469,Z3469⟩⟩,⟨⟨Z919,Z4988,(R Z7687 u85 85),Z919⟩,⟨(R u100 Z1863 100),Z5548,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2684,Z6622,Z2684,Z2684⟩,⟨Z3665,(R Z7101 u101 101),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z1141 7),(R Z5113 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,Z5730,Z2145,Z2145⟩,⟨Z2920,(R Z6777 u77 77),Z2920,Z2920⟩,⟨Z3859,(R Z7282 u101 101),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z457,(R u69 Z4364 69),(R Z7432 u85 85),Z457⟩,⟨Z1409,Z5283,Z1409,Z1409⟩,⟨(R (R (R Z2347 u77 77) u101 101) u125 125),Z5978,(R (R (R Z2347 u77 77) u101 101) u125 125),(R (R (R Z2347 u77 77) u101 101) u125 125)⟩,⟨Z3317,(R Z6913 u70 70),Z3317,Z3317⟩⟩,⟨⟨(R (R Z699 u70 70) u77 77),(R u69 Z4700 69),(R Z7576 u85 85),(R (R Z699 u70 70) u77 77)⟩,⟨Z1649,Z5415,Z1649,Z1649⟩,⟨Z2596,Z6390,Z2596,Z2596⟩,⟨Z3519,(R (R Z7024 u70 70) u101 101),Z3519,Z3519⟩⟩,⟨⟨Z976,Z5029,Z7739,Z976⟩,⟨Z1924,Z5582,Z1924,Z1924⟩,⟨(R (R Z2741 u54 54) u61 61),Z6698,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3719,Z7168,Z3719,Z3719⟩⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z5148 u84 84),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2189,Z5761,Z2189,Z2189⟩,⟨(R u121 Z2952 121),Z6804,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R u69 Z4056 69),(R Z7303 u77 77),(R u69 Z4056 69),(R u69 Z4056 69)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37596 ok37596)
