import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s32592 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10201464856) (lf 101160036270106) (lf 57349)) (node (lf 7449468967) (lf 9150611967044938924060) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192783) (lf 981896876469731404) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859763) (lf 6789149491433807593480) (lf 1859763) (lf 1859763))) (node (node (lf 83418980840614172431630340) (lf 128655343566906) (lf 7674674288259443916838) (lf 83418980840614172431630340)) (node (lf 11511056563710617616408) (lf 9150422829054728552500) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 66526426882121) (lf 9150639028225121796196) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293449) (lf 855765297221763084) (lf 3293449) (lf 3293449))) (node (node (lf 10404369013426501148690) (lf 8486204919017992585240) (lf 1044936275599753272) (lf 10404369013426501148690)) (node (lf 4362543153) (lf 9150539923744552026166) (lf 4362543153) (lf 4362543153)) (node (lf 1013431976714698912) (lf 134701180600356) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424565) (lf 891817184522125324) (lf 3424565) (lf 3424565))) (node (node (lf 10847144907794593103878) (lf 8265105198911463276568) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259986953) (lf 8265096213702441074752) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835916005) (lf 1103512766159634536) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440987) (lf 855766396733440022) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630618117) (lf 100067101294636) (lf 747685504979615776) (lf 4630618117)) (node (lf 12550840499) (lf 7822284272944942678060) (lf 12550840499) (lf 12550840499)) (node (lf 5839167571) (lf 9150548947436481200212) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 1071931485487185928) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517546408279781031942) (lf 119860189937736) (lf 96761989693482) (lf 84023517546408279781031942)) (node (lf 16711622837) (lf 9150485879449511854132) (lf 16711622837) (lf 16711622837)) (node (lf 103972048137830297449857048) (lf 1103496267042521096) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3195157) (lf 90162369609740) (lf 3195157) (lf 3195157))) (node (node (lf 990895282853224596) (lf 6715425574329711493144) (lf 8560289157077627813956) (lf 990895282853224596)) (node (lf 869298094524989600) (lf 9150639002936354357302) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1603338648727339076) (lf 1103496269055787046) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244351) (lf 675621313871790100) (lf 3244351) (lf 3244351))) (node (node (lf 11879620745) (lf 9150620972045170425880) (lf 11879620745) (lf 11879620745)) (node (lf 110514274869385) (lf 8634085138372831739968) (lf 110514274869385) (lf 110514274869385)) (node (lf 1630363545428901930) (lf 5534689829625983565832) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506533) (lf 7010510428015306260502) (lf 3506533) (lf 3506533)))) (node (node (node (lf 42333143965709) (lf 102266661453876) (lf 90165859401764) (lf 42333143965709)) (node (lf 31339772796967) (lf 954857686519414828) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 981902374027870294) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905708437688) (lf 8781478916191355863048) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 48929945346057) (lf 123159664394326) (lf 130849266401322) (lf 48929945346057)) (node (lf 12617998514) (lf 9150593965840568942644) (lf 12617998514) (lf 12617998514)) (node (lf 15101305045) (lf 134705744510988) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 87966836064268) (lf 3440925) (lf 3440925))) (node (node (lf 53330676293661) (lf 837753101091291160) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840344261) (lf 9150503897146556252218) (lf 125907840344261) (lf 125907840344261)) (node (lf 56631493189671) (lf 1103496269726875696) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457353) (lf 7305631310497920057364) (lf 3457353) (lf 3457353))) (node (node (lf 32438747504683) (lf 819740901605031964) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979623499) (lf 7896161336625625464904) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856897103) (lf 675614716802023432) (lf 62129856897103) (lf 62129856897103)) (node (lf 3359091) (lf 792721498568917018) (lf 3359091) (lf 3359091)))) (node (node (node (lf 5435957257) (lf 116560447045686) (lf 891802892078989348) (lf 5435957257)) (node (lf 9076653869361651925158) (lf 9150620983040286703660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631495) (lf 1026940569324912730) (lf 122609976631495) (lf 122609976631495)) (node (lf 991297) (lf 936823494653067272) (lf 991297) (lf 991297))) (node (node (lf 101715094462601) (lf 15301738596) (lf 855785090176237624) (lf 101715094462601)) (node (lf 34638576148527) (lf 8043645207327418089526) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 1103478675795738646) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 5905924108) (lf 3162411) (lf 3162411))) (node (node (lf 2617548835) (lf 8633977029991542095896) (lf 2617548835) (lf 2617548835)) (node (lf 127008023060679) (lf 1116994970223247418) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076843046387410583718) (lf 1103496271069052996) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391829) (lf 7010555462912068419604) (lf 3391829) (lf 3391829))) (node (node (lf 1351106279510409228) (lf 918820093407363100) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 120960239378628) (lf 9150566955237920948296) (lf 120960239378628) (lf 120960239378628)) (node (lf 13577312605488242360368) (lf 6493974564656153624584) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 16643981319) (lf 91265370996762) (lf 16643981319) (lf 16643981319))))) (node (node (node (node (lf 155655) (lf 100066027552796) (lf 891817184522125338) (lf 155655)) (node (lf 62126769446957) (lf 7084360466799689891884) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192777) (lf 1026932872743518284) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007269) (lf 747672309900558344) (lf 2007269) (lf 2007269))) (node (node (lf 117110136348821) (lf 112163071557696) (lf 8781478932684030279718) (lf 117110136348821)) (node (lf 12416639157) (lf 7896071253637961613364) (lf 12416639157) (lf 12416639157)) (node (lf 66526963769429) (lf 134699301306376) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244301) (lf 936830091722391564) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 6715389545532692463640) (lf 7674737351848366751806) (lf 15944730714125)) (node (lf 106115691421857) (lf 9150548930943806783542) (lf 106115691421857) (lf 106115691421857)) (node (lf 6913040483) (lf 1103490771363348516) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 108857557303308) (lf 3359031) (lf 3359031))) (node (node (lf 15436529831) (lf 963853890657894424) (lf 15436529831) (lf 15436529831)) (node (lf 57730333745221) (lf 9150539929242110165056) (lf 57730333745221) (lf 57730333745221)) (node (lf 16712016103) (lf 738665108095467528) (lf 16712016103) (lf 16712016103)) (node (lf 3162463) (lf 6051252714582900473878) (lf 3162463) (lf 3162463)))) (node (node (node (lf 188423) (lf 112161729380396) (lf 7305766425083811184672) (lf 188423)) (node (lf 31339638464533) (lf 8633941012189639344172) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107586579) (lf 8412724220483030745172) (lf 6107586579) (lf 6107586579)) (node (lf 2023607) (lf 7305703361494888349704) (lf 2023607) (lf 2023607))) (node (node (lf 117659959230615) (lf 136352864600136) (lf 855785088431357994) (lf 117659959230615)) (node (lf 16711622809) (lf 8265096207105371308084) (lf 16711622809) (lf 16711622809)) (node (lf 1558297154224275482) (lf 1103512759717183496) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227927) (lf 101158828064780) (lf 3227927) (lf 3227927))) (node (node (lf 6375612447) (lf 8412526029114077249560) (lf 1044943972181147718) (lf 6375612447)) (node (lf 5033746499) (lf 864793390553235514) (lf 5033746499) (lf 5033746499)) (node (lf 130307766132933) (lf 1103512761730449446) (lf 130307766132933) (lf 130307766132933)) (node (lf 3547567) (lf 792714901499101204) (lf 3547567) (lf 3547567))) (node (node (lf 15637717129) (lf 6641602571436743295004) (lf 15637717129) (lf 15637717129)) (node (lf 128107132035269) (lf 1026926275673751616) (lf 128107132035269) (lf 128107132035269)) (node (lf 15973843179) (lf 6789068426640514777096) (lf 15973843179) (lf 15973843179)) (node (lf 3457383) (lf 82469278007318) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9887797112474236461060) (lf 116560312827956) (lf 7010555471708161441828) (lf 9887797112474236461060)) (node (lf 34638307581975) (lf 8634040091381441675308) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098995421161226388) (lf 1008923971792142422) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007261) (lf 855758701897170952) (lf 2007261) (lf 2007261))) (node (node (lf 48929945329673) (lf 136353804124246) (lf 8781478938181588418608) (lf 48929945329673)) (node (lf 12685107373) (lf 1035926877858742324) (lf 12685107373) (lf 12685107373)) (node (lf 14832803997) (lf 1103473178103300116) (lf 14832803997) (lf 14832803997)) (node (lf 3178785) (lf 891802890870751244) (lf 3178785) (lf 3178785))) (node (node (lf 87046201075363972919820304) (lf 7896071238244798824472) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 116561924391109) (lf 9150539925943575281722) (lf 116561924391109) (lf 116561924391109)) (node (lf 128108608643271) (lf 1103486374658949176) (lf 128108608643271) (lf 128108608643271)) (node (lf 3244363) (lf 738671705568083988) (lf 3244363) (lf 3244363))) (node (node (lf 58827831861283) (lf 8264979100320919928860) (lf 58827831861283) (lf 58827831861283)) (node (lf 12175328519692063703115) (lf 8634031099575349706824) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16040943847) (lf 747672307484540936) (lf 16040943847) (lf 16040943847)) (node (lf 3506547) (lf 87965896540186) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1543675923) (lf 128655075131446) (lf 1071946878650351652) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 7084369478396991160372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917328870719638) (lf 9150639022727563657306) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162371) (lf 936823495189987336) (lf 3162371) (lf 3162371))) (node (node (lf 101715631349897) (lf 136354877866086) (lf 7674728341350577111096) (lf 101715631349897)) (node (lf 11732417495893667069982) (lf 864791191529979958) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332689952801) (lf 1103509462121775126) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309867) (lf 855780690384781324) (lf 3309867) (lf 3309867))) (node (node (lf 55528894275619) (lf 8265060162915189489688) (lf 55528894275619) (lf 55528894275619)) (node (lf 126458200129735) (lf 8043681241621995257920) (lf 126458200129735) (lf 126458200129735)) (node (lf 62129454243941) (lf 1103496271203270726) (lf 62129454243941) (lf 62129454243941)) (node (lf 3539285) (lf 828743700263141396) (lf 3539285) (lf 3539285))) (node (node (lf 129754184655012) (lf 9150539909450900865052) (lf 129754184655012) (lf 129754184655012)) (node (lf 1062970472298815684) (lf 9150593976835685220424) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 811091) (lf 720650712136286216) (lf 811091) (lf 811091)) (node (lf 100065759117336) (lf 108856349114394) (lf 100065759117336) (lf 100065759117336))))) (node (node (node (node (lf 548899) (lf 116558702215196) (lf 1044942872669356058) (lf 548899)) (node (lf 11216124835161333661712) (lf 9150395803058917769260) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 101553901350691461298454544) (lf 9150639015030982262860) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147495) (lf 8781397851398063046664) (lf 8121147495) (lf 8121147495))) (node (node (lf 116560313417877) (lf 123158187999296) (lf 7674737338654227218470) (lf 116560313417877)) (node (lf 106115288719513) (lf 8486367063997741006900) (lf 106115288719513) (lf 106115288719513)) (node (lf 66526426865689) (lf 1103472077786349576) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162383) (lf 1071938082556772364) (lf 3162383) (lf 3162383))) (node (node (lf 1279038238836817932) (lf 7822194189957278826520) (lf 1044939574134636606) (lf 1279038238836817932)) (node (lf 106115557171377) (lf 1008906379606097974) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 1103509463061299236) (lf 15504023779) (lf 15504023779)) (node (lf 3309881) (lf 130849266401292) (lf 3309881) (lf 3309881))) (node (node (lf 15637733541) (lf 9150566928849641881624) (lf 15637733541) (lf 15637733541)) (node (lf 48933703852041) (lf 8265123235300205346880) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241481) (lf 828737101985054728) (lf 15638241481) (lf 15638241481)) (node (lf 3318163) (lf 7010483406417541988374) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9739988966106397196292) (lf 123156845821996) (lf 747687700915863588) (lf 9739988966106397196292)) (node (lf 1387137825643986964) (lf 7896107278036934131756) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1744981) (lf 8486529211176512684116) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 8781442887394336833544) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768341) (lf 13691125836) (lf 1044936275599491114) (lf 18143619768341)) (node (lf 34638576050203) (lf 8265105214304626065460) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060556427474) (lf 16442015756) (lf 122060556427474) (lf 122060556427474)) (node (lf 3522841) (lf 4966268940) (lf 3522841) (lf 3522841))) (node (node (lf 4228112407) (lf 7379517368183718068248) (lf 1071984262045827160) (lf 4228112407)) (node (lf 55530505183301) (lf 8043681238323460374586) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003056068993060733092) (lf 134703462531114) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342661) (lf 81368826724372) (lf 3342661) (lf 3342661))) (node (node (lf 15637880969) (lf 7896017197248293535772) (lf 15637880969) (lf 15637880969)) (node (lf 936859236700815496) (lf 1053947873438023744) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726093) (lf 5903633718300100444168) (lf 15906726093) (lf 15906726093)) (node (lf 3441003) (lf 828744799774769174) (lf 3441003) (lf 3441003)))) (node (node (node (lf 647215) (lf 125356405981236) (lf 8781442902787499622436) (lf 647215)) (node (lf 93696104730988573316399126) (lf 9150566939844758159404) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232775721031) (lf 1035945569556414550) (lf 52232775721031) (lf 52232775721031)) (node (lf 1810621) (lf 882780299661443080) (lf 1810621) (lf 1810621))) (node (node (lf 48932092846089) (lf 128657491050586) (lf 882802289893998640) (lf 48932092846089)) (node (lf 12953559197) (lf 1116991671688364084) (lf 12953559197) (lf 12953559197)) (node (lf 105784551419033653416149022) (lf 1103486372243030036) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195173) (lf 91262283989004) (lf 3195173) (lf 3195173))) (node (node (lf 123705863938201) (lf 8486367048604578218008) (lf 123705863938201) (lf 123705863938201)) (node (lf 1630279) (lf 981886980865081402) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 1103496270263746616) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490125) (lf 747678904822841364) (lf 3490125) (lf 3490125))) (node (node (lf 1417261) (lf 7896071240443822080028) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 8265105225299742343240) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913457) (lf 855758700152045576) (lf 62129856913457) (lf 62129856913457)) (node (lf 3408249) (lf 828752495148040218) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1220629) (lf 109963645616186) (lf 91264431505446) (lf 1220629)) (node (lf 66524279136309) (lf 7896026217641687826484) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798001593970114710) (lf 9150612004428334268512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3252619) (lf 675621309442588684) (lf 3252619) (lf 3252619))) (node (node (lf 828746454143238280) (lf 6346382606463792283672) (lf 891813887195267128) (lf 828746454143238280)) (node (lf 12953575607) (lf 900819988549009462) (lf 12953575607) (lf 12953575607)) (node (lf 6510223393) (lf 1103472079396962336) (lf 6510223393) (lf 6510223393)) (node (lf 3522861) (lf 1071953475719790604) (lf 3522861) (lf 3522861))) (node (node (lf 10773348923200854310916) (lf 7896161310237346398232) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964805) (lf 8633977051981774651456) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129454243913) (lf 134705744511050) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490135) (lf 891794095046443028) (lf 3490135) (lf 3490135))) (node (node (lf 3288719403) (lf 8634040082585348653084) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 1035937872975020104) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 7010501413119470108680) (lf 2023669) (lf 2023669)) (node (lf 112160387203096) (lf 130849266024474) (lf 112160387203096) (lf 112160387203096))))) (node (node (node (node (lf 2483101701) (lf 128653330300956) (lf 127550328864794) (lf 2483101701)) (node (lf 3691421747) (lf 819749697698054188) (lf 3691421747) (lf 3691421747)) (node (lf 14027423944) (lf 8412679184486756958292) (lf 14027423944) (lf 14027423944)) (node (lf 7986798647) (lf 891787497708011528) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447000599) (lf 12885819456) (lf 1071947978161979430) (lf 47832447000599)) (node (lf 136901614297241) (lf 7822320306140008218676) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526426767385) (lf 1103486371437723656) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293455) (lf 792716001010696204) (lf 3293455) (lf 3293455))) (node (node (lf 120957017759892) (lf 8486276976612030644248) (lf 1044942872669405252) (lf 120957017759892)) (node (lf 869299194305118384) (lf 9150611981338590085174) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 1103483074916057126) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 6789077440436839301140) (lf 3473723) (lf 3473723))) (node (node (lf 12416508041) (lf 8634103130781108699160) (lf 12416508041) (lf 12416508041)) (node (lf 99135754491495030974873608) (lf 981890279399964736) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 61030076604459) (lf 74771756843016) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375461) (lf 6493992586751244533782) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9740205143287027277830) (lf 11543642156) (lf 828752495148089380) (lf 9740205143287027277830)) (node (lf 9002857885867424759972) (lf 918828889500385324) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1531272257522515988) (lf 9150621005030519259220) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8120901689) (lf 7674674271766769500168) (lf 8120901689) (lf 8120901689))) (node (node (lf 18143619768329) (lf 125358553464916) (lf 1071965570347876394) (lf 18143619768329)) (node (lf 1414162721943142426) (lf 9150548929844295155764) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305051) (lf 134703328296972) (lf 15101305051) (lf 15101305051)) (node (lf 3277083) (lf 828750296124751884) (lf 3277083) (lf 3277083))) (node (node (lf 35736342749213) (lf 9150404799263056248856) (lf 35736342749213) (lf 35736342749213)) (node (lf 97926090784102505085681668) (lf 8633977048683239768122) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273482279) (lf 134706147213354) (lf 57731273482279) (lf 57731273482279)) (node (lf 3260743) (lf 720657307058569236) (lf 3260743) (lf 3260743))) (node (node (lf 1044936279761125512) (lf 6863008536317934354460) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1044949476249731208) (lf 8265060189303468556360) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906480301) (lf 6493929528659879837704) (lf 15906480301) (lf 15906480301)) (node (lf 3285391) (lf 891795195497594902) (lf 3285391) (lf 3285391)))) (node (node (node (lf 3288473613) (lf 136351522422836) (lf 828752497295687716) (lf 3288473613)) (node (lf 101717107859607) (lf 1026915280557473836) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 1117010363386036310) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16510730430) (lf 891787498916200456) (lf 16510730430) (lf 16510730430))) (node (node (lf 84122774184073) (lf 128657893703776) (lf 1044931877553242160) (lf 84122774184073)) (node (lf 7084401006900703232156) (lf 7379562420672666271798) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101321435) (lf 134700107235348) (lf 15101321435) (lf 15101321435)) (node (lf 3227943) (lf 101158828195852) (lf 3227943) (lf 3227943))) (node (node (lf 123156108116120) (lf 7822320290746845429784) (lf 123156108116120) (lf 123156108116120)) (node (lf 98530627489893313900199942) (lf 8486529196882861523002) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805189808295) (lf 1103512762938409016) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260753) (lf 828743699055067156) (lf 3260753) (lf 3260753))) (node (node (lf 26941055082509) (lf 864776897878818844) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495237412451287052) (lf 9150548940839411433544) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584161873) (lf 1044909887320178696) (lf 7584161873) (lf 7584161873)) (node (lf 3187075) (lf 91262283989018) (lf 3187075) (lf 3187075)))) (node (node (node (lf 29139004465157) (lf 119859250413626) (lf 7010591501604692099110) (lf 29139004465157)) (node (lf 35737953542169) (lf 8486322028001467220020) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106603545) (lf 1117015860944175200) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178761) (lf 747678904554258444) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 7822122132363240767512) (lf 1044936275599638584) (lf 50031738740763)) (node (lf 35738356228129) (lf 7896161326730020814902) (lf 35738356228129) (lf 35738356228129)) (node (lf 123710025113761) (lf 1103489671583268896) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260721) (lf 101160036270092) (lf 3260721) (lf 3260721))) (node (node (lf 125906229502117) (lf 8486457120597125791768) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874311) (lf 918839884616663104) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738633) (lf 134705073340504) (lf 66527500738633) (lf 66527500738633)) (node (lf 3293529) (lf 1044916484390453268) (lf 3293529) (lf 3293529))) (node (node (lf 3154468903) (lf 981870488190664732) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 1117002666804641864) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 8191093033839028895752) (lf 2023651) (lf 2023651)) (node (lf 1008889885857349639) (lf 96762929217562) (lf 1008889885857349639) (lf 1008889885857349639)))))) (node (node (node (node (node (lf 155653) (lf 136349643374616) (lf 936849882931986458) (lf 155653)) (node (lf 7449600047) (lf 1035913683719208988) (lf 7449600047) (lf 7449600047)) (node (lf 53331750395977) (lf 9150566957436944203852) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 7010510420318724866056) (lf 1728691) (lf 1728691))) (node (node (lf 99516339658901) (lf 12483166266) (lf 828753596807315494) (lf 99516339658901)) (node (lf 11511308769138242404376) (lf 7379562419573154644020) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 48934106505241) (lf 1117018059967430756) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326217) (lf 882786895388639244) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 702645112269930520) (lf 1071957873766629432) (lf 1286173)) (node (lf 4362477601) (lf 8412679167994082541622) (lf 4362477601) (lf 4362477601)) (node (lf 123709957996704) (lf 1103478676735262756) (lf 123709957996704) (lf 123709957996704)) (node (lf 3473717) (lf 891820483057057804) (lf 3473717) (lf 3473717))) (node (node (lf 10847144912193109417990) (lf 8412679151501408124952) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933703852101) (lf 8412670166292385923136) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108608659657) (lf 666607512983797768) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473755) (lf 891795194289274902) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630683653) (lf 102266124582956) (lf 792721501253402656) (lf 4630683653)) (node (lf 12550856883) (lf 8043645201829859950636) (lf 12550856883) (lf 12550856883)) (node (lf 6107603027) (lf 8265123246295321624660) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 6789194527430081380360) (lf 16712130743) (lf 16712130743))) (node (node (lf 118209782161559) (lf 123158724870216) (lf 96762929217578) (lf 118209782161559)) (node (lf 12953526425) (lf 918833287546896436) (lf 12953526425) (lf 12953526425)) (node (lf 1794139) (lf 134699301928968) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 91262015455244) (lf 3227925) (lf 3227925))) (node (node (lf 2214846491) (lf 7084360455804573614104) (lf 8781695121958818873412) (lf 2214846491)) (node (lf 4765294659) (lf 1116992771199991862) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727339044) (lf 134701315194918) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3277119) (lf 720657306387431444) (lf 3277119) (lf 3277119))) (node (node (lf 15637815461) (lf 1053925883205468184) (lf 15637815461) (lf 15637815461)) (node (lf 128107132035271) (lf 1008911877164236864) (lf 128107132035271) (lf 128107132035271)) (node (lf 1630361895557480490) (lf 666607513386516488) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539301) (lf 747680007421476886) (lf 3539301) (lf 3539301)))) (node (node (node (lf 42333143932933) (lf 105565196386356) (lf 1044925280483098660) (lf 42333143932933)) (node (lf 34638441930791) (lf 9150539918246993887276) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510330671253) (lf 9150566962934502342742) (lf 121510330671253) (lf 121510330671253)) (node (lf 1121531563521933496) (lf 7305766411889671651336) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 18143619751945) (lf 125358687682646) (lf 7010591507102250238000) (lf 18143619751945)) (node (lf 12752216242) (lf 8486529193584326639668) (lf 12752216242) (lf 12752216242)) (node (lf 15101305037) (lf 1103464382010146836) (lf 15101305037) (lf 15101305037)) (node (lf 3473693) (lf 90162772344844) (lf 3473693) (lf 3473693))) (node (node (lf 53330676293657) (lf 7379562404179991855128) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377215173) (lf 7896161328929044070458) (lf 125908377215173) (lf 125908377215173)) (node (lf 65428391780423) (lf 134701986283568) (lf 65428391780423) (lf 65428391780423)) (node (lf 3490121) (lf 720657309206052884) (lf 3490121) (lf 3490121))) (node (node (lf 32438613270563) (lf 9150404801462079504412) (lf 32438613270563) (lf 32438613270563)) (node (lf 58829979639883) (lf 8043735289215570313288) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856897071) (lf 8559964864919107715080) (lf 62129856897071) (lf 62129856897071)) (node (lf 3391859) (lf 828750296124751898) (lf 3391859) (lf 3391859)))) (node (node (node (lf 3288604689) (lf 119858981978166) (lf 8560181053094384680996) (lf 3288604689)) (node (lf 9076653869361651925142) (lf 1053936878321745964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 9150612001129799385178) (lf 118211661586583) (lf 118211661586583)) (node (lf 925793) (lf 74772696875016) (lf 925793) (lf 925793))) (node (node (lf 88520954912905) (lf 136354743648356) (lf 8560145035292481929272) (lf 88520954912905)) (node (lf 34638576148511) (lf 8265006136212335362102) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690018385) (lf 1103483073842315286) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195179) (lf 127550328487948) (lf 3195179) (lf 3195179))) (node (node (lf 2885984291) (lf 900803495874592792) (lf 2885984291) (lf 2885984291)) (node (lf 14362935495) (lf 7527172407557188288576) (lf 14362935495) (lf 14362935495)) (node (lf 9076870068535266164902) (lf 134703328460868) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424597) (lf 792714904183635988) (lf 3424597) (lf 3424597))) (node (node (lf 130304007577765) (lf 9150503880653881835548) (lf 130304007577765) (lf 130304007577765)) (node (lf 129756332400836) (lf 8412724213885960978504) (lf 129756332400836) (lf 129756332400836)) (node (lf 974947) (lf 6789122469836043321352) (lf 974947) (lf 974947)) (node (lf 85772107743256) (lf 96760244813850) (lf 85772107743256) (lf 85772107743256))))) (node (node (node (node (lf 548871) (lf 102265050841116) (lf 104458571202586) (lf 548871)) (node (lf 11215908654132681342992) (lf 7822230229749414133804) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553310987325458780586000) (lf 9150611993433217990732) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007253) (lf 7674593206973476683784) (lf 2007253) (lf 2007253))) (node (node (lf 98966516727957) (lf 116561118134336) (lf 7305766428382346068006) (lf 98966516727957)) (node (lf 101717107974297) (lf 8043645206227906461748) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287332377) (lf 1103463281693196296) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260685) (lf 81369766199308) (lf 3260685) (lf 3260685))) (node (node (lf 18143888187405) (lf 7084324427007554584600) (lf 891817185730150462) (lf 18143888187405)) (node (lf 106115691389105) (lf 981884781841825846) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 1103496268921569316) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 1044943972181000204) (lf 3408183) (lf 3408183))) (node (node (lf 11879637157) (lf 9150548914451132366872) (lf 11879637157) (lf 11879637157)) (node (lf 48933166948361) (lf 8043744292016778559552) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257865) (lf 747672307484426248) (lf 15638257865) (lf 15638257865)) (node (lf 3211615) (lf 6125039690877872898070) (lf 3211615) (lf 3211615)))) (node (node (node (lf 319495) (lf 116559775957036) (lf 855771896036704288) (lf 319495)) (node (lf 1387139475112869924) (lf 864785693971841068) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430150867) (lf 8634085149367948017748) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 792708306174345224) (lf 16577781975) (lf 16577781975))) (node (node (lf 117659959230615) (lf 123158993305676) (lf 891813885987192874) (lf 117659959230615)) (node (lf 9150449853405433594008) (lf 8412670159695316156468) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1558297154224209946) (lf 134700240912396) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277079) (lf 104457765601292) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 810731503327019032) (lf 127550328864842) (lf 2080595991)) (node (lf 1613893) (lf 9150449853951027707962) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 134701985955882) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178821) (lf 828743699054936084) (lf 3178821) (lf 3178821))) (node (node (lf 12416589961) (lf 7822194192156302082076) (lf 12416589961) (lf 12416589961)) (node (lf 114912455598217) (lf 9150611986836148224064) (lf 114912455598217) (lf 114912455598217)) (node (lf 15839617250) (lf 7305577260705321746440) (lf 15839617250) (lf 15839617250)) (node (lf 3228009) (lf 7010555464011580047382) (lf 3228009) (lf 3228009)))) (node (node (node (lf 9887797121270329483268) (lf 117659824472116) (lf 792723699337134116) (lf 9887797121270329483268)) (node (lf 93696104730989123407855654) (lf 963864885774172204) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 9150593984532266614870) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007229) (lf 7305793433487435923464) (lf 2007229) (lf 2007229))) (node (node (lf 31338296188937) (lf 123159932829786) (lf 7305766433879904206896) (lf 31338296188937)) (node (lf 12685107357) (lf 9150620987438333214772) (lf 12685107357) (lf 12685107357)) (node (lf 14832738461) (lf 134700106858516) (lf 14832738461) (lf 14832738461)) (node (lf 3211553) (lf 90164919828492) (lf 3211553) (lf 3211553))) (node (node (lf 87046201075363972919787536) (lf 8043645190834743672856) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125358017413317) (lf 963872582355566650) (lf 125358017413317) (lf 125358017413317)) (node (lf 131407277777095) (lf 1103489673193881656) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342667) (lf 6493992585651732906004) (lf 3342667) (lf 3342667))) (node (node (lf 10994520702001000833058) (lf 9150422815860589019164) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 12175328519692063694914) (lf 954873079682203720) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040935654) (lf 74769609474056) (lf 16040935654) (lf 16040935654)) (node (lf 3539315) (lf 87966836064282) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1812111379) (lf 12214730806) (lf 792724797103882278) (lf 1812111379)) (node (lf 1515577) (lf 7379517383576880857140) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 1117012562409291866) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3187075) (lf 8560226073697495678984) (lf 3187075) (lf 3187075))) (node (node (lf 6789122479188201341064) (lf 15704391786) (lf 882806687940509752) (lf 6789122479188201341064)) (node (lf 11732412989545260630046) (lf 9150449851752004452406) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510338081) (lf 16442015770) (lf 6510338081) (lf 6510338081)) (node (lf 3375405) (lf 891809487940616204) (lf 3375405) (lf 3375405))) (node (node (lf 55528894341157) (lf 8412634115505134338072) (lf 55528894341157) (lf 55528894341157)) (node (lf 15436792007) (lf 8265042170506912530496) (lf 15436792007) (lf 15436792007)) (node (lf 66527500755045) (lf 134703462678598) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359063) (lf 828743701202665492) (lf 3359063) (lf 3359063))) (node (node (lf 129754989985965) (lf 8265105201110486532124) (lf 129754989985965) (lf 129754989985965)) (node (lf 5436465227) (lf 8486529204579442917448) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 720650713075810312) (lf 811059) (lf 811059)) (node (lf 102264782405656) (lf 4966400026) (lf 102264782405656) (lf 102264782405656))))) (node (node (node (node (lf 9518817198302440767492) (lf 117658213859356) (lf 108857557303322) (lf 9518817198302440767492)) (node (lf 12953460909) (lf 6863008545114027376684) (lf 12953460909) (lf 12953460909)) (node (lf 123709085556937) (lf 1117004865827897420) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147479) (lf 792708304429465608) (lf 8121147479) (lf 8121147479))) (node (node (lf 954862087519273109) (lf 125357211287616) (lf 891803991590617126) (lf 954862087519273109)) (node (lf 136902151184567) (lf 8633941016587685855284) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769417) (lf 1103473177297993736) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 82465117093900) (lf 3211535) (lf 3211535))) (node (node (lf 1279039888305586188) (lf 7895981166252251250712) (lf 7674737355146901635140) (lf 1279039888305586188)) (node (lf 106115557171361) (lf 9150593966940080570422) (lf 106115557171361) (lf 106115557171361)) (node (lf 15772459235) (lf 1103512761596231716) (lf 15772459235) (lf 15772459235)) (node (lf 3359035) (lf 675621309711040532) (lf 3359035) (lf 3359035))) (node (node (lf 12416589991) (lf 8634085116382599184408) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874249) (lf 8412697187890150195264) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016073) (lf 855758700151930888) (lf 16712016073) (lf 16712016073)) (node (lf 3342687) (lf 7305631311597431685142) (lf 3342687) (lf 3342687)))) (node (node (node (lf 79791760533807327459983364) (lf 125355869110316) (lf 6789149506826970382372) (lf 79791760533807327459983364)) (node (lf 1387139475112755220) (lf 8043681230626878980140) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 48933972369477) (lf 1026937270790029396) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147497) (lf 7231952413996934955016) (lf 8121147497) (lf 8121147497))) (node (node (lf 13745439023113) (lf 136353133035596) (lf 104458571202602) (lf 13745439023113)) (node (lf 32439015923739) (lf 8412679166894570913844) (lf 32439015923739) (lf 32439015923739)) (node (lf 14899970267) (lf 134701985955852) (lf 14899970267) (lf 14899970267)) (node (lf 3162395) (lf 5905793036) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 7896026202248525037592) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 8265042167208377647162) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 134704133701674) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162439) (lf 81369766248468) (lf 3162439) (lf 3162439))) (node (node (lf 828759099600830600) (lf 8412526031313100505116) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8560226109437932765320) (lf 9150639008433912496192) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726061) (lf 6051207670890045292552) (lf 15906726061) (lf 15906726061)) (node (lf 3457387) (lf 828744800714293270) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9961593105864873607174) (lf 126455917625396) (lf 7010591500505180471332) (lf 9961593105864873607174)) (node (lf 101717107957911) (lf 1008900882047959084) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775720983) (lf 9150621006130030886998) (lf 52232775720983) (lf 52232775720983)) (node (lf 134156258083004) (lf 8560172030501967134728) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 84628054252200188107210772) (lf 14630649946) (lf 891809489148756016) (lf 84628054252200188107210772)) (node (lf 12685058221) (lf 8264979114614571089974) (lf 12685058221) (lf 12685058221)) (node (lf 12913153249393488019486) (lf 1103489670777962516) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227941) (lf 828753594659684364) (lf 3227941) (lf 3227941))) (node (node (lf 123708011454621) (lf 864774698855563288) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630151028807) (lf 9150566947541339553850) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143526599) (lf 134702523154488) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178833) (lf 6789149498030877360148) (lf 3178833) (lf 3178833))) (node (node (lf 26941055131685) (lf 8043645193033766928412) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 8412679177889687191624) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211025) (lf 891787497707880456) (lf 7584211025) (lf 7584211025)) (node (lf 3449251) (lf 855774093314916378) (lf 3449251) (lf 3449251)))) (node (node (node (lf 29139004497941) (lf 112162668904506) (lf 91265371029542) (lf 29139004497941)) (node (lf 35737953558553) (lf 8043600170231632674868) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348821) (lf 1035951067114553440) (lf 53332287348821) (lf 53332287348821)) (node (lf 3318163) (lf 81365605449740) (lf 3318163) (lf 3318163))) (node (node (lf 828750302635278472) (lf 6715317487938654404632) (lf 8781541992974418231352) (lf 828750302635278472)) (node (lf 12819325111) (lf 9150485880549023481910) (lf 12819325111) (lf 12819325111)) (node (lf 12986944728738332016672) (lf 1103473178908606496) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3178801) (lf 855785088431357964) (lf 3178801) (lf 3178801))) (node (node (lf 12148121765) (lf 8043735262827291246616) (lf 12148121765) (lf 12148121765)) (node (lf 57729259987013) (lf 900825486107148352) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755017) (lf 134704133767248) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178841) (lf 891794095985967124) (lf 3178841) (lf 3178841))) (node (node (lf 3288719399) (lf 963856089681149980) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 9150620998433449492552) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 7231862342004387381256) (lf 2007267) (lf 2007267)) (node (lf 116558433779736) (lf 828759092217905178) (lf 116558433779736) (lf 116558433779736))))) (node (node (node (node (lf 4630585349) (lf 10469900316) (lf 130849266401306) (lf 4630585349)) (node (lf 3959857203) (lf 9150404810258172526636) (lf 3959857203) (lf 3959857203)) (node (lf 15034097868) (lf 8486466160781729382484) (lf 15034097868) (lf 15034097868)) (node (lf 7986667575) (lf 74771757088776) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447049751) (lf 136352327729216) (lf 828759092217905194) (lf 47832447049751)) (node (lf 12953526453) (lf 7896107282434980642868) (lf 12953526453) (lf 12953526453)) (node (lf 103971162662587912732344344) (lf 1103489669972656136) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326223) (lf 828744798566531084) (lf 3326223) (lf 3326223))) (node (node (lf 990895282853224596) (lf 8633850929201975492632) (lf 936856480538820676) (lf 990895282853224596)) (node (lf 869299194305118368) (lf 1035927977370370102) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 57731139264581) (lf 1103486373450989606) (lf 57731139264581) (lf 57731139264581)) (node (lf 3506491) (lf 7010438369321756573716) (lf 3506491) (lf 3506491))) (node (node (lf 15637880999) (lf 1026904285441196056) (lf 15637880999) (lf 15637880999)) (node (lf 99135754527527676485861384) (lf 9150566950839874437184) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 58830516477995) (lf 74772696367112) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391845) (lf 6789140491931134230550) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13490135177) (lf 1116987273641295879) (lf 855774093314965540) (lf 13490135177)) (node (lf 9002857885867424759956) (lf 9150503889449974857772) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1531270608053633044) (lf 1053958868554301524) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 66527500640313) (lf 828737104132898824) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 31338296188951) (lf 128657088397396) (lf 5906186282) (lf 31338296188951)) (node (lf 104466222637234) (lf 981883682330198068) (lf 104466222637234) (lf 104466222637234)) (node (lf 14832853205) (lf 134703462531084) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 855771894291628044) (lf 3293467) (lf 3293467))) (node (node (lf 53330676293663) (lf 7822257240352062128152) (lf 53330676293663) (lf 53330676293663)) (node (lf 97926681079912863791333380) (lf 900822187572265018) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616135) (lf 1103483075587145776) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293511) (lf 6493974571253223391252) (lf 3293511) (lf 3293511))) (node (node (lf 1044936280432230536) (lf 7084369465202851627036) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 50033081294923) (lf 8412634141893413404744) (lf 50033081294923) (lf 50033081294923)) (node (lf 1067481769849749676) (lf 6789077433839769534472) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3309935) (lf 1044917583902081046) (lf 3309935) (lf 3309935)))) (node (node (node (lf 5435957261) (lf 102266795671606) (lf 8560118002699601379364) (lf 5435957261)) (node (lf 105015642841239) (lf 9150611975841031946284) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215151126) (lf 8412724223781565628506) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16510599358) (lf 8191246156226359771144) (lf 16510599358) (lf 16510599358))) (node (node (lf 101715094462613) (lf 15033303136) (lf 1071953475720118320) (lf 101715094462613)) (node (lf 1564735) (lf 7527136373262611120182) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 1103509461987557396) (lf 15101321431) (lf 15101321431)) (node (lf 3260711) (lf 104457765732364) (lf 3260711) (lf 3260711))) (node (node (lf 123158188531868) (lf 7896107267041817853976) (lf 123158188531868) (lf 123158188531868)) (node (lf 98531217785703672605851654) (lf 1026922977138868282) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394310) (lf 134702925807678) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293521) (lf 855765297221943316) (lf 3293521) (lf 3293521))) (node (node (lf 1351106279510458404) (lf 9150449837458353291292) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495239061920055308) (lf 8265123239698251857992) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7584161841) (lf 6051252706886319079432) (lf 7584161841) (lf 7584161841)) (node (lf 3219847) (lf 828753594659684378) (lf 3219847) (lf 3219847)))) (node (node (node (lf 46731190509573) (lf 123157785346106) (lf 7231952430489609371686) (lf 46731190509573)) (node (lf 66524816023605) (lf 819754095744565300) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332287348809) (lf 1035953266137808996) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211529) (lf 81366679191564) (lf 3211529) (lf 3211529))) (node (node (lf 50031738707987) (lf 7895909108658213191704) (lf 936849883469054008) (lf 50031738707987)) (node (lf 35738356162593) (lf 8265096208204882935862) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709890896033) (lf 134700912541728) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309873) (lf 936849882931986444) (lf 3309873) (lf 3309873))) (node (node (lf 125356406571173) (lf 954846691403137048) (lf 125356406571173) (lf 125356406571173)) (node (lf 44535120453641) (lf 9150503900445091135552) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642313) (lf 134705744511064) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342681) (lf 720658405899059222) (lf 3342681) (lf 3342681))) (node (node (lf 4228243499) (lf 1008892085954936860) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 954875278705459276) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 8781388844198808289288) (lf 2023635) (lf 2023635)) (node (lf 123155503644696) (lf 855785088431357978) (lf 123155503644696) (lf 123155503644696)))))) (node (node (node (node (node (lf 286725) (lf 94568469331996) (lf 101160975794202) (lf 286725)) (node (lf 1450033) (lf 1053928082228723740) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 1008918474234003532) (lf 62127843418185) (lf 62127843418185)) (node (lf 1108019663920054450) (lf 7231871349203642138632) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 117108525703317) (lf 136351925076026) (lf 8191183122324250886182) (lf 117108525703317)) (node (lf 11511308769138242387992) (lf 7527136372163099492404) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 66526426882073) (lf 1117019159479058534) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178765) (lf 891794094777597964) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236565) (lf 9150287705672744402968) (lf 8781695115361749106744) (lf 18143888236565)) (node (lf 106115691421881) (lf 8486466144289054965814) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709823778976) (lf 1103483074781839396) (lf 123709823778976) (lf 123709823778976)) (node (lf 3506485) (lf 107758045659148) (lf 3506485) (lf 3506485))) (node (node (lf 88859811120685952352403462) (lf 8486466127796380549144) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 8634031095177303195712) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257893) (lf 74768535617544) (lf 15638257893) (lf 15638257893)) (node (lf 3490139) (lf 82469277876246) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630814725) (lf 105564659515436) (lf 7010591498306157215776) (lf 4630814725)) (node (lf 102266796671155) (lf 8265006130714777223212) (lf 102266796671155) (lf 102266796671155)) (node (lf 6107619411) (lf 981901274516242516) (lf 6107619411) (lf 6107619411)) (node (lf 2023655) (lf 7010555456314998652936) (lf 2023655) (lf 2023655))) (node (node (lf 12215058583) (lf 125357748158536) (lf 1044931877552914474) (lf 12215058583)) (node (lf 16711688377) (lf 9150503893848021368884) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 1103503963624030216) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 2818785292) (lf 3162391) (lf 3162391))) (node (node (lf 2214846487) (lf 7379508360984463310872) (lf 936857580050448454) (lf 2214846487)) (node (lf 5033730115) (lf 7379562422871689527354) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 1103503965637296166) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309887) (lf 738671705165348884) (lf 3309887) (lf 3309887))) (node (node (lf 12416491657) (lf 9150638986443679940632) (lf 12416491657) (lf 12416491657)) (node (lf 114912455614601) (lf 9150593972437638709312) (lf 114912455614601) (lf 114912455614601)) (node (lf 130857723322594) (lf 5903624711100845686792) (lf 130857723322594) (lf 130857723322594)) (node (lf 3359079) (lf 792716001010860054) (lf 3359079) (lf 3359079)))) (node (node (node (lf 42334217805837) (lf 109963242962996) (lf 1071946878649974820) (lf 42334217805837)) (node (lf 34638441930775) (lf 8043744281021662281772) (lf 34638441930775) (lf 34638441930775)) (node (lf 1098999269653364932) (lf 8412724221582542372950) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905574121656) (lf 855758700957646856) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 48930482233365) (lf 128657222615126) (lf 7305739412282139934768) (lf 48930482233365)) (node (lf 12953559227) (lf 1026919678603984948) (lf 12953559227) (lf 12953559227)) (node (lf 15101304989) (lf 1103469879568367636) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 828752495148040204) (lf 3490077) (lf 3490077))) (node (node (lf 87045020344130017658339344) (lf 7527136356769936703512) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125908377247941) (lf 8265096210403906191418) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 1103509463866605616) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162443) (lf 7674566191972782178324) (lf 3162443) (lf 3162443))) (node (node (lf 58827831877675) (lf 7379535384781250838556) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175256455500821782594) (lf 8265096218100487585864) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 13503521126143398363182) (lf 720650709317664776) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 3424627) (lf 855771894291628058) (lf 3424627) (lf 3424627)))) (node (node (node (lf 5436088337) (lf 123157516910646) (lf 90165859663908) (lf 5436088337)) (node (lf 9076626847213796245654) (lf 9150638997438796218412) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976533143) (lf 1035947768579670106) (lf 122609976533143) (lf 122609976533143)) (node (lf 925761) (lf 999873890375778312) (lf 925761) (lf 925761))) (node (node (lf 101715631349909) (lf 128658296356966) (lf 7305793459875714990136) (lf 101715631349909)) (node (lf 96111964126363120197550110) (lf 8486367065097252634678) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690018337) (lf 1103489670912180246) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244331) (lf 130849266024460) (lf 3244331) (lf 3244331))) (node (node (lf 2886000675) (lf 9150485864056349065240) (lf 2886000675) (lf 2886000675)) (node (lf 15436677319) (lf 7822320312737077985344) (lf 15436677319) (lf 15436677319)) (node (lf 9076870067985174806694) (lf 1103509465208782916) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473749) (lf 7010591491709087449108) (lf 3473749) (lf 3473749))) (node (node (lf 103365905588388) (lf 8412670146501176623132) (lf 103365905588388) (lf 103365905588388)) (node (lf 129757137731789) (lf 8634085142770878251080) (lf 129757137731789) (lf 129757137731789)) (node (lf 974931) (lf 7010483398720960593928) (lf 974931) (lf 974931)) (node (lf 94568200896536) (lf 101158828195866) (lf 94568200896536) (lf 94568200896536))))) (node (node (node (node (lf 286739) (lf 105563585773596) (lf 104459510726682) (lf 286739)) (node (lf 11216124826914795126800) (lf 8412526040109193527340) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901283135817486237712) (lf 1035940071998275660) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007221) (lf 747672310840082440) (lf 2007221) (lf 2007221))) (node (node (lf 116558702772373) (lf 119859653066816) (lf 855775193632063526) (lf 116558702772373)) (node (lf 136901614297269) (lf 8265006135112823734324) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426865737) (lf 1103464381204840456) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293453) (lf 999880487445102604) (lf 3293453) (lf 3293453))) (node (node (lf 1279039888305635348) (lf 7379472332187444281368) (lf 104459510825022) (lf 1279039888305635348)) (node (lf 106115691389089) (lf 9150566945342316298294) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778806307) (lf 134701180977188) (lf 6778806307) (lf 6778806307)) (node (lf 3424567) (lf 5906186252) (lf 3424567) (lf 3424567))) (node (node (lf 12416508069) (lf 8265123213309972791320) (lf 12416508069) (lf 12416508069)) (node (lf 57729259970569) (lf 963875880890449984) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 74769609359368) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244383) (lf 6493974572352735019030) (lf 3244383) (lf 3244383)))) (node (node (node (lf 581639) (lf 117659287601196) (lf 891800693055733792) (lf 581639)) (node (lf 1387139475112869908) (lf 9150449846254446313516) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14698586323) (lf 1008922872280514644) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 792708307113869320) (lf 16577781943) (lf 16577781943))) (node (node (lf 14362787991) (lf 125358016593996) (lf 936849882931986474) (lf 14362787991)) (node (lf 1531963) (lf 954862084565925940) (lf 1531963) (lf 1531963)) (node (lf 1558295504352788506) (lf 134701180551180) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293463) (lf 107756703137804) (lf 3293463) (lf 3293463))) (node (node (lf 4228112411) (lf 9150395792063801491480) (lf 1044949469739286608) (lf 4228112411)) (node (lf 55530505150531) (lf 7822320309438543102010) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003074085041039229124) (lf 134702522892330) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195205) (lf 855765297221812244) (lf 3195205) (lf 3195205))) (node (node (lf 15637881009) (lf 774704905331245084) (lf 15637881009) (lf 15637881009)) (node (lf 128106595131529) (lf 1035933474928508992) (lf 128106595131529) (lf 128106595131529)) (node (lf 15973834978) (lf 666607517547266056) (lf 15973834978) (lf 15973834978)) (node (lf 3342697) (lf 792716003695263766) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9887797121271134814221) (lf 119858847760436) (lf 792723700276658212) (lf 9887797121271134814221)) (node (lf 93696104730989123407855638) (lf 9150548925446248644652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653250196) (lf 1026938370301657174) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1941725) (lf 882780298721918984) (lf 1941725) (lf 1941725))) (node (node (lf 48930482233353) (lf 125358956118106) (lf 855780691190202416) (lf 48930482233353)) (node (lf 12953559221) (lf 1053941276368257076) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 1103478675661520916) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 90165859352588) (lf 3244321) (lf 3244321))) (node (node (lf 87046201075363972785569808) (lf 8265006119719660945432) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 125358554284229) (lf 9150548933142830039098) (lf 125358554284229) (lf 125358554284229)) (node (lf 131407277777063) (lf 1103490772705525816) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375437) (lf 7010501419716539875348) (lf 3375437) (lf 3375437))) (node (node (lf 10994736874783114616866) (lf 7379562406379015110684) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1679437) (lf 9150539933640156676168) (lf 1679437) (lf 1679437)) (node (lf 7584211049) (lf 792708304429334536) (lf 7584211049) (lf 7584211049)) (node (lf 3252619) (lf 90162772344858) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1812127763) (lf 136351656640566) (lf 828753594659717158) (lf 1812127763)) (node (lf 35737953558581) (lf 7527091336166825705524) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108003719927611542) (lf 8486529217773582450784) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195139) (lf 1044909887320686600) (lf 3195139) (lf 3195139))) (node (node (lf 720660063086346376) (lf 136355146301546) (lf 8560172056890246201400) (lf 720660063086346376)) (node (lf 106115691405495) (lf 7822320307239519846454) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332287299617) (lf 134702522892314) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440941) (lf 96762929217548) (lf 3440941) (lf 3440941))) (node (node (lf 55528894275589) (lf 918817894384107544) (lf 55528894275589) (lf 55528894275589)) (node (lf 1646665) (lf 8412616123096857378880) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 1103509465343000646) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408215) (lf 8560117993903508357140) (lf 3408215) (lf 3408215))) (node (node (lf 129754989961380) (lf 8412679153700431380508) (lf 129754989961380) (lf 129754989961380)) (node (lf 5436465223) (lf 1026930673720262728) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 738665108498317320) (lf 679987) (lf 679987)) (node (lf 105563317338136) (lf 5905924122) (lf 105563317338136) (lf 105563317338136))))) (node (node (node (node (lf 872488965) (lf 123155772080156) (lf 114354578604058) (lf 872488965)) (node (lf 12886352044) (lf 8043600165833586163756) (lf 12886352044) (lf 12886352044)) (node (lf 123159329734856) (lf 8043744303011894837332) (lf 123159329734856) (lf 123159329734856)) (node (lf 8121147447) (lf 828737101985300488) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 126456722931776) (lf 936839987864404006) (lf 1237015)) (node (lf 12416639129) (lf 864790092018352180) (lf 12416639129) (lf 12416639129)) (node (lf 53332287234073) (lf 1103478674856214536) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244303) (lf 738672804676943884) (lf 3244303) (lf 3244303))) (node (node (lf 103914654638229) (lf 8043555118842196099096) (lf 891820484265033796) (lf 103914654638229)) (node (lf 106115557105825) (lf 8486529194683838267446) (lf 106115557105825) (lf 106115557105825)) (node (lf 15772475619) (lf 134701314818086) (lf 15772475619) (lf 15772475619)) (node (lf 3391803) (lf 5903633724897170210836) (lf 3391803) (lf 3391803))) (node (node (lf 11879637129) (lf 1008889886931681304) (lf 11879637129) (lf 11879637129)) (node (lf 57730333745161) (lf 8486484164185122619456) (lf 57730333745161) (lf 57730333745161)) (node (lf 1117020816129425608) (lf 882780298318807048) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3440993) (lf 720658409657204758) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740205138888510980100) (lf 126455380754476) (lf 7010510435711887654948) (lf 9740205138888510980100)) (node (lf 99517816152213) (lf 900814490990870572) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 9150611997831264501844) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121032793) (lf 7305739390291907379208) (lf 8121032793) (lf 8121032793))) (node (node (lf 31337759301653) (lf 117661971955796) (lf 1044942872669356074) (lf 31337759301653)) (node (lf 1414164371814629418) (lf 8486466143189543338036) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14765744338) (lf 134702522892300) (lf 14765744338) (lf 14765744338)) (node (lf 3195163) (lf 738678302235164684) (lf 3195163) (lf 3195163))) (node (node (lf 6375858207) (lf 8412535036313332006936) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 8412616119798322495546) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041038983332) (lf 134705073340458) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211591) (lf 1071938082556821524) (lf 3211591) (lf 3211591))) (node (node (lf 1044936280432230564) (lf 810733702350274588) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1044945627757707400) (lf 1116998268758130752) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906676941) (lf 6124994647185017716744) (lf 15906676941) (lf 15906676941)) (node (lf 3506539) (lf 7305766419586253045782) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1140957193) (lf 128654940913716) (lf 7231952429390097743908) (lf 1140957193)) (node (lf 105015777091751) (lf 9150593961442522431532) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 1053959968065929302) (lf 48934106488855) (lf 48934106488855)) (node (lf 16040845503) (lf 891787497976676360) (lf 16040845503) (lf 16040845503))) (node (node (lf 84628054252200188107194376) (lf 136354072559706) (lf 96762929430576) (lf 84628054252200188107194376)) (node (lf 12685058205) (lf 837769593765707830) (lf 12685058205) (lf 12685058205)) (node (lf 12913148743045081579550) (lf 1103490770289606676) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162407) (lf 855775192826560524) (lf 3162407) (lf 3162407))) (node (node (lf 123708011454617) (lf 9150449835259330035736) (lf 123708011454617) (lf 123708011454617)) (node (lf 56630687899719) (lf 1008908578629353530) (lf 56630687899719) (lf 56630687899719)) (node (lf 127008828350631) (lf 1103503966845255736) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211601) (lf 747678907909849108) (lf 3211601) (lf 3211601))) (node (node (lf 26941055131661) (lf 8265006121918684200988) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 8634040106774604464200) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210993) (lf 74771756957704) (lf 7584210993) (lf 7584210993)) (node (lf 3473785) (lf 90165859352602) (lf 3473785) (lf 3473785)))) (node (node (node (lf 46731190542357) (lf 116560715481146) (lf 1071947978161602598) (lf 46731190542357)) (node (lf 66524816023607) (lf 8264961099116549947444) (lf 66524816023607) (lf 66524816023607)) (node (lf 48934106603593) (lf 1053965465624068192) (lf 48934106603593) (lf 48934106603593)) (node (lf 3482023) (lf 720657306387382284) (lf 3482023) (lf 3482023))) (node (node (lf 828750302635262088) (lf 7084252369413516525592) (lf 936849882932133944) (lf 828750302635262088)) (node (lf 105565935583414) (lf 918834387058524214) (lf 105565935583414) (lf 105565935583414)) (node (lf 123710025212113) (lf 1103478676466827296) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211569) (lf 882806686598234124) (lf 3211569) (lf 3211569))) (node (node (lf 15369347237) (lf 8265096191712208519192) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 9150485886046581620800) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642341) (lf 1103509466014089296) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227993) (lf 936830091722833940) (lf 3227993) (lf 3227993))) (node (node (lf 4228259887) (lf 9150548916650155622428) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 1053952271484534856) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 7305649318299359805448) (lf 2007251) (lf 2007251)) (node (lf 117657945423896) (lf 855780690384781338) (lf 117657945423896) (lf 117657945423896))))) (node (node (node (node (lf 1409392645) (lf 136349911810076) (lf 738678305724858400) (lf 1409392645)) (node (lf 3959873587) (lf 9150422824656682041388) (lf 3959873587) (lf 3959873587)) (node (lf 15034097864) (lf 8634040113371674230868) (lf 15034097864) (lf 15034097864)) (node (lf 2040055) (lf 74772696612872) (lf 2040055) (lf 2040055))) (node (node (lf 84022336846697872777953286) (lf 116561655005256) (lf 855780690384781354) (lf 84022336846697872777953286)) (node (lf 106115288703129) (lf 8265042163909842763828) (lf 106115288703129) (lf 106115288703129)) (node (lf 103972048106303450790821912) (lf 1103490769484300296) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3490067) (lf 82469277843468) (lf 3490067) (lf 3490067))) (node (node (lf 120958896832669) (lf 774702706307989528) (lf 8560226106682844512324) (lf 120958896832669)) (node (lf 869299194305052832) (lf 9150620988537844842550) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 55531981545509) (lf 1103489671985922086) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522875) (lf 7305586274501646270484) (lf 3522875) (lf 3522875))) (node (node (lf 15637733513) (lf 8634112137980363456536) (lf 15637733513) (lf 15637733513)) (node (lf 114912455614661) (lf 8412724209487914467392) (lf 114912455614661) (lf 114912455614661)) (node (lf 1630363545429098570) (lf 999873890375270408) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424613) (lf 738672808166719510) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13423018121) (lf 136350985551916) (lf 891802890870800420) (lf 13423018121)) (node (lf 9002857885867424645268) (lf 7896161321232462676012) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1531272257522401300) (lf 9150639019429028773972) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 13872496543862660726840) (lf 8191183105831576469512) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 48930482233367) (lf 14227996756) (lf 114355115524138) (lf 48930482233367)) (node (lf 104466222637234) (lf 9150566944242804670516) (lf 104466222637234) (lf 104466222637234)) (node (lf 14832853197) (lf 134704133701644) (lf 14832853197) (lf 14832853197)) (node (lf 3326235) (lf 891800691847462924) (lf 3326235) (lf 3326235))) (node (node (lf 35736342732825) (lf 7896044216647034552344) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926681115943859833552900) (lf 9150485882748046737466) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 61029942616103) (lf 1103489672657010736) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342663) (lf 6789122476433113088020) (lf 3342663) (lf 3342663))) (node (node (lf 1044936280432214152) (lf 7822239228152575868956) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 58829174317131) (lf 918844282663174216) (lf 58829174317131) (lf 58829174317131)) (node (lf 1957999) (lf 7010438362724686807048) (lf 1957999) (lf 1957999)) (node (lf 3457393) (lf 738678302235164698) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2214731785) (lf 105565330604086) (lf 7305793448880598712356) (lf 2214731785)) (node (lf 105015642742935) (lf 8634112148975479734316) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511405016791359471638) (lf 1008926170815397978) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 991345) (lf 8560181037701221892104) (lf 991345) (lf 991345))) (node (node (lf 88520954929289) (lf 136354475212896) (lf 7305766438277950718008) (lf 88520954929289)) (node (lf 35738356244535) (lf 7822284278442500816950) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070935) (lf 1103512760522489876) (lf 14967070935) (lf 14967070935)) (node (lf 3309863) (lf 108856349114380) (lf 3309863) (lf 3309863))) (node (node (lf 123158188531864) (lf 8265042148516679974936) (lf 123158188531864) (lf 123158188531864)) (node (lf 98531217821732469624815622) (lf 1035930176393625658) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394278) (lf 1103509464806129726) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342673) (lf 891794094777778196) (lf 3342673) (lf 3342673))) (node (node (lf 1351106279510458380) (lf 900805694897848348) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 121510062301381) (lf 8412697192288196706376) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454063665) (lf 6125039683181291503624) (lf 62129454063665) (lf 62129454063665)) (node (lf 3416479) (lf 855775192826560538) (lf 3416479) (lf 3416479)))) (node (node (node (lf 46732801187861) (lf 125356808634426) (lf 7305739406784581795878) (lf 46732801187861)) (node (lf 66524279119897) (lf 9150404814656219037748) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526963769431) (lf 9150621013826612281444) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227913) (lf 792714901499052044) (lf 3227913) (lf 3227913))) (node (node (lf 10404224882845128286226) (lf 8043483061248158040088) (lf 8560226100085774745656) (lf 10404224882845128286226)) (node (lf 4362592289) (lf 8412670160794827784246) (lf 4362592289) (lf 4362592289)) (node (lf 123709958095056) (lf 1103509462792863776) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375413) (lf 101160975794188) (lf 3375413) (lf 3375413))) (node (node (lf 1368103) (lf 9150539907251877609496) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 7896161332227578953792) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282160193960349040712) (lf 134706147213400) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359067) (lf 82466190868502) (lf 3359067) (lf 3359067))) (node (node (lf 7449468971) (lf 9150593952646429409308) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 9150539935839179931724) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 747672307753074696) (lf 2023603) (lf 2023603)) (node (lf 125354526933016) (lf 882806686598234138) (lf 125354526933016) (lf 125354526933016)))))) (node (node (node (node (node (lf 548869) (lf 98966515908636) (lf 1044936275599491098) (lf 548869)) (node (lf 35737416605713) (lf 1116978477548830748) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192781) (lf 9150593979034708475980) (lf 62128917192781) (lf 62128917192781)) (node (lf 2040053) (lf 7305658325498614562824) (lf 2040053) (lf 2040053))) (node (node (lf 117110136316053) (lf 109964048269376) (lf 8560118003799113007142) (lf 117110136316053)) (node (lf 106115288719541) (lf 7822284277342989189172) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287332425) (lf 1117021358502314090) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195149) (lf 81368826675212) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236557) (lf 6641602569237720039448) (lf 8560172060188781084734) (lf 18143888236557)) (node (lf 106115691421873) (lf 963870383332311094) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859683) (lf 1103489671851704356) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 1044942872669356044) (lf 3522869) (lf 3522869))) (node (node (lf 15503646887) (lf 8634040080386325397528) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 954868681635692608) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915977) (lf 720650709317550088) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539291) (lf 1044917583901573142) (lf 3539291) (lf 3539291)))) (node (node (node (lf 73735) (lf 109962706092076) (lf 828750298272432160) (lf 73735)) (node (lf 1482805) (lf 8486367059599694495788) (lf 1482805) (lf 1482805)) (node (lf 6107586627) (lf 9150566961834990714964) (lf 6107586627) (lf 6107586627)) (node (lf 2023639) (lf 7231916385199915925512) (lf 2023639) (lf 2023639))) (node (node (lf 14362542231) (lf 13422690376) (lf 1071953475719790634) (lf 14362542231)) (node (lf 136902151184537) (lf 7896161325630509187124) (lf 136902151184537) (lf 136902151184537)) (node (lf 1558297154224275530) (lf 1103509461182251016) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211543) (lf 96760244682764) (lf 3211543) (lf 3211543))) (node (node (lf 4228128799) (lf 7896017195049270280216) (lf 8560226107782356140102) (lf 4228128799)) (node (lf 6644342851) (lf 8043645209526441345082) (lf 6644342851) (lf 6644342851)) (node (lf 1603338648727093284) (lf 1103509463195516966) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3350935) (lf 81366679240724) (lf 3350935) (lf 3350935))) (node (node (lf 15637880997) (lf 1116976278525575192) (lf 15637880997) (lf 15637880997)) (node (lf 128106595147913) (lf 8486529200181396406336) (lf 128106595147913) (lf 128106595147913)) (node (lf 130857723322594) (lf 6124985639985762959368) (lf 130857723322594) (lf 130857723322594)) (node (lf 3408231) (lf 82468338483222) (lf 3408231) (lf 3408231)))) (node (node (node (lf 9887652997286160605188) (lf 112162266251316) (lf 6789194542823244169252) (lf 9887652997286160605188)) (node (lf 31339772698647) (lf 8412679162496524402732) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653364884) (lf 8634085150467459645526) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007277) (lf 7674701293364533772296) (lf 2007277) (lf 2007277))) (node (node (lf 31337759285257) (lf 14362214486) (lf 7674674293757002055728) (lf 31337759285257)) (node (lf 12685107381) (lf 9150611980239078457396) (lf 12685107381) (lf 12685107381)) (node (lf 14832804045) (lf 1103472078591655956) (lf 14832804045) (lf 14832804045)) (node (lf 3522845) (lf 855774093314916364) (lf 3522845) (lf 3522845))) (node (node (lf 87046200935750735069642768) (lf 7822284261949826400280) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1026937276964864197) (lf 954865383100809274) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 108203214782563847118798918) (lf 1103512762401538096) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195211) (lf 720657310145576980) (lf 3195211) (lf 3195211))) (node (node (lf 58827831894059) (lf 7896044218846057807900) (lf 58827831894059) (lf 58827831894059)) (node (lf 12175328513094859710530) (lf 8412670170690432434248) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 13503516619794991923246) (lf 738665108095582216) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3473779) (lf 891800691847462938) (lf 3473779) (lf 3473779)))) (node (node (node (lf 5436219409) (lf 125356540198966) (lf 1044925280483475492) (lf 5436219409)) (node (lf 9076653869361651826838) (lf 1116987273641852972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951430) (lf 1053962167089184858) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 794689) (lf 1071931485487448072) (lf 794689) (lf 794689))) (node (node (lf 101715094446217) (lf 15435956326) (lf 882806687000985656) (lf 101715094446217)) (node (lf 11732417495893935505438) (lf 8633941017687197483062) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510338129) (lf 134700241453078) (lf 6510338129) (lf 6510338129)) (node (lf 3260715) (lf 828759092217905164) (lf 3260715) (lf 3260715))) (node (node (lf 1351717) (lf 7822338305145354944536) (lf 1351717) (lf 1351717)) (node (lf 126458200129735) (lf 7896107289032050409536) (lf 126458200129735) (lf 126458200129735)) (node (lf 1908841) (lf 1103512763743715396) (lf 1908841) (lf 1908841)) (node (lf 3490133) (lf 7305739396888977145876) (lf 3490133) (lf 3490133))) (node (node (lf 1062952877965025444) (lf 954848890426392604) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 129757137707204) (lf 1008916275210747976) (lf 129757137707204) (lf 129757137707204)) (node (lf 974899) (lf 7305631303900850290696) (lf 974899) (lf 974899)) (node (lf 98966247473176) (lf 104457765732378) (lf 98966247473176) (lf 98966247473176))))) (node (node (node (node (lf 548883) (lf 109961632350236) (lf 1044939574134423578) (lf 548883)) (node (lf 11216124835161333678096) (lf 810742498443296812) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553901350691461298487312) (lf 1053954470507790412) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023543) (lf 8191102041038283653128) (lf 2023543) (lf 2023543))) (node (node (lf 116560313385109) (lf 1008911876090232839) (lf 855775194571587622) (lf 116560313385109)) (node (lf 12953526455) (lf 8412580087702768582708) (lf 12953526455) (lf 12953526455)) (node (lf 48933972287513) (lf 1103469878763061256) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326221) (lf 1044916484389896204) (lf 3326221) (lf 3326221))) (node (node (lf 1279039888305635340) (lf 7527046284777389129752) (lf 936853182003937342) (lf 1279039888305635340)) (node (lf 106115691323553) (lf 8486511180285328752694) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181492323) (lf 1103503965503078436) (lf 7181492323) (lf 7181492323)) (node (lf 3277113) (lf 127550328864780) (lf 3277113) (lf 3277113))) (node (node (lf 11208532105) (lf 981868289167409176) (lf 11208532105) (lf 11208532105)) (node (lf 57730333810761) (lf 9150548936441364922432) (lf 57730333810761) (lf 57730333810761)) (node (lf 16712016101) (lf 792708304429219848) (lf 16712016101) (lf 16712016101)) (node (lf 3277151) (lf 6789122477532624715798) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122313) (lf 119858310889516) (lf 1044923081460219936) (lf 1122313)) (node (lf 11363446580124630417428) (lf 7822320301741961707564) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14698602707) (lf 9150593983432754987092) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 8191147077034557440008) (lf 16577650871) (lf 16577650871))) (node (node (lf 1253401) (lf 128656551526476) (lf 101160975794218) (lf 1253401)) (node (lf 34638576115739) (lf 9150539922645040398388) (lf 34638576115739) (lf 34638576115739)) (node (lf 122060556427474) (lf 134701314785292) (lf 122060556427474) (lf 122060556427474)) (node (lf 3326231) (lf 108856348983308) (lf 3326231) (lf 3326231))) (node (node (lf 6375596059) (lf 7084369463003828371480) (lf 1071971067906162768) (lf 6375596059)) (node (lf 46734412161093) (lf 7896107285733515526202) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041039229092) (lf 134703328297002) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227973) (lf 891794094777647124) (lf 3227973) (lf 3227973))) (node (node (lf 15637815433) (lf 9150359765465805717532) (lf 15637815433) (lf 15637815433)) (node (lf 128107132035209) (lf 9150620994035402981440) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726117) (lf 675614712641273864) (lf 15906726117) (lf 15906726117)) (node (lf 3359083) (lf 7010591492808599076886) (lf 3359083) (lf 3359083)))) (node (node (node (lf 385055) (lf 123157382692916) (lf 8560081973902582349860) (lf 385055)) (node (lf 93696104703966975552176150) (lf 981879284283686956) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 9150611998930776129622) (lf 1761367) (lf 1761367)) (node (lf 1941693) (lf 7674728314962298044424) (lf 1941693) (lf 1941693))) (node (node (lf 48932092911641) (lf 126458467762266) (lf 7305793455477668479024) (lf 48932092911641)) (node (lf 12953559213) (lf 9150639001836842729524) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034775) (lf 1103483073708097556) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277089) (lf 1044925280483049484) (lf 3277089) (lf 3277089))) (node (node (lf 106113677893785) (lf 8412580072309605793816) (lf 106113677893785) (lf 106113677893785)) (node (lf 125358554316997) (lf 8265123232001670463546) (lf 125358554316997) (lf 125358554316997)) (node (lf 135805324288199) (lf 134702523039800) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457357) (lf 738671708655091732) (lf 3457357) (lf 3457357))) (node (node (lf 10994736881380318601250) (lf 7822284264148849655836) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 44535388921925) (lf 8043744296414825070664) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913489) (lf 828737101985169416) (lf 62129856913489) (lf 62129856913489)) (node (lf 3375481) (lf 792723697592205338) (lf 3375481) (lf 3375481)))) (node (node (node (lf 82814444134824463330082835) (lf 105565599039546) (lf 855775192826593318) (lf 82814444134824463330082835)) (node (lf 31339772813337) (lf 7822239241346715402292) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553853078) (lf 1026943867859796064) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3227907) (lf 1071931485487562760) (lf 3227907) (lf 3227907))) (node (node (lf 828750302635278484) (lf 16643981424) (lf 7674737348549831868472) (lf 828750302635278484)) (node (lf 12953575611) (lf 8265042165009354391606) (lf 12953575611) (lf 12953575611)) (node (lf 6510288929) (lf 134705744511002) (lf 6510288929) (lf 6510288929)) (node (lf 3457325) (lf 1044931877552914444) (lf 3457325) (lf 3457325))) (node (node (lf 10773132750418740527108) (lf 9150503878454858579992) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120453701) (lf 8486403099391829803072) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642343) (lf 1103512763877933126) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424599) (lf 8781478922788425629716) (lf 3424599) (lf 3424599))) (node (node (lf 1062952877965025444) (lf 8486466129995403804700) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6376005711) (lf 9150611991234194735176) (lf 6376005711) (lf 6376005711)) (node (lf 1666396739890462770) (lf 6493992579054663139336) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 109961363914776) (lf 127550328487962) (lf 109961363914776) (lf 109961363914776))))) (node (node (node (node (lf 1409359877) (lf 125354795368476) (lf 5906186266) (lf 1409359877)) (node (lf 1466419) (lf 8412535047308448284716) (lf 1466419) (lf 1466419)) (node (lf 123159329734856) (lf 8265105231896812109908) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986798679) (lf 855758700152176648) (lf 7986798679) (lf 7986798679))) (node (node (lf 30238247673875) (lf 128655746220096) (lf 1044926379995103270) (lf 30238247673875)) (node (lf 16711622839) (lf 9150449850652492824628) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769369) (lf 1103483072902791176) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260687) (lf 82466190835724) (lf 3260687) (lf 3260687))) (node (node (lf 103364831715476) (lf 8412490000317058220056) (lf 8560181070686570725444) (lf 103364831715476)) (node (lf 106115288670369) (lf 1026920778115612726) (lf 106115288670369) (lf 106115288670369)) (node (lf 128658297356515) (lf 1103478676869480486) (lf 128658297356515) (lf 128658297356515)) (node (lf 3440955) (lf 675621310784782356) (lf 3440955) (lf 3440955))) (node (node (lf 15637815463) (lf 9150593950447406153752) (lf 15637815463) (lf 15637815463)) (node (lf 99135754527527676485877828) (lf 8634058116775067467840) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925227) (lf 891787497707765768) (lf 1925227) (lf 1925227)) (node (lf 3514795) (lf 738672805079711766) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205143286557491204) (lf 128654404042796) (lf 792723697592254500) (lf 9740205143286557491204)) (node (lf 101716973625493) (lf 9150485875051465343020) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531272257522516036) (lf 1035944470044786772) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8121032761) (lf 828737103193374728) (lf 8121032761) (lf 8121032761))) (node (node (lf 48929945346069) (lf 123159530176596) (lf 1044943972181000234) (lf 48929945346069)) (node (lf 1414164371814629402) (lf 963869283820683316) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14899962066) (lf 134702925594636) (lf 14899962066) (lf 14899962066)) (node (lf 3244315) (lf 87963749056524) (lf 3244315) (lf 3244315))) (node (node (lf 1318945) (lf 819738702581776408) (lf 1318945) (lf 1318945)) (node (lf 55530505150469) (lf 8486403096093294919738) (lf 55530505150469) (lf 55530505150469)) (node (lf 1892455) (lf 134705744511018) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 6051252713483388846100) (lf 3227975) (lf 3227975))) (node (node (lf 1044931881714614408) (lf 9150395794262824747036) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1044949476249747592) (lf 8043699260418551283784) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906676909) (lf 675614713715015688) (lf 15906676909) (lf 15906676909)) (node (lf 3244399) (lf 855766398478565398) (lf 3244399) (lf 3244399)))) (node (node (node (lf 2214731789) (lf 12080513076) (lf 7674674287159932289060) (lf 2214731789)) (node (lf 105015777091735) (lf 8486529189186280128556) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641372183) (lf 9150639020528540401750) (lf 52232641372183) (lf 52232641372183)) (node (lf 16510730462) (lf 7674737322161552801800) (lf 16510730462) (lf 16510730462))) (node (node (lf 88520954929301) (lf 125359358771296) (lf 936845485422542896) (lf 88520954929301)) (node (lf 12684992669) (lf 9150422830154240180278) (lf 12684992669) (lf 12684992669)) (node (lf 123710025195735) (lf 1103496267847827476) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211559) (lf 96760244813836) (lf 3211559) (lf 3211559))) (node (node (lf 105563922071704) (lf 7527172385566955733016) (lf 105563922071704) (lf 105563922071704)) (node (lf 56630687883331) (lf 9150593969139103825978) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143297191) (lf 1103509464403476536) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244369) (lf 792714901499232276) (lf 3244369) (lf 3244369))) (node (node (lf 24741897609229) (lf 8486367050803601473564) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920104516) (lf 963880278936961096) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856716849) (lf 74772696481800) (lf 62129856716849) (lf 62129856716849)) (node (lf 3539321) (lf 1044925280483049498) (lf 3539321) (lf 3539321)))) (node (node (node (lf 46732801155093) (lf 117660227125306) (lf 6789194543922755797030) (lf 46732801155093)) (node (lf 66524279136281) (lf 8412535051706494795828) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426882133) (lf 9150639026026098540640) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 738671705165299724) (lf 3383707) (lf 3383707))) (node (node (lf 50031738724379) (lf 7379400274593406222360) (lf 101160975941688) (lf 50031738724379)) (node (lf 1581121) (lf 9150503894947532996662) (lf 1581121) (lf 1581121)) (node (lf 123710025212065) (lf 1103483074513403936) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244337) (lf 891813885987192844) (lf 3244337) (lf 3244337))) (node (node (lf 15369412773) (lf 8412670144302153367576) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852103) (lf 8265060184905422045248) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129454227529) (lf 1103512764549021776) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277145) (lf 936830092259754004) (lf 3277145) (lf 3277145))) (node (node (lf 7449485359) (lf 8265123215508996046876) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 9150639012831959007304) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 738665111585325064) (lf 2007219) (lf 2007219)) (node (lf 119856968712216) (lf 891809487940616218) (lf 119856968712216) (lf 119856968712216))))) (node (node (node (node (lf 2483134469) (lf 98967589650476) (lf 6789149504627947126816) (lf 2483134469)) (node (lf 12282405043) (lf 7379562415175108132908) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 963886876006727764) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 999873890375516168) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517438318590189256710) (lf 117661166649416) (lf 891809487940616234) (lf 84023517438318590189256710)) (node (lf 12416622745) (lf 900818889037381684) (lf 12416622745) (lf 12416622745)) (node (lf 103972048137830297584074776) (lf 134699301814280) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3178773) (lf 87963077918732) (lf 3178773) (lf 3178773))) (node (node (lf 120958896808084) (lf 9150359763266782461976) (lf 1044942872669519940) (lf 120958896808084)) (node (lf 869299194036617376) (lf 1053942375879884854) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57731139018789) (lf 1103490771497566246) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162431) (lf 675621312932266004) (lf 3162431) (lf 3162431))) (node (node (lf 12416589989) (lf 1035911484695953432) (lf 12416589989) (lf 12416589989)) (node (lf 128106595147973) (lf 8486511185782886891584) (lf 128106595147973) (lf 128106595147973)) (node (lf 1630363545429098538) (lf 1071931485486940168) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457381) (lf 6789149499130388987926) (lf 3457381) (lf 3457381)))) (node (node (node (lf 24740957921293) (lf 100067638165556) (lf 90164919877668) (lf 24740957921293)) (node (lf 1499191) (lf 8412670155297269645356) (lf 1499191) (lf 1499191)) (node (lf 121510330785989) (lf 1117009263874408532) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905708437736) (lf 8560117987306438590472) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 31337759301641) (lf 136353669906516) (lf 127550328864810) (lf 31337759301641)) (node (lf 12752224443) (lf 1008905280094470196) (lf 12752224443) (lf 12752224443)) (node (lf 14832853149) (lf 16442392588) (lf 14832853149) (lf 14832853149)) (node (lf 3375389) (lf 87965896540172) (lf 3375389) (lf 3375389))) (node (node (lf 53328528777233) (lf 8264979098121896673304) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747322053) (lf 918836586081779770) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273252903) (lf 1103490772168654896) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408201) (lf 7010483405318030360596) (lf 3408201) (lf 3408201))) (node (node (lf 25841543503907) (lf 7896026204447548293148) (lf 25841543503907) (lf 25841543503907)) (node (lf 50032947060803) (lf 9150503904843137646664) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856929895) (lf 7305586267904576503816) (lf 62129856929895) (lf 62129856929895)) (node (lf 3482023) (lf 87963749056538) (lf 3482023) (lf 3482023)))) (node (node (node (lf 3288473609) (lf 112162400469046) (lf 882795692824231972) (lf 3288473609)) (node (lf 7010591510958326464662) (lf 1035922479812231212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038389123694614) (lf 9150593986731289870426) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 991329) (lf 8781541966586139164680) (lf 991329) (lf 991329))) (node (node (lf 101715631349911) (lf 126459138850916) (lf 7674701319752812838968) (lf 101715631349911)) (node (lf 35738356211743) (lf 7896071254737473241142) (lf 35738356211743) (lf 35738356211743)) (node (lf 123160269373654) (lf 1103472078725873686) (lf 123160269373654) (lf 123160269373654)) (node (lf 3326247) (lf 4966400012) (lf 3326247) (lf 3326247))) (node (node (lf 1008911880453062808) (lf 8412616101106624823320) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 98531217821735768226848774) (lf 9150639005135377612858) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8781695141208057757862) (lf 1103490773510832196) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375445) (lf 6789194534027151147028) (lf 3375445) (lf 3375445))) (node (node (lf 1351104630041640972) (lf 9150485866255372320796) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323589) (lf 981894677446475848) (lf 130306155323589) (lf 130306155323589)) (node (lf 7583965233) (lf 720650709988802568) (lf 7583965233) (lf 7583965233)) (node (lf 3383707) (lf 91264431472666) (lf 3383707) (lf 3383707)))) (node (node (node (lf 83418980732527781374738436) (lf 126456320278586) (lf 828753595867791398) (lf 83418980732527781374738436)) (node (lf 66524816023577) (lf 837768494254080052) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332287348761) (lf 1053967664647323748) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260681) (lf 828743699054886924) (lf 3260681) (lf 3260681))) (node (node (lf 10404368998033204142098) (lf 8412417942723020161048) (lf 8781587028970692018232) (lf 10404368998033204142098)) (node (lf 35737953509409) (lf 954863184077553718) (lf 35737953509409) (lf 35737953509409)) (node (lf 123709958095008) (lf 1103473179177041956) (lf 123709958095008) (lf 123709958095008)) (node (lf 3391797) (lf 1044936275599491084) (lf 3391797) (lf 3391797))) (node (node (lf 10846928735012479320070) (lf 8043744270026546003992) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964745) (lf 8043735284817523802176) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196226605860044872) (lf 1103509466953613406) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3391835) (lf 828744798566563862) (lf 3391835) (lf 3391835))) (node (node (lf 4228243495) (lf 1026906484464451612) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 9150548943038434689100) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 6494001586253917896712) (lf 1859795) (lf 1859795)) (node (lf 128653061865496) (lf 891813885987192858) (lf 128653061865496) (lf 128653061865496)))))))
set_option maxRecDepth 524288 in
private def p32592 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c9c39847918f221eea388c7910e211e3e3dc878e8eef1ee43bb470f8f721c3a367c7b90d9d19b63ed866c8e5b1f6c39646d18fb61b422f7c7cb0bdd1f063e485ee8d3b1f1c2f7466f8f8217ba037c69d00dd004e33780128cdb19b400946698cd2004a90bc05d004e485a8ecc02b23b1474e036802923a5494611b80e5011546ce30f91b2a36b18848da515f8c0e457a297c6090a5d18fe303863e888f182c223452d8c1214b229ac6090a6914c630485308a671824299444d8c161132224c60b0891111630584448897182c225423b8c1a08ea11ec60d047908e630682388c87181c32146418c0e1902927c0db23f91b8637081cca49b037c0525217a42e00c2925c0d7014949262d886528ddf1efc37752478a2616aa922c6530b6a0a6c0bd5243859e079a08cc5b50ca5045e08c8651022d49062dc81e69e87188431f47218e42041c0828e868e433afc0848f428deb07d403182fb04151b6636c87cd0e420ba2371c6f50dc548fe06e80a4a40b13e426f47258f221c92172c1ff005604b490282e4a47b194418c51bd83fe04b415891bd05d61b643e687208e971c9c3a546b38fb21aca91dc05903b2007c02351f986c211b234bd1f9039d0606015818080a71a5c02946d58daa012a902d2050e4148e617d8144a46f1ccc33c522f8a8e1f0c3d351d983f246f23a3c7db0e8d1a4601380530d221f6433c8035000a1f7239bc05323b2027a34ac0530d221a543ec87cd0cf21cdc9178358a46b0e1c2055233a3e6052a918c027245f001c01a409d84920272916c015009548ae33e86e48ce3017c1f98670a4530fac013832906f60d6a34dc69b00a5489e02986910fb219e401a46718702009c33852258d22014a3eed1bf03011f0e3ee87c30bdd487e013921e85cb0ac417252238cfa1bda910c0b900ba00e60138038a43f006401851c785f6083a36ec4e908210276013809d0f221b740bf800d000a471a04ec0270d021ab404e47238f721c8a8e4c0532392052a90ec6a90d6d47360098053239a19b2374c7910dd11cbe3e6872e8e7b1c9c39e521b8e4a1e4435d5219a35a480236ac6d500a51a4e3498052a42f47cc0a252158cfa1a22909c2b10395484621284cf09511c563ee8714a41f1d74393868ea41b0734023868d8dd21e44346520b82aa14123bfc7dd0efd1a6634c80528ec31f743b05209843608b28bcc21b056d1b8637091790415481e1478318a40b1f3436c91bca407062c1305201843608aa8ffc0f723dd47f612b80a4a3f70c340ab51ef843647ba8fcc053239a1b8a8fbc7d90dc147d63e686d8a3e71b3433ec7cd0cf947c6014805323b20282379c6f3041d47be11591a3056d1c4e3ef8712a3db1b8c37a820c8d0f1f6c34351b9a37208328f5c523238717bc8e18798a3d31f6c37151df82a60c828ebc02b23bd1b5634887d90d0919ce02c81d9041919ae36a86dd0cd619cc33c873b23ad479e34a80528ce3014c34886950cd619c433c873723af475c01a51e580a60d6c34a91e38f9a1cda8f0c6dd0f221cea8efc16503010276018800301394776023820b23b71a1c37ac7db0de91aa63e686a8a3b31aa43e686948df719cc37d51d7800e0d6a352c7d90d49475601887bd80a61ef433c46b98f721ae28e2d1c50da9474e095809ca3a30bfc10551cf8fb21b5235ac7db0d691cce3ec8732a39b1f6c34951cb8d92051a8e4c7bd0d91471e04e80310d4a47163ec86788d431b2c3ed86a0a3871f7c3e051c18ce61b728dfc6dd00a619cc34c51bd82ca05fa8ddc20b2373014c37987bd8fb21a4233ac6750f7946de305833f098e11128d1d1a30e2546d63058640a367181c2c3863ea363028c13251af81ee04328d6c7d10dff1f7437f51a98c1a46a28d5c61706aa11628d4c21f0475469e311860705261902384c7df0e114696305842b0992021422351a38fbe1bf28d0c4230871467e04c824c8efb181c3be47c58f8a17ba3b1c7d30ec5467630e86588efb0a9432046778cee1df4253519b8f0a1e5c38d51998ebe465e3ef877ca32b0a9418d5193895217bc3c087d30f8946463af876b8fbe1daa360c6c10e031f4c380518f884a12a28c6c61b08fe026422d518b85a2194a8c4c33900261cac3ec8668a30f1824296864d0889461623a9183884210da782cf0503b243428c0c2ef057945fe306829b059a08e28bec0d701150de68be8e6906f239628bed16f1cd60df472b517b841a1b548bcc7d90de545de16482c0a2eb189c236517388ca137a38fc7d90e3d45c61678652a2df0e3c1bb8e5ca2d3137c8b4846ca2db038c01e4001800e000c00083ed06ee11541ac809f22d71ce4355c7b90d55153e1b285490a9e18128b4c62709bd459e31f861f0c420daa8b2c0dd02ad458e26183e4a2c317e42ff846aa2bf187c321515d8c4e312a207c3eb081d456e06e81588f131f643c4515989860fa28abca2d05922caa322c6070c89455663891538c0e1874320515189f210728a7c40b0e661f643a9446f8c3a18942ca446988de17ec234514d89f6194a27ac4f50ca5452e23584690c5645261ce8364a28f0eac01e5145874a0d8a8a1c3a50839450626582d70ca544fe26586528b430f042d0479b8fba1e6a89ec4c30ca544ee30185fb052a061c1325139878212b289bc21d05ba0ad2899c47b080644ca89ac4050812301a899c355072d) (ReplayFast.packedGroup 6 0x4e1e430848910c94e16445848911214e0e262938182a204729bfd379215246949bec6611116122494d8890a6f34de442e827b107d4de613a8271108542a680290af05624382779c0a520a64d9c05693790c9e0b5c16882d505ea3bca829c0df01b6045a779d36510da226c41e885905ba09b48548ef3038a075c476925b20a54de605280ad26f2053c926815126ca226c9bdc66711b94de605280ad022e047406d84c526ca4dde94f88dca6cf02b49b3936526eb4dcc4425027a00a3bf40839026a6e7197444153718cbe21ea9b3d37126ce22129b8c0a505464daa9b7cf2d02163aaa9b6c105020e3a029b5c66110dd4da60848ec0a6cf0aa405253658c4219029b1c42f09ba12da9b0cffb1de604247b2535f9de6041c812535d9ed640140848efca6b7028c2158445254211b29acc1f10d3119a601581610cd14d5e1fa8744a6ab05840b75353861e0bd29a8c5790aea2fc29a5c56f0ae615ac5f6534182ae4d04155934b05aa0b0417a534f8a1614929a6c3d1079e3a0a9a5c22105e94d060ae86210c824d2c30191fd26814d2e17a815726930b2c16053479d16030473853458ef61a0a9a1c3ed06f64b241af53418c424cda99fc1d3039547b62cc91eca67b005499dc3d100914ce625283c48d1b0754023868d03954cde26d846aa66b04ac03680fc80170fdc2cc81fd00b60f44024868523ee1ca41e383c90016004496a80f9039d4976011925ca667017c018533180d201b4739532f8cda19ea39bc0290e6d4cb609580fd243a027a995c16303ae072a36cc1fb02ca092436c81848dc707c410586e3039507360f8816303a60732994c3fb0a760d6a993c5d7041d4c9610f82d504750a36311828d0c814c8e176822305754c862848522a63f10842398438a63b1e943cc51eb8a1247aa98dc4c509fd4c661528644a62f1304329531589821112989c42d236d4c462168444a61f0a9c320530d8b1e18fa985c5210f3a1ec2984c70704554c1e25d842d088d4c1611082c0a6071d843cd85210bd210da980c42d08954bfe2158448a5fb0d0c22652fb859a05dc11e52f98856111a97bc2cd0ca54bd68d19208a5e718bc0518262a5e3054c18d52ef897e12c2976c62f014611aa8c3c343230d4bae3c0876308710fa61a083e8a5d31cb43aa52e7885a12ba972c2c90ca54b8e0428446a5c301f408852df8a2614ba96ec21b05714b6e1098318a5b304dc28252d7884612b296ac3f70e894b4e168811ca5a312f425a42eb85620baa967c6870e694b36194838125970d6c964d23700694b1e3528684a57b042c02350d38036017c1c68034a1a314542d250cf898a048275fcebf21a60e2c8674ebf86ea0dfc8684de9a57a37a402a8ebea57b017495e52c58b720f9a938c04724e2051a90bc2fb024e485a26bc42f0972135c25752c388ca0d8a960c5af248d47b60e9816323d94afe187815ca57b015c6cc52bb803200d295cc5170c09099e0fc816504cd4ade26d84fca56b1cf41ac469783f60ac434b52b3862a194a958c08f09920472957c42b08894ab63d58781094d099e158824304cd4aae1878214a553108c25352a782c2487c8e2817ea54b087c11c52a385a20c6a950c39f06c94a7e33188eea53b0c44329529b8c4e136c32d5299802a0e1c1ea929780664a5690a8048a5271a0c3ae8410a52308dc947c0db01154a362d885aaa3971a948e5528b8a2614b2944c30b04ae0bd2943c2f704294a160e88214a5071424292528180aa49fe00a8030a4fb13e40ad527b856204b407e52798a2a16aa93bc42b236d49d61918358a4e714dc1b252718d0e1b2a937c23f014949b63518688a4d70eac20b5269a3e6051a8b3c67d0d461aa48b38032a41b018c085801d2419499e10d82b4a4cb0f540245263898e111a906c1d5241949862768146a4bf181c329525d886a01fa92dc5ab0a2605ea92cc165239e47dc0bf81cf047e0ab417a52578c3a069c31f5255898e194a929d1c523b148d63068607055507a633786fc83cb07a432781e4a3db07c48f681cca4570e7c1a652258ee21f028e3c2ad05ee0bd28dec67d006145be2d981ea8dc3074c0b186e0a2cf01fc23a809e9e870834332820a8fbf48ac01a47dd825e1d123edc62709b6195a3ecc7090df91f4e02c801f03b247723e6c7cd014d1b9637291f523b11f36317826084cf073c37291f502fd097e12f85fd04cd1f2e8f0835a8dc307c437047c980561f72335c02d0cd51f1e01591bc8f8b018491a46dd87de1b723dfc1f5238d1eee303916686f3159c1bc47b9872245ba01ac027006900c60138030806f009c01b4033804e00ca0bfc02b02fd0d76016835c86b700b41ad4359805a0d621afc02d06bd06160158184830700ac0c140a18052028204fc029013d1ece3038f428f571f4c3e2476f8fa61dba386c7d30e191e763e9879c80271f3400947978f9a1eaa3bac7cd0ee91b4e3e686d28d471f3435147458fb24892334c7d90cd11ca63ec87448e3b1ca438e47078e521c1a378c7290de11b1e39486c68d631ca4358406f8f2e01ba3c2c7970f091dc63cb87708ecf1e5c3b347518f2e1d423a1c7970e851b163cb86c48f5f1efc3d947a98f7e1ea23a7c7bf0e9d1d063df87408f3f1efc3cf466f8fbe19ba3d6c7df0f5d1e963ef87a48e4f1c9c3d647938e4e1e4a3bdc7270ef51d76393875c8e63)) (q (ReplayFast.packedGroup 6 0x93401f8111021e04dc0378205060e0a140f0849c850b01c40b38229047a2162037cea506423a9c32782cf059a20f40e981c51d42496c476403fa6ce01ec056938526ca21b410e809525123bcc40e80df26c6235407b82b70e2e1c34126871b0d8a01bc0868071007e01f445f842b088e193432884c7116601149b6883c807f007403880ad014a4d9417b80af10b20b3411e828502e61c3c41e867f007e00c4334830f03423712334c321247e0c9e6e682a783aa372a037d36700f602b4052938526ca21b410e809525123bcc40e936311aa03dc15b87170e1a093438082f7015e04dc085805700de3efc1538859059a08f4190828503421c3c6d1867f24fd0a9e118816703ae20f4128c21303c901be02b8ef300f602b4052938526ca2074085936710da087404a928926c6235407b82b70e2e1c34128817d0e361e143b187010e3a1f8406c82a71b9637540fc81650cd2216404388bf084610ec2f7806f09520c9c010812907ea4732334c23102ce075c0d9849d842620f2153cef3221a015c03d881d02164d9c436821d012a4a24056938526c6235407b82b70e2e1c34128824d0e02189c17b80a5015e005401886790cfe1c3c142822704620894048842b0c0a141c3d58427085219a206fc2f7014a02bc05680df26ca2074436821d054e4d7c7f38eab056e1c5c38d87010e1a1e1424e80712496036418f8fc51ba2015c00a8031042619fc41e870f03ae08c41424f2d899a196a24ec86d05ee029405780ad089e025411d8f2d247e40346e8849d04a2179430793630cb6235426684a8893b3aac02a801d1fce07e40b280310cf219fc8e7870f0eee0604142853700fa12741b6837f06ca40229afc0ad01ee4d8c46a42a7a6c23fec925935e81bf0a9c06f881ca70b4a2403d8ef3014a02b417a938501be0aa440e5385a6ca226c3339379a536237206fc0df01b608ea944c07b26ce0294056928926f24df61549364a6f321b416e889aa51302b4052807b05b64a2494d9376a02b23bc46e935d11da4dbc2dc88b308360f042039014a6df0b3c9b6c21303d54d762d985ab0be645c297dc1c50572167c966c7af0e314a26153936480f701ec05682db25364e7a919c79f0a4145960e280f71fdd3efe7528fbf02163c9a7f9c0150e2b0fcc966407b9de601ec388c65d103501ee03d9367015a0254388807126c619749cf886b11a6130410e861501ee22f415b84230e2e1c343b1824d0c7210e2388c0ad26ce01ec3888ff3014a1c54944830f273e136c261850301ea414e01d84189e0f03dc4684715814a02b49b186271fe6194432681eb0e2a4b042d585150b5217fc32a865d107219749cf88e111ce055426084c30ad6119c28188bd11620d3c1b283a3008a0cd478347158c9a19440f580a5015a1c54431882110d203dc0e28feb0782217c32f84c310c91c5604a821d0c2a1c54385824d04d60c840aa8f3f273603dc32f863911b207147f647158e2a0adc15a865f01ee3ff40e288d909ae23427fec82f09ae20c27f9c0a51fe6194406d924b06353fce052823b02aa4e7a7f0c65f11b13cfe32f88308e234e3c779938b05ea01ec7799367015a1c449b1888c84773aec11d47118c2a0874052809501ee3aac80582b70e2e1c343b1824d04ea4de479f84c109861c44445888900e2108c1e9843a9e7f3aac0ad88911f8a042c7968087274a222a03dc0ad2152029403d888d05024e6a75dd36d1e7e042475d488d8cc2223203dc0ad27424be4779936700f60bd4388929b02b648ca388c0ad26fa4e2c05280af01ee4e8c7f6900d22ca49340fd82e31fc101ee05680a500f60a060aa939c84774dbc7e2407b85ee02b49d092f91de64d9c05280af20a648fc926939101ee08ec430938726ba3ccc7598dd700fa01ec02a828100621c44340423b815a4be4926939101ee197c45b93ab059a08ec11e8601270a18e479584351ffa3f9475482cd047a183497d8173069e20c40ea81c51fe623642d892b2a70b3acc7f681731062071402288d9251a22aa7f0d35d1e66405c7598dd704860074013805500623f8433c818925aa1d1480d83f30aae404a829c0ad27424be4779936720a648ce404938701ee4e8a829c2f7015a4be405280af012a414c070829d272203dc9d1865f116e213c246807d1ce6368c9c28f23002a015401982e324654e8e9d18f32a0a703d49d382db063e0c6c16693ab275a20449d49052a75b03dc9d682710486212424481951fc14eb67e18ea902163caa9d5c815116e213c07b807d04e23caa9d3c0f50c2a087432f881501ee0adc38b870d049a09c49d3884ea75309c440393a7859a08f40d08320a5ef183497b53a58846122421c93a39f96042c75953a1815a492c9ce939f8cbe197446d539d89b613fa9cdc65f11954e6632e886aa72f052c8ded1bd0d994e5632e8856a72710741f253918cbe20529c7c66110b94e2e330880ca34b197c448510d8c1a182c04850a9885e12d2829c48921513bce9b380a5015a414c77991a5221a3bcc0529367012a0b6c17a82d1029e4e0c08b807101064e2c9c6c65f10c94e2e9c293898cbe213a9c2c615043a09c411687d98fb20932886d10d26ff0b440a7831aa34b1934327811d2496047a886d1a526fe183416a80830476194c9c18601099612fc2d58661270a22244468897078242ec88682b1202d) (ReplayFast.packedGroup 6 0x3c4c04c882d0cbe19a441848d9883e108c25a882e91970f9c1f28413069922be211882d0cbe3ff2455c6f31e7d21de10982cf04d607ac0f2864d0b7216cc2db81670cba21ac47088eb1162185410e850b0536215c90087030dfa1e7c3378525083e0cac19a84451179219629188638f3e1c0a42fc2a526e6037a42dc17503c9212610c80730459205e10c822c86270a8c14d808a80f30a9406f803f00f20c4c42d46f385a2232a18bc62b23f10c4e30a826b05460a6c3f5884104320c4c045880b00e608b437e87050ed61d9c32f887b062e21d41de88790cd221dc2428099084a116c78b8f1f094a3ca2334c4c125f10c5e2488439021e108c43b84d710f10c4e168871902a64dc203cc2a501be00fc151829b00f20b4438c8317061a054c189938d11b20a8c14d82d10e320c5c1868153062619a440b86f31092076474b82491da121267d2824920d51bce0cd818903321bca40bd09d03b23b6a379c537025a0b8440b8edf1d2e3b5c7718d8d005219c402f8edd0aae3b942e886f2902f14dc0ec801f1f4a384c85290a10052015438a909f0aae429c96a86f30cf215ec01a46f387ee17143c886988cd30a8c14d82d10e320c5c186815306260bdc334903b20623e5c761903f206e04b4170819b031206640148059208614dc6f68671207a155c82285d125aa1bca334c65f03a205ec9608609031a0b4438c8153061a19a4922811f1156023c1de88648cd3132c25f886511550c4e0e881c50cd20ac495883131d8d19a60e281d11d4e19a4189cfbf02f501e614d82a303a20a9406f826b007e022c03c8317061a0c4c0ac88171092071442f88631e523a9c3f986690c1613040c6817b248a3aac9608045115d218e04580f705623a7c74081d51ec1217e0e281d1107e1fa4434807325823ca40bd8867056205ac763484982b20c4c186831701160744424883f0fd201cc6658f271cf63d5c07b804503b2218c42f8f4909724912424c08b11b203dc9af8e9f1cf607644244e9f8fe60ef43fb8073109921264248f5b1e9209240c68f5091b33a947be8fe31fce09240ec8fd9031a3f3240bc809100e087440b88d905723a947f1871703b21c0490048d983a2071475388190cd24b040bd48178fc6056494d8813090a02647d481c505622064960880703a205ec40b816b1d8e40ea03cc2a501be1c44151829b0116074401f8eb7038a01e47948fc11d263a7c05887ff0fce4b040bd87fd117705ac7504079854a037c151829b00f2022c75b81c5056203dc75d830b060a22ec46c884c917742a425a84b3077a4124462841f099a22ec4348fcf0ffd236607b808b1d6e07140e888d90fee4b04039817b119a05ac09fcf37020e39da03cc08b1d6e070c0e081c5007e193403c82b126c203dc75d85a90b5619542ff84b7233d01e60458eb71e521fcc26084c71f823ac47498e9f266200a409280b10ff61fc43f3813f00f24d8c1de87f6a6c70eec1df91cc9f8307540eb810b1f82067c7de4f299ce607540eb8f29033e3c92755ce931d460924755536191b212e47f0535f9dae04247ab52b183ae074c77452898cba23aa8ddc2db0639467e32e88d2a09312d425985ff0b5a195418e4fbfa5823f82753c1d703a63a9a763cec703aa41227d3c50b0a453ce626c84b29d6f3efc75b810702123ce275bcfbf1cf6041475b4f078cba238246ccf071031232e26281530239219643288cb1f4e23628c8c3c10b3940c681d8f97049240c2859c50b038a167a838c3c1094d3c6e24591a09de7087483843bd89760ef2424cef3202a0c3478d47f3a16621243f3807d0fe5212603a8073109142ce3f1880700ee2042838c61b01323bcc12650159e2639c40838f149de73c5c1588f12853b186c8cf410f884211e421c40df84d62214436810f1de6207407b88d5053a12e425d88dd117e037c10e807d045a1c143b3931f26c6232214ec885021e3bcc40e80f711aa21b410e826b215212cc25a88c9099a107c21688bf1f9e200c14e885900fa08b43828767263e136446e4fcf8c36026423c807508b6464421c4ef385a23f3c779811c9f9f13149bb4fa7838a0f048598fa7049241c2779c15326ed1c7603b870d8872127611682e38e0e1da2087c10f103a0b44151829b10b21274171883d0e1a0c5c38cd2b1022d1c36334816b11c64b0447681c51d4a07647f146699d423f340ea8fce893b0a6c42c82a305a221b410e826b02ce067c8f7920105b61bf418e871302a60ae424e883d02f6071496088ec893b0b440f5864d023e405404788d5077b10b425a42e385a207940f68317050b193408e4251838a3f9a087c10f04a2040c151829b1006022c42c80731ce63c940eb8f2684a3040c151819f0536200c045885900e639cc79481d51e4d043e436821d107a043c17082e3054620f41288803107a0b3c08187e105ee067c0b981eb011621642d985b900e623b44598e731e623ca402083bd2375043e13582b70e2e1c0410981e502ce480406fc29b10b100fe0529385054600fa03dc1e5107900fe9c293671de601ec94480ad26c6189c9b2881d10da235410e80f7056e1c6c3c2803f0bc6179430c84ad095223a426686570b7a172447692fb078220f4459806f8b724dba01fd36725123bcc03d80ad270a4d9440e886d043a037c9b188d501ee0adc38d86c50e321bbc38b870d012a))) (q (q (ReplayFast.packedGroup 6 0x15dc2ba8bf297d72fbc9a58beaa7ef05840ff817ea7eb036404653f3864a0f3c1e253f18a960d92063c0c700614f8606593e0a667005c99952e987060f54010805b07da0c8c974906b0e6a478c39687570672122c20552e987060f54010805b08f211fc19c92e908154fbe036812b23994fb623c847f090a30ba9f5c3ad00791d262a28748a7d3108c21b53e78dae06029acc4a309bd1ba60e586e926b13ace08581051d654f960ec816103e61f4c9f282f70d121b4c8fa935502fe089c11f82aaa7cb076402353e38b6e0d2a04ec13101394f8602e8030a4d3017493453dd82164f729efc1650cd94f7602b8048a7b70074084807ea4db007402b926ca7b316d42ca5269817249a401853d783b2012a9eac16102fd4f4e05c8f40a1cb1da438382329c6738cc71a838b21c938ce1bf83711c654f461be83891c954f3e1bd90faa1df0e4487753cda79a44541ca9116a79b0e2c1c69128a7970dd41c0837f223d4f261bf837b070244b29e3c1650f914f160fc932aa78705ac11993c190c6149a8ebc1f923ad4d6e317935aa37307648dc53bf9cba0dc472953bd86e238a21a9c1f302c2076436a804b06a61a248fa8180a7770bd472153b98c3a18fa9dbc2a301154ed605e812502954ece2e48658a24f449c1c883932251449e8928395224d4ec631e866f0f9d4ebe288852ea75b17fc2fc846ca27f076436a45638c1a44fa04ec1ff0139157e2b185f90abd4eae2dc9170a3ab00548ea53a9a1560754862526d821649b27e3d3a91f8e042475e53a98216041475753a781723c829d2c32907894e8e9d08da51b06041c6d153a1a742361c0848dc4a743042c0828d84a73705ac29345298a520d2a936c04924da01fa985c29726154b2e008800525950cee19d872d0cf54e662848520a59f4b3c02453878c460a4c32153858b6e194a9b9c07708794db631182990c814d9e2ed9320a6c7488c10653618c32470a9afc2a522a54c961549152a64702c46dd4f8f9f1e032c05c80c31e313e3e7c78f3d017e3c527c7c0b3018e3e3a985c6230c854c262658158a27f0b5489f525b897e194a922c07724121c143b3810ea3f30b8c90451ab8a2215828c9c617244a46aa850c077263d427e33f873906f60d6400380328cd719ac0c0506b86460dc41ac504982c21d2610081808e5f0d6c02881808d770fac1e783c506721cbc3a4400d8c521962001c2b103aa1aec07e8003001a1a3235dc6bb0d721ba43459213000a011a818c2cb227d1a360f8868c814304ac03680a09ffb035c053418583f206127f8c2d702393fbe26d87db253619a49ce8ec309fa492c12d842b0c16119c22291490aa618127f2c7af0f05279630986150cbe197433088db13ca231a555c2c52645279626d88991eae21aa28dc6fd0e0e19bc3eb851b0c7926ce4d98aab11fe01dc4f24aab80e601f44bb49b3925226cc03a8aaa9fc7087407b91929faf0b143294fd18c4a195a7e7c42b0c5e18127e6c36b07693f0631182970c813efe1998f7d8a1614827b0c62f08d5179e2f285e70e193d6e262850085170a2c9924f578c520bc432d42858c9e0a1278fc5111e3d3d461eb87518ea21e8279fc62f08cd3ce6285930b0b393c9e2df850f0b393a7e836907f0b324222749c66311b933ae28588af8a46176e98487a282f316dc0bc81ec8b9b084c0b981e481bf037c122c8af26e9037e03c91531e4e1bcc74f80df00f200fc41e881d1d26130c1228f3911a9091641e88ef09861bcc40e821d01ee3cfc47681c51fca3df412382451fb23f9c0c485cd1fde15340cb8ff10baa3f8a2e6c1c519d6176c2e68fe325f60c1c28586530b6a238a79fc4c3107a4b042d88ea311c6458c2d5860b0826145432988a911d21654166856d10b205ec0b58fd69d2700fc45980451e7e0714476831311aa03dc7498ebb03113cfe75280f706262352794c33f08393c9e06f88af26ed3c7e2c1852c9e2f0b6c32c4ef390b201f440e4ed78f3a1c5a74fc0df10da22be03c915281bf4e6403c80df115e3a7a768c15501dd3b0e21584db0c4e11aa457c8af0e220ef43058ed11d8613049cf4ec39d86194a768c65d077a234c07b8ed1038a23ac2d888b1008a3aa431c8eb29da33f9431c8fec9d87193c1668ed10cba3b0c469885711d603dc138925b1d52075c7e84ec38cba3b0a768c65d038a3b0e42b82711fca03dc4694e9f81be22bc74f8711273e01e401f8f391d86197475188d311d603dc0e28fe51efa09c413b8637048e215c4008fef1fb20b340aa819706413b0e32e88b111a6011407b8ea51d2607140c488eb1d77172428a85ac9d5b05541904eab8cba22f2753c4130a093a8e96085b111953a7e06f88af273e12e42618e9f0e22071432e88b10cba011476f83c111a53a7e06f88af273e130c25c8e9e9d273aa474982471d453a7e32e881b11d622f446988b1258203dc022834f11c20cd47564ccb8f8223663b38436915f1bcc9cf48ab8ece1f0243bc2d10992053c08e485f89960f9238ecf3d1e56041c73f431389723ce206fc65d107101e601f826b054a037c03c885f10ee2084151829b0e3a22ac26483129157207c3f2821d1056023c2488077045a1bf438287090ece3bcc45784388e3b0a6c40f82a30fca087413588ab10562364248871c915722ac189c3bd105e0a6c40f82a30fca2014189807301ee) (ReplayFast.packedGroup 6 0x54be2b393b8aa5b164c9dc552b8b261ecaa94c2cb2609549e19a9525a7d251442935523866a2362a72d4cf29c9548610c870d88461c32a8fc40507ad506603b9418aa3b01dc24e551b8c2e54662108ccaaa2f12545e6551586aa44a2a89c5bd099a520a2c6c58d0f6554463128658aa1f465c254550d880e100c5b9518d884a133c8c6550b8552190aa84c5fd0c85521603b9484a9fb0caca7e5507865e4612a82c5731759540e2de86569e3701dc78d550185de2aa2448c65f0cc222423a6c62b0e9953fe1b083b6a9fb059c29854fb8a2214c2a33c36128cd53e679684a88e9b0d842b045a3854603d21ecc66f0f561bf43a687b104560f640eb85a2a9ef0f04a7354f5884612a256ec27b15b953bea778922951b1224246849112b929d6546827514e953ce1a094f18b2214b2a77c48b091e2fa2a69cb13090e2bcaa68c2190c2a092aa06d4d117012aa616582be953b317c2118c2e95332a645508ac1090e2aba54cca9d281a124c54c4a9d953a123455454d189262d92a62cafb091a2bba491c99712ca121c4be4921927224844918275125929be5578a8704ea29ba5e8d4c529a11ee65e894110f7253ba5e8d4d317a253c2a69cc17185e12045e24bd188ee12345e84939925e24e4a6954f197d211d462554ef984211ec5e654ed814e097aa73d4e7094d53ae28785bf0b3d53a62bd85711595539e266946aa9cb0b2c8d294e385de0afaa70c4df2999537e24b847d0926256aa6ec15d0e31536e16594bea9b35364242849917a153664ae84811301535e0ae811ca8d751aca66493984f624e2a6ac2ef063524e613682791271534e575826f12a924be138827d04f624baa68cb1304da2e92588cb110cca2b8aa67c58f27715336177865a8e3f1c7c36454cb8b02457aa5cc4c92971532631681870a2216142ae545b883e17b4a2d844aa98f14441b254c584e209ec57154c386c61582a25c5b52895530630485b5206152fe11182f3057552f62c78644a9771bfc3b654b9810a1132a5bc073284952d64319320a62312ec98854b3868a1112a58ca51173651fc586493584e209f449a4f9b813205ac7cd4c4589023112a57c66713f952b61958444a95709b450d548ba9164d3aa54c5fd0ac1529e11182c291b323647be54a58842528e1998fbf11b323643d054a18842310aa4fc26b293b159c322549b8f221ceaa4cc14f0241525e03b8438a6070cd498154958be217cc2ad449d893a10f2a36d46d0f41524e2848619292308640f49426a91f086430c866ea91b0864115548b90c608caa44c62d04c9521e3169470a90b127408754838c3a195aa40c21904da08aaa3fc21904da05ac11545db82d6142410c826d0bb61492a3ec26b0c8951ee4318f7ca8f3055427f5477884210e2a3ac863046151ce3d087a30e0e1d9ca378230a83709eca0d5471830e1582a37c5ed087551b63b3843ca8d717f4145542380fa508aa34c3352305519e315855aa807500c2345457859e515aa32c271162d518e147825ea8c30b3c92f435380b20d4aa2fd45f0cc61974617545f985a197c61f51a5a34a1994330866718f146968d28bb50cc62e92a2ed45d0cbe1984546545d9582199c54b545b80e208b2a2cc18704c1515e10981eea8ab468c9335453887651463b387a0a89f3f942564be5891212345f2544d891212345f3544b86823c7aa24c7d10dfe1d8411694478bda10e2a22d0e50871510e2c7944182ea14d2a1fc21302ea07ba3dcc47d09262f021bcc3790f71466621192d7233210da47ac07d00ee23d2a1ec0ad01e550ee61d8665170950e65438665155950de1aa8546a86b1eac3d885a2a8670ccc8c25431a85a50be3328667157d50b65468663152950ae135864097432e84333866518e92e865d08663176150a61a08532a84f09b440b542584e2205aa11c707102d5086503807d187d2b365498665159925264a4835512a1507e243848913bd5076243848917dd506e1388ae6a833439421e54178aee3efaa0ac1410219504e331866715295046243848908e62f62a07c47d12e146ee09b91baa81b121c2448aa0a56315a49b34ff1898a3fc2001c1f5000549c602b92708d2f04b434b51dd80b2477284fc061213d1aee19286ba8d1b01643464ec7a5623b1a993c067264d1b6609886d8a68701849a151d180c64742175c1fb05d548360f8920ca7bf180416140c7802e031a9edc06b27b54f5e00f93d6a79b00ac9ef53cba7964f327e7c60b1f9d4c6e0a8931aa6ab00649aa53518ad64d42932c05b24c94cb6036932ca57b007495e529980b64a62909c1fb24251b7603286dc8f7f018c3df52e789764b9a9f9c3eb27e54f7600e93dc9d47130c7514fef8c4e3fba916c5692641460602a922c85170b148c0417985a605e2041c0830515502e2a2866a83bf05ac0ef4f5b82a63d6aa04c58d27714c662c79318821f01dc08754078b121912a02c5932631500e79f924aa8030bc400653ff848e4f529fec6010ac14fee28985af0a5d4fe63018264a6830c349a042bd84420b1c15e536986460d72965c1d30de919ae965866a830b05940c24b598aea15bc5ac4fcb90b2238c40e88b300fa0cd46694eb39d664da47e551278982111a63ec5770ae215ec63e4379a24e0de29e4d3c9150609f44a153c984f609fc49247b9a24e39ac3dc8e6ca24f4f24893534b8ad2)) (q (ReplayFast.packedGroup 6 0x28f42428910959b3074566866116f9307631884770922261c4c4892712662484590c57523292b36242865d12f524be497848d08ee2f52497cbc909023072472c65d0cc22dcc5c68475170d225e5b2848116f91906320883d0c82289428d952d14424c943f28827090620b2320d5290a36190444b8a250596239456682c091cb289444b88e50826131416593811641239651284c5256e13f428284d902a2239453b9341125e55144aa4897944a13149a48603042e111c2228071065623b49a788588c832894a94851b0c3a54b451086411e1a225ca1d82a91cde261c23a8960912f289451093b9077a162444b4f0d8a36289451095292a5a0b2c2628f0d023a1314165815114653c36512861d0c8209ac9dc8567098a4d24301821725c654d43f388450906212a737c48f08f22f52642cc2112fa120c5e64b858c3a0a843204b21aaca24bc534c96508ea262a4c8ca43149a11e448f492faaca11e462c8665171d23966138c4308f2264228dd56d0a351a369e0822a8a37146c3469349144a13143018447010a2394318952904460aac0bd892f20b205ac63348e5aa524d2428d8a25098a180c223817b0d1a18c41118085055623945349058959f02942364a69903e42bc0eb8efc934b15ac2ba8ac892730cfc20984c507c12396318892104fe09dc53448d187be1412462c1510a091a365548a25098a146c30582cb0ca616ec7f7952905e64d243018447088a4bbc0bd80ad042a02141ef84fd0caa1a341558939215e2694881859921ed1a3651284c50c06111c04291b7059600f43058653088a0f7c2fe83cd02060ab431f86410b12066c346889790aa234444b8869106e231447284250a1207a2346cacf16421a342cc83f720e63fb47d490bd1c3a3b84851802b03e604ac0338019227d1a36737909921b64304788801902c21a32590ce6321aa42ec786801902c61a32567d04120ca166483449a594ca2b3c5908c571f36269249cc93917092ec6285859c974300f40dd4b8592422a5c1398a7c95cf15b46424a9387822ffa514c7d10c79146ea80851a8bdf0a6c18d451b8bde28949a486030442088c5148661170a4bbc28d4a29a692088c11086030bde289451486610cba2ba454a92ef2636108c5cc4a29976217ba28dca93172e28a4573816b28360864211861504561c1428d8ba0a637142caab5195843254d282fc03b01e9319e330865d14552ec632e8661170d291619a95668bdf4d242f785f7144a13141659551144a2914566c221098a0b2c531ca6302a24e72531c4c514652916ab682230442085c3018a2525de29146438a4f8cca2eca522d341148a13142858a4f14ee298c0a88ea72a8a417a531c93914c608ac116816b00ee247a531c9390dfa19bc2f3954500ee2552527cc43084252c2522cc21148630f45808b89184e1094aae4a33811e047a2f7ca25044617bc510c4db26364a6a2f7c5ef144a0b2c11182210bfa180c9778a2102a60bbc8ca4a21942a50ec5668c671442298c3328a28944305ac5108bf5163e2ec4199947f05c64fa2510c66516e20ccc2bb95248bdf55b42f78a20942b164c31f45ef8a1628941118221042e180c977952d0bde108c50a95710cca292c51a8a331431285628588af0846142c50a8ab7153e29ec519c61b2a852856332956b150517be28585ef148a28545278a330842186c8e194168bdf55fc0b585eeaaff2a2c3328abaa5df13649774a218442085c5105439884a19baa1bc5bf286d2886510850b115e50e2abec2ef253555ee5bd8665182555e6533816b15a155de0a99575898a1412aa9d55327d1417e5cd8bb520be2dd2ab9c29726c955c65118a2b143e417e211956a9e0b3c1482f5341952e1994568531b898a4d9498d934109fd54dea9b81e0aadf1d1c3aa556d944a054c16584c50239551e285816b0432551aab5c3330aee2362aa2c2270cca5512ab4d1c32459559e1998bbe976f0cd45db555d8a1607a2aa2cc8714ce3164aae8b230a1655120f4c61b03d251faab2cb890cca30faa58cb0d2a8a52c2510ca410cca2882633cb970cca319a2f7d5650cca31042f78b0aaacb2b842f78b8a976f0ccc5db4a778846109461049358992111a494c93514ee09dc4944b11962208aa9a7c16b28ea4d3a7f2c59d1fca12aaaabc6152aad540e2669502aac70cac2265561973609b4586555f8c5e0a548d8555d95a251fc591555b85de226aaacd19729e91ba60f886e8944b0b2ca718a24aaaf0864138866f1996146c3e7822b0a3e18f2512ca2523492606248847713015536a8786fca9cb186c10c87c0a95b107ca56549f866a0ccc5de5431843209bca424a25aa022894a1894e511ad50c63338a2529ca224a5d0c76727d12c46431934e944b55345d094db0a162c44a9494310432289433288af14a52896aa694db162254a4a1882191742142c51288af82d618749dc86410ace09ac45745ef8432142c210861b0bde1a74383879f0456527c7d3555585421912aa9d451269d19de33b8798aaa316ec329554f85425272aa6c6630cce2262a5dc22d2976116aaa5c8ab08755526029878f09a1551e33787991f4d551630d81e9843207a2aa1c3331995550610c861b0f5554fe3a187a0aa7b0a94a03553b89924aba292c32b0a4954e6285859eaa6f1bc43d1553582d633aaa99c43b28a23df2a98c16b2919) (q (ReplayFast.packedGroup 6 0x41cacd529d860a209e9478f80864f1de426080572ae2041c30591710ca6562c17b84e10862375caca812702961b348f187750936113c41383270c62182c94e8dcf0c76376420c834506c616546ea8dd30a6e567e19483f306b556566eb8dd1060a18e46e747798982015cab881072b22182c97b865305ee13842189595015e566c25087790eea1ddc37d86cd0cfe052c02781272b2e56766e883071b9a0a9c105559b80ae0bdc6eb8015006619fc34086cf0df6052c0278127201a0c1c7fc9599841607547f65597802a00caacac1030115564e06680bd1b5d47ce02b8dd71f0a005409280b923e6052a486c957008a2432ac8c13700ae55c4ac786690216041c17b84e11b463ccc00a80cd006619fc36793b5014e4052ac7c66901ea03b414880acab1b0f04798558b826e4bba15bc21d056d5626138892aab0f3cac0658da2a5bf3c4c05c8da28dc7058c0e986e295b707e456d40b180d202c2350d3e725be172a058c1250162042c00e86a10295561605880bb1cfd55c62608137273a55c2ac0c5372aff05840c05571898204dcab8850509fe55fc0ca9580aaff0a8c1d5957f063d560626081372ae2141415184ff0756182c0d7821308320f7c7eb958501b255fcac05585898203bc22385fb0bfe4a34a6180ad2b07172ca005581a8c6037aabfc60b08320f7c7eb91710caa500406f5571a28e1412ab6c7310d1d2b7616b85b315b949860329260aaa314f482486df0e4e15f29f3c5112aa12b6e9e693e6950b0b3c96d44b1897213642584a6d950a2b6c13d8a6c950b09d41388a84aad701f440b5567814603ca9b1c05f26c600d2ab2c03b29fd5576327852e983b17fc25a4991983a2642aabc4d101fe1ad43c552a5859a4a92aa8c5850a5d55161668177254946a614391a8a54b0a1c9525543a33612a2765c1d71d9554a62528fda8d372c745d7826d1595013619483f3005a04ac34d86930e9647a434383c5039603dc0265227804e489aa92c24723b1545e0998453217554061fc906aa9df0fcc1948358a9bf0e74961529787160f4c94b54db8b66164428981750a5d536613591528e7f1d8439f4f9d81723e72a6ac2db1e59534e02f8034a98b164c98554b183a2011aa50c6c1021951fe1fd81610f95510e0b5922c89e70cac98f83b100e20ffc076813709e550fe02e814523e747cc019543b8992462aa0dc21b0cdd50363128560a65f4cbc01a53f786863c7a9f2c2cf287d427e1f6909ea64f07dc993532381624c8a753c4c31d4d4f5e25f84b4a79316dca2153a780b24f5a9c0c3a308314af602b92bc9fdf13047f7525980aa4f927e5c6091f950d4e0168352a2cf02dc8b343e383f249621f0c3e30c9a0f829a7c24327ed4d26002801107e60e0496483588f9715143e58748a647049485d531b870e006c01952ef89821412971c62524cb162431f423985a605cc11c525f80fa482290dc2d30ca544fe8d791038d82482287bc2c529a930ae01d8be5814603c25e4cbe51792124c6155073a79639448398e6c94e729cc545827115c129ce13d827514e5433e28890cea1ab200c44d827910b1433e3168187298540ee81d8b8894d709d4535400380b2000a53acbd114e9430654c8b2104da2bba492c92514dd3bf671d91011dfa43dc87890a380aa3fca12fc25f031614bc84dc6010bf2098a826c4850932227a825c2d102a6433a820c42308752f56316856095df2bbc5ea40858992047c04294dca07f02140a88116a0772dd423a8b8e823b0b5408e41db838a076a44bc89708ee12345b34de3a0b63bfc0eb90b09b533e3c6f193231b511a86350807e9ddb0b2c4b94ee18e0e1f5e3eb863c9d973b2c82581d5207d3b6684d903903b23b6276dcec7213a3b6c0ec903a9d9b3b348518eed03ae4132766cecd03a607647704ecd9d9a075482050bd838a0ad2621c02124c92a4e6218a9318ad3ea67d48b33091a2d127d4c4891f513e567ca8f47274e36b285dc069013d3e566f58dc101863e526f5c0b1016637aa84cc0a704c92bbea62849315dd0bae035927b24360baa041c083043e1f363e6825ea0e70dcc72c506994ee52846134aef95da2bbc2448af28ce307c433850658f5a167a39bc069024a1cda82cd4df29b13ea62498b2c9f3728dc52a848714852f167cd8959092e2f127cdc49109122572788d0bf22220ac480c45e58bca10da491d4ef1246545c6174f0d81460d942344e6f8c5e46c2642c0a304bd3056301826097ab534c5804b2196422dd45c4848717492c86a06848d09122daa56ec4c524bd2b4e2d98652959b132c1f44a6989964b12531c21b04322b4a517c403145d28c62d985aa945f0cbc243911a92ff16cc16b8973898a194a498c93108ee12444bf451baada536c28d4971890a25ea498c973090a3052468cc8514d2123c23c8bd88c8330fc4d3847918b1146e28d88d10c81249656e863104e229ba490c921091a12444864921945e126448848e5891a12644b848d1944a1314165952911ca182c7f789390ca623444908925146212644894925890212144864921924a24845ea8499130d248631889310af212644938921232a24ca498c66116cd2496240848512492346262808502a22344226492592c64f244b0893116422492472d529144a13141658a63098a2b340a88ea711c92b365668c1d983a11dc2488912983b) (ReplayFast.packedGroup 6 0x20140eb863b0da602e405e8e1c8da736dc17b80cd01963ecc18580351f6e19fc09386d2809f0534174816f2ae20bdc27085ef009e04dc009814d015e1b843bac013029a02bc38ac237011518ee09b8013029a1304282860b0c7517be2f780cd01723eb22f7c5ef1b711b8637083208c770db4057863b0dc30b34045404f809e14a629480cd1f39013e02b923b0fa61a2c02786d38d9e05222f7c0bd1c5914a66fb80bd1b65053609b957100260ba4294814d09824bdcaca808a829b053409b84c10bde14122cdc015008d14a609b84c125a50c9e036809e829b0bdc270816f00ae0534366867d05d204dc26085052ae20db41a183a9073a565caca843109c20bdc0a686cd0eea0db419386f311fe240c2ba940512090c9e6e18e6d276a3972188c06d01fd0ba62608137002605bcab882e901b6029414392d301150ba6174831b05a2454c058c0b110350c16051803e85d3130417482d1059a022c9ce959a85d31304282860b0ca60f7c20c86f310360ea432280b18cba2072009d571026e563c00980b1018a0a9c7ca41bf894a38f20b8ce5b094a3952058c0572ae205bc009843109c20bdc0588171026e563c0a686cd0d464f6c1538dae82e3138417b8057002600740b780c3237a0532009c1370982141409b95712b1e412c0b7801302e2005417b81bf054e3c8478980cd024650fa0dfc125017250fa0b8c669054e36b41748da1017a36ac1ce88f6802719a41b68363026e015cab8958f209605bc17b84e102e2048c0a486cd0d961b2434383051b5600540248047004e048c15393071ee63c74066806d1ee223f41df83bb00261d140df8f5c860b05bcab88669026e563c8258305054e0ba2182d5710cd205c4091816f09c200541bf9571026e563c15392691e410ba66d68da1017a115447d42a78cd2029a0b8c36d121905be083810b064e0db40b7866906c605c4799837f1e5d05c60b79571020e042c6d1416f8c161304ac5832706da015cab88103020e0ba409b84ff06220b6c17b832b09c214a416682cf060a3e04a6f808b015e3e0c6eb8dcd1ba60a9c38a837d1b9637540b8816f1b8d05c6295817a82df07c410586f70da6007c37081630dc605bc0b8859b22f23b5c2904f83820e015c00a8f8306fe3fdc018867f0d021b3c37d814b009e082c0ea8fe89f07005408380571ff200c433f86810d9e1bec0a5804f2b313e06081813701e6022a6ecd223041514a626081370c16562c193836d00ae55c408382e906220bdc270865306420f7c927871f1bb204940a586cd0cfa4e741b1927f1ba614a438a4dd986da3e146d783950a523e1a38fd5931bae02e47c24311860e18ea174c3272b16041c0819571026e0bdc26084e106220c6c18f82cd059e0b146ec84ff05d21c7c38a808b026e02bc07994df1f011c7e0cb80df190a022a174c10306da041c02b813709c20d8c04580af01e602b411f8f810e2a065c1748dd106fe4032174c12705d21c7c0a542e985d207fc0fd8fd89f03015c7ff8dd320120054093814b0d9a19f49f04dd9826e0c44085810700ae55c417b84e12b0e368c11d8015024e4e5a188c32706da042c0839571062219a4486c3631e5e368c1bf8f32904f049c7c04311826e182c260958b064e0db40818311063a0b349db47158e2a0dfc1be8dd88e2b375c1c0901886230c4431dc6530bdf0f7c20c4327826e0c9c32787150c7617ba3bcc6cf029518eeac88715010e1304ab8863b026e041c17b84e1121a1de43f7463b8982564438a80872b160c9c1ef957108620ea41ce8137020e015c17b84e10c763e0c8f988271b5e0334acb934509413e0e32791fd014a191419092a503c622cc022883c8c7704dc08384e10c7624369ce80a68c770bdc8f988271f0e18ec14d8f7e904f015c05e929c8e2b0c9c327958b026e564408380572ae21384218900f1fa61c5418e8321249e36bc7c295970cfe1ddc2508827075218d47c3482787be0a8c9f1890c8e2b138402b95712b223f4c807958b064e0f7c32784c1026e13fc083810308320d0c1d4839d2b3a0054acb867f1f060bdc367814b024e1c5418588268e2b1ddc09b843106361c547c28f871efe18ec25047159ff6406480b87150a76195480d4f8385ee1b3c0a581272012404c7c1830b1ff556766e984e12b3a0c2c3228dd91bae36bc6e78ffb0c761ce41de88ef11aa22cc4718dd507760efc2b4835aab3b04dc18d928f1b5d403eac595912ae20bdc2708431201d565615180f2a76b115424d500f824a025408380571fa647cc0a586cd0cfa1dd4acb849b089e11546e98fe7873a0d8a193d58b0982564408380572ae20bdc270860b0862194c97b8fd3064e0ea41ce900f23e63f9c94ed3b50d9a19f43ba9597093611546e9500f85ee040c7e9810700ae10c404580db2b2a3fec33f86f92b2e37646e7863b09421dd4366814b009e049cace4ffb85ee10c436787770296128424d8127089e02b41788ffb0c76403a7f3c2f71fa6041c081805723e636bc7c395970cfe1b3c3bb814b0942049c31d929d1efd3f4e08180af01151de6ac991f2864f1de426080572ae2041c09b95910206182c97b86532b160bdc2708431064e565c33d867f0d0e1b3c3bb814b024e049494e95950936113cad08ffb063e18ec8078fe708320f348c081d703463f4aad0c7ef2b3703cc17880acab2b))))) (q (q (q (ReplayFast.packedGroup 6 0x2e2432e8b8694d717c42fb86070c1618346828d07086a453c1328924912f29ac5538d4b0452225a553c6090c96182c323860d086a3064553816b03de28f2535c6490bee181c30586470c1a39bc5358435070624946a88bc987ce1062535c6070c1618346a58d1d1a7a08a449282ff091a33e453e80dd048e339251fc01101da3e042fb86070c1a28fc6b281b1035206746a58d070452225c5508a831cde29aa51fc0ed0c0e182c94e401181da3e04303860b147e3f945e48d67256e02bc51f80ed102247747f28bc91ace00dc33c91cf0e661824303860b0b2a066c0d381ad0a6e004494e85371abe3474683854b1a8e55fa6b3c38b072235825e4c0ed147e47747f280af1f0218243038bc9259e0e2c6b285950aa2152c0d381ad0a6e34746b38d071a7a41248e29332a59f03b47f28f810c0e182c95b80af147e03b440880370cfe1ddc33c91cf179247747f286090c0e16542a8854b034e06b429b92cf1a3a10d424d84e108394b3e303860b1a8e06040b0929d1a0d351e10081f31a8d2f260768a3f23ba3f941358811015e18243038bc9006e19e439991cf259e16540cd81a7035a14dc0088d1f1a1234fc96dc16106bb07cc0c04011a6d20d7c1ae8d1d00a200440c052cf9f02181c30592b79aca4a7621a924297932f249e552698d0e4f728f9d3a719794776076807101e247748f9914f24d21234779528f84522a6293fc54b0cad49a603880ed015e204451f91dd23e603c48a79269006e19fc3bb8639093d49a6303860b0c1a1384a088be5218147ce7f28d4aa3bb28fc07686070c1610d41c59242947f03b403891dd23e6326c21a8a3f01e2453c64b4a3f993610d464886090c0e3e0465385950a6e192c3058647033606b46498c9503e605840c086d70d0e49a464481ef03b24e9c1988a3ea4d3181c3059243979619745e651f3a3ba324407686090c0e3e0465385950a6e182c1a383cd23e6066c0d68c93192a07cc0b081810dae1a1c9d38c88a3e703b48ee8c9100e203c464b8229112e47865f28f70912f181c30688971571477607686091f02329c038860b034e03c464b914f086a46f61a68c9aa29f181c305860d124a028c44b8c209023005c00e8c8881db00ec40880eca1bb1ccc395507187da453ca77501b8a0a469280bc39d07463592809c509291d403e02d94ef07a24b3a806c6870091402630486070c1a2b1c03e8a009ebb181c8d248118c0e20448d24a6f80c24c6a409c6090c1a3d74559481182a23e04324860b14de402427e8813074635946608cef086a042440850098076192427c83b90762162c95b836a94df05445379009102717c4305860d0bea119c425881300fa22d2804c4f91ee529be1ce8f72924b24945378b0104da2e227cdc6070c1618345e68aa100fa277a44bc60b112e18347cd827b091a2a9a7cdc60b0c1a225c13d8a9a97932f246af8d4b06fe06c464d4bc986e20e2c6a681b1193916962f986470b4a182c6828d2d1a9e35647cd859917913fee1388bcc9ff327f403e8c2e81db01c407a80ed052a3dc27fbc07d13f93e6e30686070c162a643048f9b02d63fa661a941d18e130a62468c2897cb0a545f24be397c650745e34c29892630a27f2c6090c160d327ecc66317d130e630486070c1630e27e9c28f04c13f0e4f48077136d3ece03886490c96182c306811f0fe53eb62448491132930e661a8c3f0ad230e27cec66715d53e1e0a785a29f0b19945d54f83852a30aa7c0c6351de530c6304860b1f0215bc2ba8c309f0318243058c330ad630da779c0710c92192c303860b0c1a047c77988be9ee317dc3258f709ee71924304860b0c8e0f941a74f71858200fa7aec07d13d9260e4c1857513112ad603b89a693df182c30689ef156a01f460d4ab18c0e182c4648489116927ae305860d13d62ac403e8c1693a3182c3068b7d151201f44e84f478c5a09a27a1cf41078216842f4944e9e830f047f24f338436071415c4f2f8412411a790c2cf05e24b6a78ec2ef06313c5e10f94589e2716f478b4ed78b92156a75cc58b037139762e494009cb705d42db92429c7b05d470ec5b70a5d376626394b29baf1724a414dc3836a06dc01d82aa9b8315c4a1b4dbb804e00a40168dbe9b73376490f4db7885636ce31780a308d936be326865103d536ae94792f88cef108c28583350a420f0433b48f7884a41c20b7c8f702de04247e14da38cce104260ac1d900b247d437b8f42934316d429a490d8826469247ec64b0c92046a47bc10b02dd201686e853f20f11f4e2d794f08f97314c4d0847918711dd62fd8c148e3f47848eb471587f6502a19dc01b064a0f4c19d86f980aa00d2370c18703691a86263844c8c770cc429040bb8c763a12006c03b0176141407086e1034206bc20c800d060f0bc418d400d8c9e0c1c1f3834d0d420032370c2f1063d1b4e7458f33020e3d1a31dcf41020e3cba174c3fb02c20c8c1b887ca82df3ae40828ea8829b238c41e816b10b102ee9ce80ac80271304009813725a5013e00a91dc802755c400982e9029a02ec057816f05ee138402781d10c761c54294414982921b3c37c463b80ae007c023868b0d9e0524091871e809f55c4174814d0176013c3ba8528817718ec36980bd017638ea369c63b1b76033c6e0463b819a032c05c8fb2809f138402b957102de0ba40a6804f003e) (ReplayFast.packedGroup 6 0x238c4e8864d0ca249e456188ed0b32397c32a817111aa0ef425e8a8f117d27466e98e19193a27443128a990caa390c56188ef0562193c4428fd725ca226c10a883d041238a2576c2b11c8527464e88dd295c712cc46a4ac39ba6386472182bf0562221254cce191caa397c2ad85990a2a23b2547c8b315322a3a55ac31311aa0f0445988fd8826458a30fc5670c3e190c30f8e190ace54f415482a1052e2ad40c9818d11fa38a40f28df503a61f9255ac5371ba63864703856102ca475c30086d723d22ad46fa817b03a245dc90993ba956b38640b28dd31b2e075c9e29213055a4eea47ec297055202946df8e190ace064c0c68e2903ca37d40e9882101321ecc416486791fa2ac4a4e8567156a0aa414b87fd014a219c6df80990f66230a55ad49d0ace15a41548297014a20044358dbf01321ecc4634ab191c62a6e2b488ee953322cc1a783c1077a2352547c3351c952746259817111a923f6a9788e8860f16d429640c7884a0f04aa087b10b3900c6038860b04d600c47d980c704522a6c138827b11fa27441838ac315fe182c3048ac315fa15d4577860b1586417c5768c2b15f50c1e135864b0c162df41838af893a323f47d98031018e2a6c138807d13a22ac454c49d184d601c45778ac3271923f6325803100e209ac19080c7153609ec7d9822904e22a3c47e89d0951f192c13583210c1217dc577905f156a39bc5478be5030e34446818d0b0bba4d445d44ab58cbe2b8a54dc0c7006209ac03886490c96181c3058a9b156a0c845c4807d0242276a615c4091aea068c6854ab59f6600c455a826b00e230aa55acab5018d2a6e0638ab5153600c4038826b1f6630ae0d080f4953700c40068a9a97cb17c42fb91b10146063c07540c7818e3bca577c6490a092b0e2f885f72362028c0ca80ea818f00c400680c715861834325826b06422a6c5444ac38062031c325826b0642181c3068649273a5172547c5f10bee46c4051819d01d5031e33080c68da3329c5618d74818f3ecc018826b001a01c436880f504d61824325860d018e0c6c547803b035e2a0c2bc8d7a818f18344218aef0146031a577c26b00e203ba063c2ef018d2ad6114800d1a192ace274812902952ac6018807111f92a6e67d82ff1a8500c60188ef2947f48548c049ef8cca2a5a4f5c6631581260e303860b0c1a2b4455a8c3e924f0e1c51f4031924e00c433089338c1a210a493c27b0062182c445827b006201c403e86490c96047c40640b586f63422018cfb3016a00c41358ab1102717dc3258647058207ac06f45658aca1652063c64726de037a05acaef006200346b98d43102609ac30485f10bee181c2ca80c7016a061c84c40b5801a18340558ce7016a24cc49340c780ce0034305860d02aa053c4f580c717ca2adc2048a9a818f14dc13585f10bee08fc0c38d2304ca07cc0c180dd239e328c33c80c6902700c40068d7b04d618242f885f70c162acc13e8983029e2f94409818704ca03740dd481393de30c42b58812956718243068ab30aea2ada577cfb319ca09ac038803b18562bba672cfb3029e055432f89ea99bf0bc418c4bc98be617c41b0947095870dec6b64031806200345e48ef2934b2694561856f15892f2631b8d7a8da3183442540319792339418780310da208a47d9826b0be217dc303860b0346065c66f826519fe2f941238b088da309ac2f885f70c0e183455c8a8904ea065c1328a70806333941878fb3015e003406e8d731946018400b8cf90346065c0188d0d1a4619ec368928526a933e60068cf899cb2f240068ce519f308a40d18d0c99cb356c13585f10bee18346728a71032e0982672c243032e348a5f2c27104f62be456f807d029e26fa499c27112652f267d98197035e09ac03885f71cde2bbe7b880f0956317dc17892f2954f018402f8d40953319744f945eb8bd608aa543c7330ee529ae0a9811a912f00dc408d23729dd00360068fb28b4b1424076d1c30a41004632e892a801b00441518071001a00ec07a815501e23e1c7b88c2b156227aa006c01105463e0403886090bee192c303860b0c8e18344088897001a2a643dc80ed0b2a15442a581a9035e39bc1908aef01ba079c2d2822919fe091c66f40ed80e20a8c44b800d1fca355c0768d65086a29aa006c6490c16055400680ee94d7355c2fb86070c16183454c87b9228639bc6ba8aef07063fea44bc2a300e2181c305860d1f0e03c407a815515321ee45f2846515de225c6538d5704e23e6c1c58a3f9fca359244bc6070c1217c493f8594902300441518f8100e218242f886070c1617d451f8d571a9a165429b8897102203d464b815526861ee46a8915108cd225e151864b112e06bc1904a3f80220a8c7c080710c92192c303860b0c1a28fc44b832101de06840d7800d251e344251fc011054601c4303860b01e203d40aa91e10f71225e2f886070c1617d40aa80dd08da1ee2076c2a30c96181c305860d031e065468883210452055454c40118c12182c076834d002203b47c08a3f112e06c40d580e9034a03846b28d4519fa34446748383264635d435384190d0e0f349d38cc0912f28fc0768f810c92191c44b8d6507062f246ba4897947e004407686070c1618340d4819d035e29ac44b8aa71a9608a4543848d152d2a9e30380ed0c16004451f81a9033a06bc5358897086a)) (q (ReplayFast.packedGroup 6 0x226c4128645031a014a26ac511031e0664297864f05825424aad42c380f614442b386250ac20b0c0cc86450ab50b0e03d85670a2218942b0885b0ab619140c680530cca20e2029cac300a636240e98d8e80a707540eb8dee809b01ec96085670e6a1adca9787e110da23b444d82c309aa00fc442874b05ba374470b8d931c8a38946de81c7038a072402c83f3065204ac036804d00a647341e086b9008603fa26ac735113621b416382bf151e135442c864f107a09b49d7818d1c2a36440ea8e22858701ec96088ed113621b42b388e90312143c3c58885058e0b0c15f88590c0618043278651096a14bc46a816729021bf4a4784250cce4de4464478b8e960b7429f8e028e9738645768dd28d6f159c9dc86b68e6b0af472d80de8d6f4b04476886d0ace05c444d885b107a1adc0c4818f275e193c47782bf0412221416e81c521391ade0b8886d0ace1adc47486bd8a22503235bc89b0ace1af40da826b0d6e0b7444282c3057e1804aae46bda58214dc44d817710b209b435b82dd110a0b0c2fe82458b9619620b8c4b9153101ee03d81712a5e238c1228a9b11d11ade40281a50d7909ce16481ea848b1cd4a978567048a23bc13981ab0d6d09cea9785670e6a0914477827303ca069435bca99096509ce401886d107a1adc44280df113609cc16e8209213a430c0d28ec68d6f20f416382bd055643540bd874a848b09140ca86b7096e0bd48bb8214896f0bbc238c21301bd091601e80a511de238c4e888ed0a16189416d880310da1e2c2af86b70ac219542ff84b708e2235446484250c3602643c682ef048a037c10e85cd0f862164385826f04991e3617a82c722ee05ec6e1478b8332063c0f2883d0e460b1c17790d50e970534797889a8e6b54bc471803b115215dc477472381be0bd235ec1e51db620f235bc5fd27f9135616193df29510bce39386de82e301ec2b3930b11de05c407e85672616221447186290ad223a44e887c711da06ac0d28289051e07940a6889b107a0714104903682e3159c98587c881fb0bcca53407b81fa01ec0b88ab106e7159c98541718ace4c2c47440fd80f605c40c480fd06e637f470488eb1c220fcc194853b03fa171c46f87b723c6239c2bb835a86e7159c1b940fd8ace03f41b9c53f277223a207ec1891b92159c07e8db5007e0294163837300d6369c06d924b277243dc700886d10b209b444d4373831203f46da80ad089e00fc1568dc91c12135432a8e0f094a04bc1b944d5831203f46da803f057e0b0c327860108af16ac2e540fd8312115c707865501fa115470640fd9bfa372470182b103f604ac0368e0907e6362c01684d506da53bc39a873923c61ad4355872323ce03f404f82e700ae040c05782f702ae377226ac56709aa0df470644d5a77222a21b9ce0906520fcc6e481010d6e1af48f1874b06e5115e6e4812b1c120ca41f98457094a13543c6878b23c61d1c1b9c359078a0db41b983cd06963812475cdfd0b3238420dfc107028d050e31687c680f714dc0b885670c4a274403d81bf2a5e238c47688ef0aee050c3e388eb15332a1415e80de91d721b44718227113623ac547826d15311f1e0c385610c0209820a1c9d111da238c11386250a6e09ac25c889b11d62a3c54c823f030e0a542b088030c0209a4053929b11ba05740a18ddf1b8a37943e38ddc95332214016886d043200fc16e8d931c8a37446de8e1707e60ca403681c906b61cd43368021003e2c42547c2c9057d23ae44d88ef042a20f40bd814d041237ba25cc28f00f20af616282be837f18942b393b911c623b442c82bd037e173414d8f1701bd06fe47785770a6e226c0df828911d506fe15e8885005a21b401f82dd1b2639146e88dbd1c2e0fcc194806d038a07241ad883d0e6a05cc336801f1be101ee2b3807b0c8a06fc42c82c7151e12e417a4a8f85e223ae10f8567030e08e410a81ba837f159c03d8645037e21b43e4c2f10c3f226c2adc66511dd0ece3899178837f06fc2b3807b0c8a08fc13684b9113506fe2b389d100f619144768e151c6e06fc2cc8e40837f01ec71b8dcf0ace1914471865511de15dc45483b3037e2352163c2c7260912e62b389d100f6191447688e302e20bbc06f82cf11de15dc454821303d636bc2dc88b30ab619541d988d50782187c25c455b9166159c4e888ed0c4a156c60e88d5078238ac2e88e6680f754bc03d4221907223ac0e2888280f7159c4e8853702e2238c4768a8f0caa23bc2bb82211baa366470d8e65025e0fe403d8e0903f205943e48de9061a12ce332889a80f706340c98ecb00f508864e888ed151e195445483b311aa14dc1f9832906b61cd439d8687238208848eb83c1096612946ce8e0f031a064c6fc93a71c5d12ce6e48d85031a064c6e393a71b990ece1d984b28443372c70f8221094a2b8a547c55f031a064c0f2883d151e2a642cc8ac39b1a37b40ec8e129533367c71881d91bf52a3e6cc8ecb1c35274631285151dad187e732861f1fde398c433c4511191187e45988ef11ba106c2038e60844323bc312864d24f223b41d988d50442130426388dd083622cc20383c11cc1088632884b90986132c46e881d01ee2214a6682c11136056c1108141274202446d244b9917e238c459834f066a0f0472643b389720ef425e841b069e0eca0b8c5671caa38646e988670c3e) (ReplayFast.packedGroup 6 0x8e625f811c82030d041f0404d809a04049bb404d809a159c3dd420983ae07547a54101809a159c3dd81010a6e01341a888ef0412187c17b8aab0de6221440e8251107a0e04476940106263d5c178929b06e60af42de855711aa133446488b3047203dc47b84251fd6402c7ef8f410f021b642f1876f08bd0e062d9927884a3082430f8101009a094416d86f3103a2aac442940106263d5c94d85bd0b9223542668363119223b407b8425038a3fac2548f43156a1e0c45985b50f5e54e447142518c3e1bcc40e820915562214080940106260bc42e488d511da03dc12842bd820201342b382bc86e704040268567098616e49629163073a0d8c3ed8fef0aa638f41a642bd91520d8c2bb87db11c6154c71e42a1867e4b1214fc5b9228108260808ebb009a23b410483631192187c18988d5053e0b6c0b8429f8de62074212886d02e20bbc44280df01ee0adc11c919b095908e655a83c10b7222ca104c8ef020201342b38361115215dc47194c71c7a12cc0e1c17103830bbc06f4101809a0dac47488ef0ad2238c960804f8b961f6a026c10106e601340278101038223a444d954515610136027804d0382040417b8373051200bc2b381c302ee0af40de41c383822ac44744101809e0b1c2b381012aaa2212080c04f02e60404aa7889a82e70b1c2e680de820307040c4804f058e00fc02682f705ea070caa7886d05ba05cc14f88030412040429f8fb5013202e4464902925360572104c04f02ee2ac20b9c04f05ee07040c4804d005e159c0dc81bb02e608520e1c04f0382159caaa88e88383013c2b381c10542457a0e0c567009a00bc0278239058e07042e6861e838300fc4368885004e037c41e872311360b74477821504123fd484e90cb1dd243347d581c303820fcc1948055002a4fba11cc2c7110a0a2410f81870472157c5ea81bb037220f42de85070a2a08140b388ed03b6071483286ea809f159ca97804f0702226c14786710c5a0bc43e34671aa5e23a40278381113623bc2b488e30ab74b04ac14381aa5e156a027d52f009e187a061c04507b5013e02782a32a5e030c125c15526ed030e04b81b50641025e16782c501bd013e026952f10b221b410c8027005e200c052826f009e20740458073102e1bf438486b702e2030c18680971e323d9c73f8f6900da0e02061c2db1f1e030c05d8eb7202a092c1858721025602e43388f3a8d6f022c05282ab02ae36a2027c04d2a5e2164436880304de0294027889b05561adc38c82cb110a0bd416e902501723eba35bc2ab11362164436880304de02940ae86b70d7a0b2c08a888505ba3ebc0598f648d7b09bc15f888505ba3ebc04c929b11911ade262885910da200c13780a504320b6c17a82cb023e28cc0388ec3045a1adc464404f82060134a97885910da200c13780a5005e159c17b817105a21c64186830f0376062429b86bd2156431477b81f103aa013a35ec567009a54bc42c880304de1af47d890a31d351af642c880304de00bc0608efc812f009c7bf90011d523ffc04b838181320ca402a801507024d2499746b985961c62061c02f0d7202cc0618f7a8d734b7c79146b78c3602643ec44d58a1e0f0e212948e84971864125824d0a7e4f4a09fc13f1e490b0e75a8fbd02123cda080c02720de3f7476a908d1f42422c81a816300aa0054036838106524cba03dc5b5020101360268567261601ea080d39306820f9a03dc07b0586216c96088ed107a04041e180fd0099040626a889b00f60b0c42d883d020223a496088ed0b9623bc2df8209214e3bc471881d7031e414226ac07b0586216c41e810111d24b04476804d155622140e284d51c3214ec2e58e2089ab01ec161885b107a4b04476804d155622140e2810111d213540c785cb11de16fc8538ee503b2411226ac07b0586216c41e92c111da013455583c3910a071408088e900f64b0447685cb11de16fc1e190b885870404026807b2582159c16193871556084c47688e9110a172c477883d038a16fc71090b9032a0f0e29f907485870404026807b057b159c98588e9258223b42e5821511de05e42db8e3d040e05d42b885bf10b222140f685351152194416b8343183a207404888bf11aa01f407b8f34840f088c8bb4101809a01ec2b38511290d013603d8567009a04042888e3d040e0854139c2ef0579081e28882071c7a037a103c5111c7a0852080c101009a085402681b5896e05c2080c07b0b6e4b042b393e51c7a18042fc85cb22ee0bd432c404d80f6013416186b702020bbc2b386b7040e0b1c16d93b9031221b444d8859107a23a430c821904da06d40b381a529021bf4384824b0a7e4ea477b41b58ace370c0da88a9007a039c0748ecd022e0df440e80bb9f8e02ea103c5b704e5040603d804d05861adc26a82c7055a062416d92c10ace216c0db81bb02ce09aca97886d10b220f44748619043252041e186fd040e1c240808095049904061e181011b2e14fc6c543c39c5214fc6ff4101820214ec29f85cb1c2104066dd8e551c32374c7038dbf03f205940ea812b00da20dc0e586e90dce0f0c35c81008d6f0bd472d872289ab0b0c0c4804d05b601ec2b382c705de226c42e8843112a191410c861904d6216c0db882502ce08ac37e8709049614fc70c8d9703aa38a2161c04d00f6159c16186bd10b61c8c26a872305de))) (q (q (ReplayFast.packedGroup 6 0x74c6dc91c7039521e6227820110fa21e429e8e8f035206c473b93ff1cfd21f636d86ab2662027a43cc2012092060c73b8247034a39fa43ace9107ee3a1a439d1c503051eee1f58e868f231f8c032802d07d606bc73e886b0f221d5c8f3812702523a0474687bb08be3a2a3ddc5d70f7521c612e8e788f23478ca77880b0f2206a473b4791865247d40d8819d0f2239fc73c8e91269e1954740486b83e6210a430c2ff029521760ce885b809a3a3a429c19d1d1e0df4a778e86909b07cc12393d50db61aac0508e72908b06bc73e4843833a39e2412c44f104a1154745480b90163a32417c06100692096738881f81ba029a3f6c0670bba10423c8c7ed0f21203e0e9820c90171144745480580ce08041bd87148fe30fcc74342c78a7a0b1a3c8c7f11b051cee73e81f70bae0fb4033837b0fe23a3c3c8873b0d0248c499447918a761e442e247f183ee019c1bd87151cf2175c1f681911cee006401a86810d061bec3ae8da3041d1fb60ce81a91cf239dca3f87e386ee3a2a3f0cd830fb30dfc74547c98f8e493473a47c7824639ca3ddc6551d211bd697a917882931bd417d812702911e0e050921d26691c861cf93f08e3b1c74728837b22351c761b783751cd11bae49186b9978a2a3424c849312e911ae215846a8c6f2eac5ce8489170505be0b7871c8af7030406480cd1e2915be2b781d703a63a622b7ce9503aa3e62259cb8913b601f454b44ad895a12cc4d58077135112ce0398075141512b648888f100fa241a253c4a71eea0f4c74444a787aa0f3c743445f87da13b41bb841085ab36046b685451a4d0b1e1008690857b0af429e853f1add0af6694853b1a3d0a86907840c84ff108c97584a684a3143c8c8423b831206da11cc0f725f502360448238809b013432e808d009a18dc31a939f097e055437982a3204e206a11cc2d50992047a0bcc187037105de0bb8477091223020bbc8b508fa22da08ec04500fa044a080c313273d0236026856702020a8413f92c1023a05dc046884d10ae2154128856f022e214c40385111d6e38f40e2881e811b047413f8101009a159c3e48251057a234c2bd856f1142233c9d794fb050a0d0c0464177823a04040bb82c710f2094411c87bb101608ec437417785420134420866104e6210a08ec2a10202128c08e81771082117c35c808a82ef047413f92c1020201342b382c7110622042bd856f10e221fc0bb944b275e53ec439828506860f04405808d09650476251811d02f2117e080811704fe4b0415084ad0e4105e63e4811d8542040402681790dd6215c40d811d098a197c46d42bd82ee09fa0bcc2ad04fe4b040268103011602340bc829b0cba20e4110878311610a6e2da82bc84ff013413f845f0f8e15d4330889902e60a6c10f818705e21f323e4c04d0f7612fa3e3cf070099117e150804d10ae15d44284289822e206c1108eb684ff013413f88e10ade237a13fc45f009908ee0268101058e09443dd823b077a21d43f5807504fe04f41448f3c847709441de823b10ea1f1c3f5423b84a20bd411d83bd05ba21843f487c789221b4a3ddc2cd235205ca3c6c1c50f07011476f8ea5078203dc4404721909a201c4238855078212ca369ceb30da512ce39084b31f92042c75846b789924b4a259c7211e610a86026865d05410e063fe849111710c5682687ee857b131c1a283e68543013431a8101054201c408b87828543013408082a1044e0af426492d3097d0af604586d310350a86400827d117a124403b939f0626234c21184390ed21c1c9048817110603f44354101809a159c1c08315095a1bac400827d054216d408088a70ae612644738511275e0c1c0b3832b068a506445e42a1857a1bac469880107020c54256804d11c215e4453878d107212cc45e84c7054112ce18a86eb009a0e042568801057a234c4708579114e1e3441c85b904fa04dc3188491084601dc21c87690d621c1c06a9209005e12cc5479177040e0b2417785f70d6e25cca6e478d84fa05ac3c588bd0922108c03b94448f170cfc1f08413273d04062da81010682104c98483e6895b013442b85750af615bc42888452896214a18ac381057a01342b384ad062a215c42688470aea15ec2b78851108a214c960851110aa38f41e0881f0d7a054c04588070e9601143f98e86862b013418a84be8e6b0d0c9574315895a0e0415e804d02a6022c39a92c10f160c542a9827d15561f8c3f587f70fe21ffc07b958c8f170e04045804d0fe61d2c3c1857b0fde01cc4074783900201cc40d474b89824bf218ac381095a054c04582bd25820dcc7958f591ed21d2c1878315057e3d94158876f90f221cc1e088808e9739fc7b48f5925823d7c42d81d5106e20bc1e088288e6b0e04256815301160af402686eb1002234c40d827d00e60dcc79580f704e612ca375c65d00991ba62db93e48dcf197c46b46d98db21f9c36c827f10851b6613d827d0fd91af633088428ce3198444445cd8cc2224a2a9c5530fce157e13887e88aa709f413b883e87030e0402684bf8cc2197444c44b3809a21f42ba8882870305cc10f8380895b4e7c026445f8ad615d44734381859a05cc952828719be0c3c0c587cc857b0af4189815886e70c3425c42bd862612fc25a86030bf642a405383bd02ba0b4451982c70b9a037c14382f104c509461de808d011e) (ReplayFast.packedGroup 6 0x384742854501963a440e58e8906f620bc33c91cf269e3a042a28e910a6e172c2cb83e31cf50386070804d1d1e06b429b817d1d12282c9c0914906d20f9c9b293d882fb033c6c1804d1d1e068c73b8019101639e40b081ad1cfe14dc9508e831cf60e1c0fc882f0cf2473c0bf9525047e39c4056846506ca0bfc74640e1809a3a3c0d18e77035a202c73c85370ca208f422f821302fa032c74292a106ca3a0c2c884a707c220a4456816b108d032e026880b1cf205f474482f7019e360c74781a31cee00640d68e7f06f61a5c4178e8d0cf219fc8e786cf269e032c0708e8086bf0d7c745445f8ca219340268e8f034610060f6821486bf0e442719293105d0bfe1cf8e831d160db40678d830ea6117a0bec5371d1e072c748854513523a12070c30f1ce9033e42d817d1cea033c7388029024a038474488cf035e06740d481b11cfa39e473b8e7f2b0a21ac17f824727aa1b6c8fa91c10d9e1bdc3c8820f08021a62070c8450ace072c74883af019e39c40be8e7511d61de474683fd035239dc092802911ae21ac0ce81b11cf239fc12391bf27a9033e745856706be3a240e58e9101c20ebc0d88e7f0a063a341fe8749089e05f473a80cf09ca06bc73e879110fa1b223c8c8d710c1140e0be85031ce91d260be8e7502523a34281c8db0ef10d7e0be8e750f8e140a070c17d1cea029c0708e7f0e920d7c74287911d110d7e3a48e851d1602bc2b3817d1cea06a40e583af1cee3a443bc8e8d0252139422881af1cfa235c17f814b06be1b348f188528e9302bc0be8e75074e21e474681290a0645147444503908a21c4435820502fa39d446783ff11323a141d381b11cfe0bfc3fc80af10f2052c74685030d920fbc54680ad1d0e4d5c3a4831f111d2a360be8e75036239fc17f80af02961b243c483a710f23a3422784d28ff339d446783ff014e11947458e8d0a06033c1f787f9239122660be8e750f231e44743487182fa39d42768e8a86d70dac405c19710b50dae74583911cfa0dac2328e71268e21c433c86a5101639ca44ac295063d21360f988d70cfa47d401c8825015e49bc9a347ed91ae1fb42088e8f0bae1c84748455986fe0e2c2ac8e848e7b144c29942678032235c42680348397226474788951d1e099c73e88990e7a39d446b81f30362069c6c18e7702c23a2c06692a7243e08fc33c867f23ee1b3c5468e81039639ea546c0cd024e0bec277814a8e7b3a2c46b873d1cf619e48fb8a8f151a39e239ec17d1b061cf401c8035015e4d1c00d8019014e3a0c73b83a90a560d3454cc66908392a3e8e791d723b214dc11f924d1ce20924740830d0b96165c1f1489984ce39f446b8e8f1cfe22641b683af07460ea46c18e851d163a0c0688039064619e48fb8733239e2a3473c8e7b23b2549411f8e71015a113c4d58358951b15340c885cb1cf639dc2cb81cc91cf476473d489984ce3a3c73e8e7b113239e42a68a8c913339fc74588d7151e473c473867905fe39d40be8898951f475c29b8a8d8b96454c960859491cf07cc46b91f5239e1bdc33c820b03a639dc0d488999b06034401c873d87160dfc74187211d09099e74782670a6e06bc2a58d831d0a06b473f8e8b06fe034474383f306520d6c39e8683006e068c44c42679d1e099c47344b78832130c20e42679d1e09ac8a98e8b0b96165c9608e7b1ce616541b683af0752065c6c18e831cf2034400d8267006e3a0433c865507c63d5c25b4a0b8746216a4d5c04d1d0e3a3c1f98e850a9626a61d1836490e3235c01c4825a9a600140bf480b83120dac11f844f01411a46124817e858f1a4491382c70a6e006c7478559a5423a0a2aac5550ab218123a9c12f1ce5117e01384e307de233c3a2875308bd1f8e1d183628e9300a401588711ce1117e46783ff1d0e129c1f5840a86bf39e40b08e850e921b7c8fa873d06be202c05787791d123a2c4678e791d0a05843a486df0eba05f473a845f0bae173c412435f87f608042a280af00560d7c4d48e8d0ef21f8c74449a982fa39d409491e700c639f474581af06fa3a3a4b9c05d019a00ca34bc6971173065c73c46978a6e0fb4467802d0a8a3a442e586550b2e3a0473d81650d2e39ca3bcc85b108a06a473b88791d0a05f473a8063033a06c473c8e7f05fe22e474886551d021074093934f09c21de436d48b982fa39d40b0874923ea1bdc45c8e7a90f30d9443c8e790aa2216a491d3c71cf521e61b1846510f23a449f8885a90f305f473a8e71024a21e2483c3911d15233e0308065119d23c61b7927491d706c4ac248e7835a39fa470c1a31ced236e0678e8a91af018c02f88cf9cea05f46c148b983e2074c8e8488983ee222245ac05f243d22860c88e769133006473b4895833639e2444c5d1041d032e03080cb1565210e0ce8197032215346c18e7d1cee006442e8e8506f620bc33c91f71cfa172c2cb884290bb00642a692a10b963a0c2cb8387105e213633c91f71087073473d48259cfa06bc747417d90b605f44128e8482fb210c1d3817c904b3a2c0d88e7f10ba06bc0d48e791cee222473e81f327aa1b7c39e87f1104a21348358e711d0603749f5417d9cf606a473b81af1cfa07e40b081b102fa22240bf86d723d207349f88e910b323a1a444c23f1cf239fc123923f1ce1220632a8e8c90ff058c0fc818090fb1e2426941cb83e2)) (q (ReplayFast.packedGroup 6 0x2dec1368af6959b07fc0fd906c85c70b8c1184ac3975219846414ac18cc6304a0dfc123037d23ae40788ea8d2307fc3484ab58b162f22046c05f007102160468084956716d4566451b8a32146a001c12d00052ac61f993a491af16e446b473b89861cea478c3ed11e12a6e12e82f4952b155c2e547d3851e3c82289c5130fa52a3e6188c38951b0154acb46f9802a1be205bc0b72a2d2a1e228950094eb16bc9454a7389821132512c60d1f95282e034916685d704b417548d1816e37aa36cc6d921a9213642688d0939f09c4a6849ab94e6558455e41bf80ae06fa193c12b064d26a6073803c9303130c282459b83aa166a4adc05923711c762fd93f887c70f8c38e837f06ee0dc472743e387c6256c1c583831cad256e88983911c950f8e1f1911487d3130c2da841307d12396284856b08ee2392491c58b2ac9241ea9f913291d728942dc903091cf08f429948e590f2460a470c8792865236e0c385ca823701c408d48d78682233e2c894409173061ca3148a186c218ac2158466913316e4972488f8a12220619a887928d121fe260947890fb182c98b4879a4661d9243ac5090ada151a1f1c3e3224921c620c84fc90d701f421e486180fa043242ec52310c6211242dc85b152a2b4413a8a7a90b7216c574827b1645216e13682711769214e013805523a91f363e680a4909b213424088e4909b21342428491178121364ac847712b51eee26384448adf1eec2b78e96908b086c118484382ca2b6a143c2f1050d20a61a58444901f16c4818480b85da088c979473d8b5e1cf2402c2c51e391fe610e87c28fe3008419c956d009117ae0b5879b0dfe17ac291429985324d923f6d49f17960cc45fd47e1817202f46cd47d9824a051a3e4c07300ee273a346c21b0d191f1e2b593668f7715bc7cb81d91f491ede0ea8ed8846f08dc04746e39d923bac7578f011d7a1b8c76e479187f213942288359150e126a3bcc2f50cb51b8e03182fb05621b8a3a4c3750e911d4e1fa93388e934b24a77471f838a53aa2cfc3352a650ad62cf92cd056915e62d994608ae729d43a440e181c231f438f85790ae631ea38fcc7d0e3e320a3a4cbd115811cee2f893aa8e3f146463e8ae68dbf54dc29146db866a148236bd0e321620ac480342cd86c246aa143c2cd043e4a94143920306311a5e178929a8d2b1a5403a807713691a564f38073155915669f685590922125c60b417f82fe3bbc76781d31dc519ae32783188ab34fb42ac8c4a8b8b104c8ac4559a7da122c6104503858a0c6a274c651063512de25b899712fa11cc4c544b7896e26044ba44b78912503a131c5fb0c06098a253c6092709117e16892f087c71c741c38e5883bf086c0b58f33038a077c0848230879310ac6ec436b80fa47e421e435f8c1a486a163c33f0d41099e23b9468847b18042fc8260839f16dc0ba93e683970b4418e417f82fe42940eb904e82ff07640ea904282fb0b348d440e197d64d449a58bf8819f16c486840cb89d2134a003c1cb02fe05f40708e79015a029c11f80af000e19e48e788e6800f05f40038e85019e360c06588d700720db41b1417d839605f40bfce71025639ca0bec17f1d1205f40038e8501c239e406588d7019e360c2328e8b1d1a0e44271884d1d0e1d5c20587ed2699072e73d817d000e3a1406580e11cf207cc0678d8311ae009c9e391e70a6e0d940678d830196038473c836d109905fe0bf804d039505fe0bf80071d0a49cc7438e9102fe08f473d859901c239e40b2817d019607cc8eb86d723d21d1c0e78419079a0f2407c8e72847b05f406580e11cf207cc46b89230196038473c81f311ae033c6c1817d1d22001c74282c7009a3a3c29b85591d1505fe74880071d0a05f406580e11cf207cc0678d8306da0e8c4268e8f0f6e174429e85c482fb1eec74489ab10e9001e3f880e11cf2001c744817d019607cc0678d8311ae08f20bec5450a7e072c74840079cf6038473c80cf1b06032c4028e91000e3a040be8e73025e22020bec0e11cf205941f680cf1b060dec06581f311ae009c3a291e70d2a19e48fa844f007205fc057809902f9001e0708e7902ca0fb40678d8306f6032c0f988d7004e001c3a291e70d2a19e48fa844f007205fc057824902fb029c738400787da033c6c1837b0196038473c81f311ae04c4738817d02fe1b7c8e7867929a600e400380af014e113c95a417d826239c40708e79047e090c0be40e19d0e03841338e8481c30384744804d1d1e15444d4426781c23a2473d804d03963a442cc804d1d1e032c0678d830fb2099c45040e190b6038474280cb040a033c6c1873b10863a420c0c1f1101d038606588d7019e360c2a8819106d639dc746801907de038474885d706bd038606580cf1b06064442e8e76819703847448e7d0196013474781a3032e39dc73c81810cf2473c43f8e7a8303033c6c18019120e20ba070ce7d01c2032c0268e8f019e360c0e583a31d2239ec0fe81971cf205940d681a3030239fc73b91cf003219e49f08e7522a23a2c06880371fa2156217fc419096e4eaa070c04d1d1e22e47438e85009a03840e58e911d1e0ca417f947f11c10bfe06787e0847b1f6433540e181c239ea0bec7c91cfd03867438e851d12013474788b90196033c6c1871f2451032e0268e8f019e360c4058e79035a068c73f8e770032) (q (ReplayFast.packedGroup 6 0x181c2d9857906be16ac329850700960b5c67d848b17ba2f0c5ef8bcf176e10842a1448b99be339421183350a862cec5f889dd153e2f5c10d86170915150e5928d850ad2360c332821b15050ace61c8ebb068e30c4070859517de490c2cb8423066a42d4615901122320eec59982b10566441c32a85ad2246141c0fe80ed06ca445c2a185c72b3d2cce19a8b3d166e197c4728b3309b62cba6c2c66516dd360e28480ed0cca185c5b34d5b8c4a4eca2e3d49b0b8d0abe59d8bf917e20abc30885a496eb197433289df05a22dd267dcbbd0cca2d8a67ccbdf0cca2da2672cbcb0cca2d9266fcbed18fb19945b64c5b96762c963328b2498732efc32e8bbc98632f7c617c65d17c130ae8909119094a40425f7cbef0cba2fb2611c66513b92fae0b592b0948b2f345228bee8953136432b447f88fe12a25ecc2f126fd2f462878dc0975f0c8c19c4b93864651fa5c0c155063508be10c822e96fb0b448ef4b4f892201d426948e18666142447041e1808a07825a2c099043252ea594c4bb26012c866f08f8d0182408a57dc0531d9a03042b74aeda39e19e4a694ae9a8de08b2573c5bf10a92b6e16b9240953b162c1da46bf88aa420a1d9d1af01ee0ecc35f4a639c4e4ef47164a6180e211324fdc5090ad214820efc7990f461c4c378870703bd27de32f8be693b706442b2413f8cc62d82082c105027d0b0e2e785dd21b50416161810b020a3a824eac64b064127260e98ec490d721ac03e82e2931b26345b9865d16e92636330866517f125d625f861e92e32eac3328c828ab3279431e44b78ab212da4aac02d07f647922e2c5b90b8924fe0929260925b0074084933a904f0fc42eb84108263163c985412d81824082091c123025604940988fc48247209c091812d1f21209e4138f7a91b311dc4b8489183ca20b243cc453064d218690c863c8f1315ac46c47878c1649523b1c2690522029a39fc25d03111c3634a890300fa24aa104c209000d1a1689785d121ad190e5308a670ad2296a31bd16b064d163602a8efa88ff113c82c8be908fe2592275c2ef0395134e19a946d0db512a682c898b17b21254625448b80fa108419a954a872f11d48c2873f072d0fd62b685090c750c167fe850485fb0b5c40e42f98656516a09cc47b084a133c8c9404b85ae0c14448848b009652bc182889105ae2ba4025848b19be30ac16482cf0ca20fd45ab8c5f01ee0bf413c8bd1132e18bc09c8c2f153a01f417c87170e361d8c362878508764b8496b832b07a64b1460342f981ee45e416d82f90cb646bc266950f0d7d0bf632884a905fa01c461842fd98be03dc90486fd0e0a1c4c362917905fa46ba254cc5f01ee10c403e925f18f61bf43828b13232e1c4c362862f18710fd6333848a82730a545f58c168097122c3338ae9060a0b5c32882c905a630ac56d86210916337c16781d1009627dc6118b4f2a562f6c09c937d131904e613c848f15da13ac62d404b8ca22b6c025937d13922d1403e815f012624fc13c813d1e7a54ac14b8b3314c6123c386404b93f603dc025813900e64df44ba413998f62bec14c897504f224b2025c0f7089e108c03e8ae708ae497c09c86fd0e0a465c362876725ae12a4970843b07ea0f4c010804b09a61e24342448b99be30ac448830515d20b5c16982cf0ca2122c5c889d5174a2e7c3108adb1702108c03e858d261a2e722c6c5092a562dac2b6833310f210ea245cae9059e0b5c66f8c2b11220b4c328848b1736274c5ca8adb16fe16345c986372a562da231bc50900fa121c2b6833310f210f22c6c48b15d20b3c32882c905a60b5c615889117362b6c5bf8621164e274c66f858d16d2121c275d3c90b1e0cac321826b06d5122e2458891059e226a245c6630ca20b3c16982d71856122c56d8b868917337c16b82c9059e198c24589d90cc601f48d0875f0ed2465c3638b2901ee46bc27594f48917198c66f82d705920b3c245936504d6276459480f708ae497c27295590df9122e245843119be224418282d705a60b3c0e8915713b62c84259895501ee31f48bc82db0c6e18bc79694f50f021e1c38086c716fa21841358137179118de167889103a2455c66f82d713b603dc21882d3096631f48bc82db060a2c846158baf08462bac30c86271e5a3f8c284850f0c6e536c5d94cdf860a0b4c167942d05a60c14a174adb8f6610ac95792a115b531f638b871b0ec61b143c291a110c21394a7a4c2b859e2244615889b060a2244615937a98f7509c8d18b10987345e4a0a82db18be2a74a7c4c31a5f230ba4fdc66513f530ae2c487b2983b3b849044c1786ca36da5f5d2af1b6e056c1d09566979300ecab34891859e0c144484673a74e476c3394b898b064eba420c0bd1b411b06420827b11090c1626d865105ae0b3c1828b8888af03dc92f86c110c10c1616782c909b6115c1828bc925da44ec78644578592136c182864f08d245841b084570fb52f9607b84232a860ada5eac52b24552f2617a929a978b12941fa9548978310ac98a4b8982ae13fa5c1c42b22964c524bed1f9234124b6904813d294124164828fc300ea01cc557490592fa241403e892c96fb12cc9048a968097015c0254b1185ba0ada57ec21b19d52be663c848b187d2bb6199836a95d319448544ae784d64d92571c19703c92b6e31091b51b5611b2536ca6d154a) (ReplayFast.packedGroup 6 0xd4e00f835292f3005c505474980361d223dbc2050f6d20960f98824819704a4065414980c60522493c393124d1f2e4bc87ca8e2b017c6dc420184021c5234dca790d352d0e30b8bd0966b161459a493d89962f7a49dc93b08ee124449e493b927612145a14499893212044c34bef8cba23624b3c3330662259a514ca2903d92fb6246849912f52f9e7f791a496bb124c24c87fa8d0b104c19f83e085870b0c342456b96ba15ac5ad4be5865629a25efc2d129312f760a884c527392f6657f8491126d2f4e0718504979f055475348d991b2307c2488988978f055407a45a382aa168a5e1cb07090a24da581c2cf0426287a309c6130c2a2c0a5dec21915a92eee0f99362976f147caa84b158c2a184458a4b0580e644fa10ec21d25f52a463088b0494f329e41388275152129e6572827b14f12dd60c481ba8c5718ac1b08acf88562b3a166c62b0599273610e89cc960b184c30a8b0496e701f424e4b7180e2412a3c3c5b90f0d2cd62888b3496df29ec13e893696db18242da913c96d7024c0034b6984360b8a5b3c481091a30625b2c14f06412d8ea328ac4968b18c4330865d2a0a263259ec4f706391d8e314876304c12cee28894c2967306f412a81b6966f18a41224b35868a0c1a467c5b7119d2cce262918a96633eb4616849712f52cbe551885507822aea596c5310a6a17fc514498580760a540de4979930a306c2428978930b124423b8984964b10ac95792f92292500a588c15525dd2bc602581ec95b32f4c23b8bc6953f0d2c5e04a8385222f62535ca6b189212144ca4a6b892e11f44c4448b89164822281c2ed0a050b8e210807d05c610e251ac3611b6d28a63268444943f0a8c756410d821a004c08840fb82aa03ea0e5c153039502e67db8e49017240aa4e6c1c5286918d610c87c68c67182ca1d40fb85460c7a03ac0fb00e90be617c87c28b8f4824212848b81ee553203ac98d22a60aa42e38a1f150601d4319898d16e6122c1898b691fde2d9c212915304d64ee45b689cd1286162414b8b6f15b21424424948f0df9171e4c691530552171c4c693b922a618cc03a8fef06262d94611866512c62f5c5ef8425143e2a7c0398589052e18d45f84a1f970a26324fbc08b260d22ee01e81b68c6718cc9af88ba8a5314a44fb901d01823e224fbc5291bb5277e30d826f168927764ee89df07a20f3c77a49dfa1ce0f5477c49dd9df643d41e990e88e470bc439148e58992239245dc8bb05b923960a992d291771bcc31945c78916171a443c0e10b2a44023c4c03d037101d603a82730c65158e21082d285bb0b742b1467789b251aa319c633110d18d6a498af08c6719944534579821e09e48724575866a255a22bc899101e146a169c5090c2e55a203ac07526be0b4a03ac07508ae2dcc189857888af01d4189848a85a70b4c22b85639fb22fe222bc2d305bb19744fb42d3862601d215ad30314510a3616d8d5a80eb01d407dd35f06bd01d6672835f2a5e0d7c03a8c5b01f60a3415a8bed16e628d454f82d3264a258a169c66717ce05ac10d807704f22174a9a94850a122fd45eb8bf109b6375a15acc7d0cca122c50f8a8302d60ad49928942856b086c03b823110ba1c1428585090ece2dc45b7810f1bae136c5b3428d99f2181c14f80fb0aea2dcc54f89dd00fa0a3407b8c7b12c64db4578428d84f204f422b40fb85a633e42118cdf0aea2dcc51a828d15e2087416e82b517ea16c42b189dd01ee2f9458884cd0e2e375c5f8850901f50ad616e821d0a16071489b82b50cce1c5c2de8be70f561f6c30d8bd68aeb199444342d38c0e0b4c2dc913d0aea171e5b985798cce2f9a2bac5b90c0e0b4c89e848b8cc615e21afc8a9055f197445342878c520a1a07dc6190f5501d607d848b01f62ccc45280fb00ea171ca9782ae80eb01d407d8bf50cca4d7c5b842af866a0f0433b95131e7103ee61c82af248503e607c80fb23990abe03a8347055e18941af8bef066a1e245ef8bf517f2108c285866116e615d431a86332aa6332c0b38217043645fc54f457587820cd42ba4789985e01d45f7804d066a1e241e08f7d1e72174c7a847898cba2fda2bac6772a063ce21afcb39166a2cc459d8b3d07820cd421185751e72548c2de835e855f03842ca89df17de0cd41578bdf17ea2fe45f88423078223943c48f3917ae51342de87da855f30bc2118335202203dc45d82ae93bf2ce459a8b3116762cdc1e083350b7e3ce22bcc66516d5150e07b80451d410d7e5968fa908ee1f6c59742b381ee011408842afa02226341598bf917e20abc3088509220e03b4178821d15e10ace2a1901113f6198c32e87a117d22f843b380f708762dd44ef807114d501d61af864d24f20acc03a848b96c62ef203ac89d0566122c592807517be108c2bc4075856622bc1af82b309164d7c19a8d85084627ec33287a10cc61d9c5b5843b098a4c944e6807512852c9659d935f1649122e24582b296cb19945f648bb8cc619745f484c513bd16b602280f71175150e32e8bf286bf3aec159835f0b5a2ef42a18bba96c719949af8b628b5b3aec1af85ad16672f7c457c66526be2da22d6cebb091616b42e3cbcb0cca4d7c5b245ad8846150c59d857997e214249dc8fc10ace2bc436d821d26c1150e9af8b25170a19945b78a1f1506142410d88ae891718743be8cde86bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2284592476385e21d8a470c57711c1264e32681ec8c6b05ac31a44918922179a281c2910a05125e3058b2c88fb264c23e8497130d2cb62d98d888bcb0cd42f282b495d3218c9cd4a03866201d24c2c65d0d2905e60bc84be8f13305c6e846e18842506a256c215130906e603e8ae882f3187c3c4817905a2374c5fd8b8906861934519814f25a505e650182f10f1205e41a18bfb1ba905e637087892582280c31881791ba606e416684b68373160c14881b882f31e2430f804d02f2374c28885831c3a12b255fc65d0cbe4e44a2f85e7157d05e63c492c114060a44ac18583007605e20dcc03b0372532207ac09101e91b8650182f10f122cb459e87891406187c3708bc70d2e2fba370ca030dc237569608b3714052cf63c48b2d167a084c50182f1167a1e24501861f009a375c5e3c29102aa0c6c328920b1baa0eac0488bc6967b1e249608a030c3e013430482f11eae376c2db82cf167a45c26edc2f1112a560c2c184ac9baf164425642cd830e0b323c4d2c114060bc4a0085cb0c5a16140c3828f0f12321459d44ad812642fc8338f0f1ef2075c2564dd58636193c2998535032e08f26e7d005215e0b9487042898cba0a22370cdcf0b0a1b826e9d2c12b06280a6e8c08b0cd1373e1478a029b9b13747ab489582aa22526e5c155014603ba6e4c2d124b5371e2fc82449b8b197455145e780fa179ca24863c98a71c2c6294bfb8b0653ea501c4bf140616dca2b43b7902e08b4a238afe837306e454a83b6965f0a8c0aa803b287a2b26abe80de94ff2fec57a89e104e255ac8d6855894f710645884a03838612fa4fcc9c113f227cc50189b5140a0864212850f04e24ec2530c6ff09822984a1247f98efe2b2455d8ab714f62cbc287842529ce1fe453f4bed97ea0c7a5e5c65f0cba4e341388abe947f28fc9404b4f83b23c224d6ca0f135a2864a5b891c928f251c5f684911795178e5a784910bc60ad26e1c62b153d370619a8a469b7f197c3fd45498a924eb25a9cb4107822d4a602c46507612ece32e8c0497372dec5d983c11735368630d8da09b7b3f44a3384de9b77198c6384db99b522c8a6dacc711b57198c6414b578cc6316209fc13f16ad36a63328aea9b4f18f432e87d1168e4c0c59f4da1a44a4632629c453049d2c766298b090c2e2c72629c6190c36314a5d5c65d186528066388a0102822eaa623ca070cc627f2560cac1180d264e623848513252e1619583b88c3f2e1430f4d9f869a0f9a6c6cb2b0cca2d825fec36907c528be1a38075082a1bac517452386aa148a596c3430b222cb2522cbfd148931be6c68c12971b2e343328b9d8cce31ba5c6cb9d0cc62ea23c6c8ed103a221441e88b30f1a235230fcb8d02e6187a6cec42501d930a617a824492d31994516496392d2258a60cc1fb03f2423a28bc5171f9d262e1da898b00e9302e463848510012f5e60c8477091a2f5a5c6c173097d2e1e32e8661170e11dc5c64b59866a16922b5cb590ad5185632e866112a612145c646118c22185432e8b1a8db70cd4a2986da91b3236406680bd1b7923666f280c11f21190646c8640945f28bc5fe911a8aeb25642ba895e933b055c28245479efa4e644ce45238a12151c98e8522876f106c1db4be397c630a47f44bfd97fa30d4197833318152ff6198833317f9366641e81c51109101e89a84069b27104c2d891589b23443c724837b2215363e2939321066a30320bbc177117e237423988c895f3164c9c349a795f2269a6c6c335187d33961bf80ba977f33945df839507120e3c727498ba0e64f2c9e8898a99cb2efc672838b070639aa672ce5307224472490c9211486123c48f47e19d3a1f847604bbf99ca2efc1c283871cd92efe734838d2259101e5fc8bbf080e2fa24b1c96312ae101c4ae4cfb8b62362a67ccb130cc62c8a61ccc3919f525a66c68995080a25a223fccf91c0111ee23d847e9b1b100c204896c88f7416423d4d8b898e0f9a6c4c4c122e10c86109832081a3034484180c11f3d034606880bf1f4536166c2853d0a7e43ca6c2d07d0a7642226c1c5b124f128be89a8c13187e28bc63c4cfba1e24f3c71d4cf9a0fa0dec8404ce5a23e446c1c98e5099bf40cc76981d720d931f663e8e0b06ee381a63ec37f0722424263dce0d21260dec84a492f925e315c61e847517ed316e32e8af49893143c2df922e932f299c3318a5493174f2c9df447b932e125423d898a932f265c2418c4a987330e471c83771c6930e61bf90ee97e30d1420a42c382c22fc41ae4287858644c486c85d7225905ce1438172985b30b48754c31866651b47df41db83b62d82617c403182530b671d837521e130ae643866318ed307e2028c1e872f15c4202832f072d308e2b4850909a5307e1978355072d1fd682687f509021fba56fc27b15bd2f965f293e89837508c3d14c19983e12045e54b6780c200ca56ccb6715b10b7e16f809b049914862858521295a19ba60ac50b01d9253e24094a4928f2fb44b148f591f211dc47d47c9929e19944cd470d91ea1f244a346958e1a1a544bd4a7980aa29e2505c60714152fd6177872288af132c22b4bf38c9e52fa496c05b1259209e03388268b3701542cd40cb87de032a493c36d124d0b362c182cc909309bc42448c5898a23125f8c1f318292f4600a925894f3008494b4a25825e555a505d10d1449) (ReplayFast.packedGroup 6 0xf82281caab0cbe20c4427887b102a230428188b68ce30be430f84bf0a3205ec43b86130ce2028c26c84a88ce30ef429345eb830e5222293c4df1ead140e0b58b6889d743745d741e38b72078c30944a9a4ee305a19bc62f014644ec99b432d8322079a17cc7d3097d0ade285885c839712fc08dc61f00df01340dc86f31796046c03781c2823706e408d86f3272a072c10986770cba4e345988a6b099218cc21592f90b6611140388fe1065651ec40b41cba72a06e408d86f30cba197c4f2849109524e3452985031fc208642f5816b2a6214dc31285c90e161c0c37e86590f3e1c4c16d82ef0a4e273c1268b55066e0cb415b926700da210a08dc1b90ab21f443e786ff0e124e542f5865d0396124451c8af51606084c40b896d00ee046a0e5c9e50cbe19742ac87d10bd61f3c38486ff0f3606e431893030ce2084c33b811b28be4e342648633043216cc63a850b05f23df208dc2d1098a054c0e584eb05b61c4408d8b4712822b547f7829d169519c60dc851914822864529863310ee3fbc40b85bb0ce201c49cc832b14e519de16882a316c9046e08d92088ce3086428c891d149619dc146829c8aa70b3c109916e8a2b2c0c06f41b9837212fa254c65d0cbe4e348ca8a5284cf3f5c2fb828a8373070c03785190c3e099c0dc84918cbe2eca133c04d037219c413381b909221454309816718b6086432e8ceb181d124613381b90922145430981670cba27842e486251ab612a416d82ef180247fc59f449184ce06e4248851584e2316a248c61302ce316c10c87c70cba3032133cdc50373198402684bf0372099c5e5827d04e2124458187e8892309ac2a9815521ee037a133cbcb0922184c0b386390cba2ab4a938313157506e61338613272a06e40b3865d0cbe18c49c68219291a1f1c675870318e63f843cf85150b92149c19583350662517c03a93110b1636f2388c21b177906e60dc84918cba3fbc24882a302aa2c44829943c8cef314452f85eb0fa21564240848500ea2cbc4cf41b98c26059c32e81b90e221dfc57f86770bce2c0c5ec477f8432523467587030f3e149c19a8ebb18751c4661b8b1b1836363a0dcc65d0f8e4c8410c87a10f462bfc3b38707066a06e2133c04d100e1c44406880704ce4e44309816710121dfc10c8ceb10311dfe309849702f5099e133871184e22022133c61302ce4e4413387111375099e1338711a91a1974381879f0a4e0cd44f34267937a0cd4346852713721e84abe876704ce26fa16cc04b05b11a5630f86d888770cd421d427584ea09c456f4275951209d4538461382de12fa2d6c2cf29c5140e31c865d271a294c31a8c7289b30bc445c416f82de4e7a15ac1870ae905be0b78155056a140c952817916063d5c26c93951e0e197441c88b11106206c2d688d28aeb00ec75c416f82de0ad4952939504fa1974400431b92d625dc197895e84c7259c2ba416f856a4a94147826302aa140c17888950636193c0b78b1114f6414c30981871d71184e314804d048a16ac32e823d110617960cb86d682df02440b7871084c70ad414792a504c617922f6c0a71171179615a828f254a1a5c5f78bc88bc70a3c0488dca84c73fbc26082f1014e098c5e342b5809a0ad21dbc155054600eca1e42b5856a0edc15181551622414c7f7943c876f05e41db82b51b86187c2f1865d1252184c4cd85e5189a1c1c24287d68bc70ad432e84918c3e124424b86110bda279426085e30c7a1f4437f877f134628144248b1e8c23187c42b44918bda279442b84910fa218f42f1cfef181512462f686ff0bd626b215ac61f056a05e430882b50bc609c42488b030cba19de57f8af51382286419a807d02d651cc9cd45e38c3e0ad40bc85e30c2319745b145e38cba05e42488b030c3e0edc5568b2f15923aec03a8ab7129e215215ac1790922148415a865d160630cc4ff8b2f15922b642f342b58922148458182a3165e2b2432e8179068e27943f68bd720aa29fc0b582b51481148630f93948923187c2a9865d0c3e024c1db817913ca1a5429084910c223db413985e30b16251a308c17105de01e22f1cc1d1b4d1246619899b092227fa290cac5155a26d455185e312550ede1db86390cba0edc0e18b030c3e05e4308849710ae14844cd84851fde3132290c4c113ca3fbc4fb86770a161fe44f987030dfa1e7c2908219178527ce4f989371312263c40b8219084a01c4ab180ec93e712144248b068ff3240c24289f28eff142c3cd86ff1efa0caca2d84450f86180c10d821905162b5233bc9a3090a3152308c3b703862c0c10982cf0c6219048b7804e876f070c581861f0aa60eda2f6cb6f04ee36221dbc1c31606187c0bc83b7162a18f43e886ff0cba17964cd89ff158a212458b43b783860edc24b8b030c3e1974308863d0fa21e6c2f285ed126e151c1958a608bdb3fbc308863d0fa21dfc37f87f90cee27e40398849045a2bd45858b1f0bda53da3fccfef0c7a1f4437f83bd13f201cc4248c1d15a917967f78855077a1fe21dbc1c31606187c0bc85590fa21bfc3b085e5136619741db8ac48bcb187c0e18b030ab21f4437f87610cba1a541db8aad0bca2a8a6c4d58916dd30ae5fa929a97f7201406f4bc9812626147b54bc78116111a2bcc0770af1280e28c8a02978b3f846154b89852a2f2259ec61f02f52cb60978bc4964b)) (q (ReplayFast.packedGroup 6 0x2bc06889671c01002e00580af014d002e05780a512be031483d800b1ea602bc9f589071c01002e22780bd203e20bc062907b1da602bc4af93eb1fb641b483f800b0206055c045830f043e1f32005ce01002a016c1ff933d00161a2484491e30e4241f423f94ee905f031483d882f015e259a423cb31134d0a8602d82a1009120be062907b108e187c769805b017a407c70081b303760054417852b0cf61a1c84180d101923d4c8be810329622cf2423c0af06da2e849f587f19c021cc61c89082818b02bc062836d070e00f470040c59da60f54010832b07fe031483f83e1064a0ce430f8431015e211c04780771ea503160628e011da61cc449540c59da602bc01e895f074e420c974907c817b031405e436b87aa1fc2062c36b1ea60314841436b815e0dac700894f12cf4fac4afc04d210d253e057861f0116023ca9d80a6928f187c04949418c3e023a495c6830df1241e0649082817b420c05e8f9e91af195484448c3820e3f6a31fc10b23964c8a283c38b072a0dfc83d90870e4241f2254c65520f10dae06690828593336c32941cf8c3e05d446b88c31c7a17e449281cf0c7e046425480930096213402682b51ef1073e4958175118624942db94571c7a17e4a85804d009605d49fd84a911ae073c4d08e3d0a0e0dac30f8b870591237e23b848d113d0b26025892f059223a446f903b120e185c1aa8475187e2abc5a485bf043648bc189906886d7012c1b382c90656187c0269129097e23a44c682fd06aa0daa495c175118616dca2b8e3d0bf218fc8d249258b6e05d40f648c382ea230c0f249078cca31621b5c27506d5237e167898c86d730845a6836b15712366a108ad091a3199425948c38426163c4ba48c1898613fa454d2c10b95046616b811890031824400486ba446434a301cd9110d6180a452c053124922564e1807d160109d6029827515722c241368b8e912708fc04c889290ff21fc1b6836691270db41b380af10ff02ac7dc46718ce22b1a437c05316c6320a435c39106fe4422428cc7d18f506561a88851035e06540d08d8520b6421ca3f910490a3390429d85451c7e065c7004849964601bc58b4823894a28922f2c2f1051e2aac22f8a850d2e17945c088950c9e187c029804d258216ac0bd823d032e1b5c6f188228bcb0a3c30f8aab00a60134960817b014e518c84d928d0b56184c33591530bca2212421c9dd02f614ac87c83d11dfd210615b8a109063229c32e8831115120e61688118906309aca5e80749037515490448198c3a4c3403a481583e64f5234dc0530d3518068bb860114611f5e2da94288ec705ac3b1477f82d64a0a3b1c61f14f91b66316956f27e51b062a583688c5b0fac1e787c48af73e542bd862d11a203146d8462d8af621046d240b991b202e2301ce4306ee391a2f1c6651215168e30e8c288ab738cc61644a9868a268215ac985120909ee2fd87d680a7187c02941058d8221ba029c1050efe014a10bcd9911d905be428889304f6238a082c053042e1a5c082816f030e18b42c291ab0a22085c37983630076168c04891870c061d8a082c16f2a7a041413ccf0711c5085e0b7818704d6085c1788c84842f09e40b781870c5a16148d5953d04d60d8c15a816705e22a0c29387630eea0ef425a821702ee193478f832b102909e60b7953d04f105be2ad86d916061bcc8d3810511be238c0bd883302de2f3c45283650b2a20641aa88c30952178a40cc04d216e3c2c0eb9062902b206432f884f116e21ac40a481990b222fc435881c8db3156c8d38279820a1b9c47140538c3e09e402981310db109e613c862d00a6061c2c291ab10321a5c1788f571b9a45cc45c4819814e136213cc55b00a704143fe827900a6224a13cc2790c3e2142029c61f020a1ff4135885104fa238c9b281050ffa09f44718af9007a4e1c13580a700a61fe617894ec80a71fe40c8819700a620ca406c6f3096d04663048118901317347c248078b6e18248b848018b5e2cca3cdc50f245d188e2c290ce8233132c08c42b7948601f44d7428993d62b42104d4512865041614485190c3e1e6c02686231006216436c8aab110a2004379881d011601cc08282cf042607948b78167056e23b2082c14d107a05ec0828f491e4a0824158830f1e992006144862326ed1fe60c88ae28fd303dc55e456f81ee45e2190c2cf064102fea3a922c80a7014c05f856e8a4705ac29147d78c064262311c6232855148e2b685228f9f0cc448383f48f8f498c1a584488f37013430f82890a321dfc555879b26da1bcc581815510b2221440e814d02f6041410d807101220ef442e823110fe23542f486fd099a03dca87479b8efe1e6c311930e8f370a2447782891d251dfe9b689748bc7187c37985e28e1705ac169467195a215a4565463988ea546a281c42108ea528a203c50910b90be62038c79185e2fe2144c28905f218c428c861f0db205ec28186f30c2618e475186290d2e0bc42f682448c73140c28c82f90c3e05ec14486310db21bcc309826b1ba2029ca0082f10bda426c94685ca8a070a2430f8dbf04fa4e22144c50305f212fc31c85190c3e05ec379861302aa2aac33880911d460a22338c61f15561bcc1de865d0a3205ec41c885711a6206c441816b01ee3f52281c6390ce20be430f84bf0a3205ec54180910c26140c7c1834d083a) (ReplayFast.packedGroup 6 0x138400583ab10e245b47cf901f0fb21b34354817320fa034408a4173817a41ec4388f9f0206002c00084e101960eac8b6901f0fb21b34354908308aa0452065c05b00ae420480f8151228d02f600080bd00b6015402b90811c02407c0a887cc817b420c1958001098a040c05e8f9f019638044b580d9178202a413d84448197002c53c907e817b02f4229908500420cac081800109c2002c06583cd00921a2c36787d9203e13e41f040cb80021bcc010810309c2002c06580490d161b3c3ec901f02a2454c4b78661128902f60108103017a1a2c02480cb87a641fa05ec00b00f71aac08a4065951a015494a4001a106257c05e80cb12d63804032907b20fe0c94000807b06da002c1d1907d07e63b4c54683d302e619e422784510e5242149ac83c4819741fc000807b06da002c7cf895f07460ebc841907d1c02115406540f39c02002c01b40cb82e63b4a032c07b0c6e000605e908121060004276901f00ca035c4a0406580ca41ec841807b06da002c7cf804d1da641fc84383ad073e380416b907c8003420400580f301963e7c000815d87d641fa000c06520f6420c03d800108aa04bc83e400182ba41f4000812b1fb50d661e88ed282bb019483d807b025f0e7c4af4001a106420403d836d0016000404f8679025e2d9c700412f80ca41ec03d83ad12bd03ce03d896101e5027e39986a506b2003c04f40f39c02407c03d836d1da6002c546867f0d9e253a065c0d70ff50196841908100f60db405e800b01e6421427183ef025e407c0328f9f12d6380453786830eba13ac3e2406587de138c22980cb00ca1e3c3ac84eb081504be7ed80f3210a420c840815d1f3e114c1f784e3001604bc43c86af0f26134416ec4a520fd057605e80d712d6056416e8e0081e70cac841908100f602f400580f3203e1b647cf897701c605640ae9405020620347698fdb089e310c963832692ef02f403d832b01e6407c36c8f9f210642040058e0114de19e43528fdb064e113c4b6d15302ed1b667fe896b180903ce1959083210201ec05e84ed01e63e7c4b58e01076245cc25186d920fd25ae06c894081e701ec0798e0112c300ec05e894081e70254840908309da019409b80bd001600bc53780f30cfe1b3c3ec8103128d13ae1ea8ed285bb002c08192991da508d611a809080f701ec275915320f6420c700838b05b913ae275841d210113ae841807b22da407c83d838309d5228ea77907e80f702f403d87ef8c3e024203dc0bd06920d34265807a8c5b3a7c4b040d1889e0d8a05ec7ef20fa02f4840862d1c02420c06888a31f3e256c0058363089e3f6c19386ab0cfe25765468ed28c5b02f4840908301a21fbc83e88a31f3e256c8b6862c92b700a41c1838f072241ec8438e01035206bc390916d206641dc844901f07e207dc2eb812512b63b4a451c0d1210602f484088a30722380406c803c9147420c05e908101a21fbc83e92c3210a138c83f908525ce54a45ed47ef81a2420c05e908100160ddc451895d09da407c06b87ee9147228c215835122e92576451844f210602f4840837701a210c4005895d093603643bb909f1c01228e84180bd21020ddc068889f08aa3e7c7fe862da03e13ae27688a281a3420c05e908108620db44af80d112d641ec988862d20fa0ec449584eb1da524ae22a892b01b23e7a316c00b074e380453786830eba020c316907e8107138c041496b81a2257c1b69083017a42041d6839f1c0241f4478ced300162a3433f86cf11e211547cf8ffd203e13b44a7c1bf1fb523c600588f081a302f44af80d120fa113c1b69083210210c40058ed309d641ec1d68e0111e320bc83f44eb91e200841ea84ea81a30db4840843100160e9c1cf8e0120f6006c537867b20fe277439680d0925711540538f9e817b02f420d4791905e3b4a31bc3a912bd02f605e907d1e521eec21587e312bd03461928338817b420c218800b017a407c068907b0f764c441b8832308561e4404140d1a1060cfc1a2863701a221c606c9146905f0dfc0b94637a0fe0fcc7698345067e02f40169083079a01d41be90870c6e0dfc9f58e008c6f407c7cf812500ae03cc0d481af206641dc00f81d90daa07c48364115864e3f6a05ed083001602f419f83451da641fc08a916d01ae38047cf84fb86fe0b5e22a817390222a3208ad083228e0346700837f00e902f6841800b20f61eec988842b240a3ff48428fdb1f3e114c31b8a868107137c842400b80164204041841d0c3e02f480f800b210220bc70080d1210603247a98ffd010602bc0b981151a32453404784fb09f22f041ef887082e7055c0b9808a8107020c83b80bd203e20bc70080d10016420416b906d03e213e484284e1210603247a98ffd089e3b4c02a802712550b5e05780bd203e3b4c041907702b2040c7ed82d720f2000c83642d7817a407c4178e01210603247a980af01a20574178924a810702f480f882f1c02034484180c91ea63ff40059081015e020c27c84fb164a253c18792ab02ae187c16b8a32929f002c84080bd203e13e484284e1105e3804068908301923d4c7fe844f1da601540139079159a24ae7ed8b2d20fd020e05e901f105e3804068908301923d4c7fe924b001642040578159257e020c20d9277011d241e30f808a905f002c84080af0f9b00f4062c3af12bd002e00580c520f6))) (q (q (ReplayFast.packedGroup 6 0xdb4842907f06e20e2483e90870d823b4c2278465017a3e7a02bc04720f2049c84180011ea6015c700801700ba2b341884057808e41e41828063159a015a031d08505c200b483e80291f3e11948a24057808e41e409386930e8a1a1c3648ed3024e00047a9800b02164af4031814503a24a1c83b4009808e41e40939083210a04dc83f80011ea6002c2de8203001241ec769801d00ae042c11a836b062238048a380ef29be41f4016832912aa4b540ca86c900c641da188c02706210dae0008f531da6042c02b804720f2080c0939083210a0db41b58e01004e0dfc8f3907d12f24b0c7cf436b86da3b4c11a80011ea6015c004907b008e41e410181272106421409b803d01de537c83e802d06fa1a4c84386870352337c95e43118f7a25ca004d08320fe00047a9800b086a0c4400483499da60f4c9364311a0fe011c83c8127040600047a98ed300ae0f4c9348692860b015c76941fd8e5a01fe19c806587a63b4a023c0011ea6420c023907b086a41fc0058ed307a601949364047a10a011c700895f20da06a40d7903320ee235c0b1907f00023d4c2cc920d1da5011e84282e120da420c0008f5300160174023837f0a0e41f48448fe729be07f422787371f3d011e02e80011ea6005c836908312e619ec3438ed30216011c2cd8cdf20ee013403f42e1846a3b4a16cd2c301dd08d60008f530216003a0dfc0dd00790576408803281ff04247ed40f389820d1a03fc1a3210d003e0008f53001e01960358fda801f420c007908100b600047a9801d001641fc1e880490d121a3c351875d00fe019470080f306ee0e3c243907d210e103c0d7872120ee175c84440f3801e002c0008f53003a4204841907f07a20194700843100b60124347875d07d6102c239900f20fa0e841b2834d0692501c2da885f283d01961c88064801f420483d800f0706420a007d08120f6002c0008f532106310c34486a300b610d492e800f06d503661f683d506de0a82065c377210502f609280011ea6015c00593230c7e1a9c270868727ba0f341e9926b20f5018e0319238813f3f6c03584a501fd021e1e68348802704bc1b14001800202f4009907b013e3e7c043908109d6032c9fa815c819713045e08304810f021c83e801320f6000406580d9178245141b18e0106da006c07940d9813e3e7c009907b210602f49fa8e0107160362065c08720fa027c7cf801320f6420c05e800109c2002c33f877701960d8c2278bc127ea38041c5849f12be004c05e809f1f3e0004043907d06c62f0423184651a32153c11a86130986187c04980d709fd032e043907d0746257a04fc08720fa004c83d9083017a000404f838307124204843861f01222f043f1409f810e41f400980bd00023f6c0df809f1c02187c0488bc1228a4bba04fd01f002641ec841800109c2002c065809e837f004c83d80bd000206fc84284f9210213ac16c815d9c02057476942d981c6241a0dfcfdb210602f400084e10016114c43c86af0d561dec33f849b0862036470080e3128d0366005895c813f006c4b94087802641ec841800109c2002c1b8809f086203647cf8455010e4ed206cc001013e004c5e0907b21060dc4270800b1ffa407c7ed80a701b2380400d805d0066032e33f86cf037e3b4a04fd083002641ec05e800b1da641fc04f8f9f27ea380453c882f089e3ff4461901e813f41fc1f9801320f6420c1b8800b08aa49d403dc07b0e71004e0098443017a1fba009d08300021384005801320fa032c8408ed320fe0b6404f8e01151a20bc33f84510d9e421427c894f203d027e16c801320fa41fc1f980cb21023b4c841800109c2002c1d5887122da3e7c80f80571186027a16cc01320fa032c8408ed321060004270800b06da0dfc1be8e01210e21c48b681a9035e3e7c80f903320ee049400f81d9118649c2065c01320fa032c3ab82d920fd032e009907d21060ddc1f680cb1c020b8483f40cb8026032c1ff80bd00022f4c4a342e18002138403082dd86b2102a16cd08306ee002c8f1867d29de113c495895d1c01032e83e82d901963804841837711e1032e218907d21060ddc00084e1001624ac06542d9886241f4841837700021384005844f0197126c043c7730e66228a009d083017a0004270800b019638041d0803d0fde03642188f9f01a2004c840895b09361dcc35281148027032c70083a1007a03647cf80d1017a1fbc0008ed322da407c0098087001634648a282dd17060f7c27a82d9055a3f6c083932c81973b4c05e800b019642043f7844105ba0f346ec8a3f03a22cf466f42dd873a1062065ced301960576005908307222a34341875d00aa0004270815d081502f605e8ed285af0e2c841417386fe420a05ecfdb02e6407c05e8e01002a0154000810309c2002c0df86cd0d9619f43438a8d00920db41e684192ae905ce05e8e01002a040c000800b02a63f6c16b8f9f1ffa135c16e908102e61fc484042dd82a2002c27c908520fe12943fb42d7801604ac16b84f9210a420c43c86a70d6a0b7418842d79c020154013908105c2057416b42e1a102380400586790e622a3216bc12b00161a94359874523a64cd4170823f055a0bd483c417380ca032e1e8907e817b02f483d80010196407c0a889668197032c00084c525b1027e09287d908aa027c36440cb800202f483d80cb0206) (ReplayFast.packedGroup 6 0x4563fe93c30fc9042e379873509bd03fe045844c81df50cca2883f481a301a434a40cf81161d2a065c9ed1362271c57e89f0818b13e43bc40b7a2a6187426d929b016e47f405ed3f108d102de14c930f05e9027e5fb835518ad021e1aa88928107086431c4081912a29f203fc23f00a643f471f91011dfe42c40008391001501ee5a98b5e80df1d8c58c406b8c3e2162034c053023624a202dc05304fa21b2008d47d00b6004440140658de20782008c61f00a6016c2af805b0021018e4828b6a80bb0a2c56b405b80a6016c30f805d04fa20fa02ed47d00a621b402dc61f04ee09bca3e885880af18c4029806f10b5011e029885a806f199c45b4029946205ea011c9a50ce1004e02f81cd00321f7a007c12d1bb9002e92986f88013086c11c40018012003c000812f20f50006004836d00023d4c0118e01002e002c009867b006d004e0008f53210610d40118e0120fe0c94004801706da07f2004c0231c02002483d82d7001241ec83f8065000200247a9907b210610d4011907f002642141928e01002e0ce439587290ea63f6a009c013001241ec0118e01001e00047a9800b08ca11840789083089210d41c5895880270d8c0074009801e0344014908120fe003c4af872121120fdc0118e0121060e44004908509c601ea004c0292102008c70090830722015c0238013001e002480f80010016119423080f112ae056449a808680af011c0118e0100524204030907f001e257c390908907ee00047a9801700160f34841839100661a0c3ae840b09c64214232836501e2033c3164047805242040118e010e62227a009c00f12be004c39087da805310640078ed320fe257c390908907ee00047a983cd00523e7c9619085083a13847ed806b0212208a014ced30052015c84240298046380402a80011ea6005c005813321763f6c35381092019008e01490812106008c843838f008d008e007802320fe00a48408721035206bc844903320ee019c2eb91ed20d9011e007802307420d9402380748047003c01183a712bd008e0008f5320f600a48409083086a0e0c44e907b20fe00a48409083070600047a98023086a1aec25183cf25fe1a845398083177100a600783a5000200a47f3914915320d34023c58512bd00a68418009203e00047a9800b20f610d402380291f3e03748ad8a731da603fc47c4029a10641ec00783a512be06a48198ed300023d4c034802920fe0c940118009203e017433686a700b5017683f832507a600047a984350046018c19e80690012407c00581690102017434f406380023d4c004901f0e560176352805b816e45448424047801e002480f87cd02a2450a007c009203e011c007805b018a06fa02dd07d1c0205cc0008f53002e017483f907d0016225a007c05b0206003c769405b80ba011c83e8009203e41fc0008f530016018c840805b22b6380423f801700c2057202dc06321020174004901f008e41f483f84e100fe3b4c02d83d120e20db40df407f80c6420483f907d07e6380423f807a80c70174023907d0012407c83f800b2106018c03f80a480c7002480f806309f2027c7ab8156813f002480f908300ba011c83e907f001601fe06e87911c01018e02e8009203e011c83f907d0016456c700879121050176004901f20fa0004227908308a24214031805d21024814983896c80bb41f484180470012407c02e806322b638041bf800b00023d4c00b8061006619ec3438ed320fe00047a9892d1fb5018e83e908308a2421402e844f0012407c023907f07e6138427c908106ee01ec70080dd015609ec031407ba0fe00047a9800b002e018401986830eba0b72031c001224e420c004901f1ea6002c0ab80ab1556469c0be8fdb0962241447a893101ee24ea02ec44f008e02b4227805d20fa420c22890851c020dfc08180630eea3b4c004901f20fe41f419483f30016003c54692050cf2128c32a87291d3e0f2a031d07d210611448428103089e002480f8ed3001e4f5c902405d889e002480f881f008f41f47cf86bf008e41fc83e80630d4e1d1c558805d2a52421202ed07d20fe3e7c02e80630d4e1ab439286b529de01fc836809f00f6195483c8fdb03f60bdc09582b105cd027e0818fdb20da00047a9806924f612a203fd07d20fe0ca41f9804700c61a9c3a38e9f078d01ee004901f24fa032c84040639f3e002c08a405d801601ea02bc00922a2407a023d07f008e019483d40479f3e011c84083cd20fa3b4c02b8e010756106202bd07f001613ec841404786b241fa004d083008e0024094800b09ca015c182814680af011c004812920fe00047a986cb0d6a027a023c0011ea6042c7694009826e41fc0008f53210a420c00483f307d60fdc83e90812112015c0238e01002e25cc33c86a500ba41ec1ce92c31f3e0344991405d826e421483f800907e641f41f5908107ee422402b908300023d4c0238e01002e25cc33d872d086a0c9403f4047826e421483f800907e641f41f5908100020e94023907b258600047a99083086a41fc0058f9f00d20d2202bd08300020db42838e01008e41ec1c493f1210d011e16c914680130b8400490892106015c2838e01060a0db40239079024e421409b800100ba41ec8a380ef258641f48368acd005a0df434c90870df606a40d79033259641da02ec0092112420c02b85071c02)) (q (ReplayFast.packedGroup 6 0x4df419b410b8856021408582250456130425d825303c245a41cf93b917cd094e300803e84570dac085422584b6042c2d9860b22e1042e085808500960d0c21582bf007e0c5c313842b0c1607f695c861f0449042e1a1842b24ee0214305861f0c4e3fbca96841b12464ae40fe8224810b0a1419e808504a608ac317804b0856182c95c8361021613242c581431fde535a085c10b0c160cf4042825304560a14317842b257249dc30f8fef01164be42c5841b1b5e0684a7f428580961e1c215822b04a655cc0258a9f06960a142258417120e0de4a6b428584561324483825306964bfa115c0850456305c6db842b0c161554aaf422b8146094c042833d0c5e10ac30582e48217094c042833d0c5e10ac305810b01460a1411582e5862e4ae2142c04b085628a2115c22b04a60d2a115c5b915e1042eab98be7067a021408582530a2d042e172822b11424a9419e804b03da022c085828485cb012c4c992f8845710ac1298af10b721934414421f8456215a042c2e5010a012c215821f052a559c222864d03da06840f5421f810a0e3c10f804b0e310e3e1c7821f01150e3e17292fe866f084c5f342e5810a087c17286691fe2022c5c483370f110b96129821f02220214025804d0696106c172871901164be43268daf03da06840d1819f031601fa172c0851711094e0258924822349dc26385b92725021602582e5010a1ba4025878705ca021420d8111067a096c129834b06f3014c14789dd067322c432e88b284b7084c6d74253877a088c10f805308564be4957810b1ec23cfc12d8253073e0ce2085c42b28020bc42e58317021645f2172c04b0f0e087c3348bc10982129c1a582e50de6055404542e5a98a25d20adc053047e42b480182e521bd0216042815a81ff03fc4f1436fa58200a21b5c04b0c162b4a1acc05f03e645ec40a4349a9ba022a19ec33d2ae62f9a19ec213009645ba15bca1d135e284415b913f14a1000e02686eb00050b36166940923490ce602686d70ede43e2166d401059a22a20a1c2f1051e050a198c093009a1fcc7b64329999e194a192c14d20b50c56574953086230d945674305a412205c50942f580e233949d042ed882a0d1c88d42eb86ce0de2157c0af01320d54241887e83c752d4118412988ea51da07fc96f154a300c5828b408197032c25f82a3273e032c25f815521ee03fc9cf80cb097e05545f684bf01fe04a4240804d036a2fd402994010b96197444188a70b161b5a07fc0cb01fe4e7c25f86f3059e3ab40f1887c81ff04a432e80fe8253197446340ff88ee22f2067c07509260aba065c0cb0cba29aa065c7f50196033c32e899b090a3132067cbef0c3e0bac06740cb819603fc24287fe81ff032c30f8499062a11f45f7868509820bb44c388550c6204a4026861313e2059c03980ff04660cac9e040cb8cba29ac3fa8bef09821a1417680cb0c3e1f9c242884a85db239430a42eb8de61852065c1cb0a322fbc30f863102520134309816719d603fc10d832b29162cf410387eb090a01cc06542af988a01d2155d20910f509ee332894a84b315a444742558cca31ca0fdc6671759003e0078f8a830b0cd4a8d410991d2014c08d869a820f285c08d8a1a81433afc531401d83e2058c99f400380a64404227823f203242fc787801d1f76095c88880031ef20424175400380a64404227801d1f7642fc12c825718323c448888f0f203208fc05092910206000c0cf90d88143425c83386e52655007678790bf2032014c880823f014201b435391e90d6a00747bc818504aa4444788927b03f64cac081810720ce49448174185a032028435691c1217e476484b401d847e406405086ad23821a9c343806d22563c3c85f80532202042400e892d0f0644b47888255212e4f340c28329064a14dc8949149223d082630f82aa828b4ee40a29152816f454c05b93b9028b06b40d381e4816f24740a292e306d202dc2f14145923a051448986210efa178a0a2c2af123a05144888209066615dca0b9399123624642c489d0828b0abc48e857725c63f0448c89090432051413d87990dfa4e6419586a10f7601c42fd94270efa242a13dc6170a120c4ca1c8914828b4b8c48c861706aa14242bb890f0662101431d87990f421c243d287430c3a454c43a83990efa09ac2e085c31216051413d8852855f01d41578965114e199498c894285cf08645f542e18ada1f3a16fc49115810b769b58d8c85b3014c53640d18c62034216bc29110150a665488b1c8527014c4d5428980a6430213ec36d124109ee30d82de8473014c5b1423580fa108c07b848b29aa1bd206cc02101b1080e21188ab208102de3d987db2afa02da0e4c01915da20520e3c175039e05e2088c2932369010e029811b0ae501061e080f7227e1bd490481270e061bf438287af232e1c4c362913909564b7408885e9084e10a40e381c9008601042ce83fd239907f617791a483c3189c23541cd84e646920dfd0b31e2642f20cac213059e0bb4903417d80ee134a0b9c3550906224a085c1732546189432c810b077a49dc19f920507c1042e0b984c90c6617241de810b150a16ea0b9c3730d6d05a6430936a82bb247c50880771485051e48281b91365051620283f506621d441ed4133846621140298ad6825f2b9c568406f80de286a096c61f051104a6029811b0d29) (q (ReplayFast.packedGroup 6 0x33c01f82f105960912080c27301be00fc08086970596044617880cf0381040603481c30836013401f81790c3e18c417b805305e2500414788db0002056c42182de819f18a42fe828b01bd01a6960803f807e01a4115403f8de600fa034c03f05e20a3c22f939e807f00fc03485e5273d01a61158069019e029e5818b2e80d309cc06f8101019e09cc08d861f00d208ac01f836d078a125c75183810c62187c0a3821f1d762eac4d2897d0ad5013e0268860807f013c115803f2b05013e01f9583007e09cc08d80a7009e050a053c61f023600fc02680cf179e1a14034804f01960f5a01fc04d04e6033c30f80a705e2046c088803f0196050c5e7868500d20f5a01fc4db06c200fc2344143809a0f42088c3cb014f029c25c8a84814f033c088858b0c4a196430f80970972029a088c6250cb2187c067858b09720c640da80a791b6050c45c817b0aea0d8405340fb8b161d32067c2910b5a044431880e105220b3c1b79401023603ec11c87870096033c1e842398c6208e207dc29101f60a1c1b794010236187c16781110c62038410f878707ad0a1e135832081f70dbc14880fb22a2195c2f882fe81f70dbca00811b05220b3c31883d30f0e03ec11ccad90fb62f8a07dc36f2802046c14880fb0c3e0f6c11c8213050d0f6e30f829107a60b3c3c3836f2802046c088863101c20f5e32e89ff10ae179c61943d386de500408d8291022218c407083d307a20f5c067cad9092e033a1ebc29104260dbca00811b022218c407080fb0c3e087c143823887a3187c06583d1043d0f4e3ed86e686df0a4408885530b95087e3098167043d0a4613980df273e0bc431481110383179412241118382044434b80fb06c6050a0e0c2730202046c0e085c9009a0a4407d865d13fe31845ad8c7f22ca29620e0c2910c4a070432c42918fa6046c783421f8c3e15643e8865d0dfe087a088c22b01f604047ab82f1117245cc0a140fb80ea187c17b83d301f601a4088823f05e250042a685ed051e1a5c0008b5d1b9d044608d86e70236187c07d80690522184c0d3841906960442148c4c302e206d440993ab17e903ee07d811b0dce09cc28a80fb87a6159c080805306de0bc4a0082911cba1f542de854d04e619d464287d30a4e032c07d8b81040a068c327861322c60ffc2f08221215d0f4e318859487a3197411c43cb85e208aa1e3cf570385087e10f8856866f185c3704087889e021a165c6230a4214441b787d10dfe014c16583c7066e059c900823300e21d2c9b843c785962fcc9fb42cb80fe0a5403f85210a220cdc33083c71556059c1b787d10dfe014ca5f82cb0e1a08ca1e3c05306de1f4437f8167051e48049b5438f892622da1b7c4bf273e0134029869713ca18f42f280ca867717cc304856485c70e3c6a9407f809a160c28894870b06014ca64855705c643e419d90fd06de0e8403f436f8b06512c87683cf299622ca19dc58306da14641d2839d1c7e43b419d8efe85c7144419b8583078e0d8430f82e306de032a1e3c5110b06521a171c05322010a962f78b2084f721ec32f813e84db187c4278c4b116e0b8c4fe42578c2e148a103c16b10ca52020b9d3652536136c3ed87b304ae02f2085c173040e187c55d826d078a042c6128333054a4db44c7827b043603f45a842a5840e05cc30f8abb04da0f140858c2506662c2c10c827b264a263a13dc48f2a3909b6029826d1615081e3328173821605cc10383c50aee187c9af8b7f1516288c199816b27361e8c3838fc115c25364a46417382e6081e9af8b9882e7042c0b9935f04f6086c10c8b27040e2b8213dc3c516fe0ccc2bb915304d60aa44a5848f00ee2dcc4e9866318622e4456e8b9682e7187c9af8a8a8217042c1e3932526be09ea085d153054a0a5c1e2836d02160a5c1e283c725c619945c58ae102e62e521e3d35f17320f1c3338c5c878f4ee48a983c51fde3104992898f09060a5c2c48b0b010e31921e2c8d3078a197446a43c5aa5a22ba1dec1d503b240f21cfc39f03ae0764695439f9a02075468143999db21edc0eb9046871f003466743798a9616521b5c36b2192177487f436b8b9e1744863433d818e28ea10fc711043d0cde3eb8178862311cca8c812d043604fa172d52d04110afe0b7833311490ade61a8c63158e548458c425384a64fa43af9197255213343b2874f07ae0ffc4ba82b71eb623749f4875f232e4aa43b2874f09ce0f5a15bc253056e25d2129c25318d50ade40e93e90ebe465c211919901ee539c4424253856e1ebc6348f2711d21d3ca8f8be107ae0ffc2e985d91762318c2c18252856f1d949f488d48557040c031916f008a0ada142caa5136e0114508427780ee22da021c6310c3e197c021426f99ae33342eb8cdc84b7182c3758d5280b7016c137827729b201aa02dd4d900b609ac8a98225a72a01aa0fec7e724121faa0bac2ab109d05064f18b7b0282301a088c9dd1159042e9dc862726fa1624188404b8222012c578810b03d504462dc81fc82173fbc08581a1022205d403a81a3082a0d2c5df41fd821610ac32685b7105107863f48a8082170214085862b03c207f42d9860b04b645c20fec42b0c160214112834303c2189c13981fc84a744ac78783d12259089602592af0c9a08940f5422b82361b9a112c21303c354ac5f3410b8096042c957864d03d6) (ReplayFast.packedGroup 6 0x27a03dc31300f604bc04fcb0d013e2bda097c50f04321a743d78f270cca2e6a03dc61f13dd002604883130c3a189c834862511d2187c314860f0bfa002453e8abd025e2154287807b154a0f044e68a81051627ba03dc50f0626187c5b68665152e20e416289b703c20874540400981220c4c30e862720d2189447486290c1e01ec4348b0d0b7e027c57b8b6d1b52187431288e90a1e18a441c82c51386002456b409f8b7e143c12883c10f621ed43d587850cca086c57594e715ad01ee04883130c3a189c834862511d2051c314860f0bfa08640a7807b18ae3044a188803013e0edc527409f98ae2fdc04f839680f7143c34e86650f5e3c9c38f8b9b051601ea0a7c21901220c4c30e862720d21894474860f16da053c62b850f0d3a19943d78b8f0e3e0b145a6414f8c3a1894474814f0b7e1874476414f8432187431288e901220c4c31390690c1e053c0adc3c518d215c41aa879a829f0244312862707d22db410c83130c3a41a447481470c1e053c2b8835502c648ba0a7c21917ee20c428783c30d3a263437e87af10720b14ab5871f1389051e30e811d9d5622fa080c6651115024604880f1807e12fa061c5b529e5024607885fb25a218743148cf90c3a189447481010c4e030c45b8c4b180e31e4048825918e1024630e80c318f2301c3138c4b116e189447485f9012238f42b38591183e2fa2048c61d0186301c63c8627189622dc210814f01e21894474861f0be2295408e8c770b5e46946e489fd00fa01140488006823b143caa091a50f621c7c139887a8187056c0a781010186051c30e82190c4a23a416f8663190614240c240c38c3a517c080815b02da460c3b486c70eca1d3c078814f0c3a17c4a18880302e216bc0e382a300d2372419082df132e311c06184f10239071e30e91a482e3056c0b6861d0c4a23a430781cd0622143c5e2416d8c3a0b7c195815b029e040430e832f02da1cf42898a75082a0be441881a721f505b6210861d0c4a23a431485f90bfa50c44018663234a2f1445382a30a1e1644467803b2a8214c453386ed02ce2dd4145820503b5056e313861d16ad04e6313861d119103c630e862701e22d5c8ae40f18c3a18a467c80f10c3a1894474815b02e204e41e282e1180504e630e91a50c1e1874080862511d2053c313906901e2056c0b885190a120864267813900ea3684401816d0f861db422d809500760f0c3af82a300d203ac038931f28bd05b62848219099e4ab40b68bc482e318740b88c63078a4b040e3417182b618746d5861d029e056c10c80f10c4e41a496084cf0c3a1894474860f178a143c956816d87820b7a0b1c50f11d9056e30e88dc81e318743139069029e189447481010c3e18a4307815b01e207040b68163116e2c4c6388c5f045605c410c875f14aa043c21c816b03d2200c038826d127a2e920b6d06918422c246278219291e332c37e875f0656525c21c880300e201f44fa84cb17be29a413a95311499058e30e862511d2056c07881c1029e18a42fe816302da086c56b828b1f3905b630e862511d2056c07881c102c618a4580862720d2053c30787c10ece428498f880300e22254265816c838314242878c8082c7053c10c80f10c3a189c834862511d253943b381630272309ca198c6282c7053c30e815b0c4e41a4a7287710ece55043d887950f020864078862511d2040430783c5099e3684908845908b6200c0368351005a0d5c04a816282db2f7c8d2416380ea00ec1e6814f0c3a189447481010c1e07042b3816309e6332a0b1cc3f186a30f4a7582d3182a058c0b69188838300ec4c5832b086e517a078c61d02b6189c834814f0c4a23a408086290c1e17e428c85b529e6071c5e6889f17ee0f140e08be90a1e133c10c94e51b42332c3b3877110060cac98f845b0a6614b403880950352069c07841c78c3a189c0a7862511d218a4307821f038d08ae6258b1318be135463b421fa0d215c43318c4b162631dc1aa82191891071e6438c7916463164635850f043204e20adc15b0c3a23ba0adc61d28be18740ad866322b9056e30e862720d2053c31288e9020218a40ad92c11b75070658c94f315e5056e28488e1078a056c3318171962653943b3843917ca3fda0adc6631626295410c870a829f187403541478c3a517a080c6270c3a05da034cebb06e601a204bcb0918b229341738c4e80d34d7c960803f04e6187c04b805b1006053c0aa88e900d216540a38c4700a6187c02d803f100605540ad856702e20704542810083830c249a9916f01bd05c601f8071025a198c03e9307187d056e01f88dc828f00fc1b6861f00b6200c0a781550ace04dc1e2814705b6056c096813f0452311c07b91790e2e1e749908db482b704b409f83b3188d051e02981708203198c07fcc8310ae2d84abc8406812f09cc034814726be025c07f803f0fa61fe441e8191032e040207fc55301bd025e9af8147026e00fc30f827302b60c4c0a985e51fde03fc40e81b5012e0aaa0add35f007e4dda0a3d35f007e092a0a1c41505f211ec87d4069a582154c02680690c8a00fc30f8b3d0649040676c839913923b9a034c06900a606d2034c05317f500fe01f81c700d1033e19589dc80d300fc30f8101107201a406781c300a60bc4a008697059a0a3c46d8775190a376402686b90c622afa067c1c300d2))))) (q (q (q (ReplayFast.packedGroup 6 0x68c0c581a119de34dc6608d711aae349c653801500b60414149802b02ca07e402a8a3f077e0eec07c40838016191c2f985ab0c9617dc16086070106014c69680ef842e197411040838c1a18240bd864b0bee0b0406f80828017191c2f985ab0c9617dc160804d06da18243038193035606b40cf8d27194e34dc6608d1103da085c0eb800b106608fc0e540ed81ba0e9c0718ce31a9a354c22a82e281d703c4401405d80ba014c07540c38c1a016c304860701a2200a02ec05d0be217dc07580ed1fa603ac02e830f0616030c051844f0c92182c30682e325a6024a061c0ed01d6017406185f10bee09941858f4681db03ac0c380c281d706d402e40c78c0e183450894ab1459017602e81a301050176303860d0c1603ac06388a5008e18240b786490c8e017403d83330aee35946cf834680bb017406185f51ee20c5a075c19f0105031e02680830346355a02ec0c30c9217dc325860b0c1a01740c3955f1466055a02ec053018617dc303860b030e2ad4aaf807b018e01340758aef00ba096c0d68d7a81d71924304860b0c8e03aa063c5f70186061caaf8ab50c9218243058647018e1414075cd9f0831031e32486090c0e182c3238d9f145d030e06181a3010603c40618213032e06b40d185f70c96031caaf82c108e1031e30486070c1a200c02d814d1a09030e2f986070c8e01342d58d371ae2172c6c08599013f4a24476409980f60d943684095992632742a28ca8812301346ab40838c96191c200407b90320d7a03ac205058a287a031c05903b2082a02ec48d071d013e2629383146500fe26188ca8013002401f804f0c3e1af2004c05d009e051c04886290c4a189c30e861f11d201d400480230c3e2a9455c8ac701de2a84284888108f2020a004c0750dd21874027861f0c4a051c048805d11d2189c55c8aa510ae01ec55080750012200414280ed00c501eea748c1e80eb013c30f861d268101760048ea30121013e004814701220c4c31486250c4e187430785f10c3e017401f804f00f601d440780950132027c0b3804d0e7a0cac06187d10ec24fa444640c38c7a1974023409f968a4e3c1388168813317e4061409591be0d046c9407b80ba18a40e58f06809f013c02e803f0012024431485f100f625fc0dc85cc80f7013c02e803f0c3e18a431285cd0cba1984633938f00ae18d45d6404f80ba00fc00480910c3e187430785f10b5e05e40b380751dda01ec32e936b008e013a03dc05d007e189c5c3407580ba024401f81470626187c30e86290c4e4e2c32e8661170e4e3c03e80472a422e6202ec009258204e430e862511d2017403a80e108de051c3138367018d017630e862900ba36e402e814701220c4c1b683c50c3a189c834862511d20024314860f0be2187c75182192af625c42848b59066a15a4101807b12fe236202ec09106260db41e281390c3a189c834862511d200240a386290c1e17c402e8083876e200a02ec61f00b601dc08784790ebe01740418b191646308c57b40838ed61c2410c83c30132093c2a0845c80bb187c02d9245098616c47eb943115ad00260a38091062618a431286270c3a17f407888e920d200240e08095013e020c0758567076e017462c8569189d03ae0a380910626020c30e862901e2002404f80950c4a23a40e0862720d2183c30f83b71006016c03b81290e7603ac08784790eca1d7c15b879f291e01bc990412980ee0704094810f0ebe523c4348b190b3e2bda094cc57189e167c5ff40ed8c52189c1db405d81e2200c008810f248a1d7ca47805c8107027c04a861d0c5203c431288e900120244189862720d2051c307807508de0384041873b06d2031c075cb0918ae313caa38a4c818f11d4a8a40838c5203c40048075013e187431288e903820244189862720d2051c3078a45018e2c640418c4e813f1874035c0f100d5025631480f100120244189861d0c4e41a431281470c3e183c04a89ef101203c447481c1062615a404f821901da47ac1958335066605ac03a89690b8a04bc608409f81e236a204ac61d0c5203c431288e90012070404883130c4e41a40a3860f0be20254308809f0b7244f417e807d164652445da40c78ada03b410c88690a062c2204fc09106261874313862901e241a4004862511d2070403d8610812b187c42b80910c5203c430e83130c4a23a400481c10c4e41a40a3861f0c1e321c6418b2318b231ac0238c1318de08641e080c704a630543e192ad0a7a314a03dcc83164631645da81e914cd002604881470626187c30e86290c4a189c30785f911d241a40048c8710ae2c8c62c8c6b0a1e0864a4786fd0ebe043c401807b18260f04a8388a70b220edc71e8bb5008e299ca4094fd07b101ee30e80910626189c62c861f10ae051c31288e920d218a4591948f0ebe043c40194e50ee2086430785f90b6a0fa4453847506aa18e4094845d065601c446c8095060e14cc0a881a9034e03aa004c0910c3a187c004807b013e053c508873b13dd053e048861d0c4e0c4c834862511d218a40a781cf1435053e287860f04321f0c3d383e9039e29345a18a36813f18740e78a6480f7187403d8a4f0c3a01ec00486e914c901ee30e80910626002431390690c4a23a430f86290c1e01ec04f86e91421027e03d85bf0a1e0c4c04f82190d3a1ebc7938a930dd20cf40ad409f8626) (ReplayFast.packedGroup 6 0xa4016801f012a017406681050752009400e4127801625cca698cf4803b007402ac67900a900761d4836d0e66049400e8d2f1a622a1c1918d3506b60fec32a8d38824b0db46848d0706462a1c1ad8d0f07f61954689401d8e6647dc1b6800b003a34fc69e9369089e1154670825d015900761b685f10c0e17d402f801303e200740e980350b2e0ab434086fb04160bdc54d858b08da032c474410586da002c6a28d111ada03e602f80190281033602e8095005a0db4014800b07460e746a28d11004a017c01a8679239e4b6c6938d370026165c54a8d810b3235c202ec02d005201741d180cc80bb017401480cd8a6e007c0058b3904750176303860b00ba05dc014801f005a0ea429b80cd0be217d4227846d001a1cfc00581b3249e33546638cd319920ba466e405d8052007c01683a9019a17cc32385a700b903362f8864b0c0e182c30685f50caa03c423380cd0826013c50588be819b181c3058176812b00b400f85f10c0e17d46538ca30746327404a865501e232942338866812b329c01683a3019a0ea464d86490c8e02540cd8147192d03360168ca70c0e162c031c0f111d100b6014800b0c12181c03d80630b2a14dc0168c95194632447f28c9b06e232742a88c9305863222016c6090c0e00a403185950a6e01ec01680cd1a1a0e2c0b18d06819b1824303802900c6165429b802d02c601ec30486070052018c2ca8537005a1544066838b01f20412066c00b1a86348c1618cbe805b018c03d800b0c12182c3068125025e00b2031cca71a2235ec066812e8067002c69f92db1a3d007e0318029003e00cc2c58d108067007c03180330b16329a019c01f0066018c093858b1ad9049e00c8063003e0db429b800b024e0ea46a2805f028300d409ac6790e66567c6b8412780c600cc54e801e80ab0db402a803480b30584397401f8066018c29b802900161824305860d00f6049400f8d7b194600b66a18d6b06ea358c1a383cd197e076451f805b1aa60b0c0cd8d22803f01ec014800b0c12182c0978c95193232740fa802d06e2326c1a383cd193e32241f9801f00b2076436a8127026a323c8a88ca4825f01ec00586090c96181c305864707160dfc6af8d3f068e0f340f78cbb03b228fc057827c824b3244684837f1a1904160058c95071634f207ccd1d058632e2019c063005200cc2f8854b0cb100ce303860b194e35ec066839d202e0d840bb8d110032002c6a2805f06da00d434086fb0cfe1ddc367867b0d0e1924325864709c2104c07c8033059210d406484a10c26040c91d8cc0806701c401984f91ffa35fc2298ce8806700640058d451aba192c18e803319f903e6688800b1a8a1824325860b0c8e07bc66081d9274e370451e40cd80f6058c07c40558016017c02a8cb280bb192c2fb82c10016079432485f5096a1824303860b0c8e183402e40638be617c432385ab0489017601f804f0c261e32019c0cd00be1824303860b03ea049c17d92170296222c031810309c2122465c8a01028210cc28e86da804b017464d8025192100a630485f30c1a00a40198163025e069c0c686070be217cc2b080f111d2172c059c2bd05a9027629f88e8810702cc0754033809a020c1b6812f00161924325860b0c8e04141d19017194e35146bd801b00660b24a698679046e1a940058d4501b633a40c68d2701ca33f402f80af013a357409281f3004e05a41938cee82d3114c6bf8d710caa4b546c04033810604141d18ca70016351402f9017003635ec1b6812f01920034019844f0cf2473c0c68fcd1a4e14dc8eb8d3682cb192c005864703d5041604183b5034e04ba041c12f034e01ec0828083194d04160b2807b071a04120b2c12f034e01ec64d80f91ac5056e005864b1d5a1072097c12f00a6002c409860712e904be0978c971a96056c0c88d5702c635340b285370a7635642e585f30c8e16aa0b2cd4b02c635340058d3b00be32d47f98d4e82c71824305839d0699056e0978d4b192e002c30581bb07522f5403d8d4d06fe354a09cc1f310e6534a097c6090c0e182c3068163025e056c09c412f825e002c69d8c971ab207dc00d81651aae17441c69363196a07546964165992e04bc0b24163825e002c17b814f1a76325c6ac81631aae05960c8800102ca0e8c03d838b1aa505960058d3b00be356430485f30be2181c4ed8d4d06da08020b1c05f10d622220a7c00b00a6204a097c32b0c92191c097814787ce051a097c00b029e04bc2f885f71a76325c6a6801b06ea534c33c8d530e662a1c6aa865504c2354c64b800b1a76017c6a78749089e11540568ce282b705bc4528333121a01ea0a7c12f065618240c8898a828f030c005864b02723ab420d41398c12181c305860d02de229419a82d8825f002c304864b0c1a04bc0dd8a9522de05ea097c6090c0e0e8c1bc412984e22832082c3891945020e04180f9872a0e2c6b240839ac60e346bd405d80360064683402b8706328a005c00b0c12182c306834d005605ec02e80f9010632e207cc00b0c16182432386491b3e181c0788a448107341c0eb8d2e80bb00ac305800b0c12191c2f985ab009a01ec02e8833106e20b4281882a8057017400583630c16182432386491b3e013403d864b03da10640d181a10da1002e32485f70c96181c323860d0bea013425a82c10016020c0e881ed0426)) (q (ReplayFast.packedGroup 6 0x46c33b8109043250840f14021802618242f885f70c0e1834649803300b2322c010806701ca035c64b8c8d04ca0172033c0330016181c3068067192e2754023406780420074015c6490c0e0a8c80d40218056326c00e8ca1004232a41f88067079e327a010c025003a3284009802b193600cc02c8c8b0c1618340498021194a030c64b85f10bee181c0408ca30c82211c23295770caa09a491a4081803a32840158c9b00660164645860b0c1a024c0818c9d01b23222033c0c3192e016464580330046004c64981f3003a328403380250c1610343ab875b046e47d437d8c91041e205417b806d847e48d2010c10307de32241ea80210541017e078898280bb011c123884880b300cc0158c9b0c0e182c6518435009303c461f4033803a008c2ef8ca0805700747b9402586da18243058025237a0074012802b1941009600e80250066359c6b9403386da3f92012c391070e0db47f28d628047004c00e800b0c12181c3058d41192a345c0118679239e00941b6838706f60e4c69e8d3f1a8a2f5439085951a06351cac04025803a002c6a08c95154e008c33f86cf0c0e009401980590206012469d80eb0016036c0728d4319c224fc67a404980b2007400580490185016688680338016181c305860d199a017415a800b00ba333402c80f100650176324864b023d0166078800b003a350464a8aa7004a008c33f87770c0e182c61f8663001612846a1403380b2182c019860d0c0e020446c801d0016004c68b807b00ba09ac0188241036606ec21081670b160b4c474405d8c161834303800b1a760a8c46840598c12181c305900918690156239800c8093231433b8f5c8067002c02982951a7500b623b800c804b008c33d86870016009466680c91a850096057800b0c12182c3068093020632cc00a8c43009234f41e6834e8047002c01186f91965008e00583911a85004e00e800b0026350402a826b004a008c0e98d328047002c00e8033005a004c0118d7500aa0634325864703de017202ac01d0026354402980548047002c6a08aa70c12192c30386470b2a066c0c8836d1aa2342c95d80530d021bec69981e703e2074c10582f700d9004e011801f00b2066c011800b003a00b4325864703ce0174009836d0131004e02c819b001600b432586470046079c02e8d451a6e07c40198d110032004c2cb93630bae172c6c0405d8c12181c078864280b3008c005801d00662a9c01686090c0e06f42ca836d00ba017c0468d3b1a0a34b402c80131ab2165c2e5408d8016192c32381e70c0e0074061806d1d5a265c3038609020e183408d812880db030c30486070c1a05bc063804383722314021405f8046007a02ec0f10c12181c2ca80531a0a002c69d836d00ba014c00585df1a75017695d86830eba1a0437d80190c12181c3068857190605ac9b1821100a2368a011c033005a0074005818d00aa014c69d8191124e002c553802280af1824306817a804706340c880531aae177430380f111d22a3c30686090046059c69681f100ae0b6c39f8ce30c0e1824641850900a608fc324864b297e2d8490091ef0dfa04ac0369197066e31648f890a907d60fbc95483c480af014c69685f70c96181c15d8d4916c20ac46764055805a0622019c02d001600cc02a818d192e014c5ba40558066329c07886070c12002c64a801d19421774641860d0c96191c64881ef2af100ce016819b192e014c0c4402d8016192c323804d006600b41968ca6805b00cc0e8802d003a183402a85510a9a162c0cd819100f6015c02e8d771aa207dc02d83010e290176303860d06f635bc6a681f70bae016c38a82f7008d0156005801d154e00cc0e8802d009a192c3238d7500aa36042ab8d6d0da201740c681ee80bb14dc3068d5700b604d401c40558c1a07dc2eb820d00ba1bdc688867d124e063401c805b1aad00ce016804d003a18243068055006615442ab8d751b0201740bd8d1080bb175c0fb86090c1601641b683871aca0d1c1e686731981016600c86070c1a175c42b81f70c124d8ca69816b0d06320c3ae865f104d00ce00e8055005a013429b86090c1a00cc6b686d102f603e468840338a9a162c0cd819100f6015c0198d6f06f635da02bc0b51a1500ce03d86090c1618340198d691aa20dd402d8d61116a0d1c33d83cd0d0e47ca019c6090c0e18341bd85d70066353202ac02d009a007430486070c1a329c650854d033606446548c971922175c019c86f00ae55e2016c04d003a002c6a28d41192a154469f837b0b1601ea014c36d00162a9c30380290afe072c2be40298f2e1c9c37b8683041e023417b80af04110096685818d1aa10076026801c803f002c1cf8cb3195a074c658401d812a00b41b6801f00521924323801d1af634341d483a31ac60094691819b028e354a012c0190016350ca6986790e6635ac33e805f004e17c42fa81f303922e4c11f8d7d0caa35e423383f9015a479c93a809b19cd007604a802d06da007c014805d019a04141d48025003a049402a800b0c96191c0f38733239e049c02c860700be534c96d80330d02347468a86fb26d22a1c00981d30302113c69285970cc613e40658a54824f33fc8eb8d00824b0db409386790e66473c092836d001604bc02ccd3f1a2e34f41918058825f0db496d80331a3a0c8c543835b1a4a0fec32a8d28803b) (ReplayFast.packedGroup 6 0x660058d3b1a0a0014304864b0c0e182c323844f05c6038c4ea81e71a5a12fc0e98a5b0666290a00ac03d0009004e00e8005001618243038019002601ec2ca81b1033a06a47f28537003603744ea8d53002a358a00ec007000a002c30485f30be2181c3068d7d1a86004c00e8d7b01c217442ae8fe5031e06646b18d0d1aa6147c437401d802601ec673800b1a86001c6be80050c1217dc303860d0b2a06c40ce81a90bd63f9429b8d531a46358c00d8247002a056c42485d71ae5004e00c8005036200ec0094017800e00142f88607002d006e00580c31a0a008c69d4017833a0cea003c005002e0694003801b001a01340788017000a002c304864b0c0e182c323860d003a200c23c8aaf186a06c4688816b03ce057200dc04d0035001e00f80f1002e001400586090c0e001c01381991a8634346bd8029074a0e846b98d630bba147c64140299a4635ec2f985f10c0e35ac2b0809c804f005c010c1b10009001e00b80050362007402e86470016192c0f7801d003e03c400b80050c9218242f986070c160b240038991033203ec321401d803a007e00b80210c8e002c32581ef003d00860d28004803f001400b802701ce008407886490c96048400f8028800f002c6638ccd03b2001a014c07b0c12181c305860d14b6290c4208333069a334a013c017000a002c0d281b1033222ea010c017000a03a401e401b802e00140d88d7a802f03c400b80c30c1a181c325800b00423ab430588a500360096304864b0c16191c306803f009e0d2c50540218036005c029800b0c0e182c306802110260a22010c01700a6002c30486070c1a00840e5881302dd008665f81650016350c00d801700a60014303860d00ae34340ec8a11018e08a44ea916d19b1006e00b801d0185005e00b801b0c0e182c3068d53003a12dc227808f05c5007601d80048037005c00e8d57083a35440108d4d0036354a010cd51004e01ea00ec07b1fca00746a540178c12182c0108d51004a01ec0148385002d00a6012807b0042354430486071aae16542a58d4d004f0ddc6a940258042354400286490c0e01346ab83a7075a35342828d531a9603b4078880325d232d2010c00500420ebc0484021800a002c69d86090c0e00840d485951a0a067429b802380020b0c65a402180f6355c0108d4b02c635341be8d528043355c03d801d8712354a00dc0050e420e9c6a5838300f500660268d7a802f0d346a540158c12181c305860d057d004e0618d52800b001433280150026006407282a3003a181c305860d1116005c66b8d7300aa00b425988c51749006600e801300560052009c0150042008c009801d0c0e182c30680171a423ecc66b80930032040c6858bd1197900663058236802f008c2ef8004802b0014005801d00422a9c012807b0046004c2f885f70c1618340d981bb0ace162c00a80c31aa200042eb81f31ab2006c33c80171aaa1954130808f0186192432586470652009c00c80aa802f0fbc00b40278186181c0418ce2803700740098023004a0084002800b036606ec2b3807b0b1600540618058802f030c01380168033113c171401580162a9c013864b015e00e433c80150632053c6a880010bae07cc6ac86551aaa0fbc00bc7dd19d9005633f870f015e059c30486070c1a199400a816f0d364c843d187071266005c14182190462086430686070c1205bc305888b0ac600c200bc053008500562ef8d50800b008c00d80050c1a181c00589d5008e33dc181860701e22ed2002c01b0c0e183442b800b003a008455380250046004c304864b0c1609ac00a81f300320bdc14782a3063a083c42482db0dee086433e91f5257600d4002801706ba08bc30c86fd0e1209349108cf1046e331200ac00b154e34846798015006a1a0434186fb0eba1efc36e8d1b1a4a195469481f707e2209c993813b244d005600a8cae8037002c00e8021154e009401180130c12181c306803300360bdc147830d109200a468d81f5041e1bdc33e86f9195d00a60f9820f0dee19f48fa86f9006a001400b802919a209249268cc28053492c6558691196d006e0198019801600740108aa7004a008c0098029036e159c00d8019006a2eec9b186810d06348402886fb0eba104433382108033005400c8cac80371824303860d03a2017c0788c832af2006a02fc6070c1a215c3048cff02d62b0a014c033034e004c014804d1a4d00a6019800b003a00845538025004607cc014820d0dee19f48fa8039104a02bc0364029804607cc01981a702ce09ac303860d10ae0084012860900be03c4641802916460a544c182330e061e7c033857f05e6060a033c02500f600745c2877e80531824303801d0046009403d80210066017c0788c830c1a215c0f981a702ce09ac11f948d00521c0c29c879f0a4a0ee202fc16701e2006e13586070c1a215c3048c83176a017c00d94d3027219e410391cf0a1a0d7200dc01700364f0a02fc6090c0e320c306885704d6142499082070f462c8c3838295130608ca019c6070c1a002c00e8021154e009403d8023002606cc0dd81670ace162c0198047000207cc02f80af00721a0437d820d03a2015a02fc6490c96191c02e805f06510176305860d011d00ce0058aa705ee00cc00081f3041e1bdc33e80598df232d2019c6070c1a215c00586090c16014c061886f1092))) (q (q (ReplayFast.packedGroup 6 0x97c02e80a3166a000a000c0f1051e014c11f82f9082a437c02690fd0b0a06bc0cb81a300ba38e40009057028607fc057858d254d004614785b5005a00441838535031608f202ed2c10c5e0912016c5b5051e065c0d1805d11cd00461a0834500224b043118009048900461a085b500ba00449d7818b0c4a2cea008c3410b6a01741b3802d0342067c008402d8a5e4fec6e3401180f60bac02f83dd002200b4a1e405d81e20d1430f83410b6a16140d681af032e01741b3805f0046200c033883901e9019e078805300f600b41ee88510c06090c67c405d832e06bc0d68585068201ec0da805d190a132c0ac84e880bf01ec20e8c3880bb0db402e80a30e3a0d946d9405d8792014c1b6861f00ba0d9419880f100a6187c04980010b1e23a44828f670a8a22a47b7405d87920db41b281190c3e017451982d10429017602981bb036614ac2ad4059885a002a00fc223003d015e594800a80a30b442658004808f12bc005403ba5ce002a017c32f00f5009e113802700a240fc16888a502a213144718bdd04ea014c1358505287a0ffc017803b00f611d419991850eca1d041cd8577008d01461139383004d001e23a8006809f2fd432d40258b72130c012403182d608ca007c00f264a00c4a9687db09b64ee40b980a5017900c602c93b900ce4ee402f814526be014410a841300f64c947e094cf25c6015c0278821106a00c4416404f828a187c02787e680af016402b805c80cf015402fd52d0b120da202ec0a100ba017c6f981d91b29017e02f81d91b360dc46cb405f9bea0dc46fb405d80ba0e2c1ba8b4f20c10176782837f20ba07647814059a77206c48a94057a4ae454a02ac3e3076201ea028d3b922a6164c2c481b100f610645fe400fa2a60a5c154935f22a60b94a67834b001e4d7c30e8051018a1de427b83e526be4b8c02885b10b4501460288a210156454c9dc935f0362069c0d682e525c6533c0f28055069600543e4405580f60d2c00a8afb14ae291c0188a1680a3003c9af8156809f02dc48b403f91f6109402a40318906021a007d35f22a60b9430f92e306ca4ee40d881a7035a533c2b3826b009e017426183df273a07940078907007e02ac2bd87e700f60cac931841f00aa1b4c17a805e801f4d7c8a982e50c3e533c027805d277206b40d384c3273a0c4c0f283df01560f341ff807b25c60d940d8832b0ace09ac00584e1020600c4033811700e2003c16d805115f6015c18287030f3e1ea402c886914920abc52e40599efa296452b8b43148d015e5048665141d01463f387eb03fa086c37e80510e264f0c85e8998801f46742de861f299e4ee48a981ad034e07940d892e30ace09ac0388123001e016437187e703fa1fac381821b0f3e19d40288547077a17844cd400fa33a16f49dc915326be187c0d681a703ca0b9403d81b103364b8ca678057017214a41528afb0292003c1a987e106fe361a033d3b922a64d7c30f81ad034e0794261939d09fe02ac172807b03624b8ca67856704d613842d4928d0caa17fc6cf912700e2017c57d805911220d5441a405f822a1f9a02ed35f22a60b94a678419009d0146489891712322424212805080b302e41528afb029240b47c980c11bcd015e03d87e71292199448e89891336095c4cf405591e623ec47f89010432014630d85a4809f2604079850480870c4c0054005800a492201ec005227900e600293aa806b00144074033800a2262018c005206100b600292b2804b00148b8401f800a181200ec01d236e17ec50a401d8d0a0074012931300160b1c038801f0b6a16e42d8939f132e311c09f812d178a086c07b81c51e663fb438b871b0e021b141168845235e09ac0b584ef22a9007649c84c7067e0074226402781a2009a00ec33f098e0f9c044833f2972009400e864f0b72037c1a4402b800a194a014c00511d5009e02d8802804b1a14989833f098e49dc22285fb29c24692011c61f00b5008604b8ab8803b131c19f801d07cd007e19f8d8a803b1e2c34294c5234a16c42dc85b5298a187c029828f1556053410b817b2071006e25e800a802f001414f400b8016533c00b4019892a01ea00bc00b0216233200ac00508ad004e202807a801b0ccc03d400ba33e2352003cbcf00f500162fa86470c16192c2f88649000a004c00a800d075e0e9400c8015000a00341d78007074a5254005803b0186004c303860b0c821f2c05981991ab234ec2e88d56801b0054002803b0c92192c305860d001a28cc049400d800a005401d80070016181c3058013001a113c3208fb304dd003600280150076030c00b836d0026001c00586490c96191c00682e319ba334c13781a5033206c46638cc9176e0b2200bc005002a0eb41d080130c9217c4325860b0c8e17d400b8019889e11b4006896b009a0b2200bc005002a00ec06183ad000e0e84a4a800b0756004c303860b0c821f2c059819906d6355a00ac6090c160d3400a8007000a18242f985f10c0e005c00d801901c1006e00a8005135201ec00980070c9217cc2f8864b0c8e35941648371001a35b42278369003306642ae40178042005600a807b0026181c305860d002e0a24452848d0049005e0a7801580f6004c00a8d4d06fa005c6ab4015800a001c6ac801500f6004c303860b0c8e3f946a583891aae06a400c836921a2353c49785991a59) (ReplayFast.packedGroup 6 0x1b603a855300da035c75d92c1004d01b630f80a52582020410d82791d76018c5f5806c810325d413993748097006c01c403b8232027a00fcb030075000600f8be70002012c0e1407f81d203ec07681df04f5007e000862126fa2b3ca95926506c9000600f8131003e2f9c03f80a31b6e00041a184d906c900065f3801f17820004957407f803e02041a2834300fe2f9c042805300d20a3c555813901ca03bc856408197ce2f0400f8081000319440004081aa76187c215808b089501fe960801e80030a3c17880010631007e30f801e80f305ac076401f803e131c09384c90ca20214a5f817b2ae602449ba833901ba150c058401faae6021400f8053255e0cac13c804d26ea03743468224803f02140228b3d25f201e4215801f010a022c0518c1705ae013410a80910a9205fa03cc085167a011497c808b146a0b5c9ad84ac80eb1994066406d8cca0252032c4230239011655482ef12e900b606286630195009e30f822504f2018c013806916062f3c070802d0c3e0372016c06902aa0a8c284806b264221743cc87a30e0e010c09190f7018e0f0c0794027809a01a4581861f00c609e4284806b010e00b404c80ff10ae039c03f82c52642009c50f87a3015e0814032402d8c3e018c112806b04f2187c0348b03010e14240168079012100b60348b0304f214240358053004e01b40378081005a011404680750dbd01b602980691606142403582190c3202fc0b58043014e048c5018d9d00d9021e28480bd016e041c05c807900a602fc10c80c080ff026403c885680d301a401d83c680b701a4460404581020114060403ba6be1bcc01d805b004a02d202dc03b26be01a407586f30c3e089402d806b00fe1c0c38287af0ece021c04f8043092e02b400840878de602bc37482790086142c1e0859d1e4e16f47e8806280ff482440b807f032a00b201dc61f26be03ac02d80cf26be023c30f8225059e01a408880eb00d600ec139808680771c1436286fd0e26032401d40878982187c112805b00d61f4c7f78807010e031c0508278811f4d7c034808f01d5033e30f8121044903262b791bb235d023e30f8225059e016c0358043007a1f4c1398009019e196c37e870505b61c4c3b3856f011e020c2119041027e10ec195811e815b108c09f843b29b609e203cc16b10ca00c2034c27300d20a3c03c40a18086109410c88170c361bf438490130cde0a74031850b015902263798088811b09e4037885d010d0226021935f00d20a3c266861f01d6016c0358089014200b426d80c9084a122c13980868113130c01c804326be1334075861f09b6089402d827300d604b4044808d018e50c4212810d010504b602e9431084a0044086c9df003a04b2046c06b102e1c1436286fd0e26122c07b80db1e66043467d809e811302ac04685c700d901a608880690986022418f866b09f20f92067c115045902260348111004a20143914069a6be187c112935f0c3e03ac02d811100d2022419084f709f24d7432a880702421c0c3cf833904f2027c30f80eb00b603441b580cf1ef90486139814281134d7c30f80eb00b604445fa806996fa133430f806b150a0c7c91e866b026e13e413381410112050c37e8705232e1b1409080b50086136c034805d11ee027a090c121235e010a090c1210119050e035920926e902267738efb0bbe02bc04491030225050642b80f91dce177c77d413f826600bc21e413b81d6016c049884d1ed50446088821317ea4a6c2f681b48223084c08881b482430114047407d8e3e027a039c121063501ae9af8b7100e601ac03e80b080e701cc08e40ad851a027a027c009009d01ce379813b00e204fc0398669015a3b4209fc13b00e2500417885e511b61dd4893413b82764d7c03882a301d613042268505228e0a9c2bd413b82aa054c039d35f0c3e08949af80eb00e602c209cc34317e1049602c8127088d042e01888630efd007e317801e808f04940858046826b0db4205407b86fe01ea099c48f00f504be204807a825b120c03d412b86aa01ea094c48700f5002e25a800a824f12ec0054125885e002a091cb031855048628c8262814b1994052411f919e09e208dc36900a904660b592010e061bf43d78713022f086c0df411584360864043410b89ba002a00ac4130a32231400a802701d6042692282dc807b16e401e4107817205ac05e4105911619940244103880601ea078c0f11ff1009e0788026804303c401040ff81e203fa07dc0f1188d03e6078828480df03c403740f581e24a7a079c0f1026503b6078812c81d303c44cb40e781e255e2072c0f105f1038e07882fc81bb03c40a640db81e229da06cc0f11075035e07888dc81a303c447740cd81e2226a065c0f118b103260788b08818f03c45a640c581e2312a061c0f1165503060788af6817b03c451d40b981e22a9205bc0f1182502d607889e2816703c44fe40af81e2281a055c0f1135d02960788a96814303c453e409d81e22baa04dc0f1160102660788a66812f03c452a409581e228b2048c0f11079023e0788b40811b03c450e408981e22d82043c0f115ad020e0788b48810303c450d407f81e2272a036c0f11499019e0788a1080bf03c44db405d81e227d2016c0f11385004607889e8800703c428d94c111c5000614792c1000201fc59b4001851e00042da802d0022)) (q (ReplayFast.packedGroup 6 0x1dc0134029800200aa013c00d00fd008e0028b9c804300040318219001200640038025001600846198c0900ee00bc03f40218002002400c80070ace018c284802100b205f4029402180c608640028001004a00643f680090cce0082004c0010032001c00e8011004a002c02f801500c625ec02589371336002410c800d0bb6138403e891d12062b6c4b180228033001c01280630032002c01940238002002c00a80228033000400c802680470d1c20a80732235006600689fb0f421d9c9b986630031001e0128007026604a40048019802a00140244009802a00144ca40078002009400a800712f6001400c4007804e0006007802500ca008c00d8031000a1074000834b00a9000630f8015000e00a404580010c3e005402f80a900ca01342bd87e7001211341958125003600c40118567007e4e8c05d807b0da5004e0388057002600d2019c0050065001e02f8005000d01ae03a806a804301d4010408380ea042a040c075062901fe03a849c80fb01d45b94011835a004203cc19b002101d6135801080e304bc081805280df199c12a406d8cce31b2035c0770cce127410c8b0e80d319944cf40678cca0172032c1b1002100760d380108017008c007400780120004003801d00150126332804880c70014031884e803f007c0fd401d803e0072031c01f2825000e971800280c3007ca86405f9f82000a02ec01f173d016e00f89d680b3007c4454057803e2dda029c01f16f1014600f89d8809f007c5d4404d803e057a025c01f12a5012600f894c808f007c4a84045803e2e9a021c01f175901062c08002807b161c001403b803e2b9201cc01f144d00de00f8a2a806b007c5d14033803e2e3200cc133003222da010c8b7109e0084099849c806300041b3402da366000a015c01f1116001401b4027803e0402012c5930005008e2c78002804309dc427401fa6be000a004c00300124ee200ed3590ef1002600185930006163c0044015a64a000a004c00322a60054004401b8b12000a00ac443087e1f1a008d1530005002626084c700021054004400fa772000a004c0030b2606c42c4811a800f18740014005801e000e4ba8003000a007c59a8273009a187c00f8003098e00e406e801f0006131c01c8091000e027c13c8fa70f324dd43d68713000e027c30f80050c4a045c1124007803e360c002c00500c6187c0018001000e03ac011801f098e007401c847b0536221c1b380e10b2a0a3c894812b0041001e1398003003e21dc14d8009003e000c26380390c3e0074002806304f20384ac180110656001c03880ff01d2001403180ed00f2045405f4011813e01fc7be400780060004004801f003a560c14c80e104f2131c01c800500c6015c0768115000d0016002801e8013000c004801d003d002600485b1003d0026001801f098e00149c9400781d2000c000816b23d61094016400580060a6c01340038c3e089404080f501ae007c0018053055a25d401280de8007004401d800301ea0ab401a822701a225d400f8009000e03ec0788175012e08d438186fd0e0a006c3cf87af0e261d9c02380c5084210e43dc80050c9e005413c944b248e01f403140158436510c0df806324f2027a002c01f005600142da8014800f007c0198043000e00c2008c03b006a25d4a2f801100d6010c032804f099a122a01dc975059e00eca2f803d003d00ee4ba82cf006a007c004804b007a08d407d403592ea007c0018045002e2a0c06f400780d6482438287670842491421c800701d500ce00f84c3050225d2018c23500b9000e001806912e9000e07580230012007c001804504f6469400b883900a203a400ac03b04f1000e0e680eb28be000c004827b003e00b400a80770046482438287671e3608d405940158036011a001c00328be007c00a85b5089e000c07580230012491413d91a5299a099c9ac801a802b03ac0118003002a4914004827b00ee008c13c810f0ed21c1c018844f003e4694074804b26b2533200ad45f0007007c0758015002e000c3798034802b007c26180150082104c28080890c3e024c15a801f0986005402084130a021334227804301b6016407589df006600d4024864f11fa007a024c01f16da52fc04e809b00de15e2019c01f0986104c28084cd089e010c06d8023006600f4071848b0106030c09e805f1e89010600a844f01d6187c02082b50276012410480fd0069012602d801e808303ac379801f002e000c01ac02302120412001c0350005005622780150082054c4ba4041803e130c004861f056a04ec020915101122672020d1fb0cb50056030801f0826054c5598279002a01040244061803e130c20984fd099a04dc021805901d6187c15a80931eee047402fc4e100460f34922810f04fe1d7c3b483eb232e1ac4363870707d2463c06980d504f2018401881350eaa1ad434393352302044a02cc0eb08f20472020c1530201002e02c800a803f03d4068804112ea007c06b404192ea010404082ad00a6037a020c06d01ae020430f809f008601ac02081c500ce02e4379805f01f20acc36186ef0f5e07742ea85a080cf02040e2806b0086086c904881b0e061bf416d87af0e261c7c15c806301ee54442de85a10de602d2020c06b0086020430f8067017a036402086f3015501b6036808500a6020415680df00e9021606b801f00e9) (q (ReplayFast.packedGroup 3 0x445b4011800230da004c0010022002402c800700c6003c2b3801b002a017c0128047007600340998219010201f401c801700b50046000800900b2001c002800f0022010c0298035007a0cd4030812905d900460078005000e004401e866300b90046000800f00b200140048007001a0d1c0098415223604a400d805c8013001c0018044800f003c000800b00be00540318567004a01940088079003a001c00c800900422c5c57f850900ee0034269808315ea286400b80931ec63d3c6d683591ea9008600080090032001c01285670016018c10c802100460164027800d010201f401b801700a1008e10c80230052) (ReplayFast.packedGroup 2 0xc3e00040058008800300040168003000a01ba001c61f000d000630f80050002003c02080070006019c63940038002003c02080070cc6007a000c003000e003400280010cc60042006c009000e001400a806d00be00140038063001a01a4099806a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32592 : (runProg 6 (evenMask 217) (s32592,get4 s32592 0) p32592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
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
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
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
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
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
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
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
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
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
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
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
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h64 h69 h84 h108 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s32592 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u69 Z4040 69) u120 120),(R (R Z7356 u77 77) u101 101),(R u1 Z3 1)⟩,⟨(R u7 Z1148 7),Z5045,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2038,(R Z5729 u120 120),Z2038,Z2038⟩,⟨(R u121 Z2962 121),Z6808,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z464,(R u69 Z4408 69),Z7592,Z464⟩,⟨(R Z1415 u20 20),Z5338,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2250,Z5858,Z2250,Z2250⟩,⟨Z3357,(R Z6892 u70 70),Z3357,Z3357⟩⟩,⟨⟨(R Z625 u5 5),Z4746,(R Z7764 u108 108),(R Z625 u5 5)⟩,⟨(R u64 Z1624 64),Z5471,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2504 u128 128),(R Z6354 u85 85),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3566,(R Z7002 u70 70),Z3566,Z3566⟩⟩,⟨⟨(R Z940 u20 20),Z4869,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1828,Z5610,Z1828,Z1828⟩,⟨Z2694,Z6710,Z2694,Z2694⟩,⟨Z3737,(R Z7179 u77 77),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u69 Z4196 69),(R Z7419 u108 108),(R u1 Z42 1)⟩,⟨(R u121 Z1268 121),Z5237,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),Z5759,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),(R Z6828 u85 85),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z519,(R u69 Z4484 69),(R (R Z7637 u85 85) u101 101),Z519⟩,⟨(R u84 Z1435 84),Z5361,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2268,Z6010,Z2268,Z2268⟩,⟨Z3413,(R (R Z6918 u70 70) u77 77),Z3413,Z3413⟩⟩,⟨⟨(R Z704 u70 70),Z4784,Z7815,(R Z704 u70 70)⟩,⟨(R Z1658 u128 128),Z5504,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6430,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3609,(R Z7049 u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u84 Z1008 84),Z4896,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1848,Z5634,Z1848,Z1848⟩,⟨(R (R Z2743 u54 54) u61 61),Z6731,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3782,Z7218,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z262,(R u69 Z4260 69),(R (R Z7508 u85 85) u108 108),Z262⟩,⟨Z1343,(R Z5274 u120 120),Z1343,Z1343⟩,⟨Z2171,(R Z5793 u120 120),Z2171,Z2171⟩,⟨(R (R Z3120 u108 108) u128 128),Z6847,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z555,(R u69 Z4596 69),(R (R Z7684 u85 85) u108 108),Z555⟩,⟨(R (R (R Z1498 u77 77) u85 85) u125 125),Z5401,(R (R (R Z1498 u77 77) u85 85) u125 125),(R (R (R Z1498 u77 77) u85 85) u125 125)⟩,⟨(R u126 Z2386 126),(R Z6094 u70 70),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3454,(R (R Z6942 u70 70) u108 108),Z3454,Z3454⟩⟩,⟨⟨Z774,(R Z4823 u120 120),Z774,Z774⟩,⟨Z1750,Z5540,Z1750,Z1750⟩,⟨Z2629,Z6514,Z2629,Z2629⟩,⟨Z3656,Z7075,Z3656,Z3656⟩⟩,⟨⟨Z1025,(R Z4963 u120 120),Z1025,Z1025⟩,⟨Z1879,Z5663,Z1879,Z1879⟩,⟨Z2831,(R Z6760 u108 108),Z2831,Z2831⟩,⟨Z3833,(R Z7296 u77 77),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 Z341 7),(R u69 Z4332 69),(R Z7548 u108 108),(R u7 Z341 7)⟩,⟨Z1389,Z5305,Z1389,Z1389⟩,⟨Z2226,(R Z5825 u120 120),Z2226,Z2226⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6869 u101 101),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z580,(R (R u69 Z4684 69) u120 120),(R Z7737 u108 108),Z580⟩,⟨Z1564,Z5435,Z1564,Z1564⟩,⟨Z2454,Z6190,Z2454,Z2454⟩,⟨Z3517,(R (R (R Z6978 u70 70) u85 85) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z814 1),Z4845,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1799,(R Z5584 u120 120),Z1799,Z1799⟩,⟨Z2663,Z6610,Z2663,Z2663⟩,⟨Z3708,Z7119,Z3708,Z3708⟩⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5009 u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1972 u70 70) u101 101),Z5685,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R Z2901 u54 54),Z6782,(R Z2901 u54 54),(R Z2901 u54 54)⟩,⟨(R u69 Z3966 69),(R (R Z7328 u77 77) u108 108),(R u69 Z3966 69),(R u69 Z3966 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u69 Z4064 69),(R Z7363 u77 77),(R u1 Z9 1)⟩,⟨Z1197,Z5195,Z1197,Z1197⟩,⟨Z2047,(R Z5740 u120 120),Z2047,Z2047⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6812 u101 101),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z485,(R u69 Z4428 69),Z7596,Z485⟩,⟨(R u84 Z1422 84),Z5343,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2254,(R Z5954 u70 70),Z2254,Z2254⟩,⟨Z3375,(R Z6896 u70 70),Z3375,Z3375⟩⟩,⟨⟨Z657,Z4769,Z7777,Z657⟩,⟨Z1635,Z5479,Z1635,Z1635⟩,⟨(R u57 Z2509 57),Z6374,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,(R (R Z7018 u70 70) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R Z4873 u120 120),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨Z1832,Z5615,Z1832,Z1832⟩,⟨(R u84 Z2701 84),(R Z6717 u70 70),(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3750,Z7188,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u69 Z4212 69),Z7454,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1302,Z5243,Z1302,Z1302⟩,⟨(R u57 Z2102 57),Z5768,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6832,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R u69 Z4508 69),(R Z7643 u85 85),(R (R Z543 u67 67) u73 73)⟩,⟨(R u84 Z1440 84),Z5375,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6026,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3425,(R (R Z6922 u70 70) u77 77),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z714 7),Z4793,(R Z7828 u108 108),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),(R Z5518 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2598,Z6446,Z2598,Z2598⟩,⟨Z3620,(R Z7057 u77 77),Z3620,Z3620⟩⟩,⟨⟨(R u84 Z1012 84),Z4921,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1856,(R Z5640 u120 120),Z1856,Z1856⟩,⟨(R (R (R Z2769 u85 85) u101 101) u125 125),Z6738,(R (R (R Z2769 u85 85) u101 101) u125 125),(R (R (R Z2769 u85 85) u101 101) u125 125)⟩,⟨Z3789,(R (R Z7234 u85 85) u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),(R u69 Z4276 69),Z7513,(R Z269 u5 5)⟩,⟨Z1358,Z5281,Z1358,Z1358⟩,⟨(R Z2186 u108 108),(R Z5799 u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3205 126),(R Z6852 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z561,(R u69 Z4616 69),Z7696,Z561⟩,⟨(R u126 Z1535 126),(R Z5409 u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2393 126),Z6118,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3469,(R Z6952 u70 70),Z3469,Z3469⟩⟩,⟨⟨Z782,Z4829,Z782,Z782⟩,⟨(R (R Z1760 u66 66) u97 97),Z5549,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2642,Z6534,Z2642,Z2642⟩,⟨Z3665,(R Z7083 u85 85),Z3665,Z3665⟩⟩,⟨⟨Z1041,Z4972,Z1041,Z1041⟩,⟨(R Z1895 u5 5),Z5668,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R u127 Z2862 127),(R Z6766 u77 77),(R u127 Z2862 127),(R u127 Z2862 127)⟩,⟨Z3840,(R (R Z7301 u77 77) u101 101),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z389 1),(R u69 Z4356 69),(R Z7563 u108 108),(R u1 Z389 1)⟩,⟨Z1393,Z5314,Z1393,Z1393⟩,⟨(R Z2237 u108 108),Z5833,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3317,(R Z6874 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z589,(R u69 Z4704 69),Z7743,Z589⟩,⟨(R Z1578 u63 63),(R Z5440 u120 120),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2463,Z6226,Z2463,Z2463⟩,⟨Z3524,(R Z6983 u70 70),Z3524,Z3524⟩⟩,⟨⟨Z873,Z4852,Z873,Z873⟩,⟨(R (R Z1816 u67 67) u103 103),Z5590,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2667,Z6634,Z2667,Z2667⟩,⟨Z3715,(R Z7131 u101 101),Z3715,Z3715⟩⟩,⟨⟨(R (R Z1125 u70 70) u85 85),Z5019,(R (R Z1125 u70 70) u85 85),(R (R Z1125 u70 70) u85 85)⟩,⟨(R Z1976 u70 70),Z5691,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R u57 Z2945 57),(R Z6787 u101 101),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R u69 Z3992 69),(R (R Z7336 u77 77) u85 85),(R u69 Z3992 69),(R u69 Z3992 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u69 Z4084 69),(R Z7375 u77 77),(R u1 Z17 1)⟩,⟨(R Z1208 u20 20),Z5206,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2055,Z5748,Z2055,Z2055⟩,⟨(R u57 Z3020 57),Z6817,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R u69 Z4444 69),Z7613,(R (R Z491 u66 66) u73 73)⟩,⟨Z1426,Z5347,Z1426,Z1426⟩,⟨Z2258,Z5974,Z2258,Z2258⟩,⟨Z3382,(R Z6900 u70 70),Z3382,Z3382⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4774,(R Z7792 u108 108),(R (R Z677 u30 30) u46 46)⟩,⟨Z1643,(R Z5491 u120 120),Z1643,Z1643⟩,⟨(R u121 Z2535 121),Z6394,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3586,(R (R Z7033 u70 70) u108 108),Z3586,Z3586⟩⟩,⟨⟨(R u84 Z1000 84),Z4881,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1836,Z5625,Z1836,Z1836⟩,⟨(R u84 Z2708 84),(R Z6721 u70 70),(R u84 Z2708 84),(R u84 Z2708 84)⟩,⟨Z3756,Z7193,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u69 Z4228 69),(R Z7489 u85 85),(R Z162 u20 20)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5249,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2136,Z5774,Z2136,Z2136⟩,⟨Z3071,Z6838,Z3071,Z3071⟩⟩,⟨⟨Z547,(R (R u69 Z4544 69) u120 120),(R Z7650 u85 85),Z547⟩,⟨Z1461,Z5383,Z1461,Z1461⟩,⟨(R (R Z2344 u77 77) u125 125),(R (R Z6054 u70 70) u85 85),(R (R Z2344 u77 77) u125 125),(R (R Z2344 u77 77) u125 125)⟩,⟨Z3439,(R (R (R Z6926 u70 70) u77 77) u101 101),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z722 7),Z4801,(R Z7851 u108 108),(R u7 Z722 7)⟩,⟨Z1724,Z5524,Z1724,Z1724⟩,⟨Z2610,(R Z6466 u85 85),Z2610,Z2610⟩,⟨Z3641,(R (R Z7062 u77 77) u101 101),Z3641,Z3641⟩⟩,⟨⟨(R u84 Z1016 84),Z4943,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1866 u108 108),(R Z5647 u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 Z2806 126),Z6749,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3805,(R Z7251 u101 101),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),(R u69 Z4292 69),Z7521,(R u7 Z316 7)⟩,⟨Z1367,Z5290,Z1367,Z1367⟩,⟨Z2194,(R Z5808 u120 120),Z2194,Z2194⟩,⟨(R u126 Z3209 126),(R Z6859 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z566,(R u69 Z4636 69),(R Z7708 u108 108),Z566⟩,⟨(R u126 Z1542 126),(R Z5415 u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2423,Z6134,Z2423,Z2423⟩,⟨Z3489,(R (R Z6959 u70 70) u85 85),Z3489,Z3489⟩⟩,⟨⟨Z797,Z4833,Z797,Z797⟩,⟨Z1765,(R Z5563 u120 120),Z1765,Z1765⟩,⟨Z2649,Z6550,Z2649,Z2649⟩,⟨Z3677,(R Z7095 u85 85),Z3677,Z3677⟩⟩,⟨⟨Z1076,Z4982,Z1076,Z1076⟩,⟨Z1928,Z5673,Z1928,Z1928⟩,⟨Z2885,(R Z6770 u77 77),Z2885,Z2885⟩,⟨Z3859,(R Z7310 u77 77),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z440,(R u69 Z4376 69),(R (R Z7572 u85 85) u101 101),Z440⟩,⟨Z1398,Z5318,Z1398,Z1398⟩,⟨Z2241,Z5841,Z2241,Z2241⟩,⟨Z3322,(R Z6884 u70 70),Z3322,Z3322⟩⟩,⟨⟨(R Z596 u108 108),Z4734,(R Z7750 u108 108),(R Z596 u108 108)⟩,⟨(R u127 Z1586 127),(R Z5451 u120 120),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u64 Z2474 64),Z6294,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3534,(R Z6991 u70 70),Z3534,Z3534⟩⟩,⟨⟨(R Z887 u20 20),Z4859,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1820,Z5594,Z1820,Z1820⟩,⟨Z2672,(R Z6666 u101 101),Z2672,Z2672⟩,⟨Z3722,(R Z7152 u101 101),Z3722,Z3722⟩⟩,⟨⟨(R u7 Z1132 7),Z5025,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),(R Z5699 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2949 121),Z6797,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R u69 Z4008 69),(R (R Z7342 u77 77) u85 85),(R u69 Z4008 69),(R u69 Z4008 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u69 Z4108 69),(R (R Z7393 u77 77) u108 108),(R u1 Z38 1)⟩,⟨(R u57 Z1239 57),(R Z5219 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5755,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z3033 57),(R Z6822 u85 85),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z503,(R (R u69 Z4460 69) u120 120),(R Z7629 u108 108),Z503⟩,⟨Z1430,Z5353,Z1430,Z1430⟩,⟨Z2262,Z5994,Z2262,Z2262⟩,⟨Z3388,(R Z6906 u70 70),Z3388,Z3388⟩⟩,⟨⟨(R (R Z700 u70 70) u77 77),Z4779,(R Z7806 u101 101),(R (R Z700 u70 70) u77 77)⟩,⟨(R Z1654 u128 128),Z5497,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2560,Z6410,Z2560,Z2560⟩,⟨Z3594,Z7043,Z3594,Z3594⟩⟩,⟨⟨(R u84 Z1004 84),Z4890,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1841,(R Z5629 u120 120),Z1841,Z1841⟩,⟨Z2735,(R (R Z6725 u70 70) u101 101),Z2735,Z2735⟩,⟨Z3775,Z7204,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R u69 Z4244 69) u120 120),(R Z7502 u85 85),(R Z166 u20 20)⟩,⟨Z1336,(R Z5265 u120 120),Z1336,Z1336⟩,⟨(R (R Z2159 u46 46) u58 58),Z5781,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 Z3090 64),Z6843,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z551,(R u69 Z4568 69),(R Z7672 u85 85),Z551⟩,⟨(R (R Z1472 u30 30) u61 61),Z5388,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),(R Z6070 u70 70),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3446,(R Z6936 u70 70),Z3446,Z3446⟩⟩,⟨⟨Z761,Z4811,Z761,Z761⟩,⟨Z1734,Z5528,Z1734,Z1734⟩,⟨Z2617,(R Z6490 u85 85),Z2617,Z2617⟩,⟨Z3647,(R Z7070 u85 85),Z3647,Z3647⟩⟩,⟨⟨(R u84 Z1020 84),Z4952,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1870 u108 108),Z5656,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u126 Z2818 126),Z6753,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3823,(R Z7274 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 Z337 7),(R u69 Z4308 69),(R Z7527 u108 108),(R u7 Z337 7)⟩,⟨Z1375,(R Z5300 u120 120),Z1375,Z1375⟩,⟨Z2210,(R Z5814 u120 120),Z2210,Z2210⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z6865 u108 108),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z574,(R u69 Z4660 69),(R Z7728 u108 108),Z574⟩,⟨Z1547,Z5431,Z1547,Z1547⟩,⟨(R u127 Z2430 127),(R Z6154 u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3501,(R (R Z6972 u70 70) u85 85),Z3501,Z3501⟩⟩,⟨⟨(R (R Z806 u72 72) u79 79),Z4839,(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨Z1787,Z5572,Z1787,Z1787⟩,⟨Z2659,Z6566,Z2659,Z2659⟩,⟨Z3692,(R Z7108 u85 85),Z3692,Z3692⟩⟩,⟨⟨Z1088,(R Z4988 u120 120),Z1088,Z1088⟩,⟨(R (R Z1949 u46 46) u54 54),Z5678,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u64 Z2895 64),(R Z6777 u77 77),(R u64 Z2895 64),(R u64 Z2895 64)⟩,⟨Z3866,(R (R Z7320 u77 77) u85 85),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z457,(R u69 Z4392 69),Z7588,Z457⟩,⟨Z1406,Z5322,Z1406,Z1406⟩,⟨Z2246,(R Z5850 u120 120),Z2246,Z2246⟩,⟨Z3351,(R Z6888 u70 70),Z3351,Z3351⟩⟩,⟨⟨Z615,Z4741,(R Z7757 u101 101),Z615⟩,⟨Z1612,Z5464,Z1612,Z1612⟩,⟨Z2489,Z6318,Z2489,Z2489⟩,⟨Z3548,(R (R Z6995 u70 70) u101 101),Z3548,Z3548⟩⟩,⟨⟨Z908,Z4863,Z908,Z908⟩,⟨Z1824,(R Z5605 u120 120),Z1824,Z1824⟩,⟨Z2680,(R Z6690 u108 108),Z2680,Z2680⟩,⟨Z3730,(R Z7168 u108 108),Z3730,Z3730⟩⟩,⟨⟨(R u7 Z1141 7),(R Z5033 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R Z5705 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),Z6803,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4021,(R (R Z7349 u77 77) u108 108),Z4021,Z4021⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u69 Z4044 69),(R Z7357 u77 77),(R u1 Z5 1)⟩,⟨(R u7 Z1149 7),(R Z5048 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2041,Z5730,Z2041,Z2041⟩,⟨(R u121 Z2963 121),Z6809,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z478,(R (R u69 Z4412 69) u120 120),(R Z7593 u108 108),Z478⟩,⟨(R Z1419 u20 20),Z5340,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2251,(R Z5860 u120 120),Z2251,Z2251⟩,⟨Z3359,(R Z6893 u70 70),Z3359,Z3359⟩⟩,⟨⟨Z652,(R Z4748 u120 120),(R Z7765 u108 108),Z652⟩,⟨(R u64 Z1626 64),Z5475,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6358,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3568,(R Z7009 u70 70),Z3568,Z3568⟩⟩,⟨⟨(R Z942 u20 20),Z4870,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1829,Z5611,Z1829,Z1829⟩,⟨Z2695,(R Z6713 u70 70),Z2695,Z2695⟩,⟨Z3738,(R Z7181 u77 77),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u69 Z4200 69),(R Z7440 u108 108),(R u1 Z44 1)⟩,⟨(R u121 Z1274 121),Z5239,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2089 57),Z5761,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),Z6829,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z529,(R u69 Z4488 69),(R (R Z7639 u85 85) u108 108),Z529⟩,⟨(R u84 Z1437 84),(R Z5370 u120 120),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2295,(R Z6014 u108 108),Z2295,Z2295⟩,⟨Z3415,(R (R Z6919 u70 70) u77 77),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z707 7),Z4786,Z7817,(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R Z5506 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6434 u108 108),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3610,(R Z7053 u77 77),Z3610,Z3610⟩⟩,⟨⟨(R u84 Z1009 84),(R Z4898 u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1850,(R Z5635 u120 120),Z1850,Z1850⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6732 u77 77),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3783,(R Z7223 u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z265,(R u69 Z4264 69),(R Z7510 u85 85),Z265⟩,⟨Z1346,Z5275,Z1346,Z1346⟩,⟨Z2180,Z5794,Z2180,Z2180⟩,⟨(R Z3121 u108 108),Z6849,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z557,(R u69 Z4600 69),Z7688,Z557⟩,⟨(R (R (R Z1499 u77 77) u85 85) u125 125),Z5403,(R (R (R Z1499 u77 77) u85 85) u125 125),(R (R (R Z1499 u77 77) u85 85) u125 125)⟩,⟨(R u126 Z2388 126),Z6102,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3455,(R (R Z6947 u70 70) u85 85),Z3455,Z3455⟩⟩,⟨⟨Z777,Z4826,Z777,Z777⟩,⟨Z1752,Z5542,Z1752,Z1752⟩,⟨Z2630,(R Z6518 u108 108),Z2630,Z2630⟩,⟨Z3658,(R Z7076 u101 101),Z3658,Z3658⟩⟩,⟨⟨Z1028,Z4964,Z1028,Z1028⟩,⟨Z1885,Z5664,Z1885,Z1885⟩,⟨Z2832,Z6762,Z2832,Z2832⟩,⟨Z3835,(R Z7297 u77 77),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 Z342 7),(R u69 Z4340 69),Z7550,(R u7 Z342 7)⟩,⟨Z1390,(R Z5307 u120 120),Z1390,Z1390⟩,⟨Z2230,Z5826,Z2230,Z2230⟩,⟨(R u64 (R u62 Z3278 62) 64),(R (R Z6870 u101 101) u108 108),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z583,(R u69 Z4688 69),Z7739,Z583⟩,⟨Z1565,Z5436,Z1565,Z1565⟩,⟨Z2459,Z6194,Z2459,Z2459⟩,⟨Z3519,(R (R Z6980 u70 70) u85 85),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z817 1),(R Z4846 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z5587,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,⟨Z2664,(R Z6614 u108 108),Z2664,Z2664⟩,⟨Z3710,(R Z7124 u108 108),Z3710,Z3710⟩⟩,⟨⟨Z1115,Z5010,Z1115,Z1115⟩,⟨(R (R Z1973 u70 70) u101 101),Z5687,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R u57 Z2939 57),Z6783,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R u69 Z3976 69),(R (R Z7332 u77 77) u85 85),(R u69 Z3976 69),(R u69 Z3976 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u69 Z4068 69),(R (R Z7364 u77 77) u101 101),(R u1 Z11 1)⟩,⟨(R Z1203 u20 20),Z5198,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2052,Z5741,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6813,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R u69 Z4432 69),Z7598,(R (R Z487 u66 66) u73 73)⟩,⟨Z1423,Z5344,Z1423,Z1423⟩,⟨Z2255,Z5958,Z2255,Z2255⟩,⟨Z3376,(R (R Z6897 u70 70) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z663,Z4771,(R Z7778 u108 108),Z663⟩,⟨Z1637,(R Z5485 u120 120),Z1637,Z1637⟩,⟨(R u57 Z2512 57),Z6382,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,(R Z7020 u70 70),Z3574,Z3574⟩⟩,⟨⟨(R u84 Z997 84),Z4874,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1833,Z5617,Z1833,Z1833⟩,⟨(R u84 Z2702 84),(R Z6718 u70 70),(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨Z3752,Z7189,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u69 Z4216 69),(R Z7457 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5244 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2112 121),Z5770,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3058 121),(R Z6833 u101 101),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R u69 Z4528 69),(R Z7645 u85 85),(R (R Z544 u67 67) u79 79)⟩,⟨Z1443,Z5376,Z1443,Z1443⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6034 u70 70),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3427,(R (R Z6923 u70 70) u77 77),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),(R Z4796 u120 120),(R (R Z7838 u101 101) u108 108),(R u7 Z716 7)⟩,⟨Z1712,Z5519,Z1712,Z1712⟩,⟨Z2602,(R Z6450 u85 85),Z2602,Z2602⟩,⟨Z3632,(R Z7058 u77 77),Z3632,Z3632⟩⟩,⟨⟨(R u84 Z1013 84),Z4927,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1857,Z5641,Z1857,Z1857⟩,⟨(R (R (R Z2770 u85 85) u101 101) u125 125),Z6741,(R (R (R Z2770 u85 85) u101 101) u125 125),(R (R (R Z2770 u85 85) u101 101) u125 125)⟩,⟨Z3795,Z7239,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),(R u69 Z4280 69),(R Z7516 u101 101),(R Z270 u5 5)⟩,⟨Z1363,(R Z5282 u120 120),Z1363,Z1363⟩,⟨Z2187,Z5800,Z2187,Z2187⟩,⟨(R u126 Z3206 126),Z6856,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z563,(R u69 Z4624 69),Z7698,Z563⟩,⟨(R u126 Z1536 126),Z5410,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2394 126),(R Z6122 u85 85),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3470,(R (R Z6953 u70 70) u101 101),Z3470,Z3470⟩⟩,⟨⟨Z783,Z4830,Z783,Z783⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z5556 u120 120),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2645,Z6538,Z2645,Z2645⟩,⟨Z3670,Z7084,Z3670,Z3670⟩⟩,⟨⟨(R Z1044 u5 5),Z4977,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R Z1897 u5 5),(R Z5669 u120 120),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R Z6767 u77 77) u85 85),(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R (R Z2874 u87 87) u103 103) u120 120)⟩,⟨Z3841,(R (R Z7303 u77 77) u108 108),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R u69 Z4360 69) u120 120),(R Z7567 u85 85),(R u1 Z392 1)⟩,⟨Z1394,Z5315,Z1394,Z1394⟩,⟨(R Z2238 u108 108),(R Z5835 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3318,Z6876,Z3318,Z3318⟩⟩,⟨⟨Z593,(R (R u69 Z4712 69) u120 120),(R Z7744 u108 108),Z593⟩,⟨(R Z1579 u63 63),Z5441,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u64 Z2464 64),(R (R Z6246 u77 77) u85 85),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3527,(R Z6985 u70 70),Z3527,Z3527⟩⟩,⟨⟨Z882,Z4853,Z882,Z882⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z5591,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨Z2668,(R Z6638 u108 108),Z2668,Z2668⟩,⟨Z3716,(R Z7133 u108 108),Z3716,Z3716⟩⟩,⟨⟨(R (R Z1126 u70 70) u85 85),Z5022,(R (R Z1126 u70 70) u85 85),(R (R Z1126 u70 70) u85 85)⟩,⟨(R u7 Z1981 7),Z5693,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),(R Z6789 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R u69 Z3996 69),(R (R (R Z7337 u77 77) u85 85) u101 101),(R u69 Z3996 69),(R u69 Z3996 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u69 Z4088 69),(R (R Z7379 u77 77) u108 108),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z1219 84),Z5208,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2067,(R Z5750 u120 120),Z2067,Z2067⟩,⟨(R u57 Z3021 57),(R Z6818 u85 85),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z492 u66 66),(R u69 Z4448 69),(R Z7614 u108 108),(R Z492 u66 66)⟩,⟨Z1427,Z5348,Z1427,Z1427⟩,⟨Z2259,Z5978,Z2259,Z2259⟩,⟨Z3384,(R (R Z6901 u70 70) u77 77),Z3384,Z3384⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4775,Z7798,(R (R Z678 u30 30) u46 46)⟩,⟨Z1644,Z5492,Z1644,Z1644⟩,⟨(R u121 Z2538 121),Z6398,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3589,(R Z7037 u77 77),Z3589,Z3589⟩⟩,⟨⟨(R u84 Z1001 84),Z4885,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1837,Z5626,Z1837,Z1837⟩,⟨(R u84 Z2712 84),(R Z6722 u70 70),(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨Z3757,Z7195,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z163,(R u69 Z4232 69),Z7491,Z163⟩,⟨(R (R Z1314 u30 30) u58 58),Z5250,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2138,(R Z5776 u120 120),Z2138,Z2138⟩,⟨(R u64 Z3076 64),Z6840,(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨Z548,(R u69 Z4548 69),(R (R Z7654 u85 85) u101 101),Z548⟩,⟨Z1464,Z5384,Z1464,Z1464⟩,⟨(R (R (R Z2345 u77 77) u101 101) u125 125),(R Z6058 u70 70),(R (R (R Z2345 u77 77) u101 101) u125 125),(R (R (R Z2345 u77 77) u101 101) u125 125)⟩,⟨Z3441,(R (R (R Z6928 u70 70) u77 77) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),Z4804,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,Z5525,Z1726,Z1726⟩,⟨Z2611,(R Z6474 u85 85),Z2611,Z2611⟩,⟨Z3642,(R (R Z7064 u77 77) u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u84 Z1017 84),Z4946,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1867,Z5648,Z1867,Z1867⟩,⟨(R u126 Z2807 126),Z6750,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3806,(R Z7253 u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R u69 Z4296 69),Z7522,(R u7 (R Z317 u5 5) 7)⟩,⟨Z1370,(R Z5295 u120 120),Z1370,Z1370⟩,⟨Z2196,Z5809,Z2196,Z2196⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z6861,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z569,(R (R u69 Z4640 69) u120 120),(R Z7714 u108 108),Z569⟩,⟨(R u126 Z1544 126),Z5424,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2426 u63 63),Z6138,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3491,(R Z6961 u70 70),Z3491,Z3491⟩⟩,⟨⟨Z800,(R Z4835 u120 120),Z800,Z800⟩,⟨Z1771,Z5564,Z1771,Z1771⟩,⟨Z2651,(R Z6554 u108 108),Z2651,Z2651⟩,⟨Z3689,Z7097,Z3689,Z3689⟩⟩,⟨⟨Z1077,Z4983,Z1077,Z1077⟩,⟨Z1931,Z5674,Z1931,Z1931⟩,⟨(R u64 Z2886 64),(R Z6772 u77 77),(R u64 Z2886 64),(R u64 Z2886 64)⟩,⟨Z3861,(R Z7311 u77 77),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z452,(R u69 Z4380 69),(R (R Z7574 u85 85) u108 108),Z452⟩,⟨Z1400,Z5319,Z1400,Z1400⟩,⟨Z2243,(R Z5844 u120 120),Z2243,Z2243⟩,⟨Z3326,(R (R Z6885 u70 70) u77 77),Z3326,Z3326⟩⟩,⟨⟨(R Z597 u108 108),Z4736,Z7753,(R Z597 u108 108)⟩,⟨(R u127 Z1592 127),Z5452,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2476 u46 46),Z6298,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3545,(R Z6992 u70 70),Z3545,Z3545⟩⟩,⟨⟨(R u84 Z901 84),Z4860,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1821,(R Z5595 u120 120),Z1821,Z1821⟩,⟨Z2674,(R Z6674 u108 108),Z2674,Z2674⟩,⟨Z3725,(R Z7154 u108 108),Z3725,Z3725⟩⟩,⟨⟨(R u7 Z1135 7),(R Z5026 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z5700,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),Z6798,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R u69 Z4012 69),(R Z7343 u77 77),(R u69 Z4012 69),(R u69 Z4012 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R u69 Z4112 69) u120 120),(R (R Z7394 u77 77) u108 108),(R u1 Z39 1)⟩,⟨(R u57 Z1242 57),Z5220,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5756,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z3034 57),(R (R Z6823 u85 85) u101 101),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z512,(R u69 Z4464 69),(R Z7633 u85 85),Z512⟩,⟨(R u84 Z1431 84),Z5354,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2264,Z5998,Z2264,Z2264⟩,⟨Z3390,(R Z6907 u70 70),Z3390,Z3390⟩⟩,⟨⟨(R Z701 u77 77),Z4780,(R Z7808 u108 108),(R Z701 u77 77)⟩,⟨(R Z1655 u128 128),(R Z5500 u120 120),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2563,Z6414,Z2563,Z2563⟩,⟨Z3595,Z7044,Z3595,Z3595⟩⟩,⟨⟨(R u84 Z1005 84),(R Z4891 u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1844,Z5630,Z1844,Z1844⟩,⟨Z2738,(R (R Z6727 u70 70) u108 108),Z2738,Z2738⟩,⟨Z3776,Z7205,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4245,(R Z7503 u85 85),(R u84 Z187 84)⟩,⟨Z1337,Z5266,Z1337,Z1337⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5783 u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3091,(R Z6844 u108 108),Z3091,Z3091⟩⟩,⟨⟨Z552,(R u69 Z4576 69),(R (R (R Z7674 u85 85) u101 101) u108 108),Z552⟩,⟨(R (R Z1495 u85 85) u125 125),(R Z5394 u120 120),(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,⟨(R u126 Z2380 126),(R Z6074 u70 70),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3447,(R Z6937 u70 70),Z3447,Z3447⟩⟩,⟨⟨Z768,Z4816,Z768,Z768⟩,⟨Z1735,(R Z5529 u120 120),Z1735,Z1735⟩,⟨Z2619,Z6494,Z2619,Z2619⟩,⟨Z3649,Z7071,Z3649,Z3649⟩⟩,⟨⟨(R u84 Z1021 84),Z4953,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1873,Z5657,Z1873,Z1873⟩,⟨(R Z2821 u120 120),Z6754,(R Z2821 u120 120),(R Z2821 u120 120)⟩,⟨Z3824,(R Z7288 u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 Z338 7),(R u69 Z4316 69),Z7529,(R u7 Z338 7)⟩,⟨Z1379,Z5301,Z1379,Z1379⟩,⟨Z2212,Z5817,Z2212,Z2212⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6866,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z575,(R (R u69 Z4664 69) u120 120),(R Z7729 u108 108),Z575⟩,⟨Z1553,Z5432,Z1553,Z1553⟩,⟨(R u127 Z2433 127),Z6162,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3503,(R (R Z6973 u70 70) u85 85),Z3503,Z3503⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z4840,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1788,(R Z5574 u120 120),Z1788,Z1788⟩,⟨Z2660,(R Z6586 u108 108),Z2660,Z2660⟩,⟨Z3694,(R Z7109 u85 85),Z3694,Z3694⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z4989,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5680,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u64 Z2896 64),Z6779,(R u64 Z2896 64),(R u64 Z2896 64)⟩,⟨Z3868,(R Z7322 u77 77),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z458,(R u69 Z4396 69),Z7589,Z458⟩,⟨Z1407,(R Z5324 u120 120),Z1407,Z1407⟩,⟨Z2247,(R Z5854 u120 120),Z2247,Z2247⟩,⟨Z3352,(R (R Z6889 u70 70) u85 85),Z3352,Z3352⟩⟩,⟨⟨Z618,Z4742,(R Z7759 u108 108),Z618⟩,⟨Z1614,Z5466,Z1614,Z1614⟩,⟨Z2495,(R Z6334 u108 108),Z2495,Z2495⟩,⟨Z3550,(R Z6996 u70 70),Z3550,Z3550⟩⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R Z4865 u120 120),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨Z1825,Z5606,Z1825,Z1825⟩,⟨Z2683,(R Z6694 u108 108),Z2683,Z2683⟩,⟨Z3732,(R Z7173 u77 77),Z3732,Z3732⟩⟩,⟨⟨(R u7 Z1143 7),(R Z5039 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R Z5714 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),Z6805,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R u69 Z4024 69),(R Z7353 u77 77),(R u69 Z4024 69),(R u69 Z4024 69)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u69 Z4056 69),(R (R Z7358 u77 77) u108 108),(R u1 Z6 1)⟩,⟨Z1182,(R Z5051 u120 120),Z1182,Z1182⟩,⟨Z2042,(R Z5735 u120 120),Z2042,Z2042⟩,⟨(R (R u121 Z2964 121) u125 125),Z6810,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z479,(R u69 Z4416 69),Z7594,Z479⟩,⟨(R Z1420 u20 20),Z5341,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2252,(R Z5866 u120 120),Z2252,Z2252⟩,⟨Z3372,(R Z6894 u70 70),Z3372,Z3372⟩⟩,⟨⟨Z653,Z4749,Z7768,Z653⟩,⟨Z1633,Z5476,Z1633,Z1633⟩,⟨(R (R Z2506 u108 108) u128 128),Z6362,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3569,(R (R Z7012 u70 70) u108 108),Z3569,Z3569⟩⟩,⟨⟨Z943,Z4871,Z943,Z943⟩,⟨Z1830,Z5613,Z1830,Z1830⟩,⟨(R u84 Z2696 84),(R (R Z6715 u70 70) u77 77),(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3739,(R (R Z7184 u77 77) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u69 Z4204 69),Z7444,(R u1 Z45 1)⟩,⟨(R (R Z1282 u73 73) u81 81),Z5240,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u57 Z2095 57),(R Z5765 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6830,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R u69 Z4492 69),(R Z7641 u85 85),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,⟨(R u84 Z1438 84),Z5371,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2310,Z6018,Z2310,Z2310⟩,⟨Z3422,(R (R (R Z6920 u70 70) u77 77) u85 85),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z710 7),Z4787,(R Z7823 u108 108),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z5509,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6438,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3611,(R Z7054 u77 77),Z3611,Z3611⟩⟩,⟨⟨(R u84 Z1010 84),Z4899,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1851,Z5636,Z1851,Z1851⟩,⟨(R (R Z2766 u101 101) u125 125),Z6733,(R (R Z2766 u101 101) u125 125),(R (R Z2766 u101 101) u125 125)⟩,⟨Z3784,(R Z7227 u85 85),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z267,(R u69 Z4268 69),(R Z7511 u85 85),Z267⟩,⟨Z1347,Z5277,Z1347,Z1347⟩,⟨(R Z2183 u108 108),Z5796,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3123 u108 108) u128 128),(R Z6850 u101 101),(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨Z559,(R u69 Z4608 69),Z7690,Z559⟩,⟨(R u126 Z1530 126),(R Z5405 u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2390 126),Z6110,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3456,(R Z6949 u70 70),Z3456,Z3456⟩⟩,⟨⟨Z779,Z4827,Z779,Z779⟩,⟨Z1755,Z5544,Z1755,Z1755⟩,⟨Z2632,Z6526,Z2632,Z2632⟩,⟨Z3661,Z7077,Z3661,Z3661⟩⟩,⟨⟨Z1032,Z4967,Z1032,Z1032⟩,⟨(R Z1893 u5 5),Z5665,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R Z2850 u63 63),(R Z6764 u77 77),(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z3837,(R Z7298 u77 77),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 Z343 7),(R u69 Z4344 69),(R (R Z7553 u101 101) u108 108),(R u7 Z343 7)⟩,⟨Z1391,Z5308,Z1391,Z1391⟩,⟨Z2233,(R Z5829 u120 120),Z2233,Z2233⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6871 u101 101),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z584,(R u69 Z4696 69),Z7741,Z584⟩,⟨Z1574,Z5438,Z1574,Z1574⟩,⟨Z2461,Z6202,Z2461,Z2461⟩,⟨Z3521,(R (R Z6981 u70 70) u85 85),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z823 1),Z4847,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z5588,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨Z2665,Z6622,Z2665,Z2665⟩,⟨Z3712,Z7128,Z3712,Z3712⟩⟩,⟨⟨(R (R Z1123 u70 70) u85 85),Z5015,(R (R Z1123 u70 70) u85 85),(R (R Z1123 u70 70) u85 85)⟩,⟨(R (R Z1974 u70 70) u101 101),Z5689,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨(R u57 Z2940 57),Z6784,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R u69 Z3984 69),(R (R Z7333 u77 77) u85 85),(R u69 Z3984 69),(R u69 Z3984 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u69 Z4072 69),(R (R Z7366 u77 77) u108 108),(R u1 Z15 1)⟩,⟨(R Z1205 u20 20),Z5202,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2053,(R Z5744 u120 120),Z2053,Z2053⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6814 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R u69 Z4440 69),(R Z7599 u101 101),(R (R Z488 u66 66) u73 73)⟩,⟨Z1424,Z5345,Z1424,Z1424⟩,⟨Z2256,Z5962,Z2256,Z2256⟩,⟨Z3378,(R Z6898 u70 70),Z3378,Z3378⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4772,(R (R Z7783 u101 101) u108 108),(R (R Z675 u30 30) u46 46)⟩,⟨Z1638,Z5486,Z1638,Z1638⟩,⟨(R u57 Z2516 57),(R Z6386 u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3575,(R (R (R Z7023 u70 70) u101 101) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u84 Z998 84),Z4876,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1834,(R Z5622 u120 120),Z1834,Z1834⟩,⟨Z2706,(R (R Z6719 u70 70) u85 85),Z2706,Z2706⟩,⟨Z3753,Z7191,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u69 Z4220 69),(R Z7470 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5245,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2115 121),(R Z5771 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),(R Z6835 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R u69 Z4532 69),(R Z7647 u85 85),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨Z1447,(R Z5379 u120 120),Z1447,Z1447⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6046 u70 70),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3428,(R (R Z6924 u70 70) u77 77),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z719 7),Z4797,(R Z7844 u108 108),(R u7 Z719 7)⟩,⟨Z1718,Z5522,Z1718,Z1718⟩,⟨Z2607,(R Z6454 u85 85),Z2607,Z2607⟩,⟨Z3633,(R Z7059 u77 77),Z3633,Z3633⟩⟩,⟨⟨(R u84 Z1014 84),(R Z4934 u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1860,(R Z5644 u120 120),Z1860,Z1860⟩,⟨(R (R (R Z2771 u85 85) u101 101) u125 125),(R Z6744 u108 108),(R (R (R Z2771 u85 85) u101 101) u125 125),(R (R (R Z2771 u85 85) u101 101) u125 125)⟩,⟨Z3800,(R Z7244 u108 108),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),(R u69 Z4284 69),(R Z7518 u108 108),(R Z271 u5 5)⟩,⟨Z1364,Z5283,Z1364,Z1364⟩,⟨(R Z2188 u108 108),(R Z5804 u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3207 126),(R Z6857 u101 101),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z564,(R u69 Z4628 69),(R Z7699 u101 101),Z564⟩,⟨(R u126 Z1539 126),(R Z5412 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2401,Z6126,Z2401,Z2401⟩,⟨Z3471,(R (R Z6955 u70 70) u108 108),Z3471,Z3471⟩⟩,⟨⟨Z784,Z4831,Z784,Z784⟩,⟨(R (R Z1762 u66 66) u97 97),Z5557,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2646,Z6542,Z2646,Z2646⟩,⟨Z3671,Z7086,Z3671,Z3671⟩⟩,⟨⟨(R Z1046 u5 5),Z4979,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1924,Z5670,Z1924,Z1924⟩,⟨(R u64 Z2883 64),(R Z6768 u77 77),(R u64 Z2883 64),(R u64 Z2883 64)⟩,⟨Z3854,(R (R Z7308 u77 77) u85 85),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z398 1),(R u69 Z4364 69),(R Z7568 u85 85),(R u1 Z398 1)⟩,⟨Z1395,Z5316,Z1395,Z1395⟩,⟨(R Z2239 u108 108),Z5838,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3319,(R Z6879 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z594 u108 108),(R u69 Z4716 69),Z7746,(R Z594 u108 108)⟩,⟨Z1580,Z5444,Z1580,Z1580⟩,⟨Z2472,(R Z6254 u77 77),Z2472,Z2472⟩,⟨Z3530,(R (R Z6988 u70 70) u108 108),Z3530,Z3530⟩⟩,⟨⟨Z884,(R Z4856 u120 120),Z884,Z884⟩,⟨Z1818,Z5592,Z1818,Z1818⟩,⟨Z2669,Z6646,Z2669,Z2669⟩,⟨Z3718,Z7135,Z3718,Z3718⟩⟩,⟨⟨(R (R Z1127 u70 70) u85 85),Z5023,(R (R Z1127 u70 70) u85 85),(R (R Z1127 u70 70) u85 85)⟩,⟨(R u7 Z1984 7),(R Z5695 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),(R Z6794 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R u69 Z4000 69),(R (R (R Z7339 u77 77) u85 85) u108 108),(R u69 Z4000 69),(R u69 Z4000 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u69 Z4096 69),(R (R Z7383 u77 77) u101 101),(R u1 Z36 1)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u120 120),Z5214,(R (R (R Z1232 u72 72) u87 87) u120 120),(R (R (R Z1232 u72 72) u87 87) u120 120)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5753,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u57 Z3022 57),(R Z6819 u85 85),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z493,(R u69 Z4452 69),(R Z7623 u108 108),Z493⟩,⟨(R u84 Z1428 84),(R Z5349 u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2260,Z5986,Z2260,Z2260⟩,⟨Z3385,(R Z6903 u70 70),Z3385,Z3385⟩⟩,⟨⟨Z690,Z4776,(R Z7799 u108 108),Z690⟩,⟨Z1646,Z5494,Z1646,Z1646⟩,⟨(R u121 Z2544 121),(R Z6402 u85 85),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3591,Z7038,Z3591,Z3591⟩⟩,⟨⟨(R u84 Z1002 84),(R Z4886 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1838,Z5627,Z1838,Z1838⟩,⟨(R Z2713 u120 120),(R Z6723 u70 70),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3760,(R Z7198 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u69 Z4236 69),Z7492,(R Z164 u20 20)⟩,⟨Z1322,(R Z5255 u120 120),Z1322,Z1322⟩,⟨Z2151,Z5777,Z2151,Z2151⟩,⟨(R u64 Z3088 64),Z6841,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z549,(R u69 Z4556 69),(R Z7665 u85 85),Z549⟩,⟨(R (R Z1469 u30 30) u61 61),Z5385,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2346 u77 77) u101 101) u125 125),(R Z6062 u70 70),(R (R (R Z2346 u77 77) u101 101) u125 125),(R (R (R Z2346 u77 77) u101 101) u125 125)⟩,⟨Z3443,(R Z6932 u70 70),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z725 7),Z4807,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,Z5526,Z1729,Z1729⟩,⟨Z2612,(R Z6482 u85 85),Z2612,Z2612⟩,⟨Z3644,(R Z7067 u77 77),Z3644,Z3644⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4949 u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1868 u108 108),(R Z5650 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u126 Z2815 126),Z6751,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3808,Z7258,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 Z335 7),(R u69 Z4300 69),Z7523,(R u7 Z335 7)⟩,⟨Z1372,Z5296,Z1372,Z1372⟩,⟨Z2198,(R Z5811 u120 120),Z2198,Z2198⟩,⟨(R u127 Z3257 127),(R Z6863 u101 101),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z572,(R u69 Z4644 69),(R (R Z7719 u101 101) u108 108),Z572⟩,⟨(R u126 Z1545 126),(R Z5428 u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2427 u63 63),Z6142,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3498,(R Z6962 u70 70),Z3498,Z3498⟩⟩,⟨⟨Z803,Z4836,Z803,Z803⟩,⟨Z1773,(R Z5569 u120 120),Z1773,Z1773⟩,⟨Z2655,Z6558,Z2655,Z2655⟩,⟨Z3690,(R Z7103 u108 108),Z3690,Z3690⟩⟩,⟨⟨Z1079,Z4984,Z1079,Z1079⟩,⟨Z1937,Z5676,Z1937,Z1937⟩,⟨(R u64 Z2887 64),(R (R Z6773 u77 77) u101 101),(R u64 Z2887 64),(R u64 Z2887 64)⟩,⟨Z3862,(R (R Z7316 u77 77) u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z453,(R u69 Z4384 69),(R Z7577 u85 85),Z453⟩,⟨Z1401,Z5320,Z1401,Z1401⟩,⟨Z2244,(R Z5847 u120 120),Z2244,Z2244⟩,⟨Z3335,(R Z6886 u70 70),Z3335,Z3335⟩⟩,⟨⟨(R Z598 u108 108),Z4738,(R Z7754 u101 101),(R Z598 u108 108)⟩,⟨(R (R Z1600 u79 79) u87 87),(R Z5461 u120 120),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨Z2482,Z6306,Z2482,Z2482⟩,⟨Z3546,(R Z6993 u70 70),Z3546,Z3546⟩⟩,⟨⟨(R u84 Z903 84),Z4861,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1822,Z5596,Z1822,Z1822⟩,⟨Z2677,Z6682,Z2677,Z2677⟩,⟨Z3727,(R Z7158 u101 101),Z3727,Z3727⟩⟩,⟨⟨(R u7 Z1137 7),Z5027,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),(R Z5702 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),Z6799,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R u69 Z4016 69),(R Z7344 u77 77),(R u69 Z4016 69),(R u69 Z4016 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u69 Z4116 69),(R Z7407 u108 108),(R u1 Z40 1)⟩,⟨(R u57 Z1248 57),Z5233,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5757,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z6825 u85 85) u108 108),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z514,(R u69 Z4476 69),(R Z7634 u85 85),Z514⟩,⟨Z1432,Z5356,Z1432,Z1432⟩,⟨Z2266,Z6002,Z2266,Z2266⟩,⟨Z3408,(R (R Z6913 u70 70) u108 108),Z3408,Z3408⟩⟩,⟨⟨(R (R Z702 u70 70) u77 77),(R Z4781 u120 120),Z7810,(R (R Z702 u70 70) u77 77)⟩,⟨(R Z1656 u128 128),Z5501,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2570,Z6418,Z2570,Z2570⟩,⟨Z3596,Z7046,Z3596,Z3596⟩⟩,⟨⟨(R u84 Z1006 84),Z4894,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1845,Z5632,Z1845,Z1845⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6728 u70 70),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3778,(R Z7211 u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u69 Z4248 69),(R Z7505 u85 85),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1340,Z5268,Z1340,Z1340⟩,⟨(R (R Z2162 u46 46) u58 58),Z5784,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3095 u58 58),Z6845,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z553,(R (R u69 Z4580 69) u120 120),(R (R Z7678 u85 85) u108 108),Z553⟩,⟨(R (R Z1496 u77 77) u125 125),Z5395,(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨(R u126 Z2382 126),(R Z6082 u70 70),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3449,(R Z6939 u70 70),Z3449,Z3449⟩⟩,⟨⟨Z770,Z4817,Z770,Z770⟩,⟨Z1737,Z5530,Z1737,Z1737⟩,⟨Z2620,Z6502,Z2620,Z2620⟩,⟨Z3651,Z7072,Z3651,Z3651⟩⟩,⟨⟨(R u84 Z1022 84),Z4956,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1874,(R Z5660 u120 120),Z1874,Z1874⟩,⟨Z2825,Z6755,Z2825,Z2825⟩,⟨Z3829,(R Z7293 u77 77),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 Z339 7),(R u69 Z4320 69),Z7539,(R u7 Z339 7)⟩,⟨Z1384,Z5303,Z1384,Z1384⟩,⟨Z2213,(R Z5820 u120 120),Z2213,Z2213⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6867,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z577,(R u69 Z4668 69),Z7734,Z577⟩,⟨Z1554,Z5433,Z1554,Z1554⟩,⟨(R u127 Z2439 127),Z6166,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3505,(R (R Z6975 u70 70) u85 85),Z3505,Z3505⟩⟩,⟨⟨(R (R Z809 u72 72) u79 79),Z4842,(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨Z1789,(R Z5578 u120 120),Z1789,Z1789⟩,⟨Z2661,Z6594,Z2661,Z2661⟩,⟨Z3696,(R Z7111 u85 85),Z3696,Z3696⟩⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z4999 u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1961,Z5681,Z1961,Z1961⟩,⟨Z2897,Z6780,Z2897,Z2897⟩,⟨Z3875,(R Z7323 u77 77),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z459,(R u69 Z4400 69),Z7590,Z459⟩,⟨Z1410,Z5325,Z1410,Z1410⟩,⟨Z2248,Z5855,Z2248,Z2248⟩,⟨Z3353,(R Z6890 u70 70),Z3353,Z3353⟩⟩,⟨⟨(R Z620 u5 5),Z4743,Z7761,(R Z620 u5 5)⟩,⟨(R u64 Z1616 64),Z5467,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6342,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3563,(R (R Z6997 u70 70) u108 108),Z3563,Z3563⟩⟩,⟨⟨Z917,Z4866,Z917,Z917⟩,⟨Z1826,Z5608,Z1826,Z1826⟩,⟨(R Z2689 u20 20),(R Z6698 u108 108),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3733,(R (R Z7176 u77 77) u85 85),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z1145 7),Z5040,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z5715,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),(R Z6806 u85 85),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R u69 Z4028 69),(R Z7354 u77 77),(R u69 Z4028 69),(R u69 Z4028 69)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u69 Z4060 69),(R Z7360 u77 77),(R u1 Z7 1)⟩,⟨Z1196,(R Z5054 u120 120),Z1196,Z1196⟩,⟨Z2044,Z5736,Z2044,Z2044⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6811,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z482,(R u69 Z4424 69),Z7595,Z482⟩,⟨Z1421,Z5342,Z1421,Z1421⟩,⟨Z2253,(R Z5869 u120 120),Z2253,Z2253⟩,⟨Z3373,(R (R Z6895 u70 70) u101 101),Z3373,Z3373⟩⟩,⟨⟨Z654,Z4768,Z7774,Z654⟩,⟨Z1634,(R Z5478 u120 120),Z1634,Z1634⟩,⟨Z2507,Z6370,Z2507,Z2507⟩,⟨Z3570,(R Z7014 u70 70),Z3570,Z3570⟩⟩,⟨⟨(R u84 Z952 84),Z4872,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1831,(R Z5614 u120 120),Z1831,Z1831⟩,⟨Z2700,(R Z6716 u70 70),Z2700,Z2700⟩,⟨Z3741,(R Z7186 u77 77),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u69 Z4208 69),(R Z7449 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1288,Z5242,Z1288,Z1288⟩,⟨(R u57 Z2100 57),Z5766,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6831,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),(R (R u69 Z4504 69) u120 120),(R Z7642 u85 85),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨Z1439,Z5373,Z1439,Z1439⟩,⟨(R (R Z2316 u46 46) u61 61),Z6022,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3424,(R (R Z6921 u70 70) u77 77),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z713 7),Z4790,Z7825,(R u7 Z713 7)⟩,⟨(R u1 Z1669 1),Z5513,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6442,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3613,(R (R Z7056 u77 77) u85 85),Z3613,Z3613⟩⟩,⟨⟨(R u84 Z1011 84),(R Z4901 u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1854,Z5638,Z1854,Z1854⟩,⟨(R (R Z2767 u85 85) u125 125),Z6735,(R (R Z2767 u85 85) u125 125),(R (R Z2767 u85 85) u125 125)⟩,⟨Z3786,(R (R Z7232 u85 85) u101 101),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),(R u69 Z4272 69),Z7512,(R Z268 u5 5)⟩,⟨Z1349,Z5279,Z1349,Z1349⟩,⟨(R Z2185 u108 108),Z5798,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3204 126),Z6851,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z560,(R (R u69 Z4612 69) u120 120),Z7692,Z560⟩,⟨(R u126 Z1533 126),Z5406,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2391 126),Z6114,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3458,(R Z6950 u70 70),Z3458,Z3458⟩⟩,⟨⟨Z780,Z4828,Z780,Z780⟩,⟨(R Z1759 u97 97),(R Z5548 u120 120),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2634,Z6530,Z2634,Z2634⟩,⟨Z3663,(R Z7078 u108 108),Z3663,Z3663⟩⟩,⟨⟨Z1038,Z4970,Z1038,Z1038⟩,⟨(R Z1894 u5 5),Z5666,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R Z2851 u63 63),(R Z6765 u77 77),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3839,(R Z7300 u77 77),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 Z344 7),(R u69 Z4348 69),(R Z7562 u108 108),(R u7 Z344 7)⟩,⟨Z1392,(R Z5310 u120 120),Z1392,Z1392⟩,⟨(R Z2236 u108 108),(R Z5832 u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6873 u101 101),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z586,(R (R u69 Z4700 69) u120 120),(R Z7742 u101 101),Z586⟩,⟨(R Z1577 u63 63),Z5439,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u64 Z2462 64),(R Z6218 u108 108),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3522,(R Z6982 u70 70),Z3522,Z3522⟩⟩,⟨⟨Z864,Z4849,Z864,Z864⟩,⟨(R (R Z1815 u67 67) u97 97),Z5589,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2666,Z6626,Z2666,Z2666⟩,⟨Z3713,Z7130,Z3713,Z3713⟩⟩,⟨⟨(R Z1124 u85 85),(R Z5018 u120 120),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R (R Z1975 u70 70) u101 101),(R Z5690 u120 120),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨(R u57 Z2941 57),Z6786,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R u69 Z3988 69),(R (R Z7334 u77 77) u85 85),(R u69 Z3988 69),(R u69 Z3988 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u69 Z4076 69),(R Z7368 u77 77),(R u1 Z16 1)⟩,⟨(R Z1207 u20 20),(R Z5205 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2054,(R Z5747 u120 120),Z2054,Z2054⟩,⟨Z3018,Z6815,Z3018,Z3018⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4441,(R Z7601 u108 108),(R (R Z490 u66 66) u73 73)⟩,⟨(R u84 Z1425 84),Z5346,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2257,Z5970,Z2257,Z2257⟩,⟨Z3380,(R Z6899 u70 70),Z3380,Z3380⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4773,(R Z7787 u108 108),(R (R Z676 u30 30) u46 46)⟩,⟨Z1640,Z5489,Z1640,Z1640⟩,⟨(R u57 Z2518 57),Z6390,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3585,(R (R Z7032 u70 70) u108 108),Z3585,Z3585⟩⟩,⟨⟨(R u84 Z999 84),(R Z4880 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1835,Z5623,Z1835,Z1835⟩,⟨(R u84 Z2707 84),(R Z6720 u70 70),(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3754,Z7192,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z141,(R u69 Z4224 69),(R Z7484 u108 108),Z141⟩,⟨(R Z1312 u58 58),Z5248,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2121 121),Z5772,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3060 121),Z6836,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z546,(R u69 Z4540 69),(R (R Z7648 u85 85) u108 108),Z546⟩,⟨Z1459,Z5380,Z1459,Z1459⟩,⟨(R (R Z2342 u101 101) u125 125),(R Z6050 u70 70),(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,⟨Z3430,(R (R Z6925 u70 70) u77 77),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z720 7),Z4800,(R Z7845 u108 108),(R u7 Z720 7)⟩,⟨Z1723,Z5523,Z1723,Z1723⟩,⟨Z2608,(R Z6462 u85 85),Z2608,Z2608⟩,⟨Z3635,(R Z7061 u77 77),Z3635,Z3635⟩⟩,⟨⟨(R u84 Z1015 84),Z4935,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1863,Z5645,Z1863,Z1863⟩,⟨(R u126 Z2803 126),(R Z6748 u77 77),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3801,Z7248,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),(R u69 Z4288 69),Z7520,(R u7 Z314 7)⟩,⟨Z1365,(R Z5289 u120 120),Z1365,Z1365⟩,⟨Z2189,Z5805,Z2189,Z2189⟩,⟨(R u126 Z3208 126),Z6858,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z565,(R u69 Z4632 69),Z7705,Z565⟩,⟨(R u126 Z1541 126),Z5413,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2402,Z6130,Z2402,Z2402⟩,⟨Z3472,(R Z6957 u70 70),Z3472,Z3472⟩⟩,⟨⟨Z796,Z4832,Z796,Z796⟩,⟨(R (R Z1763 u66 66) u97 97),Z5559,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2647,(R Z6546 u101 101),Z2647,Z2647⟩,⟨Z3675,(R Z7091 u108 108),Z3675,Z3675⟩⟩,⟨⟨(R Z1049 u5 5),Z4981,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z1925,Z5672,Z1925,Z1925⟩,⟨Z2884,(R Z6769 u77 77),Z2884,Z2884⟩,⟨Z3858,(R Z7309 u77 77),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z410,(R u69 Z4372 69),(R Z7569 u85 85),Z410⟩,⟨Z1397,Z5317,Z1397,Z1397⟩,⟨(R Z2240 u108 108),(R Z5840 u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3321,(R Z6880 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z595 u108 108),(R (R u69 Z4724 69) u120 120),Z7749,(R Z595 u108 108)⟩,⟨(R u127 Z1583 127),Z5447,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u64 Z2473 64),(R Z6286 u77 77),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3531,(R Z6990 u70 70),Z3531,Z3531⟩⟩,⟨⟨(R Z885 u20 20),Z4857,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1819,Z5593,Z1819,Z1819⟩,⟨Z2671,Z6650,Z2671,Z2671⟩,⟨Z3719,Z7136,Z3719,Z3719⟩⟩,⟨⟨(R Z1128 u70 70),Z5024,(R Z1128 u70 70),(R Z1128 u70 70)⟩,⟨(R u7 Z1986 7),Z5696,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6795,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R u69 Z4004 69),(R (R Z7341 u77 77) u85 85),(R u69 Z4004 69),(R u69 Z4004 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u69 Z4100 69),(R (R (R Z7384 u77 77) u101 101) u108 108),(R u1 Z37 1)⟩,⟨Z1235,Z5216,Z1235,Z1235⟩,⟨(R (R Z2078 u72 72) u103 103),Z5754,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u57 Z3032 57),(R Z6820 u85 85),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z496,(R u69 Z4456 69),(R Z7628 u108 108),Z496⟩,⟨(R u84 Z1429 84),Z5350,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2261,Z5990,Z2261,Z2261⟩,⟨Z3386,(R (R Z6905 u70 70) u85 85),Z3386,Z3386⟩⟩,⟨⟨(R (R Z699 u70 70) u77 77),Z4778,Z7801,(R (R Z699 u70 70) u77 77)⟩,⟨Z1649,(R Z5496 u120 120),Z1649,Z1649⟩,⟨(R (R Z2556 u81 81) u97 97),Z6406,(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,⟨Z3593,(R Z7041 u85 85),Z3593,Z3593⟩⟩,⟨⟨(R u84 Z1003 84),Z4887,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1839,Z5628,Z1839,Z1839⟩,⟨Z2719,(R Z6724 u70 70),Z2719,Z2719⟩,⟨Z3763,(R Z7203 u85 85),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R u69 Z4240 69),(R Z7501 u85 85),(R Z165 u20 20)⟩,⟨Z1328,Z5256,Z1328,Z1328⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5780 u120 120),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 Z3089 64),(R Z6842 u101 101),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z550,(R u69 Z4564 69),(R Z7671 u85 85),Z550⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5387 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2347 u77 77) u101 101) u125 125),(R Z6066 u70 70),(R (R (R Z2347 u77 77) u101 101) u125 125),(R (R (R Z2347 u77 77) u101 101) u125 125)⟩,⟨Z3445,(R (R Z6934 u70 70) u85 85),Z3445,Z3445⟩⟩,⟨⟨Z758,(R Z4810 u120 120),Z758,Z758⟩,⟨Z1731,Z5527,Z1731,Z1731⟩,⟨Z2613,(R Z6486 u85 85),Z2613,Z2613⟩,⟨Z3645,Z7068,Z3645,Z3645⟩⟩,⟨⟨(R u84 Z1019 84),Z4950,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1869 u108 108),Z5655,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u126 Z2816 126),(R Z6752 u85 85),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3821,(R Z7261 u108 108),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R u69 Z4304 69) u120 120),Z7526,(R u7 Z336 7)⟩,⟨Z1373,Z5298,Z1373,Z1373⟩,⟨Z2207,Z5812,Z2207,Z2207⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6864,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z573,(R u69 Z4652 69),(R Z7723 u108 108),Z573⟩,⟨(R u126 Z1546 126),Z5429,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2428,Z6150,Z2428,Z2428⟩,⟨Z3500,(R (R Z6971 u70 70) u85 85),Z3500,Z3500⟩⟩,⟨⟨(R (R Z805 u72 72) u79 79),Z4838,(R (R Z805 u72 72) u79 79),(R (R Z805 u72 72) u79 79)⟩,⟨Z1779,Z5570,Z1779,Z1779⟩,⟨Z2658,Z6562,Z2658,Z2658⟩,⟨Z3691,(R Z7107 u85 85),Z3691,Z3691⟩⟩,⟨⟨Z1082,Z4986,Z1082,Z1082⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5677 u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2888,(R (R Z6775 u77 77) u108 108),Z2888,Z2888⟩,⟨Z3864,(R Z7318 u77 77),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z456,(R u69 Z4388 69),Z7578,Z456⟩,⟨Z1404,Z5321,Z1404,Z1404⟩,⟨Z2245,Z5848,Z2245,Z2245⟩,⟨Z3341,(R Z6887 u70 70),Z3341,Z3341⟩⟩,⟨⟨Z609,Z4739,(R (R Z7755 u101 101) u108 108),Z609⟩,⟨Z1606,Z5462,Z1606,Z1606⟩,⟨Z2484,Z6310,Z2484,Z2484⟩,⟨Z3547,(R Z6994 u70 70),Z3547,Z3547⟩⟩,⟨⟨(R u84 Z905 84),Z4862,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1823,Z5601,Z1823,Z1823⟩,⟨Z2678,Z6686,Z2678,Z2678⟩,⟨Z3729,(R Z7163 u108 108),Z3729,Z3729⟩⟩,⟨⟨(R u7 Z1139 7),Z5029,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z5703,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),(R Z6802 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R u69 Z4020 69),(R Z7346 u77 77),(R u69 Z4020 69),(R u69 Z4020 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u69 Z4192 69),Z7413,(R u1 Z41 1)⟩,⟨(R u121 Z1265 121),Z5235,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2083,(R Z5758 u120 120),Z2083,Z2083⟩,⟨(R u121 Z3046 121),(R Z6826 u85 85),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z515,(R u69 Z4480 69),(R Z7636 u85 85),Z515⟩,⟨(R u84 Z1434 84),(R Z5360 u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2267,(R Z6006 u101 101),Z2267,Z2267⟩,⟨Z3412,(R (R Z6917 u70 70) u77 77),Z3412,Z3412⟩⟩,⟨⟨(R (R Z703 u70 70) u77 77),Z4782,(R Z7813 u108 108),(R (R Z703 u70 70) u77 77)⟩,⟨(R Z1657 u128 128),(R Z5503 u120 120),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2576,Z6422,Z2576,Z2576⟩,⟨Z3606,(R Z7047 u101 101),Z3606,Z3606⟩⟩,⟨⟨(R u84 Z1007 84),(R Z4895 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1847,Z5633,Z1847,Z1847⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6730 u70 70),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3780,Z7217,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z261,(R u69 Z4256 69),(R (R Z7506 u85 85) u101 101),Z261⟩,⟨Z1341,Z5271,Z1341,Z1341⟩,⟨Z2167,(R Z5786 u120 120),Z2167,Z2167⟩,⟨(R (R Z3118 u108 108) u128 128),Z6846,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨Z554,(R u69 Z4584 69),(R (R Z7683 u85 85) u108 108),Z554⟩,⟨(R (R (R Z1497 u77 77) u85 85) u125 125),(R Z5400 u120 120),(R (R (R Z1497 u77 77) u85 85) u125 125),(R (R (R Z1497 u77 77) u85 85) u125 125)⟩,⟨(R u126 Z2384 126),(R (R Z6086 u70 70) u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3451,(R (R Z6940 u70 70) u101 101),Z3451,Z3451⟩⟩,⟨⟨Z773,Z4819,Z773,Z773⟩,⟨Z1749,(R Z5539 u120 120),Z1749,Z1749⟩,⟨Z2623,Z6506,Z2623,Z2623⟩,⟨Z3653,Z7073,Z3653,Z3653⟩⟩,⟨⟨Z1024,Z4957,Z1024,Z1024⟩,⟨Z1876,Z5661,Z1876,Z1876⟩,⟨Z2826,Z6757,Z2826,Z2826⟩,⟨Z3830,(R (R Z7295 u77 77) u85 85),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 Z340 7),(R u69 Z4328 69),(R Z7542 u108 108),(R u7 Z340 7)⟩,⟨Z1388,(R Z5304 u120 120),Z1388,Z1388⟩,⟨Z2215,Z5821,Z2215,Z2215⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6868,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z578,(R u69 Z4676 69),Z7736,Z578⟩,⟨Z1559,Z5434,Z1559,Z1559⟩,⟨(R (R Z2449 u79 79) u103 103),Z6178,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3506,(R (R (R Z6976 u70 70) u85 85) u101 101),Z3506,Z3506⟩⟩,⟨⟨(R Z810 u72 72),Z4843,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1790,Z5582,Z1790,Z1790⟩,⟨Z2662,Z6602,Z2662,Z2662⟩,⟨Z3707,Z7118,Z3707,Z3707⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5000,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1962,(R Z5684 u120 120),Z1962,Z1962⟩,⟨(R u64 Z2898 64),(R Z6781 u85 85),(R u64 Z2898 64),(R u64 Z2898 64)⟩,⟨Z3881,(R (R Z7326 u77 77) u101 101),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z462,(R u69 Z4404 69),(R Z7591 u101 101),Z462⟩,⟨Z1413,(R Z5337 u120 120),Z1413,Z1413⟩,⟨Z2249,(R Z5857 u120 120),Z2249,Z2249⟩,⟨Z3355,(R Z6891 u70 70),Z3355,Z3355⟩⟩,⟨⟨(R Z621 u5 5),Z4745,Z7762,(R Z621 u5 5)⟩,⟨Z1623,(R Z5470 u120 120),Z1623,Z1623⟩,⟨(R (R Z2503 u108 108) u128 128),Z6350,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3564,(R Z6999 u70 70),Z3564,Z3564⟩⟩,⟨⟨(R Z938 u20 20),Z4868,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1827,Z5609,Z1827,Z1827⟩,⟨(R Z2691 u20 20),Z6702,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3735,(R Z7178 u77 77),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z1146 7),(R Z5044 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,Z5723,Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z6807,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R u69 Z4036 69),(R Z7355 u77 77),(R u69 Z4036 69),(R u69 Z4036 69)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32592 ok32592)
