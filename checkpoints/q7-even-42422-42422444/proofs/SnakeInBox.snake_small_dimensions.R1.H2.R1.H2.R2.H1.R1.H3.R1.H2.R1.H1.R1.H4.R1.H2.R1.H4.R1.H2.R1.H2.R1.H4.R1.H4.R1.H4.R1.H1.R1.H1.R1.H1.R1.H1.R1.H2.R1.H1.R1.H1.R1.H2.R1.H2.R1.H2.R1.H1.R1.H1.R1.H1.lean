import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s36383 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 138004279394374) (lf 90117)) (node (lf 1026915284114751620) (lf 864774695634255896) (lf 1044931877553094704) (lf 1026915284114751620)) (node (lf 12249124497688531386380) (lf 1144008871808679980) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2023669) (lf 123151745499222) (lf 2023669) (lf 2023669))) (node (node (lf 106507) (lf 12483387450) (lf 7674701293364533772296) (lf 106507)) (node (lf 106114751783085) (lf 9150503880653881835548) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308434414017740820) (lf 1008908577555300406) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105533) (lf 1130496974085505032) (lf 2105533) (lf 2105533))) (node (node (lf 1220629) (lf 102258474139659) (lf 8191264172823892541452) (lf 1220629)) (node (lf 69823350956091) (lf 123157785346106) (lf 69823350956091) (lf 69823350956091)) (node (lf 794719) (lf 9150449853951027707962) (lf 794719) (lf 794719)) (node (lf 3162391) (lf 1130488178931875862) (lf 3162391) (lf 3162391))) (node (node (lf 1286173) (lf 123154362794070) (lf 8191120065332397817882) (lf 1286173)) (node (lf 125907571875973) (lf 136354877866086) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835916005) (lf 1117002666804412488) (lf 136904835916005) (lf 136904835916005)) (node (lf 3547567) (lf 1130525563401519142) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138823) (lf 10201653272) (lf 7453115184498247565320) (lf 1138823)) (node (lf 10994736873683535806474) (lf 1026904284635775000) (lf 999913478834339920) (lf 10994736873683535806474)) (node (lf 8117504253868195217548) (lf 918844280247222324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 991349) (lf 1144050653250650198) (lf 991349) (lf 991349))) (node (node (lf 112710479126669) (lf 868363) (lf 6051198665889813790732) (lf 112710479126669)) (node (lf 1387172460461703204) (lf 1035913683316555804) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510272537) (lf 1144019866924613686) (lf 6510272537) (lf 6510272537)) (node (lf 140204310257855) (lf 1103503963624030216) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 47832447000599) (lf 900822184887795723) (lf 747678906701889556) (lf 47832447000599)) (node (lf 1144019871287689374) (lf 139650862661696) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7181459491) (lf 1035930175722438714) (lf 7181459491) (lf 7181459491)) (node (lf 3244321) (lf 1130525562327777302) (lf 3244321) (lf 3244321))) (node (node (lf 990895282651824268) (lf 139646433181707) (lf 936849888569327652) (lf 990895282651824268)) (node (lf 44535120453701) (lf 94563637575724) (lf 44535120453701) (lf 44535120453701)) (node (lf 58830516477995) (lf 9150620998433449492552) (lf 58830516477995) (lf 58830516477995)) (node (lf 3178833) (lf 134702523875376) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409392645) (lf 1143997877296545816) (lf 7231817306008113594376) (lf 1409392645)) (node (lf 26941055082509) (lf 126454307012636) (lf 999913472794427462) (lf 26941055082509)) (node (lf 14966989007) (lf 125351037141044) (lf 14966989007) (lf 14966989007)) (node (lf 7986667575) (lf 9150621013826612281444) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433739) (lf 94567060373548) (lf 6125012663782550487052) (lf 1433739)) (node (lf 136352328261784) (lf 11543593004) (lf 136352328261784) (lf 136352328261784)) (node (lf 12691900407449651839000) (lf 7114227766) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3219847) (lf 138001058463756) (lf 3219847) (lf 3219847))) (node (node (lf 204823) (lf 105559156588555) (lf 693636810684973078) (lf 204823)) (node (lf 1153027620231119024) (lf 139651667968076) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130307766132901) (lf 1008911876090396736) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326251) (lf 1130494776941264932) (lf 3326251) (lf 3326251))) (node (node (lf 158336117375000) (lf 139646433312779) (lf 999900283486847014) (lf 158336117375000)) (node (lf 7047094345) (lf 900814490588217388) (lf 7047094345) (lf 7047094345)) (node (lf 130307430383788) (lf 9150593979034708475980) (lf 130307430383788) (lf 130307430383788)) (node (lf 3539291) (lf 1103509463866605616) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122439) (lf 1008892084880637963) (lf 765686708141637640) (lf 1122439)) (node (lf 6936768500368374268044) (lf 1035913683047727132) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085524113) (lf 139646433181748) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056315) (lf 138001460928574) (lf 2056315) (lf 2056315))) (node (node (lf 1204243) (lf 3624304651) (lf 8191120057635816423436) (lf 1204243)) (node (lf 105015911211163) (lf 12482723894) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701911) (lf 1117015860944044086) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178765) (lf 1130496974890811412) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 1026932871938015243) (lf 8560172038198548529174) (lf 1269787)) (node (lf 1613893) (lf 15033172058) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 9150593972437638709312) (lf 6912794663) (lf 6912794663)) (node (lf 3408183) (lf 1103503965503078436) (lf 3408183) (lf 3408183))) (node (node (lf 15235080355) (lf 10201251864) (lf 8191210146121038413866) (lf 15235080355)) (node (lf 58829979607107) (lf 1008900880974135340) (lf 58829979607107) (lf 58829979607107)) (node (lf 663601) (lf 123151745499220) (lf 663601) (lf 663601)) (node (lf 3309935) (lf 1130517868430622782) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 155659) (lf 3441021) (lf 1130525565817438282) (lf 155659)) (node (lf 161635054706722) (lf 9371783742546483036184) (lf 104465953243198) (lf 161635054706722)) (node (lf 130306155323595) (lf 5637586996) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007219) (lf 136347495645270) (lf 2007219) (lf 2007219))) (node (node (lf 1155211) (lf 13422878792) (lf 8191237149027105013768) (lf 1155211)) (node (lf 97318457409680) (lf 1026906483659014172) (lf 97318457409680) (lf 97318457409680)) (node (lf 5839052823) (lf 1116994970222805046) (lf 5839052823) (lf 5839052823)) (node (lf 1941725) (lf 134702523547656) (lf 1941725) (lf 1941725))) (node (node (lf 46732801155093) (lf 9060401206) (lf 675621312663830548) (lf 46732801155093)) (node (lf 1432213955031851066) (lf 136351925076026) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 141302345490641) (lf 8486421110491804434490) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293463) (lf 1130496975025029142) (lf 3293463) (lf 3293463))) (node (node (lf 1279038238836817932) (lf 7114244107) (lf 999900282681540634) (lf 1279038238836817932)) (node (lf 8412634141899923931268) (lf 139654620758136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117020816129425608) (lf 109958277021768) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3342661) (lf 1130500274902138922) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204363) (lf 83572212269080) (lf 7231790284410349322248) (lf 1204363)) (node (lf 102815948431523) (lf 1143997876692271128) (lf 936853181466984510) (lf 102815948431523)) (node (lf 1695823) (lf 1008916274136809524) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 125351439925338) (lf 2040053) (lf 2040053))) (node (node (lf 112711552966797) (lf 16644137080) (lf 828743704692031500) (lf 112711552966797)) (node (lf 34638307680295) (lf 11543150636) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510256201) (lf 109958276907062) (lf 6510256201) (lf 6510256201)) (node (lf 1153061709118423230) (lf 666609718516678668) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1252047979033067543) (lf 1026922976333217803) (lf 7674638249566820237332) (lf 1252047979033067543)) (node (lf 1581121) (lf 125357748158536) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 1035930175990972474) (lf 15504007363) (lf 15504007363)) (node (lf 3227941) (lf 765696606900404250) (lf 3227941) (lf 3227941))) (node (node (lf 12819095703) (lf 123152416636939) (lf 936838887815823396) (lf 12819095703)) (node (lf 5436416071) (lf 1144008871808253996) (lf 5436416071) (lf 5436416071)) (node (lf 7315742821) (lf 1008918473160163404) (lf 7315742821) (lf 7315742821)) (node (lf 3391829) (lf 882802292242808880) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630683653) (lf 774704907143184412) (lf 828752500516749320) (lf 4630683653)) (node (lf 11068532859376786243596) (lf 774704903854850076) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750412361) (lf 139646433132596) (lf 53331750412361) (lf 53331750412361)) (node (lf 139654621749478) (lf 1117019159479009382) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1695879) (lf 94563771711499) (lf 7231817308207136849932) (lf 1695879)) (node (lf 34638576050203) (lf 12885426228) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 125351037157430) (lf 50033349713947) (lf 50033349713947)) (node (lf 3318163) (lf 137998105100300) (lf 3318163) (lf 3318163))) (node (node (lf 1677893641) (lf 1144019866924613643) (lf 7674584207470803320854) (lf 1677893641)) (node (lf 5033730115) (lf 15301640276) (lf 5033730115) (lf 5033730115)) (node (lf 9003056068993060733092) (lf 1144019866924777536) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178801) (lf 1130500274499485732) (lf 3178801) (lf 3178801))) (node (node (lf 2885984291) (lf 7526974227183351070744) (lf 8560145025396877279270) (lf 2885984291)) (node (lf 128107132035269) (lf 8412634126500250615852) (lf 128107132035269) (lf 128107132035269)) (node (lf 1040487) (lf 1035940071595622476) (lf 1040487) (lf 1040487)) (node (lf 3514795) (lf 16845832262) (lf 3514795) (lf 3514795)))) (node (node (node (lf 145137145552900) (lf 1116978478823964700) (lf 792708305905909768) (lf 145137145552900)) (node (lf 8707709974640019669132) (lf 7527109337371195686940) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229322190992) (lf 125351439925300) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007675) (lf 138003608412254) (lf 1007675) (lf 1007675))) (node (node (lf 1812127763) (lf 112155286732811) (lf 882806691430170636) (lf 1812127763)) (node (lf 9224227824150619963546) (lf 688182) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12913288357932668993614) (lf 126450951569462) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3293453) (lf 138001058529300) (lf 3293453) (lf 3293453))) (node (node (lf 10404224881745549475850) (lf 9060401236) (lf 8560199059796312801302) (lf 10404224881745549475850)) (node (lf 55530505183301) (lf 16643981402) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108013067185963174) (lf 1035933474525855808) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3391803) (lf 1103478676869480486) (lf 3391803) (lf 3391803))) (node (node (lf 1351717) (lf 10201415704) (lf 8560226092389193351210) (lf 1351717)) (node (lf 113813212455107) (lf 1008900880974168108) (lf 113813212455107) (lf 113813212455107)) (node (lf 958563) (lf 139646433181780) (lf 958563) (lf 958563)) (node (lf 3482023) (lf 134703328313412) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548883) (lf 3359103) (lf 1103509466014089296) (lf 548883)) (node (lf 95668720124038) (lf 8265042148516679974936) (lf 909834889216999492) (lf 95668720124038)) (node (lf 130305886871693) (lf 136347495350324) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023603) (lf 123152416637014) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 688139) (lf 999873890375745544) (lf 1155085)) (node (lf 1466419) (lf 85767947468828) (lf 1466419) (lf 1466419)) (node (lf 65427317907527) (lf 105558753935414) (lf 65427317907527) (lf 65427317907527)) (node (lf 2089087) (lf 1130511267736879112) (lf 2089087) (lf 2089087))) (node (node (lf 86321931657349) (lf 6040240139) (lf 6272586620770541846548) (lf 86321931657349)) (node (lf 106115691405471) (lf 12885590080) (lf 106115691405471) (lf 106115691405471)) (node (lf 140752589668560) (lf 1116994970223018042) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244315) (lf 138001058545686) (lf 3244315) (lf 3244315))) (node (node (lf 121506572230797) (lf 123154362794074) (lf 936833390257684506) (lf 121506572230797)) (node (lf 47834058006599) (lf 94563771777068) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355080093896) (lf 1144024264971337800) (lf 136355080093896) (lf 136355080093896)) (node (lf 3260743) (lf 1130511270018580522) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597587) (lf 900803497418096664) (lf 6493929528659879837704) (lf 1597587)) (node (lf 837765199746654346) (lf 10469425180) (lf 8560226103384309628990) (lf 837765199746654346)) (node (lf 663631) (lf 1008918473160097844) (lf 663631) (lf 663631)) (node (lf 8121147495) (lf 136347495776346) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046286980775231620) (lf 94567060111404) (lf 7453151215494289850380) (lf 7527046286980775231620)) (node (lf 65425170161687) (lf 109962706092076) (lf 65425170161687) (lf 65425170161687)) (node (lf 5704851481) (lf 1026932871938015286) (lf 5704851481) (lf 5704851481)) (node (lf 17249067201) (lf 1130485979237498892) (lf 17249067201) (lf 17249067201))) (node (node (lf 83573018345606) (lf 1144016568994218042) (lf 882786895523250196) (lf 83573018345606)) (node (lf 106115691389105) (lf 13690896460) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076773038304280644) (lf 900825484228100160) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227943) (lf 1130507970409906202) (lf 3227943) (lf 3227943))) (node (node (lf 4362313753) (lf 1144037459110920203) (lf 828759099599880230) (lf 4362313753)) (node (lf 4899528713) (lf 864785692092792876) (lf 4899528713) (lf 4899528713)) (node (lf 893005) (lf 1008918473160179788) (lf 893005) (lf 893005)) (node (lf 3178841) (lf 909823889604427824) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11074084997) (lf 864776894657298443) (lf 6494001586253917896712) (lf 11074084997)) (node (lf 95119232770189) (lf 85767544537116) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223433) (lf 7114244148) (lf 6510223433) (lf 6510223433)) (node (lf 141303956299961) (lf 137997837049864) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 7600842271574581133446) (lf 1008900883859898412) (lf 8191048000041778364428) (lf 7600842271574581133446)) (node (lf 11585104751532957843482) (lf 704564) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12765696388194831515674) (lf 123151745499190) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3547567) (lf 1130525561656688652) (lf 3547567) (lf 3547567))) (node (node (lf 101715094462601) (lf 1008916274136809483) (lf 7674638250666331865110) (lf 101715094462601)) (node (lf 5570650179) (lf 17046683732) (lf 5570650179) (lf 5570650179)) (node (lf 7047274595) (lf 105560230510656) (lf 7047274595) (lf 7047274595)) (node (lf 3309873) (lf 1103489671851704356) (lf 3309873) (lf 3309873))) (node (node (lf 3422904355) (lf 702645111867277336) (lf 7674755353052736733222) (lf 3422904355)) (node (lf 127557309112516) (lf 94563772039212) (lf 127557309112516) (lf 127557309112516)) (node (lf 7181492303) (lf 9372062994310682837068) (lf 7181492303) (lf 7181492303)) (node (lf 3457381) (lf 114361558327376) (lf 3457381) (lf 3457381)))) (node (node (node (lf 110511187370117) (lf 11543085067) (lf 8560081958509419560968) (lf 110511187370117)) (node (lf 12819243183) (lf 864776896402423836) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 139646433312820) (lf 6107603027) (lf 6107603027)) (node (lf 208915397509228) (lf 1130484879457419272) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 12013707411) (lf 6040223755) (lf 7453340366678639755276) (lf 12013707411)) (node (lf 12685107373) (lf 15301640246) (lf 12685107373) (lf 12685107373)) (node (lf 139653010940110) (lf 1144050653250650166) (lf 139653010940110) (lf 139653010940110)) (node (lf 3244303) (lf 1130514567077117972) (lf 3244303) (lf 3244303))) (node (node (lf 102815008792731) (lf 123154362794068) (lf 828753601236353050) (lf 102815008792731)) (node (lf 97926681079912863791333380) (lf 15033253984) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274597) (lf 9372062987713613070400) (lf 7047274597) (lf 7047274597)) (node (lf 3244351) (lf 1130507971215212582) (lf 3244351) (lf 3244351))) (node (node (lf 10773132750418740527108) (lf 774702704563159064) (lf 936849889374634032) (lf 10773132750418740527108)) (node (lf 112163810721930) (lf 1144008871808548908) (lf 112163810721930) (lf 112163810721930)) (node (lf 974899) (lf 1035953265466703956) (lf 974899) (lf 974899)) (node (lf 3252619) (lf 1130525565414785092) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 94567060045835) (lf 6051162634893771505672) (lf 1138821)) (node (lf 1035923583015338118) (lf 83569997938712) (lf 114361557975110) (lf 1035923583015338118)) (node (lf 130306155323533) (lf 1008911876090232884) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859795) (lf 1144039658134208598) (lf 1859795) (lf 1859795))) (node (node (lf 9887797121270128132100) (lf 15033524320) (lf 8560226073697495678984) (lf 9887797121270128132100)) (node (lf 3959873587) (lf 1035913683048022044) (lf 3959873587) (lf 3959873587)) (node (lf 8120885333) (lf 1026926274868150326) (lf 8120885333) (lf 8120885333)) (node (lf 8523604031) (lf 1130514566271811592) (lf 8523604031) (lf 8523604031))) (node (node (lf 83572884127876) (lf 123154631229494) (lf 693635711173345300) (lf 83572884127876)) (node (lf 140200551866543) (lf 125357211287616) (lf 140200551866543) (lf 140200551866543)) (node (lf 7181475939) (lf 1116994970223034426) (lf 7181475939) (lf 7181475939)) (node (lf 3473693) (lf 137998776188950) (lf 3473693) (lf 3473693))) (node (node (lf 990878240020267148) (lf 126450683035659) (lf 828759099465662500) (lf 990878240020267148)) (node (lf 12027736550504451858498) (lf 1116987273641361452) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 59930564976683) (lf 9371954905720602493000) (lf 59930564976683) (lf 59930564976683)) (node (lf 3342667) (lf 1130517867088445482) (lf 3342667) (lf 3342667)))) (node (node (node (lf 872488965) (lf 83572212580376) (lf 7674521149379438624776) (lf 872488965)) (node (lf 26941055131685) (lf 10469687324) (lf 1044942872669372484) (lf 26941055131685)) (node (lf 6375989319) (lf 1144026463994478644) (lf 6375989319) (lf 6375989319)) (node (lf 8523800663) (lf 1035951066711900256) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302673) (lf 837764092583575563) (lf 5682272791614206427148) (lf 1302673)) (node (lf 12886417560) (lf 11543461932) (lf 12886417560) (lf 12886417560)) (node (lf 8120967193) (lf 1144026463994478646) (lf 8120967193) (lf 8120967193)) (node (lf 1157564758855778496) (lf 1130494775330652172) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1677910037) (lf 918839882200645643) (lf 936830091722801172) (lf 1677910037)) (node (lf 869299194305118384) (lf 125358016593996) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 128108474425541) (lf 918839882871832640) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162411) (lf 909811795379175450) (lf 3162411) (lf 3162411))) (node (node (lf 158333969596440) (lf 1117019160754192486) (lf 882806693175001126) (lf 158333969596440)) (node (lf 44535120437257) (lf 9371810775139363586092) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315497005) (lf 1144026463994560588) (lf 7315497005) (lf 7315497005)) (node (lf 3391835) (lf 1103496269726875696) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221601413) (lf 85767678558219) (lf 7674593206973476683784) (lf 13221601413)) (node (lf 130304007577765) (lf 864776894657511452) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085573321) (lf 125351037190196) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445854497302812360888) (lf 137999850315814) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11879456905) (lf 94567328989228) (lf 7674593209172499939340) (lf 11879456905)) (node (lf 105016045559963) (lf 15435874356) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832738461) (lf 136347495645238) (lf 14832738461) (lf 14832738461)) (node (lf 3227913) (lf 1103472078591655956) (lf 3227913) (lf 3227913))) (node (node (lf 101165338640532) (lf 1144024264971190283) (lf 855766397270605846) (lf 101165338640532)) (node (lf 15235326147) (lf 15435874390) (lf 15235326147) (lf 15235326147)) (node (lf 6913024071) (lf 105560230543424) (lf 6913024071) (lf 6913024071)) (node (lf 3473717) (lf 1103492970386636836) (lf 3473717) (lf 3473717))) (node (node (lf 12013838499) (lf 102264782405656) (lf 7453277332776530870314) (lf 12013838499)) (node (lf 1663051) (lf 94565114216492) (lf 1663051) (lf 1663051)) (node (lf 893009) (lf 126450683002964) (lf 893009) (lf 893009)) (node (lf 3342697) (lf 1130511271360757822) (lf 3342697) (lf 3342697)))) (node (node (node (lf 900799099506311300) (lf 1105974) (lf 936849886690279432) (lf 900799099506311300)) (node (lf 855780697969082534) (lf 9150449837458353291292) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14161559698) (lf 918836583665713206) (lf 14161559698) (lf 14161559698)) (node (lf 2056381) (lf 1130488177992351752) (lf 2056381) (lf 2056381))) (node (node (lf 14161207443) (lf 126452897726516) (lf 8560172032700990390284) (lf 14161207443)) (node (lf 12684992669) (lf 17046683702) (lf 12684992669) (lf 12684992669)) (node (lf 1144037465621381278) (lf 864793389076840506) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178773) (lf 1130517865612050452) (lf 3178773) (lf 3178773))) (node (node (lf 711654513434574986) (lf 136348770959444) (lf 828755800259641370) (lf 711654513434574986)) (node (lf 125907571876035) (lf 15301689444) (lf 125907571876035) (lf 125907571876035)) (node (lf 7047258185) (lf 109957203263560) (lf 7047258185) (lf 7047258185)) (node (lf 3375425) (lf 137999849930790) (lf 3375425) (lf 3375425))) (node (node (lf 94569074278532) (lf 1026904284635496472) (lf 8191210149419573297200) (lf 94569074278532)) (node (lf 44535388921869) (lf 1026915280154820652) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 1144040757645852756) (lf 811091) (lf 811091)) (node (lf 3449251) (lf 134704133701702) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 936859781019861066) (lf 155653)) (node (lf 125355869642884) (lf 83568655515672) (lf 7674755358550294872112) (lf 125355869642884)) (node (lf 12249124496039062568972) (lf 9372062976718496792620) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056437) (lf 125351037190230) (lf 2056437) (lf 2056437))) (node (node (lf 221195) (lf 12886007872) (lf 882780298453483528) (lf 221195)) (node (lf 106114751766673) (lf 9371864809538799108124) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376054855) (lf 1026922976333217846) (lf 6376054855) (lf 6376054855)) (node (lf 2007277) (lf 1103478674856214536) (lf 2007277) (lf 2007277))) (node (node (lf 29139004465171) (lf 105557411676171) (lf 5682272796012252938260) (lf 29139004465171)) (node (lf 69823350956087) (lf 125356808634426) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510338129) (lf 9371810782835944980538) (lf 6510338129) (lf 6510338129)) (node (lf 3211543) (lf 1103472078725873686) (lf 3211543) (lf 3211543))) (node (node (lf 1946378261) (lf 123151745466379) (lf 7010555466210603302938) (lf 1946378261)) (node (lf 125907840311429) (lf 139653412798566) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608659657) (lf 1144024264971288648) (lf 128108608659657) (lf 128108608659657)) (node (lf 3178821) (lf 1103509463195516966) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204359) (lf 10200743947) (lf 5534689829625983565832) (lf 1204359)) (node (lf 10994736881380184383498) (lf 83569997955096) (lf 1044949475108126800) (lf 10994736881380184383498)) (node (lf 8707854109071898132620) (lf 109956800512052) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958565) (lf 123152416637018) (lf 958565) (lf 958565))) (node (node (lf 95118293049477) (lf 1138794) (lf 6124985642184786214924) (lf 95118293049477)) (node (lf 1387172460461703188) (lf 9371981903129110954012) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8120885321) (lf 918844280247222326) (lf 8120885321) (lf 8120885321)) (node (lf 1153061709118619870) (lf 1130525561388253192) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 47832446984211) (lf 918836583665713163) (lf 7674593213570546450452) (lf 47832446984211)) (node (lf 9371810785588751483038) (lf 112163608428616) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15504023779) (lf 102261695660090) (lf 15504023779) (lf 15504023779)) (node (lf 3277089) (lf 1103509462121775126) (lf 3277089) (lf 3277089))) (node (node (lf 10671579287) (lf 139647305891930) (lf 882795691616272420) (lf 10671579287)) (node (lf 4899528773) (lf 94563771793452) (lf 4899528773) (lf 4899528773)) (node (lf 109412288167125515646877738) (lf 9371981927318366765128) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3211601) (lf 101166881923120) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483134469) (lf 10470088732) (lf 693629114103578632) (lf 2483134469)) (node (lf 11068532859376786292772) (lf 10469851164) (lf 1044949469739221062) (lf 11068532859376786292772)) (node (lf 14966972619) (lf 126450682986548) (lf 14966972619) (lf 14966972619)) (node (lf 17114800375) (lf 1117018059967381604) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695883) (lf 94563637493771) (lf 6272586616372495335436) (lf 1695883)) (node (lf 1531963) (lf 136350985551916) (lf 1531963) (lf 1531963)) (node (lf 52232909905995) (lf 136347495596086) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227907) (lf 1130507969470382092) (lf 3227907) (lf 3227907))) (node (node (lf 1677910025) (lf 1008911876090232843) (lf 828752501456273430) (lf 1677910025)) (node (lf 1153027620096901296) (lf 704596) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 128108474179749) (lf 1026926274868314176) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440941) (lf 1130496975964553252) (lf 3440941) (lf 3440941))) (node (node (lf 1297089473536032792) (lf 139647305891946) (lf 1044936279760633894) (lf 1297089473536032792)) (node (lf 5436416009) (lf 9150485875051465343020) (lf 5436416009) (lf 5436416009)) (node (lf 876647) (lf 1026932872340865100) (lf 876647) (lf 876647)) (node (lf 3162463) (lf 138001461477438) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1237127) (lf 1008892087766876188) (lf 828759097586614280) (lf 1237127)) (node (lf 8707709976289488486564) (lf 1116978477548355612) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322191048) (lf 123152416636980) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1040507) (lf 16845283398) (lf 1040507) (lf 1040507))) (node (node (lf 1543675923) (lf 102258474123275) (lf 828759097855049740) (lf 1543675923)) (node (lf 102816351084699) (lf 12885426230) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451415) (lf 1144037459110920246) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 1103478675661520916) (lf 3195149) (lf 3195149))) (node (node (lf 32437539397651) (lf 112157300195339) (lf 909809593067552790) (lf 32437539397651)) (node (lf 42336097181763) (lf 15301640282) (lf 42336097181763) (lf 42336097181763)) (node (lf 135255501365474) (lf 9371954901322555981888) (lf 135255501365474) (lf 135255501365474)) (node (lf 3424567) (lf 1130525563267301412) (lf 3424567) (lf 3424567))) (node (node (lf 12013887651) (lf 123155503644696) (lf 882798990151155754) (lf 12013887651)) (node (lf 99740291179273090748661770) (lf 94565114232876) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315726385) (lf 125351037190228) (lf 7315726385) (lf 7315726385)) (node (lf 3408241) (lf 1130525565012131902) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 286731) (lf 3473789) (lf 1103509465611436106) (lf 286731)) (node (lf 161635054829607) (lf 9371810764144247308312) (lf 936853188446388286) (lf 161635054829607)) (node (lf 114912724082829) (lf 5771804724) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056439) (lf 139646433181782) (lf 2056439) (lf 2056439))) (node (node (lf 1269899) (lf 13691314252) (lf 8560172030501967134728) (lf 1269899)) (node (lf 864788446912544912) (lf 85769021194268) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641470535) (lf 1144016568389681206) (lf 52232641470535) (lf 52232641470535)) (node (lf 1941693) (lf 138001058430984) (lf 1941693) (lf 1941693))) (node (node (lf 46732801187861) (lf 5771804683) (lf 7674521155976508391444) (lf 46732801187861)) (node (lf 1432213955031851062) (lf 139650460008506) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 123709958095056) (lf 918836585679126586) (lf 123709958095056) (lf 123709958095056)) (node (lf 3326231) (lf 1103478675795738646) (lf 3326231) (lf 3326231))) (node (node (lf 86322065875085) (lf 9329000534) (lf 855768596293861402) (lf 86322065875085)) (node (lf 1026930679425286276) (lf 900814488306352172) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136355080093924) (lf 1117002666804428872) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162439) (lf 138001058709546) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 83572212285464) (lf 666607516339306504) (lf 1335435)) (node (lf 102816082649251) (lf 9150593950447406153752) (lf 999903577189695550) (lf 102816082649251)) (node (lf 5436465227) (lf 109958276907060) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 1144039658134208602) (lf 2007269) (lf 2007269))) (node (node (lf 6346382602072256233604) (lf 17046757502) (lf 7010429357724455305228) (lf 6346382602072256233604)) (node (lf 34638307680279) (lf 11543167020) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120967253) (lf 1144024264971190326) (lf 8120967253) (lf 8120967253)) (node (lf 1148555360443547838) (lf 1103463281961631756) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1252047979033059346) (lf 1035930177937129530) (lf 101165002440724) (lf 1252047979033059346)) (node (lf 4362592305) (lf 126457259802696) (lf 4362592305) (lf 4362592305)) (node (lf 15504007331) (lf 9371981919621785370682) (lf 15504007331) (lf 15504007331)) (node (lf 3309861) (lf 1130496975293464602) (lf 3309861) (lf 3309861))) (node (node (lf 14966579351) (lf 123154631311456) (lf 8560226089090658467876) (lf 14966579351)) (node (lf 57729796874311) (lf 7084387488397454164012) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742797) (lf 112157300260940) (lf 7315742797) (lf 7315742797)) (node (lf 3424597) (lf 1130511270421233712) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630814725) (lf 85765396856843) (lf 7231862342004387381256) (lf 4630814725)) (node (lf 97318390292645) (lf 774704904928591900) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 6040502324) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 1144040757645885542) (lf 2039929) (lf 2039929))) (node (node (lf 1433759) (lf 94567328825388) (lf 693631313126834188) (lf 1433759)) (node (lf 32439015923739) (lf 13422362676) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696389844703002698) (lf 7114244150) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3350935) (lf 1130514566540247052) (lf 3350935) (lf 3350935))) (node (node (lf 204809) (lf 109960223162440) (lf 828753600967917590) (lf 204809)) (node (lf 5033746499) (lf 15435874388) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 105559156768832) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211569) (lf 134702523777060) (lf 3211569) (lf 3211569))) (node (node (lf 2886000675) (lf 702645110390882328) (lf 882796791127900198) (lf 2886000675)) (node (lf 114912455598217) (lf 918828889097732140) (lf 114912455598217) (lf 114912455598217)) (node (lf 843855) (lf 9371981929517390020684) (lf 843855) (lf 843855)) (node (lf 3375461) (lf 138002266783818) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1188989885655097348) (lf 1144000075715018763) (lf 7453277314084833198088) (lf 1188989885655097348)) (node (lf 8707709976289488437388) (lf 837755298638151708) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322158224) (lf 1117018059967332404) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2089211) (lf 1103458883646619656) (lf 2089211) (lf 2089211))) (node (node (lf 5570256915) (lf 9060384820) (lf 909828289194442764) (lf 5570256915)) (node (lf 9224218816401005428890) (lf 704566) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12913288357382577635406) (lf 1144040757645852726) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3326221) (lf 1130507970007253012) (lf 3326221) (lf 3326221))) (node (node (lf 10404368996933625331722) (lf 5772050443) (lf 8560226081394077073430) (lf 10404368996933625331722)) (node (lf 55531042054213) (lf 17046683738) (lf 55531042054213) (lf 55531042054213)) (node (lf 135255501365414) (lf 9371981922920320254016) (lf 135255501365414) (lf 135255501365414)) (node (lf 3473723) (lf 1130500274633703462) (lf 3473723) (lf 3473723))) (node (node (lf 29140078338083) (lf 136349643374616) (lf 855785096081817648) (lf 29140078338083)) (node (lf 927853687049044106) (lf 1035922479141044268) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958547) (lf 1026943867054456916) (lf 958547) (lf 958547)) (node (lf 3359091) (lf 1130514570298343492) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 5460866824533992112136) (lf 548899)) (node (lf 1035923583015338118) (lf 83568655761432) (lf 936856486981271620) (lf 1035923583015338118)) (node (lf 121510062301381) (lf 139646432886836) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056419) (lf 1117015860944044118) (lf 2056419) (lf 2056419))) (node (node (lf 42334217805837) (lf 1106006) (lf 1044909887320539144) (lf 42334217805837)) (node (lf 3691421747) (lf 85769021210652) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 105558888153142) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800671) (lf 134699301781512) (lf 8523800671) (lf 8523800671))) (node (node (lf 702645114753925252) (lf 9328869430) (lf 828747003763834900) (lf 702645114753925252)) (node (lf 140200686117051) (lf 12885606464) (lf 140200686117051) (lf 140200686117051)) (node (lf 140752589652176) (lf 1144016568389894202) (lf 140752589652176) (lf 140752589652176)) (node (lf 3277083) (lf 1130507970141470742) (lf 3277083) (lf 3277083))) (node (node (lf 103914386137229) (lf 123151745499147) (lf 999883785980395546) (lf 103914386137229)) (node (lf 56630687899719) (lf 1008900880973856812) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080077512) (lf 8486511190180933402696) (lf 136355080077512) (lf 136355080077512)) (node (lf 3293511) (lf 134701583482922) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597603) (lf 83571944095768) (lf 828744803935240200) (lf 1597603)) (node (lf 837764100167843978) (lf 105563585773596) (lf 909834881834991684) (lf 837764100167843978)) (node (lf 5302214727) (lf 1026932871938015284) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 139646433312858) (lf 8121147479) (lf 8121147479))) (node (node (lf 18120032266) (lf 94567328546860) (lf 7674512144379207122956) (lf 18120032266)) (node (lf 11437512784544503578662) (lf 112161729380396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120868889) (lf 1035940071326974006) (lf 8120868889) (lf 8120868889)) (node (lf 17249018081) (lf 1130488178260787212) (lf 17249018081) (lf 17249018081))) (node (node (lf 86871620378758) (lf 1144016568389681163) (lf 7453367392674450538516) (lf 86871620378758)) (node (lf 141300197744825) (lf 13690912844) (lf 141300197744825) (lf 141300197744825)) (node (lf 107598678076773038304280612) (lf 900825484362317888) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260711) (lf 1130511268944838682) (lf 3260711) (lf 3260711))) (node (node (lf 6509797401) (lf 1144037459983581280) (lf 792724798580326438) (lf 6509797401)) (node (lf 57729259986953) (lf 864785692495446060) (lf 57729259986953) (lf 57729259986953)) (node (lf 892973) (lf 1026932871938097228) (lf 892973) (lf 892973)) (node (lf 3227993) (lf 1103492971191943216) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221568645) (lf 918820095219302428) (lf 828753600028393480) (lf 13221568645)) (node (lf 103915460059277) (lf 1026906483658752028) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396644407632502292552) (lf 136347495612468) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 136905775456441) (lf 137998105485324) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9731940489) (lf 1026915279751708683) (lf 7453223273088327909388) (lf 9731940489)) (node (lf 11585104749883086422042) (lf 737332) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825607806998102042) (lf 125351037190198) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3383707) (lf 1103509461450686476) (lf 3383707) (lf 3383707))) (node (node (lf 101715094446217) (lf 109960223342664) (lf 8560081966206000955414) (lf 101715094446217)) (node (lf 6644392003) (lf 737366) (lf 6644392003) (lf 6644392003)) (node (lf 7047274567) (lf 1144019866924793920) (lf 7047274567) (lf 7047274567)) (node (lf 3375413) (lf 1130511269615927332) (lf 3375413) (lf 3375413))) (node (node (lf 6644129827) (lf 9150287705672744402968) (lf 8191291208715307974694) (lf 6644129827)) (node (lf 114362699776136) (lf 94564040474668) (lf 114362699776136) (lf 114362699776136)) (node (lf 8523702351) (lf 6040502356) (lf 8523702351) (lf 8523702351)) (node (lf 3506533) (lf 138002669437008) (lf 3506533) (lf 3506533)))) (node (node (node (lf 110511187435657) (lf 1105972) (lf 855785093397463048) (lf 110511187435657)) (node (lf 11745452199) (lf 8412580074508629049372) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 1144050653250650164) (lf 6107619411) (lf 6107619411)) (node (lf 2105595) (lf 1103464381204840456) (lf 2105595) (lf 2105595))) (node (node (lf 14161191059) (lf 9328869428) (lf 7674701295563557027852) (lf 14161191059)) (node (lf 12685107357) (lf 15435874358) (lf 12685107357) (lf 12685107357)) (node (lf 123160269275294) (lf 7379562422871689527354) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260687) (lf 936830094205911060) (lf 3260687) (lf 3260687))) (node (node (lf 102814874558611) (lf 123151745449995) (lf 747682205236772890) (lf 102814874558611)) (node (lf 97926681115941660810297348) (lf 136354475212896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121032807) (lf 8486421118188385828936) (lf 8121032807) (lf 8121032807)) (node (lf 3277119) (lf 1103489671985922086) (lf 3277119) (lf 3277119))) (node (node (lf 10773348923200854310916) (lf 9150359763266782461976) (lf 1044936280431722544) (lf 10773348923200854310916)) (node (lf 113263322349706) (lf 1008900881645305900) (lf 113263322349706) (lf 113263322349706)) (node (lf 1007715) (lf 1117018059967332436) (lf 1007715) (lf 1007715)) (node (lf 3375481) (lf 1103509465208782916) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204357) (lf 105562176487435) (lf 6272523563778688778248) (lf 1204357)) (node (lf 1400875) (lf 1116976278525345816) (lf 122058139484230) (lf 1400875)) (node (lf 121509793800333) (lf 1026926274868150324) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859763) (lf 1144040757645852758) (lf 1859763) (lf 1859763))) (node (node (lf 9887797121271134789642) (lf 15301927012) (lf 8560289124092278980616) (lf 9887797121271134789642)) (node (lf 12550824099) (lf 85769021243420) (lf 12550824099) (lf 12550824099)) (node (lf 5839167513) (lf 1035933474257109046) (lf 5839167513) (lf 5839167513)) (node (lf 14093884496544902398014) (lf 1103496267042521096) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 85771907383428) (lf 136348770959414) (lf 7674539170375017906196) (lf 85771907383428)) (node (lf 140200551866527) (lf 126456722931776) (lf 140200551866527) (lf 140200551866527)) (node (lf 6778806339) (lf 1144016568389910586) (lf 6778806339) (lf 6778806339)) (node (lf 3522845) (lf 1130514567211335702) (lf 3522845) (lf 3522845))) (node (node (lf 990895282651873428) (lf 7114276875) (lf 7231916400593078714404) (lf 990895282651873428)) (node (lf 12027736550504854519879) (lf 1144008871808237612) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 7181459531) (lf 8486529204579442917448) (lf 7181459531) (lf 7181459531)) (node (lf 3375437) (lf 1130525563669954602) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1409359877) (lf 1008889888475185176) (lf 8191029983444245594120) (lf 1409359877)) (node (lf 26941055131661) (lf 10469720092) (lf 7674755369545411149892) (lf 26941055131661)) (node (lf 647239) (lf 5772050484) (lf 647239) (lf 647239)) (node (lf 8523800631) (lf 9371981940512506298464) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433745) (lf 864785690750451723) (lf 675616914617319436) (lf 1433745)) (node (lf 16644571321) (lf 123156845821996) (lf 16644571321) (lf 16644571321)) (node (lf 8120770585) (lf 5772050486) (lf 8120770585) (lf 8120770585)) (node (lf 3162371) (lf 1130496974353940492) (lf 3162371) (lf 3162371))) (node (node (lf 13745439023113) (lf 105558753935371) (lf 7674755343157132083220) (lf 13745439023113)) (node (lf 9445602264933595545776) (lf 126457528238156) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108474425509) (lf 9150503900445091135552) (lf 128108474425509) (lf 128108474425509)) (node (lf 3195179) (lf 1130514567479771162) (lf 3195179) (lf 3195179))) (node (node (lf 158336117080088) (lf 1144040758250029158) (lf 101166210400294) (lf 158336117080088)) (node (lf 7047028805) (lf 7527172396562072010796) (lf 7047028805) (lf 7047028805)) (node (lf 15906676941) (lf 112157300310092) (lf 15906676941) (lf 15906676941)) (node (lf 3440987) (lf 936845487771353136) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074183301) (lf 85771235803164) (lf 8560036922513145774088) (lf 11074183301)) (node (lf 130304007577741) (lf 918820090991263772) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085556937) (lf 126450683035700) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153058410315284664) (lf 138000118751274) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14026940553) (lf 1116987274916986924) (lf 828755799320117260) (lf 14026940553)) (node (lf 103916399583387) (lf 868404) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 139646433181750) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 1130493676355878932) (lf 3260681) (lf 3260681))) (node (node (lf 828746454143238280) (lf 112159514853452) (lf 8191210135125922136086) (lf 828746454143238280)) (node (lf 14161633475) (lf 868438) (lf 14161633475) (lf 14161633475)) (node (lf 6913024039) (lf 1116998268757950528) (lf 6913024039) (lf 6913024039)) (node (lf 3506485) (lf 1130514568150859812) (lf 3506485) (lf 3506485))) (node (node (lf 15235063971) (lf 105563317338136) (lf 855785095679164458) (lf 15235063971)) (node (lf 50032947060803) (lf 1116987273641623596) (lf 50032947060803) (lf 50032947060803)) (node (lf 892977) (lf 7114244180) (lf 892977) (lf 892977)) (node (lf 3441003) (lf 134702925660222) (lf 3441003) (lf 3441003)))) (node (node (node (lf 900803497552822404) (lf 442379) (lf 999900281473581064) (lf 900803497552822404)) (node (lf 1450033) (lf 9371810766343270563868) (lf 1450033) (lf 1450033)) (node (lf 5704933397) (lf 102260219002934) (lf 5704933397) (lf 5704933397)) (node (lf 2105589) (lf 1103472077786349576) (lf 2105589) (lf 2105589))) (node (node (lf 12013756563) (lf 136348502523956) (lf 909804095509413900) (lf 12013756563)) (node (lf 864795044787617948) (lf 105565599039546) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 139652943691934) (lf 8265006138411358617658) (lf 139652943691934) (lf 139652943691934)) (node (lf 3195157) (lf 1130525562193559572) (lf 3195157) (lf 3195157))) (node (node (lf 837756402579759242) (lf 139646433132555) (lf 765696603746287642) (lf 837756402579759242)) (node (lf 125907840311491) (lf 136354743648356) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500738633) (lf 1008916274136907848) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408193) (lf 1130514568285077542) (lf 3408193) (lf 3408193))) (node (node (lf 125355869642914) (lf 83569997676568) (lf 882802288686039088) (lf 125355869642914)) (node (lf 42336231399437) (lf 9371972904725949218860) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 136347495776340) (lf 811059) (lf 811059)) (node (lf 3473785) (lf 138002668585030) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 1103496271471706186) (lf 286725)) (node (lf 1368103) (lf 1143997876691976216) (lf 8191291214212866113584) (lf 1368103)) (node (lf 12249124497688531337228) (lf 102258474139700) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2007267) (lf 126450683035734) (lf 2007267) (lf 2007267))) (node (node (lf 352267) (lf 12885426187) (lf 7453367386077380771848) (lf 352267)) (node (lf 864788446912544912) (lf 85767679016988) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7986733143) (lf 1035930175722176566) (lf 7986733143) (lf 7986733143)) (node (lf 2007261) (lf 792708309462679560) (lf 2007261) (lf 2007261))) (node (node (lf 29139004497941) (lf 109960223064118) (lf 6272568606372032331796) (lf 29139004497941)) (node (lf 69823216705591) (lf 126456320278586) (lf 69823216705591) (lf 69823216705591)) (node (lf 794705) (lf 9371846811632964010042) (lf 794705) (lf 794705)) (node (lf 3227927) (lf 1130493676490096662) (lf 3227927) (lf 3227927))) (node (node (lf 1946378253) (lf 123154631229526) (lf 792718201510559770) (lf 1946378253)) (node (lf 1026932878649893058) (lf 16643981418) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 136904835915977) (lf 109957203279944) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195205) (lf 1130531060959739942) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335431) (lf 774702707851493400) (lf 5682263782215928414216) (lf 1335431)) (node (lf 10994736881380117200906) (lf 1116976278525362200) (lf 882809985267433534) (lf 10994736881380117200906)) (node (lf 8707854107422429315212) (lf 109956934729780) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958549) (lf 1117015860944044122) (lf 958549) (lf 958549))) (node (node (lf 112710479093893) (lf 16644104312) (lf 6272559594774731063308) (lf 112710479093893)) (node (lf 11363716796102272647188) (lf 1144000075715657756) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5839069209) (lf 109956800512054) (lf 5839069209) (lf 5839069209)) (node (lf 1153061709118619838) (lf 1103509461182251016) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1252030384833749010) (lf 102260219002891) (lf 7674611227969055965204) (lf 1252030384833749010)) (node (lf 1144019871287591070) (lf 13422461000) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15369789635) (lf 1144016568389943354) (lf 15369789635) (lf 15369789635)) (node (lf 3178789) (lf 1130493676758532122) (lf 3178789) (lf 3178789))) (node (node (lf 12819095707) (lf 1035951068658057312) (lf 7674728330355460833316) (lf 12819095707)) (node (lf 57729259987013) (lf 1008900880973873196) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 1144024264971468872) (lf 1941613) (lf 1941613)) (node (lf 3244369) (lf 1130507971886301232) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 10469212171) (lf 6272631650169745866760) (lf 4630618117)) (node (lf 11068532859376786292748) (lf 136349911810076) (lf 8560289163674697580624) (lf 11068532859376786292748)) (node (lf 122059751022794) (lf 7114227764) (lf 122059751022794) (lf 122059751022794)) (node (lf 16712130791) (lf 1144039658134257764) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302663) (lf 94567328809004) (lf 828747003226963980) (lf 1302663)) (node (lf 34638576115755) (lf 139649520484396) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232909905947) (lf 139646433132598) (lf 52232909905947) (lf 52232909905947)) (node (lf 3252619) (lf 1130511268005314572) (lf 3252619) (lf 3252619))) (node (node (lf 1677893641) (lf 1026926274868150283) (lf 7231862349700968775702) (lf 1677893641)) (node (lf 1597507) (lf 737364) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 105560230494272) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457325) (lf 1103478676735262756) (lf 3457325) (lf 3457325))) (node (node (lf 1335331) (lf 1144050654123114616) (lf 855775193363628070) (lf 1335331)) (node (lf 57729796874249) (lf 918828887621337132) (lf 57729796874249) (lf 57729796874249)) (node (lf 1040491) (lf 9150611993433217990732) (lf 1040491) (lf 1040491)) (node (lf 3277151) (lf 134703329247300) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1368199) (lf 85769020735499) (lf 7010555456314998652936) (lf 1368199)) (node (lf 8707655931444491223180) (lf 1144000075715231772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8265082710607389065360) (lf 1117015860944044084) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1007723) (lf 138002266234954) (lf 1007723) (lf 1007723))) (node (node (lf 1812111379) (lf 105557411659787) (lf 792710504929165324) (lf 1812111379)) (node (lf 9224227824150620029098) (lf 13422362678) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 105785658228184424664186958) (lf 125351439925302) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3244301) (lf 1130500273425743892) (lf 3244301) (lf 3244301))) (node (node (lf 50029725442067) (lf 112159515033676) (lf 936831191234428950) (lf 50029725442067)) (node (lf 55530505150531) (lf 15435874394) (lf 55530505150531) (lf 55530505150531)) (node (lf 1108013067185963174) (lf 1026926275271098432) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3522871) (lf 1103509463061299236) (lf 3522871) (lf 3522871))) (node (node (lf 15235113123) (lf 125354526933016) (lf 936842186350706730) (lf 15235113123)) (node (lf 99740291233317385855918090) (lf 1116987273641639980) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7047094321) (lf 7114276948) (lf 7047094321) (lf 7047094321)) (node (lf 3441009) (lf 1103509464806129726) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 548875) (lf 3506557) (lf 1130531063375659082) (lf 548875)) (node (lf 1324114369164140578) (lf 900803493995544600) (lf 999903583229689918) (lf 1324114369164140578)) (node (lf 121509793849541) (lf 6040240180) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023651) (lf 1026943867054456918) (lf 2023651) (lf 2023651))) (node (node (lf 1400971) (lf 13690830859) (lf 909801896486158344) (lf 1400971)) (node (lf 105564995960976) (lf 1116978477548601372) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232641470487) (lf 900825483422728246) (lf 52232641470487) (lf 52232641470487)) (node (lf 1810621) (lf 1130507969201946632) (lf 1810621) (lf 1810621))) (node (node (lf 46732801122309) (lf 9328836662) (lf 6051225691885624573972) (lf 46732801122309)) (node (lf 1432213954964701238) (lf 109964048269376) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 140752589668572) (lf 9371864826031473524794) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162395) (lf 1130500273559961622) (lf 3162395) (lf 3162395))) (node (node (lf 103914386186389) (lf 139646433148939) (lf 882790194058133530) (lf 103914386186389)) (node (lf 1026932878448541828) (lf 918828887084269612) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108541542600) (lf 109958277054536) (lf 128108541542600) (lf 128108541542600)) (node (lf 3211591) (lf 1130507971483648042) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 837753097467133963) (lf 7674512142180183867400) (lf 1597579)) (node (lf 6862972516324592599178) (lf 94568469331996) (lf 1044939574134489150) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 1144024264971190324) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 126450951569498) (lf 2023543) (lf 2023543))) (node (node (lf 7526974222789667537028) (lf 17046683659) (lf 7231790286609372577804) (lf 7526974222789667537028)) (node (lf 34638307581975) (lf 102266124582956) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510256153) (lf 112155823800374) (lf 6510256153) (lf 6510256153)) (node (lf 17249067257) (lf 666609718919331852) (lf 17249067257) (lf 17249067257))) (node (node (lf 711652314142883974) (lf 102261695397899) (lf 855765297758978068) (lf 711652314142883974)) (node (lf 175926223028272) (lf 13422641224) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 1144016568390074426) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 1130500273828397082) (lf 3162407) (lf 3162407))) (node (node (lf 14966841503) (lf 1117015861950873696) (lf 828755801064947750) (lf 14966841503)) (node (lf 44535120453641) (lf 837764095804915756) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742765) (lf 1117004865827668044) (lf 7315742765) (lf 7315742765)) (node (lf 3490133) (lf 134701986136112) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9463472261) (lf 85771235524636) (lf 738665110377365512) (lf 9463472261)) (node (lf 97318390292621) (lf 9150359765465805717532) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448841) (lf 123151745466420) (lf 5436448841) (lf 5436448841)) (node (lf 1693419988264583272) (lf 9372063008604333998182) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695903) (lf 94564040146955) (lf 7453178237092054122508) (lf 1695903)) (node (lf 11585104751532957909034) (lf 13690830900) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696389844703002650) (lf 136347495612470) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3416479) (lf 1103496267310956556) (lf 3416479) (lf 3416479))) (node (node (lf 84122774184073) (lf 109960223178824) (lf 7674593214670058078230) (lf 84122774184073)) (node (lf 5570617411) (lf 868436) (lf 5570617411) (lf 5570617411)) (node (lf 9003074085041038983332) (lf 1008911876090413120) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244337) (lf 138001058660388) (lf 3244337) (lf 3244337))) (node (node (lf 3422871587) (lf 702645110525100056) (lf 936839987327451174) (lf 3422871587)) (node (lf 128106595131529) (lf 9150503889449974857772) (lf 128106595131529) (lf 128106595131529)) (node (lf 1040463) (lf 1117004865827848268) (lf 1040463) (lf 1040463)) (node (lf 3391845) (lf 114361558278224) (lf 3391845) (lf 3391845)))) (node (node (node (lf 145140366778372) (lf 1144000076588236828) (lf 7674638242969750470664) (lf 145140366778372)) (node (lf 11879702699) (lf 837755299711893532) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229187940496) (lf 1144039658134208564) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056379) (lf 1130480481410842632) (lf 2056379) (lf 2056379))) (node (node (lf 10134659219) (lf 9328820276) (lf 936849886958714892) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 737334) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202833862863) (lf 136347495776310) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162383) (lf 1130511268542185492) (lf 3162383) (lf 3162383))) (node (node (lf 10404369013426366930954) (lf 9328836692) (lf 738675005982015514) (lf 10404369013426366930954)) (node (lf 55531042086981) (lf 125359358771296) (lf 55531042086981) (lf 55531042086981)) (node (lf 135255434215590) (lf 1116998268758081600) (lf 135255434215590) (lf 135255434215590)) (node (lf 3506491) (lf 134702523793446) (lf 3506491) (lf 3506491))) (node (node (lf 29140078338053) (lf 139648178307096) (lf 882806693846089776) (lf 29140078338053)) (node (lf 927853687049044106) (lf 94565114265644) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974947) (lf 123152416637012) (lf 974947) (lf 974947)) (node (lf 3391859) (lf 1103496271069052996) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 9518817198302440800260) (lf 3408255) (lf 5534653800828964536328) (lf 9518817198302440800260)) (node (lf 126455045701766) (lf 1008889885857841176) (lf 999906881764573252) (lf 126455045701766)) (node (lf 130306155323589) (lf 900825483422728244) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056403) (lf 1144037459110920278) (lf 2056403) (lf 2056403))) (node (node (lf 9887652997285959254020) (lf 1106010) (lf 8560199052099731406856) (lf 9887652997285959254020)) (node (lf 3959857203) (lf 1116978477548617756) (lf 3959857203) (lf 3959857203)) (node (lf 6510272597) (lf 105559156588598) (lf 6510272597) (lf 6510272597)) (node (lf 8523800639) (lf 137997836664840) (lf 8523800639) (lf 8523800639))) (node (node (lf 702645114753925252) (lf 123154362794038) (lf 7010456383720266088468) (lf 702645114753925252)) (node (lf 140200686117039) (lf 12885639232) (lf 140200686117039) (lf 140200686117039)) (node (lf 1859683) (lf 102260621885498) (lf 1859683) (lf 1859683)) (node (lf 3375389) (lf 1103489670912180246) (lf 3375389) (lf 3375389))) (node (node (lf 121506572181645) (lf 123154631229530) (lf 828753601907441700) (lf 121506572181645)) (node (lf 12027664488512367419458) (lf 1026915279751774252) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 7315742795) (lf 1008916274808094792) (lf 7315742795) (lf 7315742795)) (node (lf 3342663) (lf 138000118366250) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 83572212531224) (lf 7231799291609604079624) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 112160655638556) (lf 936856480001867844) (lf 837765199679471754)) (node (lf 6375989323) (lf 112157300195380) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 1144050653250650202) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187979) (lf 94561624227851) (lf 8191020978444014092300) (lf 1187979)) (node (lf 11437512784544503578646) (lf 11543412780) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120967241) (lf 112157300195382) (lf 8120967241) (lf 8120967241)) (node (lf 17249018049) (lf 1103472078054785036) (lf 17249018049) (lf 17249018049))) (node (node (lf 86871553228934) (lf 1144016569262653498) (lf 7674728321559367811092) (lf 86871553228934)) (node (lf 106115557171377) (lf 13690945612) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678076771388835266596) (lf 900825485704495168) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309863) (lf 137999044624410) (lf 3309863) (lf 3309863))) (node (node (lf 6510092317) (lf 125351439925259) (lf 7674638259462424887334) (lf 6510092317)) (node (lf 5436416069) (lf 864785693569187884) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 112157300277324) (lf 7315693645) (lf 7315693645)) (node (lf 3277145) (lf 1130514568956166192) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000375941) (lf 85767544340491) (lf 7231871349203642138632) (lf 10000375941)) (node (lf 130303739125901) (lf 1116978477548339228) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912858317001) (lf 139646433148980) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303956185273) (lf 137999045009434) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11879456909) (lf 1035922481624170540) (lf 828753600296828940) (lf 11879456909)) (node (lf 105016045559987) (lf 15033172020) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101305037) (lf 126450683035702) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 1130485979774369812) (lf 3178761) (lf 3178761))) (node (node (lf 828746454143238280) (lf 109960491778120) (lf 882806692101259286) (lf 828746454143238280)) (node (lf 13624713411) (lf 15033172054) (lf 13624713411) (lf 13624713411)) (node (lf 7047274535) (lf 1008911876090445888) (lf 7047274535) (lf 7047274535)) (node (lf 3391797) (lf 134701180829732) (lf 3391797) (lf 3391797))) (node (node (lf 11208532131) (lf 94568200896536) (lf 8560226090190170095654) (lf 11208532131)) (node (lf 127556839309448) (lf 1008900880974118956) (lf 127556839309448) (lf 127556839309448)) (node (lf 8523669583) (lf 123151745466452) (lf 8523669583) (lf 8523669583)) (node (lf 3539301) (lf 138003608961118) (lf 3539301) (lf 3539301)))) (node (node (node (lf 684626317392527492) (lf 425995) (lf 882806691161735176) (lf 684626317392527492)) (node (lf 12819226795) (lf 8486367050803601473564) (lf 12819226795) (lf 12819226795)) (node (lf 6107586627) (lf 864793387331960886) (lf 6107586627) (lf 6107586627)) (node (lf 2056429) (lf 1130485978969063432) (lf 2056429) (lf 2056429))) (node (node (lf 10403111059) (lf 123154362794036) (lf 882782497476739084) (lf 10403111059)) (node (lf 12953559213) (lf 868406) (lf 12953559213) (lf 12953559213)) (node (lf 139653010940062) (lf 864793388674187322) (lf 139653010940062) (lf 139653010940062)) (node (lf 3293455) (lf 1103496267847827476) (lf 3293455) (lf 3293455))) (node (node (lf 102815008776339) (lf 7114227723) (lf 7674593216869081333786) (lf 102815008776339)) (node (lf 97926681115943860034904068) (lf 139653010145376) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7047274569) (lf 9150503904843137646664) (lf 7047274569) (lf 7047274569)) (node (lf 3309887) (lf 1130511269750145062) (lf 3309887) (lf 3309887))) (node (node (lf 125905692565667) (lf 83568521281560) (lf 855780690921766960) (lf 125905692565667)) (node (lf 1679437) (lf 9150593961442522431532) (lf 1679437) (lf 1679437)) (node (lf 1007699) (lf 1144039658134208596) (lf 1007699) (lf 1007699)) (node (lf 3408249) (lf 1130531062973005892) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335429) (lf 702645113813434392) (lf 6493884492663606050824) (lf 1335429)) (node (lf 58827831877675) (lf 1143997876692221976) (lf 127555697705030) (lf 58827831877675)) (node (lf 130305886822541) (lf 105560230330420) (lf 130305886822541) (lf 130305886822541)) (node (lf 1728691) (lf 136347495776342) (lf 1728691) (lf 1728691))) (node (node (lf 95117487743109) (lf 15435874315) (lf 5534689831825006821388) (lf 95117487743109)) (node (lf 12550824083) (lf 1144000075715526684) (lf 12550824083) (lf 12550824083)) (node (lf 6510272585) (lf 105560230330422) (lf 6510272585) (lf 6510272585)) (node (lf 141304358953151) (lf 936823497538797576) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 85772108734596) (lf 139646432886795) (lf 7674584206371291693076) (lf 85772108734596)) (node (lf 864796144299262110) (lf 12885770304) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181492323) (lf 1008908577555562554) (lf 7181492323) (lf 7181492323)) (node (lf 3178785) (lf 936831194120192022) (lf 3178785) (lf 3178785))) (node (node (lf 990895282651873420) (lf 9329000538) (lf 792723699068698660) (lf 990895282651873420)) (node (lf 12027736550504854511682) (lf 837764092583657516) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181459499) (lf 9150611991234194735176) (lf 7181459499) (lf 7181459499)) (node (lf 3457357) (lf 1130531061228175402) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483101701) (lf 1035911486239457304) (lf 8559964864919107715080) (lf 2483101701)) (node (lf 24741897609229) (lf 123155772080156) (lf 8191291225207982391364) (lf 24741897609229)) (node (lf 778319) (lf 6040485940) (lf 778319) (lf 778319)) (node (lf 7986798679) (lf 1117015860944126048) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695889) (lf 900814492534374444) (lf 7674521151578461880332) (lf 1695889)) (node (lf 136352328261784) (lf 125355869110316) (lf 136352328261784) (lf 136352328261784)) (node (lf 12691792315561036808216) (lf 123151745450038) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3187075) (lf 1103478675124649996) (lf 3187075) (lf 3187075))) (node (node (lf 1677910037) (lf 105562176667712) (lf 8191291198819703324692) (lf 1677910037)) (node (lf 1153027620231151800) (lf 13691076684) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 125909316706469) (lf 9371864829330008408128) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244331) (lf 1130517866014703642) (lf 3244331) (lf 3244331))) (node (node (lf 1297089473536032792) (lf 1144040757645852683) (lf 909828290939273254) (lf 1297089473536032792)) (node (lf 4899512329) (lf 900814489111822380) (lf 4899512329) (lf 4899512329)) (node (lf 15906676909) (lf 1144026463994593356) (lf 15906676909) (lf 15906676909)) (node (lf 3473755) (lf 1130517867491098672) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221666949) (lf 85767946993675) (lf 6494019600652427411464) (lf 13221666949)) (node (lf 103915460010125) (lf 85767544553500) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724066449) (lf 7114276916) (lf 114912724066449) (lf 114912724066449)) (node (lf 1121531563521933496) (lf 138000521404464) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14027202705) (lf 1144008871808172043) (lf 7010528436916257636364) (lf 14027202705)) (node (lf 105015911276715) (lf 16643981364) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034775) (lf 1035951066443415606) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293449) (lf 1103473178103300116) (lf 3293449) (lf 3293449))) (node (node (lf 101165338640520) (lf 112159514902604) (lf 882787995034877974) (lf 101165338640520)) (node (lf 15235375299) (lf 16643981398) (lf 15235375299) (lf 15235375299)) (node (lf 7986798663) (lf 1144019866924826688) (lf 7986798663) (lf 7986798663)) (node (lf 3522869) (lf 1103496268921569316) (lf 3522869) (lf 3522869))) (node (node (lf 11476983971) (lf 112160387203096) (lf 909828291207708714) (lf 11476983971)) (node (lf 58829979623499) (lf 1144008871808499756) (lf 58829979623499) (lf 58829979623499)) (node (lf 860241) (lf 136347495612500) (lf 860241) (lf 860241)) (node (lf 3457387) (lf 138001460543550) (lf 3457387) (lf 3457387)))) (node (node (node (lf 900803498022609030) (lf 1138742) (lf 7231979435594699227144) (lf 900803498022609030)) (node (lf 4362477613) (lf 900805693018800156) (lf 4362477613) (lf 4362477613)) (node (lf 46734814781461) (lf 102260353220662) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105581) (lf 1130493675550572552) (lf 2105581) (lf 2105581))) (node (node (lf 14161240211) (lf 139647037456436) (lf 936825693676290060) (lf 14161240211)) (node (lf 1564735) (lf 12482936890) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 8486367067296275890234) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 1103509461987557396) (lf 3227925) (lf 3227925))) (node (node (lf 837755303000948874) (lf 9060434006) (lf 7453250302382673575962) (lf 837755303000948874)) (node (lf 125907840344261) (lf 139653278580836) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121032777) (lf 1026930672914825288) (lf 8121032777) (lf 8121032777)) (node (lf 3473729) (lf 1103496269055787046) (lf 3473729) (lf 3473729))) (node (node (lf 1026915284114751620) (lf 1116976278525083672) (lf 7674728336952530599984) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 1035922479409578028) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 139646433312852) (lf 679987) (lf 679987)) (node (lf 3539321) (lf 138003608223814) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 1130517869235929162) (lf 548869)) (node (lf 161631833481250) (lf 7084387477402337886232) (lf 8560226095687728234544) (lf 161631833481250)) (node (lf 114912724082885) (lf 109955995058228) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007251) (lf 7114276950) (lf 2007251) (lf 2007251))) (node (node (lf 614411) (lf 12886040640) (lf 7674728314962298044424) (lf 614411)) (node (lf 105564995961004) (lf 85767947452444) (lf 105564995961004) (lf 105564995961004)) (node (lf 6376054807) (lf 102261695397942) (lf 6376054807) (lf 6376054807)) (node (lf 2007229) (lf 1130500272620437512) (lf 2007229) (lf 2007229))) (node (node (lf 46731190542357) (lf 9328820278) (lf 828744804740546580) (lf 46731190542357)) (node (lf 1432179870104240182) (lf 12483117114) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 123710025212113) (lf 918836584605384762) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277079) (lf 1130494776001740822) (lf 3277079) (lf 3277079))) (node (node (lf 1946329101) (lf 126450683002891) (lf 936849887898239002) (lf 1946329101)) (node (lf 918844288368394372) (lf 17046683754) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136904835899593) (lf 1008916274136924232) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227973) (lf 1103478677137915946) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597575) (lf 774702701744422923) (lf 828743704423596040) (lf 1597575)) (node (lf 102816082665643) (lf 1143997876692238360) (lf 7674728344649111994430) (lf 102816082665643)) (node (lf 8707854109071898083468) (lf 109957203165236) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958517) (lf 1144037459110920282) (lf 958517) (lf 958517))) (node (node (lf 112711552835717) (lf 16643981323) (lf 6493920523659648335884) (lf 112711552835717)) (node (lf 1387172460461588500) (lf 9372062967922403770396) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8120885273) (lf 109956934729782) (lf 8120885273) (lf 8120885273)) (node (lf 9445881521099733975230) (lf 1130531058946473992) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1252047977019793426) (lf 102260353220619) (lf 792714902975676436) (lf 1252047977019793426)) (node (lf 1144019321196232862) (lf 13422477384) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15369789603) (lf 9371954898024021098554) (lf 15369789603) (lf 15369789603)) (node (lf 3195173) (lf 1130494776270176282) (lf 3195173) (lf 3195173))) (node (node (lf 14966579355) (lf 123154362876000) (lf 8560172045895129923620) (lf 14966579355)) (node (lf 40136939708425) (lf 94565113970732) (lf 40136939708425) (lf 40136939708425)) (node (lf 893035) (lf 112155958083660) (lf 893035) (lf 893035)) (node (lf 3342673) (lf 1103489672657010736) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483200005) (lf 10470121500) (lf 6493992579054663139336) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 7084324429206577840156) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1712209) (lf 136347495596084) (lf 1712209) (lf 1712209)) (node (lf 17114783975) (lf 9372063007504822370404) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433735) (lf 94567060389932) (lf 7010456379322219577356) (lf 1433735)) (node (lf 34638576115739) (lf 442420) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909840411) (lf 123151745466422) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 134699570216972) (lf 3260675) (lf 3260675))) (node (node (lf 204821) (lf 105560230330379) (lf 738672806958759958) (lf 204821)) (node (lf 4765294659) (lf 15033172052) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 1116998268757901376) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522861) (lf 792723702625468452) (lf 3522861) (lf 3522861))) (node (node (lf 2617548835) (lf 85772107743256) (lf 7674701309857208188966) (lf 2617548835)) (node (lf 7047028745) (lf 8265060173910305767468) (lf 7047028745) (lf 7047028745)) (node (lf 876623) (lf 9371972922318135263308) (lf 876623) (lf 876623)) (node (lf 3318163) (lf 16443179078) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 85771235967004) (lf 7231916385199915925512) (lf 1122313)) (node (lf 8707709976289488486540) (lf 7084387479601361141788) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 941365585509941392) (lf 1144037459110920244) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007707) (lf 138002668888144) (lf 1007707) (lf 1007707))) (node (node (lf 5570207763) (lf 109960223064116) (lf 7674638245168773726220) (lf 5570207763)) (node (lf 9224227824150620029082) (lf 13690830902) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12913288357932669026382) (lf 1144039658134208566) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3260685) (lf 134702523645972) (lf 3260685) (lf 3260685))) (node (node (lf 50031738724379) (lf 1144026463994478603) (lf 1044917583901933590) (lf 50031738724379)) (node (lf 46734412161093) (lf 868442) (lf 46734412161093) (lf 46734412161093)) (node (lf 127558852821158) (lf 9371972915721065496640) (lf 127558852821158) (lf 127558852821158)) (node (lf 3359035) (lf 1130496976098770982) (lf 3359035) (lf 3359035))) (node (node (lf 8338730055520019054755) (lf 126454038577176) (lf 1044928579018211370) (lf 8338730055520019054755)) (node (lf 99740291233317385788735498) (lf 1144008871808516140) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657384043480219696) (lf 136347495645268) (lf 1657384043480219696) (lf 1657384043480219696)) (node (lf 3457393) (lf 1130531062570352702) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 286739) (lf 3539325) (lf 1130525566220091472) (lf 286739)) (node (lf 127005338427555) (lf 900803494129762328) (lf 107764488126532) (lf 127005338427555)) (node (lf 112713566560397) (lf 7113982004) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 1035951066443415638) (lf 2023635) (lf 2023635))) (node (node (lf 1663115) (lf 1106004) (lf 936823494653034504) (lf 1663115)) (node (lf 105564995944592) (lf 1144000075715477532) (lf 105564995944592) (lf 105564995944592)) (node (lf 47834326425623) (lf 918839882200645686) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445858999802391134396) (lf 1103489669972656136) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 83418980732527781374738436) (lf 9060433974) (lf 6125012668180596998164) (lf 83418980732527781374738436)) (node (lf 106115691405487) (lf 112163071557696) (lf 106115691405487) (lf 106115691405487)) (node (lf 1153045214564942032) (lf 102260621869114) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195163) (lf 134702523662358) (lf 3195163) (lf 3195163))) (node (node (lf 103914386186381) (lf 139647305891926) (lf 909811792090808346) (lf 103914386186381)) (node (lf 1026932878649892996) (lf 94563637559340) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1117020816129425608) (lf 1117002666804461640) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227975) (lf 1103489672254357546) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 864774695634010123) (lf 6051207670890045292552) (lf 1335443)) (node (lf 783720904639398026) (lf 10469408796) (lf 8191291221909447508030) (lf 783720904639398026)) (node (lf 6376005711) (lf 112155823800372) (lf 6376005711) (lf 6376005711)) (node (lf 8523817079) (lf 1144040757645852762) (lf 8523817079) (lf 8523817079))) (node (node (lf 7527046280383705464964) (lf 17046790270) (lf 666609715362562060) (lf 7527046280383705464964)) (node (lf 65425170161703) (lf 105564659515436) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120868937) (lf 112155958018102) (lf 8120868937) (lf 8120868937)) (node (lf 17249067233) (lf 1130484879725854732) (lf 17249067233) (lf 17249067233))) (node (node (lf 711652314142883974) (lf 102263910383674) (lf 7674701299961603538964) (lf 711652314142883974)) (node (lf 106115691421881) (lf 136352864600136) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731139018789) (lf 9372062984415078187066) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211559) (lf 138001058578458) (lf 3211559) (lf 3211559))) (node (node (lf 999903581552459926) (lf 1117015860944044043) (lf 7674611237864660615206) (lf 999903581552459926)) (node (lf 7047028807) (lf 7379562415175108132908) (lf 7047028807) (lf 7047028807)) (node (lf 893029) (lf 1144026463994544204) (lf 893029) (lf 893029)) (node (lf 3539285) (lf 138000521019440) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10000343173) (lf 85765531074571) (lf 7453223270889304653832) (lf 10000343173)) (node (lf 130304007577771) (lf 9371720694350722990108) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510223437) (lf 125351037157428) (lf 6510223437) (lf 6510223437)) (node (lf 141303956300009) (lf 1144050653250650218) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1695919) (lf 1008900880973791243) (lf 7674539165976971395084) (lf 1695919)) (node (lf 11585104751532957909018) (lf 688180) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696389844702937114) (lf 139646433148982) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3482023) (lf 1130517865075179532) (lf 3482023) (lf 3482023))) (node (node (lf 101715094462613) (lf 1008916276754251848) (lf 792716002487304214) (lf 101715094462613)) (node (lf 6644359235) (lf 16643981396) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 1026926274868330560) (lf 1892455) (lf 1892455)) (node (lf 3260721) (lf 1130507971080994852) (lf 3260721) (lf 3260721))) (node (node (lf 6644097059) (lf 8412417942723020161048) (lf 1044926379994955814) (lf 6644097059)) (node (lf 128107132035209) (lf 9371864818334892130348) (lf 128107132035209) (lf 128107132035209)) (node (lf 8523702375) (lf 1144026463994724428) (lf 8523702375) (lf 8523702375)) (node (lf 3424613) (lf 134704134553680) (lf 3424613) (lf 3424613)))) (node (node (node (lf 145140366901257) (lf 11543830572) (lf 8191147077034557440008) (lf 145140366901257)) (node (lf 11879702695) (lf 9371783744745506291740) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 136347495776308) (lf 5839167571) (lf 5839167571)) (node (lf 1007725) (lf 1103463281693196296) (lf 1007725) (lf 1007725))) (node (node (lf 10403094675) (lf 9328836660) (lf 855760899712466956) (lf 10403094675)) (node (lf 12953559227) (lf 15033172022) (lf 12953559227) (lf 12953559227)) (node (lf 140202833862815) (lf 139646433312822) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211535) (lf 137998641971220) (lf 3211535) (lf 3211535))) (node (node (lf 10404369013426299748362) (lf 6040485899) (lf 6494001596149522546714) (lf 10404369013426299748362)) (node (lf 97926090784102505085681668) (lf 126458870415456) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 1144019866924957760) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 138001058676774) (lf 3522875) (lf 3522875))) (node (node (lf 55528894341157) (lf 7379472332187444281368) (lf 101166881488944) (lf 55528894341157)) (node (lf 113263389532298) (lf 1116987273641672748) (lf 113263389532298) (lf 113263389532298)) (node (lf 974931) (lf 1117015860944044116) (lf 974931) (lf 974931)) (node (lf 3424627) (lf 936856482887630916) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 5682227753418909384712) (lf 1106053)) (node (lf 126455515504774) (lf 1026904284635758616) (lf 1044942878038360132) (lf 126455515504774)) (node (lf 114912724033677) (lf 105558753935412) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056371) (lf 125351439925334) (lf 2056371) (lf 2056371))) (node (node (lf 9887797112474035109892) (lf 15033491552) (lf 8191291192222633558024) (lf 9887797112474035109892)) (node (lf 3557187603) (lf 1144000075715493916) (lf 3557187603) (lf 3557187603)) (node (lf 5839167561) (lf 1008911876090232886) (lf 5839167561) (lf 5839167561)) (node (lf 69826975096895) (lf 1103492968507588616) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 85772108734610) (lf 123151745204235) (lf 7231817312605183361044) (lf 85772108734610)) (node (lf 140200686117023) (lf 123158187999296) (lf 140200686117023) (lf 140200686117023)) (node (lf 6913040483) (lf 1008908577555529786) (lf 6913040483) (lf 6913040483)) (node (lf 3440925) (lf 1130511268676403222) (lf 3440925) (lf 3440925))) (node (node (lf 846763051944411276) (lf 125351037190155) (lf 7674593222366639472676) (lf 846763051944411276)) (node (lf 12027736546106405347394) (lf 94565113954348) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 7315742763) (lf 9150593976835685220424) (lf 7315742763) (lf 7315742763)) (node (lf 3195211) (lf 1130514568553513002) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 83571944112152) (lf 675614715594063880) (lf 1089541)) (node (lf 1417261) (lf 10469670940) (lf 999906875724578884) (lf 1417261)) (node (lf 647243) (lf 1117004865827602484) (lf 647243) (lf 647243)) (node (lf 8523800679) (lf 9150612004428334268512) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187975) (lf 837764097751072812) (lf 8559955859918876213260) (lf 1187975)) (node (lf 136902151184537) (lf 11543429164) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510157849) (lf 1117004865827602486) (lf 6510157849) (lf 6510157849)) (node (lf 17248821441) (lf 1130493675819008012) (lf 17248821441) (lf 17248821441))) (node (node (lf 1253401) (lf 900825483422728203) (lf 8560172037099036901396) (lf 1253401)) (node (lf 141300197695665) (lf 123158993305676) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678076773038304034852) (lf 9371846814931498893376) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3326247) (lf 909811794976522266) (lf 3326247) (lf 3326247))) (node (node (lf 6510092313) (lf 1144039658134208523) (lf 855785095410728998) (lf 6510092313)) (node (lf 57729796874309) (lf 9150449846254446313516) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693613) (lf 1117004865827684428) (lf 7315693613) (lf 7315693613)) (node (lf 3359067) (lf 936845487368699952) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074117765) (lf 85771235786780) (lf 747672309632122888) (lf 11074117765)) (node (lf 97318390243469) (lf 837755296490635292) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 123151745499188) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153058410315284712) (lf 137999716098084) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14026940557) (lf 94567060553772) (lf 7453232280287582666764) (lf 14026940557)) (node (lf 105016045559979) (lf 15301640244) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101304989) (lf 7114276918) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 1130488178797658132) (lf 3211529) (lf 3211529))) (node (node (lf 84122707067016) (lf 1117002667811340360) (lf 101165136658454) (lf 84122707067016)) (node (lf 14161584323) (lf 15301640278) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 1026926274868363328) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424565) (lf 137999715713060) (lf 3424565) (lf 3424565))) (node (node (lf 11476967587) (lf 10200973336) (lf 792726997603581994) (lf 11476967587)) (node (lf 127557309112456) (lf 1035922479140995116) (lf 127557309112456) (lf 127557309112456)) (node (lf 1648386739964526670) (lf 125351037157460) (lf 1648386739964526670) (lf 1648386739964526670)) (node (lf 3178857) (lf 134705745166440) (lf 3178857) (lf 3178857)))) (node (node (node (lf 7379382255801213173892) (lf 1138740) (lf 101164197134344) (lf 7379382255801213173892)) (node (lf 12819226791) (lf 864776897476165660) (lf 12819226791) (lf 12819226791)) (node (lf 6107586579) (lf 900822184887795766) (lf 6107586579) (lf 6107586579)) (node (lf 2056413) (lf 1103466580228128776) (lf 2056413) (lf 2056413))) (node (node (lf 12013723795) (lf 123154631229492) (lf 7674728317161321299980) (lf 12013723795)) (node (lf 12953559197) (lf 16643981366) (lf 12953559197) (lf 12953559197)) (node (lf 1144037465621381278) (lf 864793388808405050) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326223) (lf 936830094608564244) (lf 3326223) (lf 3326223))) (node (node (lf 6862900449933387776138) (lf 9329000532) (lf 8191102050933888303130) (lf 6862900449933387776138)) (node (lf 112713432342723) (lf 126459138850916) (lf 112713432342723) (lf 112713432342723)) (node (lf 8121032805) (lf 109956934828104) (lf 8121032805) (lf 8121032805)) (node (lf 3350935) (lf 134701315047462) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565637) (lf 83568655499288) (lf 7453340386469849055280) (lf 125905692565637)) (node (lf 44535388921925) (lf 9371954890327439704108) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007667) (lf 126450951569492) (lf 1007667) (lf 1007667)) (node (lf 3424633) (lf 138002265882694) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597573) (lf 702645114081869848) (lf 630578719320277000) (lf 1597573)) (node (lf 10994520700901422022666) (lf 1008889885857857560) (lf 936859785516154954) (lf 10994520700901422022666)) (node (lf 8707854109071898132676) (lf 1116998268757737524) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224480056518695862450) (lf 139646433312854) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 95118293082253) (lf 15436177510) (lf 5682263784414951669772) (lf 95118293082253)) (node (lf 102266595197074) (lf 9150593952646429409308) (lf 102266595197074) (lf 102266595197074)) (node (lf 8120967255) (lf 1116998268757737526) (lf 8120967255) (lf 8120967255)) (node (lf 141304358756543) (lf 1130517864806744072) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1237015) (lf 864793387331960843) (lf 828753600833699860) (lf 1237015)) (node (lf 1144019871287689390) (lf 136352327729216) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 7181459523) (lf 1026922976333479994) (lf 7181459523) (lf 7181459523)) (node (lf 3211553) (lf 1130517865746268182) (lf 3211553) (lf 3211553))) (node (node (lf 8117414155484147122316) (lf 136348770959450) (lf 7674638258362913259556) (lf 8117414155484147122316)) (node (lf 1646665) (lf 918828887084285996) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 1035937872572366920) (lf 7181262891) (lf 7181262891)) (node (lf 3490125) (lf 101166881873968) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630585349) (lf 1116976279532273688) (lf 6493947543058389352456) (lf 4630585349)) (node (lf 59926403964965) (lf 125354795368476) (lf 8560226106682844512324) (lf 59926403964965)) (node (lf 14027448523) (lf 123151745450036) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 9372063005305799114848) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302667) (lf 918828887084204043) (lf 6051225687487578062860) (lf 1302667)) (node (lf 16644513944) (lf 126455380754476) (lf 16644513944) (lf 16644513944)) (node (lf 12691900407449786056728) (lf 125351037141046) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3195139) (lf 1130500272888872972) (lf 3195139) (lf 3195139))) (node (node (lf 1677910025) (lf 105558888153099) (lf 8560226080294565445652) (lf 1677910025)) (node (lf 1153027620231151792) (lf 136353133035596) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 130307766132933) (lf 105558888316992) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309867) (lf 1130525562596212762) (lf 3309867) (lf 3309867))) (node (node (lf 158336117375004) (lf 136348770959466) (lf 936849888703545382) (lf 158336117375004)) (node (lf 57729259970569) (lf 900814489246040108) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906480301) (lf 1008918473831350348) (lf 15906480301) (lf 15906480301)) (node (lf 3490139) (lf 1130525564072607792) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221798021) (lf 85771235835932) (lf 7231889363602151653384) (lf 13221798021)) (node (lf 130303739076749) (lf 85767678771228) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556881) (lf 136347495645236) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153058410180968632) (lf 16443179131) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 936845489248239752) (lf 1144008872681259052) (lf 7453250294686092181516) (lf 936845489248239752)) (node (lf 105015911276699) (lf 17046683700) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701915) (lf 123152416636982) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326217) (lf 1130494775867523092) (lf 3326217) (lf 3326217))) (node (node (lf 101165338624136) (lf 1008918476045942860) (lf 7674728322658879438870) (lf 101165338624136)) (node (lf 1017928978064244931) (lf 17046683734) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7986798631) (lf 8486511185782886891584) (lf 7986798631) (lf 7986798631)) (node (lf 3359031) (lf 936838890701586468) (lf 3359031) (lf 3359031))) (node (node (lf 12013854883) (lf 10201235480) (lf 7453340383171314171946) (lf 12013854883)) (node (lf 58829979639883) (lf 94564040491052) (lf 58829979639883) (lf 58829979639883)) (node (lf 860209) (lf 139646433149012) (lf 860209) (lf 860209)) (node (lf 3285391) (lf 1130514569895690302) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138699) (lf 12482723851) (lf 855758700689211400) (lf 1138699)) (node (lf 167130062790700) (lf 918820093004709916) (lf 167130062790700) (lf 167130062790700)) (node (lf 5704818709) (lf 102260621656118) (lf 5704818709) (lf 5704818709)) (node (lf 2105565) (lf 1130494775062216712) (lf 2105565) (lf 2105565))) (node (node (lf 7748434236364146507923) (lf 139646432870411) (lf 999876089399001100) (lf 7748434236364146507923)) (node (lf 35738356244535) (lf 12482953274) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338129) (lf 864793390150582330) (lf 6510338129) (lf 6510338129)) (node (lf 3277077) (lf 1130531059751780372) (lf 3277077) (lf 3277077))) (node (node (lf 837756402512576650) (lf 9328869462) (lf 7674611231267590848538) (lf 837756402512576650)) (node (lf 112713432342661) (lf 15435907174) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282196222757368004680) (lf 109958277005384) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522881) (lf 1130517866820010022) (lf 3522881) (lf 3522881))) (node (node (lf 125355399856260) (lf 837753097467379736) (lf 936845484885590064) (lf 125355399856260)) (node (lf 12249124497688531386436) (lf 1116987273641803820) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 111830139851395718072385586) (lf 1144050653250650196) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3187075) (lf 134705744511046) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p36383 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25c9e1c6ed0ffe1b829e0c089009a02aa9dfc66d0cd634ac2e28d28a77b018c33c8677277601dc0a6819aa77719e433b804d009e067a9dcc0390d9201b410486d500261af43c58396a60f10fc9835379886e10ec7fb46cb8f2a02cc36586f68d931cb439a86bd0d921b543c99378a76f1b149dac6f101654ece2f08f98a76302cc37686f10d7a1b1436a878f26f34de403653af868e4eb605983970de24eae3f8878ea7531cd43e38792a74f17843358f7f1ff64e8c21d87350d921e4c1cb834b2672401a9d2c1c504694e8e0e58208a60f022498353a18cd613ea9cfc76504ea4e760178234a73710ec7d753998b3e0d2c26383e6a5f3022c97c4a49810a08ec3a44205840a29229cbc069000604929cac05125194e4e04a874b84fe1b8c400874aa723013c03a5361811e10fc0684a49a67e4c2413b80650cf219dc336866b063e0c9c1088329017e03340d681a5006607140ea819d07e64d847968ebf1e923e247df8fb5030a131c11e8a48a6c34e449b09367047208ec75b53918cf219dc0ce8ebb1e863cac7cb8f9b048206142638a48840b09dc03292ed04094e3e33c86730cda19ac1a1831ea71b4e1c0595383a70602ca9c5c7f10e094e263358b1d0b8a2c829c3c705270b1fc437853838de64e069558124a6ff178474f537d8d921d429bdc5e11e794de60038396a6ef167c78d53758106021479553738ffe1c029b8c03d027e4dbe034936d81664bde97b86d4840b08149b5c27726d3019410847138fbe1c4a9b3c085086e167c9b2c22126c71b0439d535f84ee4c729aec5c9170d3d4e7a98e7d074e3d5a998c66d0cd6087458585cf16091b363358ac1158a173c55f4205805e4c64019801d0cf219d413b808926ba098c102866d0cd60bf418f92f3064e0ca405580cd035a06a40c083f30d9a3c347848f211e0a02149af46cd8cf219d4131933126c2167c3668af4a6c302147da8f5b20124d7e11c843d0e911b36336866b0cc2167c5608b0716ce2e1c14c863b05661d843668769059e131c7b182391f7d4cc67958f9b1f2e020c074843d098e4cc29aec66d03ba08d29add3370e394d66336866b06620c7a9abc275064d4d56138931ca6a719b4335874926a30ca418f534f84ee0c9a9a6d3110e594d2e2c181fea6934bcc03a53478ffe1cb29a2c06100e94d0e400870ea68304dc0dc533f8cf219d4336826704d6023413a933aa67b09ac99dc1d704694ce622184faa66f1ffc3c55335885a02cc37686f10d7a1b143d0878f08a613741ca533390021bba998c16b0e1e1b06360932f8dde02ca996c6bd26571c740dd531f81d24c7a994c1b9264f02cc97b871ca64b19b4991c08b02f54c8607480b3263f1bb437786f10d7a1b04362871d0e1e1c140dd816b09ba049a98ec66d263719ac1935319834a1d9298bc7070fbe1cca98ac12500d24c4e38093118ffe1b52987c71f261b200437d530b90261faa984c66d25ff023497f530788160fba94ec08f25394c163648734a607013403a53018e6a02cc36486f4a5f319b497c52ff84ea08c20fdc1fb003a080a97ec08b25f14bee0e58206a5f303d40bf474984fe02cc3a492f78ffe1bb297ac05501554bce336866b25e302e405d8326a5df019413b92ed83aa084203dc06100f51f9e032827703aa084a367c6cf0fcd4bae33a86130c060144029854aa5d3007c01981f8a5cf014c93c46d390221b4c401c8030ce11d963368321811605fa18fc32101960c7a368c6d10ec94b5696a876683c3077c0f0861ea58f0bdc96352e58142109a971c62f25ad4b863fa8755900e1d5296fc0cf09f14b760ed8034a5b718ec34d52d98ef21d7e409875ea5af198c34d52d590261d4a94fc2a30eaf19c494f8756a5a7048415a47ef8fde17fa3d5c7f90f551ede3db88130e294b4633586430d494b3e40987b6a59b1edc40987f2a59719b417382e9053608ba964c7f90ead4b1e26c92c581420672961c2f70d1d11b6139822e88c7118c05e846ca58318ec18182b2a57f006c0188386a57b07640eb82eaa5770b9c175808d03ae09d411752b986260b9a32fc6b30cbd4ade9579099075e423a95ac7ff0e910bae33682eaa56719ac35892b185ea1a3a957c3c10752424a956c79125571f7c38352a9835604d2953c0c3019200d2952c5af2547188c29b92a18ce21f3c94fc7f91011076e0ec81db0c3d4a7622183f2a537190c278529981e611e294bc4d508454a5635a865ea527191432e52918062046a3e1c7ff0f854a3e26a8426a51b01841e78078a51716fc34752898c52197a943c6290c86196a942c66b0cda34b2941c06101b201e2940c061079a01e293fc4530f161ffc3d0527d8a12141c347527b888211ac05c84f689eb3a642638ea287d7023c1aa83ea89e313d406684f0a4f3018406d83cb00f149de03080db079601da1f5c407087e0faa93ac671065a2014403877a8c0f16fc30a860724e7136417c868ea4e31364347526f8cce0f742d5926d899649ae33887b724d3204c401526783ba08b2932c6210c9a14cc3fa87cd900e1f32931c6670b72090c930c6710e8a1fa4405525f89aa1a3a92ec66707ba134292dc45908c2034292cc8131021495e07e8178a4ab171c05952538b66494613e85e6a49f19a414c82ff059949360ee82730431492e33384dd08e6132a924c5b107fd491e22684511b81) (ReplayFast.packedGroup 6 0x3b0c0be8081030202cc21a842f08724fe47ef54819f4a0ab478645d18cda022c0bf80e10396021409287070fbe1bcc39980b30ba20832a03c66b0cda09c4a03533b993a33fa999c01501664ccc35f473f8f8e1cfa7a4c66d1e923e24046933aa8ff03b4a3f546b83ae51aaa3fc063035604ba3c3c7f10f0d51f60eb82668263018c09847958eee1e52a3dc331051951e6044866d049a08c2a3bc0ed02314f0e9e180b2a8eb015c12881d703f151ce07280e31e4e4be478353db8cda4f6c092808b01c205f2a38cf8905923e92a37c08d288551b606a82849d8306040c293cb1d8151ae336808d049608caa34d3eb03714e0602d9380a8cf0b240b44edb807200ec76d8eaf27963b92a32c09500d6518e9cf86e4a8c303a4092545f8592087aa2ec47309ba1332a15c0652855516e065944ea8b3021410f5435a86a02caa13c621284d515e3b280ef0341510e3369442a8ab105c8074769902a201c3b4545383720494a28d38b0e41513e05c828ca89b19dc335867309e213ec22c8512a85319dc3399428a8970354a1f54498f4e1ddc375544780b60462a22c26f05194f2e04480d504ae4f2aa21c1dd04e608d2a20c4fd09e150b697c942ca87f095c144543d84de0842a1dc64d0ce21fd44038804a5ef02cc97b806aa873006c0269437834205f2a1ac7df0de550ce33c867302a60cf29c8c0b9018a4e42a18c06301da04c2a17c6790ce6053c19e542d834e1a64790542b84de4bb2a13c62f0c9905ee045866d02fe05ec33c8677005e006c077942703f150a6280848709b61434708542784ae0682a12c8150f73201c3dc47f78ff21fdaa11c6f501654b8e79892f91e251a6e3368b070cd62e1c34d830515e91a6e3368b0716ce19ac5c3866116b618e4271869b102a201c3b492e28f53201c3d4541f8c4e0a5415152b587e63f7a942c2351f193276194866d193a507c94247398e724ad413f54218cda50825d6c66b0cda2eb460083011769508667f8c9d8cd6327417f83051add32763358cef06023272a0fc303190d507631c84e10d35506e14a82a0a83310dc7ef5417811619b41198231005e032c3b2541581de05fa97cc1a325f15046045866d2821504e045866d007200ec7618eeb282303bc0c5817ca81f0a6418282cea5c70b3c14a8ada9023204c40892e28df71bec40086d6a81b3cac2cf8f3aa81711c493444f589ea39e2a04c4391ef1501e0d28326a80b034c9e053ed81de4c629c0c1d503f14bd605c80bf25e93b5e76b8eaf03063aca76bc187030a3b5a096c063035204b29aed38126b94f6e09280e901c63b5a9aec6f30e6602cc2ea820c8d9b4fb436653498ffe1ce2366c66b15891af610286130c161af42b69349009a014499f93090d9a4bce97993db1d754d2635e806126914d4e0698074953703340678326904706b427d472d887610c421486c5a7c24de235eca4915361af4362843b1d291b165248a9b0d7a1b14740808526611b16336808d04ea08c411a8237005e4c649a980831cf11af633686bd011a09d41188235267e0094017803326321b149fd8083104604fc78046c5885210c421b843d07e6401c80480d7035a034235ec66b26ba1b142148431086e10ec7ca872d0d7a1b54a018f1b027e27b42e989e8a8074f8478c8039280304fc034535d810a208c09f8f088d8b19ac05986ed0de21af436286d50e624cc4784813f00d227b44f480050b9e0822998c0b30de21b14398866b27464d4c2a7933126b94ffe2b093fd96fe17145c153fb811a09d43368231046e4d4a9fcc3ef27c20fd49fbc039012d4fd60e5856104194fce3f88730a7e33c247708e8127df04ec09253ed8b8a2b02979c24104763d0a54dc66d0cd606a418f92f3064e0ca406080cf04ea2a6a988c15100e92a6e97c937500c619e433b93111e562a6c096801b01da01d4770819b1d02060c0a289c695374be4795813702a2053c7408ee115364f5c9f5c721273f1fc436c5311a5f24e7c9f5813702a2053c73c872d1dae4c449eb53eba5f2018c096801b006203b403a83f31dae39e479d81450b3e27a29cfc063026604dc0a7872d0d7a1c7454dc66b037207040c184fd09ee140477d472d8cd61bb439680b3274617442ea8b8694930814336866b27ca4e7c524806303524be4793831f064e0ca406080cf04ea3d9c54d812d026e053c76f818326512a6e97c8f2727ca19e433b866b006203b41f98edf03363dec0c1859f153602cc26386ed1f021af427b871d09fa06fa9cfc66d00fe020c0428f271ece06949cf53e98b3e3dea524c2051e0e4f943368a491ece023413a8231046a4cfc00e8025005e075c98c8f411e4e020c9b88e7f0bc2177c06980791efe0f3c7c24a49840a3c1c9f2866d0cd6021405986ed0d7a1c7418f92f3065229243a48eb9046e08e42f085df01123d047bf8f8500ae4e540558e7f03024f9e09f81b8a7cb10ec7bc412b81664e1c09553e38cd6124c27d8f808ecf204c3b350018aaa158480053e1811e0fbc764840b1ff54f7e3358d690b9235ba9eec62705424b8432653db84723ada9ecc5c919d14f5e01d8068a7ab3dec2b08ff6a7a7200437153d19e4e4f3e2b08f34a4d317fc33892690fd54f3637680b28da71b4c34d530b8bfe4c2c3e553cb80ae02aa9e4c08503964e8c110872f278f200439d5385a70a1cc29e2c1850166)) (q (ReplayFast.packedGroup 6 0x514c3828eb90302060c3f88edf0ee24bd4a4b8f67060f0b241834391823e048c0d79401027e032c1c88f271ee251cc75c874f0302060c76f92f5292e4f940918f271ee23d9c16486790cd619cc336833f2842527e2e28d02a92f08dca3c82511ed63d0401e827f00d24e7c3a6474fa8e63ae40918f27280204fc06580bf0cda06e49fb872305921f7c7b3874f046251e411b827f1ed551ce0918f270106500409f80cb017e19b40c281b927ee1c8c16487df1ece1b9c1188237007202529f2c083019651e49e58f671e820b240e493f703063b7c97a8237043e1cec40093e5265d4fde0748083292205a21c8c123027e19e433b8673055a3cc404180e927ee06040ce949703720cfc39087230fe21f7c36c87050de6049c059947300d60e447ee54738172032c01e943f1e9d4fde15693f6a80319ac336832928020c7ca3982ad292e4fde94293f70246047c0d7949b8cee19ac33994998a2613c29fbd3f702463cc40748083023e06bc09f80cd017e19aca4d806b0daa1ffc35d8015068a0fcc2788fdf09fa5262a4dc0b9017e00dc01c803f1d8652747ec549982463cc4041806b0daa1b643ff87f10d761c8400a81bb0692527c7ec5285819602fc33681c503964a129fbc39f29323f849fb83bd1fb14fde0918f3101d2020c09f80cd0172526c09387010ffe1b8438e949f037613f423283f5082e4fdc761549f817202fc0c181851dd63b0c02a949d882e02b2a4bc1230cda19ac18f82ad1e6203a409f8181292e06ec39087f10e0a049ca4dc4891fb952661d68fdca92f048c336866b063e047ca2081aea92319ac38788010e3e520ea2081baa8e70ca4336866b28020c7c09f81231e4e3dc404180e905fe0c0ca39818102d21c443878d130fe22004382871f024e12540dd547382463c9c05c80bf0cee19ac339866d14de060c0c281b51dbe3ae46938055015a144c20b845b1eea0ef46825401827e048c3c58f270106518438387df0de64f940595315807a01a27a9c039030a02523c5c13f0e11048e06680cb017e19b40d281a7262a520c091878b1ee23e04a4794011ece505c11a8237005e00cc0be83f303023dec0438f53065652547b5949128f21f7c75c86e701293d4e09f948f0372514c39194730fbe3b7c3739411012a3ae23c5d483034e51bc3c59487087a3d4aa43c6770ce6021404080871d763e5c7ca93070926143c7cc850313053d4ea41813f0246520c05f866d1ea605f40709382a8131bcc0594f5383021e2c0598123290619ac37686f10de61ffc3f887df0e3a1c1409494910376138466d478ba8de048ca4181a7034a02e406580bf0cda3f8c7cd813f010a1e2c05986ed0de21ffc3f886e10e3a1c14a43812506520cac070800301c63efc0be8efb050a0604a088237012a3b423c5c1a7043310ec7fe4123a9064c540d380cd0196031405f8f531f0251bc09f8f9b010a522c7b1803d03924dc403486d50ffe1e2c35d843720120fcc7fe8033068a0d5410c80151fe2153c09183a707313d4e98a81a5019a032c05f866d1ea63dc4a04948f28023d9ca0b8235046e00bc019817d07e606047bd8087265e200437180951d7251e47b5832b0e91500698a940902c21a6c04280b30de21fc43c7940127d1523e01c803b1d72504476f5401a62a5024a4180cd017e0fcc7bc834506aa124c1ca83a71ee93d4e21e948f007a3d4c3c587ff0daa5004a41548f9ea61e3c3f886f1293202140594f53a906032c062948f292e4bb406680bf00ce3d6c1f98f57068a0d542498f5307295266a37948b1e85525ea47946f2906033406580c5017e084401983f31f2e02149b8548fa8de520c0b0869b010e167ca4593711e85522e06580c525d9520e98a81610d36069c97c8f071e4251bca448f09010a02cc37887f10f1e4ddc06680cb018a02fc1f98f1900660d141aa82191e2e153ca16c3a7072d4e962a78212a72f0ca41465315834e4be40659483272e3c84a449315291602cc37887f10e62032c05f866d25f6081c9d28f08a62b4be40d293971e26520c0b0869b0cf219cc19f8f0d0656240ca1647098e121f1c39a8207001e001498a5397a906069c06580bf0cda523c09f87090f8e1cd497d8207274a3e6a384c6dd0e124e5aa47d48f290619ac34c8af8a70b4e14105548fa90606940d380bf0cd619b4a098fe3027e01a436a86d90db61ffc3f887df0e021c84a4881250252336c07084e1291d5256335866d19b60c0463f54918e461c1c05f866d027e049409480e109ba523e0be81810375521e05f866d027e04940dc80e1290d520ea4181610d36069497c86790cd619cc3368f13291e0cfca40832b285a247c1828948a85b4be40d28f130656069c79094890cd619b43a48237282e3c2410e942d1a05523e97c81a71e4252240b0869b019a032c05f866d291602cc37687ff0dc2523c75880392922051476a80ef02fa060404b809507ea08dc1f794171e36524e2cf8f08a9234be4a478eb10072069c79094890196522c9b7548fa5f2069c79094890196522c05986ed0ffe1b54a088ed5291b00ec0a28068a91702140408f0928f23ac2a44c4391e31520e0d282ad282604fc03486d50dae1ffc40086ed0e021b8ca415487830205f2a41c1a5027e069c7f194831dd6038c09384931fb9521621a80b2a90706940d38fe3019a02fc336941101de) (q (ReplayFast.packedGroup 6 0x1cec16494b5043e08dca5954b58432032c06281c5042152ce2e694b18172032c14454ad82460864a379375087602cc37887f10f1e032c06294aca95f02cc37887f10f1e0e9c1a394ad872e52ae2a78216a9530ca414254a7843251bc09194a5a81a1a6aa51c59f07cd527605c80bf293952861639268a7ef048c10c946f27ee3caaa4bc21928de048c79586790cee3aec0ce8185153a3e6c9fbc1ab1e1204fca3093f705fe06e254ec66b0d32131c54e542d819a02fc1f980332859525637887f10f1e0d1401983a7274a0e5aa44c13f27ed51ce9ac8fd4a8ab4d6478853cfa73e1e922e6c2190b9a4f3c1028fa4a8a7074c0e885b924d10f861648011002605bc1f08224a79f048c2e68f2d043251bc7c482c9019a032c06280bf0cf219d49e78fbf03563c3409f93f70302060c0c28ee51d7e522c13192f4a79f51bc7c482c90cd619b434c8d25098e3ed41f9803304210ac624986991a350aae15882ab24d14ad610c946f1f1a048c9ba80cd017e00f40e4801504420d142cf92b48b9b0864a3780cd017e19e43398675040a0cfc9e785cd06563e34a16803303aa0fcc1318fdf0b3e2b022e6c219040a19cc33c833f279e1732a16c2190196031410845cd82460864a3793750e9219ac2e385cd1add4f3e13e93889ea73f8c0d58f129e9b4c1c7ef4f4986560b245d545d38592140c67d43e5a6ea3cac1c8c1cb06a50d4621c8fdc84330e440d485d302460d447c08fe31e7e0f947cd82c904320f947cd81cb02463cfc04180cd017e02cc37786f110021fc439d878f044a167c80483f31ffa0d141aa8561285a3fc21f2c1231e7e020c06680cb017e19b411a8033038a0fcc804843706a615847fe4351872206a433c866b0ce610f47a9833f06a24f3c04180b30de21fc43c783e51e923dc47bd8f6b0d32514a7a4cf4d0ce619e40d4833f019602fc335866d038a071c94282351e921a647cb94538656131c6ae4f4d887a020c339867903520cfc1a985611fba3d3419594530e9d3d36041843d1e99514e2638fb4a79f19cc33c839103520cfc21e8123019602fc335866d1e4e3cc47968f2b0d320cac11a8949038a3d321a8c6730cf20e440d48f53067e10f4091808506a23c9c7988f2d03960cac7a64f53887a048c06680bf1ea61a6c79393cf26ea503405983f30de24f4479a834506aa1fc4799878f28594f3e09180cb017e19b411a9479038a3acc04093cf06a53d4e21e808301661bc43f8878f06a20f9437987df0f8a1bb43ff86e1072206a406580bf0cda514c34c9403098e3e5c1189479046e3d4c76554538106032c05f866d1f1a08c4a3c82371ea63b0aa01c50109cd122e248848b24d150063358f8d1f2e1a642638e2e87cb033406580bf0cda0fcc019834506aa08d47c88f670d263e521a8c43d010602cc37987df0ee61bc43f887310dde20043cb873b0dda1ffc37083910352033405f86130c160d441f783f30ada0fd41f28355088e4c1ca0093df1d9206149fc540181063dd475c803f030a025a9efc56127451a4e2b0942c87cb174c1c886730cee143c05f80cd035210f404180b30dde200439d87970de61f7c3b9835107de0fd437687ff0f421b84335866d07ca1a6416483091a56349c0da850327f215847bf43e59fc23f7428183ad08a50d46041843d0cc219ac33693011ee24a147308fdf098e167c69182211c660f941f382cb0d260d42980c6610cd619b434c82c91a4a0c3469684c7098a16742cb8f7b1cca0aa615782a924d11ba62cf8d228723174c1c881231e023c1c79080830dd2522439ad3df06a74c0410443518b720d441a992688ba70e440d58f07035a3c4c2e98c9d0e9e1ba40918f0101060334a0087350f8e1bd436e80b307be10c421d94031e355006335866d040e0bfc1818b0a8ba70e440d58f070dd2174c10493df8ac23c6292ac59f04491ba606580bf0cda07140e582351e11174e1c881ab035a3c4c0918f01010619e433987350f8e1bd42e9833f24aa50822e9c1ab0722048c78080831e0e06b478987350f8e1bd405987310fe21dc439e86e927be3c240e582c90612174c11253df824606ac7808083019602fc336823128f208dc7a98eb0a71f167c7c64f4d81661bc43f887310412170c2a793de992b0e7c03647ed900e1fb42ff4a4986022b823a8c237043d1d3e335866d292a0bfc1818d24889319ac3368c951aba0c1467c4391a8020e44224874f26b23dba3a7c3912802112436ccf6b14924e3a224c13f08921c8439187f10fbe1b6439886f30e9d112609f84490e021c1c3ff87df0daa1bcc399874f80d2000400280b30b960822224c13f037206040e094730e9e06b409180b9017e525c04180e9030a514c093874d0ea23d343f887c71da23d8c36c86f500ae02b4034806f016600fc22494551fe1525e2808f3ea8e719b43a7813f0246032c05f93150daa1b643ff87f10e021c843a681c10372514c796827f046e08e41188f2aa8a706040d680e9030606140938f4d1f7e3b4477d827f263f08dc97a4f4d8cd613742708b6a8e9f06b409f812326b23cbc7ea80e90e9e3d3498a86d50ffe1c04760c487024d1d3e0918f2f010604fc06680bf1d8206e498f872301661f7c217843508721b9c9fc8fca87231d3c09f83910e114f962e28cea8e9f0e4408f8123035e500409f80cb1e4e3dc4074946128e6) (ReplayFast.packedGroup 6 0x500e9ea8352a7ef10ac1a593e1875a0e5a9dbc3311fa94c76075931c9eeb10e49db878f0e620e5c1d393a31ee94e6604181231f2a3e4401c843927314e961f783f307ea0d142e65399874e139e27380b2a66b0e9c9d85321864e3f7a7a6cfb51f2e0bf433c86730cea19b406b833f1d96099c7a4c23b1e913c5e0358137025d3b160e2801303960e5c9d28f7a8ea3009c06846c584721b322e6c083075a4cd2273c6f1273e01b2158c66b1f1a3c247cd84930d32382a10cc66b0cda0ac20b1cfe31fc23b0c2638f4c82473e6c75d8f99098e4c1c7cb40eb824603ac79a81631e2e03ac06686c51d8a08640758163035a1734091946f26ea02cc37788010e761d42155d3591f15058e10c85cd01d60aac0b1812328de4dd405984e726b24c829a8c39f00d54c860758fc889cf1bcc3ef87c50dde200439d870f26ea06bc273816d14520b247ee4a298de61f7c3e28f8d1f361a64a0144e789ce1d467ee82c90ea1139e3358f8d091e3e6c34c84e7036a06cc6ae942f14514c7e37b80b2a5eb0b24330866b0cda167c26384c907c234b4111822507c639a434a94529ddb3c842638f1a82c7058c7768f16a56b10dc78d4f17835606b40758123043251bc9ba8f191e2e04fca484f179e323e547ee80e928cd3bb677680eb019a1b160c284310d891b0e3f886c29ddb059c07585cd02460864a37937501661bbc400873b1d8a1d460c08183030a3bbc76493cb25ea1d447ab4ec5843251bc0758f9482c703ac091821928de4dd4335866d0556058c0d780b30dda1ffc38e8ec51dda4ad47904eed9d8a03ac0b182ab01d6048c10c946f26ea3c6409f93209d8b03ac7fe8123043251bc9ba80eb0556058c05986f10fe21c14263816502ce033433b866b0ce619b478c8ff7291606149f084dd09c6111c2878d2682c7086407582ab28de3e54091937503523f7416480b302c61bbc400870f0e7605a4007821f046e3ff4091821928de4dd405986f30fbe1dcc2e680b901961a64a548308855710f47fe4163843251bc0758f950352048c9ba80b30de61f7c3b98ffd1fba0b2434c83090cee19ac339866d036a143469340eb82460864a379375087603ac15580b281d7058c33680eb1a4619ac2e28d2481d7058c77680eb1d8a3c5c0d694891e253c5e21d8123043251bc9ba80b31e2e3b160b28ec482c7058c21d8123043251bc9ba931f01663bb407585cd02460864a3793750dde2004387816b01d25154789531f82c610ec091821928de4dd405980eb0cd61bb43ff871d1e2e136c0d68f53027e520a78bc6ed0ffe1c7477681230cd619b40d78f17256b04fc9a881b89e2f3bb421d8219019a032c06280bf1e42131c78d83f3292a0d5478b4eed81d610ec091821928de4dd408f81a91ea63e3405986ef10021e5c77693991fbd3bb6091821928de4dd421d80eb0166033406580c5017e0fcca4a83551fb1058e0b18ec59d8a06b476281a90b9a08649ac843b024651bc9ba80b30de21fc43828f112916124c7ea4ec5830203ac21d85cd02460864a379375030606140598eeb1d861bbc9e592f510023d3c11b86bf0e764ad2075c43b02460864a379375016603ac155c43b0432048c06680cb018a02fca5383f3292a0d5479940eb81d6048c10c946f26ea10ec05986f30fbe1f1437887f10e0a1bb43ff871d055652cc7cc8ec527ee3e6c34c850309cd3b6e11b82889d8b0aac0758123043251bc9ba843b01661bc43f887050dda1ffc3d0871d019a02fc7cc83ad27ee3e6c26385031f2e114c1f3c3f507dd0aae091821928de4dd421d80b30dde200439d870f0172032c06280bf03020aac1f38ed7091e0b24a57816f001e039410f8eed046e0164055448f83063b821f3c2ab030203ac091821928de4dd421d80b30dde200439d870f017202fc1f382c902de0614008800f1d8a087c11b80ab295a0eb476743e7830203ac091821928de4dd421d80b30dda1ffc3d086d50b9a02e405f8f99075a061475d93cb00aa02b47a183f5007a114c0d9806a85570604091821928de4dd421d80b30dde200439d85cd04f6059c1f381850556001401e8edb1e863adc98f821e855703ac33b8673285a13f428781ab091e0aaaa4bc3ad027601aa155c16502460864a379375087602cc37887f10e0a060ca5a8ed508e60aaa247c0eb0ce619dca16850f035613f410c946f02464dd421d80b30dde200439d81670de21fc41f3818502ca06043829497293a123c1554e6787ea114a155c0eb02460864a379375087602cc37887f10e0a1bb43ff871d0daa198409f946100d607041d68c9d1f32399c2cb859d055550b633584f1285952de09d8126a96b060ca458ed4a93b048c10c946f26ea522ca4bcf091d623c1497a875183921d42a45c13f024d50b609180eb02ce060417e81af03060614a168ec501da046aa16c66b0cda3be477d85030d32349a762c21928de10ec09193750196031402e8055295e3b121f3d48b043103ae091821928de4dd421d80b30de61f7c3e286f10fe21c1437788010f2e1c3c37687ff0e3a1984335866d285a529ca5a8e5b1f2e0d2ca4b949d27ee3e6c34c84c707ce34940b584eb0b36165416380eb09231244934549d8dda1ffc36a85cd043251bc0c0818327963b847a18055007a52747c883a700d952d6a1694a72967048c10c946f26ea10ec05986ef1002)))) (q (q (ReplayFast.packedGroup 6 0x403a349c5531a51157e7c086130c1619b47fe855b8ada12462b08d2883fb09b4a3c41cd8136402421b81cd1fc607f41edcf8128e608120fec09b03fa3e6c04183db26623efa1edc0eb0cd619b413893b7064507f6075866b0cda4d5a0e6c09b086e020c05986ef10021c3c39d8797039a51bc97a8f9a839b026c21b808301661bbc400873b1f0207347cd859f0592072c11241cd81363e0421b80830166132473481fd1f7e176c0e68ffc869f166c934430d80260d4a0e7c55f0ab649a20e6c437010602cc37887f10e621e3c330834b0ac20d4c1ce820b039a073c154c64124d107f604686ef10021afc37687ff0dc2026c041866d04da51e411882351da208dc0e2803902cb3b3c04a83db02c7059400a409b81360aa4186834f011e10f404180b30dda1ffc37081fd040a3e942f08fe10d26058a1f3c23b07cd07f621e808301360aa4186834f01661bc43f8878f0dda1ffc3d080eb04de173424886f501d6173433b866b0ce619b40fe942e8db3170c262c3ad011e1b62248c0eb04de173404184c502ce0b2c24886f59fc24d647e9449184de02cc37687ff0e3a03ac37a80b30dda1ffc38e87a10de21fc43c7826f126212442ae85590bb3198433585c30bb249a43128dfc89230eb405986ed0ffe1c7437887f10f1e12441cd832909ba06fa498c0eb0b9a19ac33684df03fa3e447f0434f85921a641a746d9a7c20e6c1a284dd1cce0fc2349c23b087e0f9e1f38ece892302cc37887f10f1e023c9f0834529060fca186c2a901360c34498808f019e0fcc1aa8345087a020c05986f10fe21e3c349827109223dd42b086d88d273f747b886931fb124c6164860b0c2615b4335866d12610c3604d8935087a020c1868491087a020c05986f10fe21cc49ef86d91ee112467ee8f7926623eba186c43d0106026c49a80b30de21fc43c786ed0ffe1e8430582a90c2615b4075866b0cda173498e81fd1e9a020c05984c502ce0b2c186849083fb03ac335866d03fa39867ee832306623f22186c6ed0ffe1c74075830d0deb140c980449181d619ac3368f7109220c8a186c6f50f8e1f8437887f10f1e03ac330866b0cda158418683271cc1173604785cca63b03ac335866d064e3f82980c66b0cda3f747c8c323065206fa49ac60b0c2615b404d866b0cda0b24498c6991e991d461aa80d5084d173621f80dd0ea20fca0fec3ad03f90d3e335866d161507f604784e309be0e54229834507ea0fc204dc0eb0cd619b404d81fd28de4d3c7c641fd81360aa4047843d010607f41a780cf04ea0fcc7ee8f7106aa158499a8fd8869f07f41a782a889230cc47b7434f811e19b411a803307e20fd41f9843f046208dc30586130ada10f404180b30dda1ffc3708ecf0922103c0548931055f17142e493bf02ce2a820fec09b1f1a4c747ca82a9011e033c1f783f307ea0d141aa85cd2731026e154808f087a020c33c8675126a033c1f783f307ea00cc00f834506aa026ca37826f1f2a3e447c485cd007e0e9c09180b301221bb413387ff0dc21e0c04c837125e614b40fe409b8552023c49a80cf07e600cc336834f04da08cc11b860b0552184c2b6808f07e60d541f784c5087a19ac33686991262111c9838f4d010602cc37687ff0dc2023c1f783f50cc2059c163809b27f23ae47298ebf0ac20aba498c6770cd619d4336842701524c043358930926b0aa4047843d010624d4032946f1f2a02cc9cb83eb087e3e44a4a83f2a72f51bc04784c51f324e5c05e93a4a72f51bc7cc843d010602cc37987df0ee61a64a48948906134e5c1845491a8de3e6421e808301661bd43e387e10de21fc43c786991cb61984163830d0a9e50b2a44c5e11f1150b60328216861b175c2d3830c926b182c15486130ada023c21e80830cd619b434c834f046208d401983f307e210fc49a930182ce3d3669685c31a553b3e01c8098926b0fd411b80b30dda1ffc370860b0c2615b4335809b092202a4498caa50b862a8a248cecf1d723b241d6856127610d3e34c843d010602cc37887f10f1e1bb43ff86e10c160aa4309856d011e1314330866b0cda3e5472d8f670ac2392c6958167058e169c1868f99024610fc01c83e7012d0c361d693e107360d3c24842a9898e10f40418931126a3e5ca4884c7126a3e5c498843d01060b2434c82a904de3ed405986f30fbe1dcc7a642a9898e24d47cb843d010602cc2638f7b0cd61a6433682c91a5a16742cb8e65098a198437987df0ee60aa418649359262131c21e808304ea09b47ef8fb50d3202cc37987df0ee624d47a6c32b061124d621e80831262131c1368fb50182510c7bd82751fbe39942628661058e4f54157c0b30de21fc439883530416073c15785db24d124c698084c701d619ac336942d29124c847cb866b0cda0b2434c89351262034406e8f4ca91310f404180b3098e50b47cb80eb0cd619b499086f30fbe1dcc164869906120ca4a41832b1f69520e05e828ca8cf184c305866b0cda5222a16c4c7087a020ca165301898e10f4041946701661bcc3ef877329063e5c98094919fbe09dc1388f7b26623ed2980c4c7200e4c041379454a91315b49ea8d2aa907401c1369454a8cf131c21e808301d619ac336942d1f2e4c84164869928a551562f08fb4a8a7401c33b866b0ce619b4a17c50f0a06349aa16c66d011a510c11a8f7b038a) (ReplayFast.packedGroup 6 0x1bb437886f30ffe1fc43ef87a10f1e1dcc3e286d9061213ac162848a8bb3026c1d684290d36184c305866b0ada3c9c2b093b7281a110c79f93a70bb14ede04d81fd27723aca9d3c09b1e4e158430586130ada111c214866b088a3cfc34c89bd098b02cc37686f10ffe1fc43d0878f09894e9624994b6a72f022c992817f004603bc9cb80d0a73b124ca5b8ef8a73305fc017943ca72f03540d05385a66e1b529abc09b01d619b47988f8d2673022c99c5355813603ac3368f3b1f2e4ce69ce817ea66b021c36593f6a6433dc4309860b0ada3f742b08e2c99f30cac67c531d89f63f8a224c74f08914c0619584488137026c3358b6b0b8a2d9a97ac6790ce61d3c19f84489fe30fd42334fd38d3215847174fc99f7e124c7864f918f2a0e52730c66b0cda39823cbc0b30f2e1bba7a6c2c71cc7166c2ca92689a4b0d2ca514d158cd619b46928d1d09c23452730c2c90d32349272cd385016534360759354891f3dc4309860b0cd6123a54ec1851539342e3c6879790021e5a684c08d04da034249ac08f07dd15661d68558925702cc37687ff0daa01b400283528f47170c71744eb8d3213aa371cf6703fa3ae22ecc6991c5d15661ca839b068a0d2c11193d4891f15b42b08e2f0b8a38b2165cec303fa3e32155c0c9026a033c06180830cda00bc07080ed046a05bc0b582c9091d058e0599387024d026e04d866b01d6058c27d4223811e0fca0e7c66b0cda15620b1c09b02c6398c0e785e11f5d073e075866b019e19b40e78e6102c7073c04d84410c26182c33581631fc2088c1028f7f0ada4ffa111c0eb0cd6033c33681cf013611040b18fe106460cc47e94163839e088c0b182050bc23e920b1c09b0882088c0b183ad088610a404182cb055602ca2acd3bf0b9234b2165c0eb1f6a4f549d342ab8de21fc43c786e327ed088e0e7809b0886088c7ef93591f95088e1558163017a033c041866b0cda167c69682230b9234a2111c54f27ee1e341448801046e1cec11142ab8136110c06781cf01d619ac33693210852020c0b180b30de21fc43c782cb09924fdc2ac855d0b9217620b1c1cf02c60aaca3782051f190aae04d844102c6110c21482ab12691b8e2b085e11ed50aae7a6945482c7073c0b1946f05563e320b1c09b0886110421480830c26182c2b686e31cb21c940b181fd1ece1b2c49547258cee19d404883f9084619ac3368d0b1a1a173c68446e3839e026c21480cf010603ac335866d02ce1c94371816303fa3e3419183311f15058e04d84430852058c75d47258136110c21481631f2d1b8e01c83f9012e1b8c40087a30e493d5e1568ec58b3e321a731c4411ff5395e032826f01a1156e803859f0ab52c1e164859f0cda2c1a0e8c70f0e761e5c0e8455b8c26182c336855b1efd073e04d866b01d64ce40e74e538772114a0e7c09b01d619ac0e7842909f524be1958cfe839f073c04180b30dde2004387873b0f2e24bc0e88ff6839b020c0e6492f813603ac335892f09f524c639d808300260d34112859724d924be0e7808301661bbc400870f0e761e5c0e8893100ca1bc43f8878f0592026c0678441200e0eb4762821f046e51541f0c0bd03a7033c14441d18592020c330866b0cda13241f0859f07c6089449782231a5a0fd42dc800f0392074c0e882370d2a05a40c0809324d2394c72b8057016124c60e7808301661bbc40087970e761c3c16486130c1615b44988e59a7aa4efa498c60b0c2615b416480830cc219b426483e10b3e0f8c1128d29044616e40e581d303a2157472c92688e4b19ac1d6944108a5073e04d81cf0cd603ac99c41cfa6f2026c04180b30de21fc43c781cf28de3e5c7ca946f126211043928935a9123e62498c0eb27411c96137946f00ca11047cc94ab27ed073e04d8931126a3fdc04d80831ef2132405980eb0cd63dd4046866d046208d411b81c503ae1bc43f887310dda1ffc39286611cc63d5c01e81f303e2082410385af0526073a49ac08d010602cc37887f10e621bb43ff86d501d619b47a68f7b27aa082410581c5000a0ab411a80691e36031c49a4f4d810602cc075866b06963adc7a68f75819e13ea7a6c08d0dde200435f86ed0ffe1b54041866d046a007401781c503ae3d0401e801500d2039409b81191dbd3ade04680eb0cd619b42b084fb1ccf033c11a8165838a0d4a0b1c08d010602cc336826d28d607f41188235046e07140b18ff70dde200435f86ed0ffe1b840418f571d9200f40b24163810602cc37788010d7e1bb43ff86e11cce00f437a8f7b1d720d2c0b14e678dde200435f86ed0ffe1b840418f5b1d6e0d2c01c816382c60252498c08301661bc43f8878f1f2e3d9c7ca892b81d619ac2b093f71f320f9e22084fa87b70ab438441cd81d20ab4095409b813607347fe893107ce3f8c1ed843b0106072c37ac56106a50f9e04182c91ffa10ec04780b30dda1ffc37086f51f7e17848079307087e0f9c76846f58dea3ff421d80b30dda1ffc36a86f10fe21e3c398892b00ca1bcc3ef87730dde200439d80eb04de17348078e6729564f82733c26f011e0d1400983f3044a02f42e2830892573ff421d80eb0c26182c3368f810ada072c2b0820d12560e5c15680071e4201ac49ac137026524c604d81cd1ffa10ec04780831f36510c7c085610dea4ec47fe46f59ffa0e9c1d68ff107d6)) (q (ReplayFast.packedGroup 6 0xeb410e946517ce02a475f43ef813603ac3358f0126ea10ec05986f10fe21e3c1f78223068a0d5479983a7072a124c27d8f3e8bb3026c07592f926ea10ec05986ed0ffe1b541f7822300620d54799803f074e3c5a1f7c09b1e5a10fc9bd42b18256023c04d80eb0cda0ac479a8f7925f205fc07785d8856304ac04780eb0cd619b41f792f902fe00c41f982b1087e110c78f8f7f201e0ab434c8493199d0fbe04d8f2727a210ec1f283ef04460d5479983a70b3b24ac364800b801608221f7c09b08764f44793860b0c2615b421f84430e0e3cf49d38998825704ac1f78ff68ab313ec80443ef87de04ac04d869b28de167c7ca43ef82561b64336808b01d605fc07792f90dea083409586d9137610dca0b80870cda022c075817f01de038497c80b30dda1bc43ff87f10daa1c141f78559291e3c1c76f813b00d1156604380b30de21fc439886ed0ffe1b8411b809b0d361d242e1874f06a6082c1ee8005038e0ab404c8f0504a23ac21f7cf0d1dca16747b5412b825651bc262866d011603ac0bf80ef25f24de42ac83ef1f2e3c6c7788085007604ec05986ed0ffe1b541d8806a87df03ac33584fb010e02cc37687ff0daa026c34d92f90cda022c075817f01de11042cf83ee8b9b0cac0dc4559898a19b404580eb02fe03bc07092f926f2026c34d8559010e02cc37887f10e0a524c2cf8ee1274a3e6a2accf971e363bc480480850276124c0b144eb9f6a167c7c4412b8e1219b404580eb02fe03bc070802f25f219ac39984fb0e12022c97c866d01d605fc01780e101de1ccc9bc875101661bc43f887050b9a083438492f90ea219b404580eb02fe03849bc84eb0256505c11b85588ea3182c309856d010e3c6c80493d50926261a2acc60b0c2615b43a48561277e0bfc72c412b9f6a52047868fc9010e04aa275c70901164be433680eb02fe00bc07080ef0e664de42ac84eb010a072ca0147338cda033c9aa47098c16184c2b693790136131479d8f270ac2021c04d866b1d6e3cfc34c8b828e0f02343368e668bb33c642ec8eee8987130c93446f59ef63c6c77885d9855a04ec3844559869610cc043866d011603ac0bf80ef01c24be405986ed0dde1bc43ff88010fe21b5435f87050e620c242ac85cd9e0e3b7c9f194b68ab319b404580eb02fe03bc07092f90396005401d8ed5055a4bea184c66d011603ac0bf80ef25f23b841848f0887df3b847848f990076525a184c13b27ad083604d869b01d619b41068f3125c6022c0bf9413006203bc775813b061202142cf8fdf07e63f74214843f1fc20eb497b4309841a4d5c1368f8c841b03ac33b867506120834a37826f0dea17342628447011e0fbc1f987511cad0836184809b01d619b42ac820d011e0fcc79a803102fd08362ac830901d6176437a826d0cda022c075817f01de038497c809b0d3626ec7ca8f7b1e363bc40e582ad0276049438387df0e66170c10649bb8cda022c075817f01de038497c809b0d36021c21b859f1ece3b8472a8f088bb3026c34d8f271e761314043843728d63c940e385c306a5156618480eb0cd613ec2ac45d1855a17422acc60b0c2615b4184809b01d619ac2ac808f07e600c41a283550eca3ccc79f93d1074e10ec34c8397137a1b2a2acc60b0c2615b4184809b0d3603ac33585590bb24be437a826d09d6167c9ea90091e361a649ae45d98c16184c2b6809b01d619ac79e8f271e7e131406e86990ac2023413689bb01a115669bc809b06121a6c075866d1c0a022c97c817f0dea0384077826d09d6176404280b30de21fc43c7855909264dda702d37901363c9c79d856126691bd633c86770cda4e5a262c09b29490c2618486f5019e0324a3784c50b9b026c34d80eb1e7a1734a0646f581360c249c180cf018603ac33686f51e6a4be40bf802f01c203bc11a8e050b9a3fea9c1c0cf0186026c34d80eb0cda11042218f3d200e05fc2cf802f046a3e6237ac60b0c2615b418480cf013603ac33586f50b9a3cf47bf900f0ac24be434c8f1f26bb124c70d46f5819e030c075866d0dea4be40bf802f01c203bc9aac2351c0913ae30586130ada3e6c2cb84ea8deb10a406780c301361a6c3368f271e7650340438235038a1bd2184c0c9018603ac336830926aa4e6436c5355861210a406780c301d619b436c92f902fe00bc07080ef046a3e547bc8f191dde021472ac2ad02764e0a702c42901361a6c702808501661bc43f887050b3e3dec78d859d1de1381621480cf0186019c9aa8f671e12021c15680b3270e4fc236cc09b1e690c2618482b10192131633680c301d64e62158c66d019e030c075817f005e08d407780e125f20ac4221809b0d3613142cb856127d1167615693ee898b182c309856d0852033c061866b266a3dec9aa8f1b1de2072c042859c85634be430586130ada19b406780c301d605fc017823501de038401883ad088e10a404d869b088a0fc41fa85d9098a0ac404280b30dda1ffc3d084530b8619ac71784e11c09176630586130ada19ac7cd8f811e423bec042856103961676156813b26ba33aa262c09b0d3613142cb808501661bb437887ff0fe21e843c786d88b2f15847b344c58c16184c2b684eb010a1312275c66b1ece3c24245c699055a33aa184c429017a033c04d869b0cc239542ec946f26ea3caca06859d0b2e110c79f80b30d32) (q (ReplayFast.packedGroup 6 0x31405f86790cee19b410c8309043651ac0fe8231046a067411b81c507ca0fbc7bc8f070dc63d041a580e9030a010c00a869701290fbe156873487cb026c24883ef1ef239fc2a983e51f090fbe24883ef07ca4002248c66d190a33540b38a6087df026c74a8e6d0ac2061453043098c16184c2b6866d09860fbc1f284911ef23d9c7c282c90b3e1a4a10cc12b019602fc33c86730cda06ac360855f043208d42cb833d02761122158c60b0256184c2b6866b05623dec9ea830909173c6c15693e519d10c2680386770cd619cc0d5850f2012140c34c8e3a8563182c309856d26f2020c33682b1091602440fe83ef09221b8c164830889230ab424882c91e110fbe33683ef05923b12261c09b1d020b24261448b8c16184c2b686790cee19ac33a8423033a122c7bf8eb907f21c940c28a5b060a2a0a245c6750cee108c384870709150ac609593790106032c05f86790ce619b40d586c10abe0864a3582350b2e0cf422484c71ec6403c0fe87311da1086610c8f9a825704ac046866d04da08d4012809b056239e406c80d11e4e3cec79881fd0cee184c305866b0cea15b479a85610d863c04156848b19d6108c34c84411e7d0ac6095821b05620b2ca358f4f008650647ef80830cda02341368235038a3f741a586c31e2603a4999459781b2171a158c66d025602341368235004a07f433b86130c1619d49bc856d0d860ac426d86e90846165c7328f7b1e364f541568cd519d232cc0e6847324dd165e33a867703fa108ca3580830c16184c2b693790436165c38486e31efe3d04398c3f900864f12384c6750cee108c33582ad1e3e3ac478c83f90e4a15841828dca8b2f07f410d866b09161c1c37185971efd122e2458cd48e0f19ac2b08ffb1d92165e1fc8cb50b9e32e2245cce907ba32ca158c60b0d86184c2b6866b05623dec78d93d509164022158c66d025602341368235004a51ac0fe8231046e020c2cb80d90c16184c2b680d1088a0f94361801d0c06198433586730e0e0fcc03c925b08aa0ac432b82c7060a38cc7178e0b1b7a38d46f486310a3a16ac310846f24d11c1e30586130ada1c1c7bc8f811f0a131c2a98cd48e0f1c1c8008cd48e0f1984335866d098e1324734900119d23214675859b0b2a1bfe163869524d1165e9bc809b1d32165c37486c08deb19ac3368a6514ae0c0452c46e981ba1b6622080d08d8719b4095808d04da176411a46c18c16184c2b6809b0cd639fc74a84f51fa63a8a34bc6c30dc9176601780250269171e012801d2621165e04d8e9f1cfa39b402183f9091f4f0c04c43f3898e3bb41568f808257123ca52860b0136184c336856d02563a347ef8f711fba018406c85610b3e4c8469484c702ce3f8c55093bb289a01e2095c60b0c2615b424794a5025619b416483f31ef63c6c9ea82ad19090fce24794a526ea0fca2acca570606299a248c66d055a3c64a49849087e70b2433686e926f20fca261c09b0cda39fc7ab8e74891f52940958f8d1f2e3d9c78482ad07df396c309860b0cc219ac3368f950ada165c6428cd519d633a416384c90d2a398a162c697058a130a158c66d18fe34547c082ad1e4104ae09594a507de0ac2184c59f07e6348a158c60b0c2615b418480d900c619e433b866d0ab23f7c7b88fdd091e15842cf8d2902ce2a849dd82b08ab319ac16485c728ce1a642ac45c78cd613ec2afc2c90cd619b42cf8d2d0d32157a262c59f039d0fbe0958309085202f403193750c26182c330866d07de136c2b684c51fbe39947bd8ff7059215840598d210dde1bc440087f112621e3c1cb839f1f96054403e44c58c16184c9ba812b061215b421480bd0cda13147b88fdd06961584059859f0de24c8469487f102ce1e3c5508397073e4ef2262c66d05921ba421483f38d8207421f7c3ef1fbe4024164869928cd0fbe1f78fe30592167c2af43ef898e39842cf932087cb0f3c2c692eb00f10c2604d86130c1619b473f8e8d1d320b242cf856d09223a5210cc6130c163e542b68597280104ae7cb84371e564dd4095821901650ac60cd82ab829a01d210cc66b09f610dc7cd84c7145104ae7cb8437016610dc37887f10f1e04ac7cd8f9508820d2c2cb8f99041b0ea41cb412b8dde2004387812b1f1904ee2638fd48257131c15540eb8fbe1bfa04dc12b013603ac9af409b841a023c075866d013605fc01883f3019e086204dc13b0256026c309860b1e4e3cd4796856d087615841f2889d27f5083609580eb0cd619b49a7820d0136171c34d420d8256086413a820d010a021c7cb420d81361a6c09d812b041a086413a84eb01661bb43ff86d50612167c9988f7a843319b4075931b0255083609d809b1e5a3cec21b809b1e76021c09593fb098904ee686812b813603ac336820d02563cc47d2808b25f205fc01880e101de04ec7ef83f31fba033c214843f08864d5c04286d9016504ee095809b25c63cc4336808b01d605fc0778eeb02764f5c36a87ff0dda021c33580b3085210d498e412b841a04ac158806528de023c04d80eb0cda08647d78f3502fe00c41f9843f0bc23fea10cc08f01d619b42ec83ef264a05fc01880e101de0fcc1f88429087e110c10c86d90166021478494871f351b6637887f10e0a178478f939d201d08660c0809b0d3619ac7df8f0d1f923b947c48fbd0d32086401d813b010a) (ReplayFast.packedGroup 6 0x89616480db00ca184c3058079079e158c262421f8ce619e419f946f1f120cac10f8f9b086e4dd433580b30dda1ffc38e822501120b1c27842259f120cac10f8f9b0cf219dc335819d28820c1a10fc66b098e087a10cc123025651bc3398679067e086433b866b293108661a7821882db19dc33a866d009e01349dd80531dae10945358a6d07ba29a20b2d46f013605b4743412b8246026c0b2812b1d190596091809b044a3a64095c165293604aa112c12b02460894a4d816581b209bca3786790cea0a24a15816504d1089604d946f160e3a02095c12328de4dd40958fdf1f1a3f8c21a84c71fba1e5c692412b824651bc09590091f2e0b2434c9453024651bc7cb809b1d3219e433b866b0cea0594a158ecb033a09a47ad8185047a293a095c12307de0364137946f26ea19e433a942b02560594134828882cb036413780650c26182c0268079079e158c10b412b82ca10ac0954165a01e0f947cc412b8ce619dc287812b02ca3e6c164859f03924d8c11241658ce619dc287866b098e0c22095c66d1e863d8c16484c70595048e0918f271e76021c0958f311e5a1a6c336832b294a023421b8749046e170c0b2823287e7014c93b4123824604ac7ef8083283213247e18fa51ee202cc37788010e76026c746806107ce036c1e7855b00f23e3400c83f28ab7026c74680610cf219dc0e5859f044208dc11c823b1e9e3b0c02893c126a6054c0cd44c99f4a12462ef8fe687e7036c03086790cea19b41e7939500f20074026826b04650f9e7d285e11fc10ac6030805100f109e633582b1060232e20dfc09b26fd048e09586790cd619cc19f812304f23dec7da832b037e40240d58f1b28420ab42e28ca084f3048c06580bf0ce619e4095833f0cda09e426d81ab07ce08c40b782370892020c1f9832b28420f7c3a443f388921324335866d1ed63974a4083f3193a49bc24885c519151246224866b02ce0c0437a80a919710fce22484c90cc219ac33683f328410f9e3398679067e0f9c22484c90cc219ac336832b28420f7ca49859f0b36165472d8f67055a073463a8ca10c7252821f3c66d09d651c499d42798ce619e4095833f04f21a4a1a7c2c9069e0cac349434f8cda167c67f41238ce619e4095833f010619ac0918fb506560f9c0df900909f610a41a741bf810619ac336843d0d3202cc6ae8d030dda059c3ff871d0a0206fa1f3cfb5065619cc33c833f0cd619b47cb81d18592527c67f41238256048c0e883e704f10fce2cd859518ea1bfc65043e78656020c335843709f60d3e046866d019e08c411b8748858f13f4069804d00c206fc0e08181026e02b422d807684f319cc33c812b067e09e42e38f8084f319cc33c833f0cd60cac13c8d590b8a357213cc083086e02cc37887f10f1e19cc33c833f0b8e0cac2648e69086e184c30586610cd619b42b68ffd069615841ce8cfd1ad635a431c8f4c843f1a646ae41d18ce619e419f8083013619ac7438f6b2736171c7df81d1009a034c27d809b1d0e01842208fbd1f5e130c1a585610de21fc43c78079073e0e5a0e8c66b1eea05be04686790cea19b499e8230824719cc33c812b067e020c13c855f024605b4030821f0112034c068842908824ecc16482c709861bbc400870f0e76495400781d102dd087e091866b07ce04ac3398679067e157c33b819d043e0b242cb81230cd613ec16480830852074440086ef09860b1e2ad8ffa843f19e433a82670cc219ac3368e5b1d760cac0c28a71148e299c53d8a77099216b41638695069d05b604d866d1d02167c164892e824704ac3398679067e0fcc0918491043e05b41f28f808abf19ac33684eb1ed63e24a38939b1a5a348c67f830303a2200439793f51f5d0fce339867902560cfc0918218860f020c7c48ebb030a0cac0df8a7714e21c8c1ef9434824719cc33c812b067e020c336821f00c21244026812305921a4c97a84c7065633fc1ef80b30de61f7c3b9830707e6157c7ea46939f7e171e2638448824702443398679067e111c7c481232601157e0a89352892319e433b86750cda099c0ce84910592157c2cb84c71e923b422cbc66d19f1157e3368ebf1f7e06142638a6a89233e2475d8f9b030a0cac2638a70843f026c3368e811d0e13d41648cf882db034c04182190592072c2af86ef10021c3c39d821f046e4f04248818102da05a40748eec8abf130ca42900e898710ac059449181a6018433c86772782066c076814d025d086633986770a1e3e247cd8f990656131c2818d54825719b409580bf0196086479d8087294a51ac0fe8231046a10dc7928eb3046e0074021848f013639e41fd83f91e6649e479e448b8aaa0d4a1f7c09b0cf219dc27a8ea31cc23a040fe819d153a39b21f2c4c71cc10c2634c85031c4d0b2e2818d1c856319b46438c7f07ba31e210cc08302564de410c8fdf1ee23f74942834b05623c4c07483090b3e3e34165946b1e9e010c99943098c163dc47ee856101363a34309856d0cf219dc33693211a52059c5508fc30336054c9c842b19ee23f742b0860b0c2615b433c8677023e3d4c26393210b3e3e3416581fd030a067454c42198c1604ac309856d0cd608647bd93d509164f5430586130ada19e433b866b0356402434c94671c5e0b240b38f97154607f40ce4219856204ac30586130ada4de404180b90196))))) (q (q (q (ReplayFast.packedGroup 6 0x49410b92e31d1a3f7c18480871dd6038c09c80b3034e3f8c21b83e48167048c0b092e31dd604e47ef808701363a3410c80650cf219dc9928181034207440698fe100f249e41cf84371fb23f74059834909123e4437b4217824a0194339867902560cfc09192f9013619dc10b8e991f6a3c6c184832b069e069c804850d090e14046a6434fa5f23c6c77880e301363a641658137043219e433b9325030206840dc80d30e4201e43f88705024e121ca269008842f04ac092946f0ce619e419f8123042e0c241658137058a0d3c06581a7086e0d4633986770a1a0d441958087011619b4108817d03024ca21a8c66b0cda3efc24385011a9a345c1808e14842301940178210869f10dc0919325030204ac3398679067e51bc10b82cb026e0b14043834f06564ca21a7c0650246086433c8677264a06840698079025651bc2759429289a3efa162c0870256048c97c92b5069d085e04392f901363a1c73a832b042e39c40718139058a069c751843501661bb437887ff0fe21c7438281c1024e137422442c58136021c3359325030206e439187df0de602cc214843509f63a8a10bc09b1d023a1c72886790cc219ac33a866d282203bc73682670eca08ec5d68bb3034e2ee45d585990b420b1475141258246058404d812525c63a347ef82190612021c77580e30272085c99281a71fc60d441f2c48702c5085e33b8eeb02723dc404d8e8d00c219e4309860b03020684069807903a23f8493c83cf1fb23f9c7ee856908fe155c2448dd883a3021c2618505265a1bb2092c12325f219cc33c812b067e026c0928e991ef63ed478d821906120ab419582cb1de2074409b87010ffe324438e847f03823fac2829279200d049609186730cf204ac19f844902c21a6c04383df042e0c241658137069e049405c83e701650496091812b0c1619cc33c833f0892058434d83df042e0c241658137043201841ee860300f20e7c09283cf0cae0aea092c087069e0f9437686f10ffe1fc43d0870507ce069c1f78181024a038c77c8efb09fe114a1f7c08b0cda05f49ed80e1055a049c2438f8087cf022c336932502fe0604070812487cb021c05941258dda1bc43ff87f10e3a1c1409282ad0b9a3daa1a7d2f91e1a0cac05986ed0ffe1c740e081b90a02060479081a726490b2e10c80610cf219dc03a935301720b2a184c0ef02a64e443b242178892058434d83df010e4be4045809b0cda39fc7438e75055a0cac05986ed0de21ffc3f8871d0e0a074473880ef02fa0ae40c0934083a3038c09c8124825704ac09182171fbe0584a3781d0860f09a413cc0d50519085e095826f00ca048c0b086130c161a6ca1e8217003a00bc3b280b904f201e418383cf0ac50c1e091812b00ca50f40178765034e4be40b0869b04f2007405c866d011605f433b866b0ce6143c1838f1b201214042438cc71a2e0c1470a430780ca01d409b818104de0a341948437010e4ca213cc12b28de026c74c859f1d010896018838c843f022c0d386e88407026c745412b824604ac7ef809b1d1a086406c8061011619e433b866d00ea080c0fe826d046a00bc0be81a102a63f0a101c16103a34e3c34d417b843e1122095c1230256086406c8061011619e433b866d00ea05ec0fe826d046a00bc0be81a128660a320bdc123025619e4339817b067a080c09580d903a1086602782188407036403092f90cf219d41478269282201340ac935283a3022c336828d060e032ca0a417b8256036403086030c1619cc0e8815302f6086403c83cf0cae080c15d4219811619e433b866d2871080e09581d10652184c30b817b0406079c09b815301b2018497c81610d36022c30a8219009a49e41af803501c208947bd8f1b055a09e2112d493044a09e609287050fe21dc42e2830a843319e433b867504d2068414480cb2649080e09581d102a6036430186130cea01449ca92790a8a022c33c86770cda07fc101802f04ae50da0bdc12b03a204dc0a980d900c24be40b0869b0cee180c30586730cea05ec13c804d00f20c2415d8657079a0a3420f80cb04323dec7cb85d11e350866224949307ba089410c430983a24be415b830884f319e433b81a104f24c92184c091009a0c241a78f7b1f2e40340e580850e5a122a1a7c087292610dc2cf8f671f3a0ab42aa8e588613036403080790c06184c3058675079a15b42a5858a860f19e433b828d051e032c12b82cb83424c920bdc12b03a204dc0a980d902f6032ca1f8279834e058434d92f9011619e433b866b0cda06840be80e104f23dec78d8ef120123b2c1568699030e299213cc087292610dc05986f10fe21c140928225855a167c7b3421f87ba3c4410c82ad1edd086613c8c8e83a30364030808b0cf219dc33680752606006c02794368257058434d92f90116026c335866d1cfe3a6473a8087055a10dc2cf8e81282e51ac0fe826d046a08dc73e8e6d005e010c247876507ba069c66d86991d45048e091946f025652920b6c06525d90596019838c8257048ca378065013619e433a812b02ca3a347ef8fa51f1a167c0b680db03a201e40278051009a4eec13192f31dae292a0e8cfa501363a341e7849082db059409583e682cb19cc33c812b067e048ca37866b0cda05947da8f97065607420b2c123025619cc33c833f02ca086410f82c902da0892163c1d503fd) (ReplayFast.packedGroup 6 0x24d41118355251d398602d81fe9cbb4f4c3c64e5b86960ecc72cc397270a01b2370d3730dc139560c380949ca318ac0ff4e05808a123a6ecc4d7034136f601f83a7072e35569c2806a9a5b0ec41de91fa9a53158487d4d25809a02b2690c08b09da034401181789a3b16fc21245118a2219fc2854d1781b23456029928086730cac19c4d0d808a0ff404c4d0380aa046267fc0dd051133e601e806c99d3110427c4cb3a69a0822650c2710662322a64ec7e1070d323e23884ca991703741464c87885e1d3a63fc063035203425efc03900d106e602d81b90f012ee619a868e975b01aca31809697574b641964b0780364d12552d373265520160278804954710c42294aa1835a0c7254ec27105192a6618880d0950709c40d686e88e7b0724110873d03e529de282845294e30d1c1ca4a6d81da04d2535c1bb012e4f4c38f4a698dfa1b92533d30d021d29861e1850500de296e9f581ba949f00bc08c4a4b852a0b32523c3fd012d28a605d80b9063926f606d928c937700cc0ff499985421d543bd832c930f14140dd4931824e4aac00a492f84be0974347492b8ece200a409c6ff07ea0dc2407c501090e06eca288126901b1d3c995480b8a5e07ca404c47f021d201e95e81f8900b054c9a240eb81d60052400c5ff0ea509961a3839684c3099434582608fff4a8429a47f9a5f64c5ca3046e7a59e132a0dcc02f023502ce07486e10dce02cc380816903720b0c194831c8fe34e7c03747efa73e01a23f5c54303f51fa606b8417015d1cfe39f822087cb021411c81c907c91f861ac83570c3d1f7e034931328c11f7635692868e7b1ca439e47d9809e4d123e8d391025d1f3e02182410f691f2639886f48f8f03b409747c5a7520e5a3dfc01f25211ed60409392891f020424746d38cc61b4a3d9c43326691eb6042945e8f4f136ca43479f8102519235ec27b0d791e762b792b68f3319b495d478f885a4f823c4c0811d9d1e16334940e89eb026c27a478180b607e23bfc66325b51dde1e192ae8eeb19b495c477380c64aa22d1c6650b45134e33384d2899f199c26744cb8cce132a29ac6230a6905a604181688133020404c4221810a08820b5c08302d50256040809487c7021c1f140978102025a3b8c44f24910a9631382a48547189c15142a78c4e0a9a240c62509010a8631382a08c9b188432642cd8cd20b32268c66709a1133633384cc85a719a416942d18cd20b42167c669059d14de31185368a63188c29845338c4614ca091c06302451dbe3fc87ee8ec71fe43b1475d8ff21f3a379c8070de51d463f887b28e531fc439446fd8fe21bf23a7c7ff27991aee3ff86ba8e8f1e043bf47458f021dba39dc7810eb91ce63c087468e371e0438d47358f921efa399c7c90f591cc63e4879e8e5b1fa43ee472b8fd21e72393c7e90fa117fe40985fe8e4b1ddc3ec47238eee1e9a387c7770f111c363e387e08e131f1c39547078fbe1f12382c7df0f691c063ef87228d7f200435f46ff90021e1237bc8010e4d19c640786708deb203433846f3900a19c2378c80b0ce11b1e40486708bff1fac2ff40158d8e005235fc6bf00291aee35d80148ddf034c02693448ddb0194a1e46e38c4e506a361c66728b91b06331941c88db0234236465f8c52197a355c62925251aa631492948163022405840af811202ba2a3c62b0a8d0fb604783ec87e3023c1f8421580ca0852109c065042508d60468234845b0234116422f811a08ba118c08d04611a9e04692668467023411946a58cd61aaa351c66b0d511a5e33586a485cf19b417346958cd61a8a349c66b0d4d195e3148656826b018c09a407780c201da03ec06100f902b604480ac81570224055412f80c604ba2a2c62b0a891536315854c8a9318ac2a4454b8c56152a03cc06100f1196631486588cbb18a432e465b8c52196a176c66d05d90ba633682e885cb19b417246618116495a0bcc08b02f105de045817682fb022c0be412b87b204aa301c0512505174606d93948b8f0194926459b81363a8a2ccc09b1d3d165e04d8e988b2b026c74a455f81363a422adc09b1d0d13ae04d8e808993026c73f44c5813639f2261c09b1ce9124604d8e6c8917026c73c444981363a321f7c09b1d4d0f9e357868e87cb1ce41104351829e50c21a7c14b03750d0609b9430867351a40344309810603940c181688597105c23341998fd21d12099c0630265065e0cc868d032d0b162df8262855f0cac13f42ab855a518210cc137057107f63e3877483a319fc346833a82770d043408338825701d4a0386790cee04ec0fe819d055604ac0e7c1cf0d3504ae33582ab025601d4138866b0cda0c9c0d6935903a104ee10c813b16cd0aae309860b0ad904ee10c869b00ea09c4335866d0275086603a93590b3e3e2a10bc4e117bd04ee19381ad26b204ea0e8c13b1e5d073e33581d1039e19ac0b382af15490746719817f8b9238b20bdc7770f3104ae2e287a28247013c15540b38ffe1c3203ac0b31f9602cc7e18123025602cc101817f043201840b092f90d3619cc33c833b08920f7c0bd81d10eca032c05c81a700ea04dc1a882c483a34be40e8417f8246086403080b325f205fc05c8075042e50440ac42178cee19d42119279084905fe09180b325f2022c336817f03a303bc0ac82ca824b02041208043012902ce09181610136)) (q (ReplayFast.packedGroup 6 0x236c43e82990cd225e4312885f0b6626fc42d8f8b138a0bf448d88c51372234632386969197160c2a248c58c7e1474934486385fa1a5a42fc471133d216e312884d85320c147c5482b90560bdc35a881f018202fc32d8643109920ae431885b1056218c40f80c3017e022c4bf84f310bd20ae431882b0c8625fc4c284df131d22ce943832690c7218c35a80c3017e22cc32184f30d2922ce17b881f0d6a030405f884c90c721f440f80c3018202fc04584f31056190c193886323124834182891302ce21b2431c863132a13844d1486389ba138c4d9485f82ce4622415c81f10552126060883580564da2415c6b50cb507460e88907093224320e8c82b1166207c41a884703a208742d6829901120234495818521b5074645989ab12ee20ac459881f106a074442380890116212435b84af12aa214e22d8512909b0c9c19e41d1903e20ac4598835011e023443184d5109a08740e8885f118a214a0e8c2990c4208742d686691f1619c449582fd0e720744479484d905622cc40f883510c613544338089011621264b2884d1091218e431899502ce26ac14c85ad11dd20d67948835123123161ee91dc9073136421148358532188433480c3018202fc01080890116065c7338101106a0a8c39d86710b7220e2459c4ab093e25b244cc4f30d4507460e8809304f60912424c093218920ae40f88c51056212404480290032022c459811b0216444c0c290a890573ca425588d0903f3fec40f88a91056220444c88c50932232a44cc89910f9215e7e588569133403c060802b26d20cc4044808b1132065c42b8846913304047e580c3018202fc010808b1e52399c7f0895f1131215e42b8f950592256a807c2f5201b0224046826704c216f47f150098aee18d493250078a66400639387589fcf0a4c1514fdf8112022c0cb482b90562202794c2f71f69067e080819e92bb06148504189831219c24adc08901163ca47ca48f78eae1b8a479c85302ce2572477c21d125520ae40f88a910563f2c4238857043a228a476c5190a65215e7f381851fce02240468183214921367ef8866907316b44b2482b85ee030c06080bf004202240458fb5032e399c0808835283e1cec4ad86690c4220aa41ac8f7095623b240fc2b72002207a415c5b90ce120a61ee84ca903f0adc40f88391056241c24d890c903f207c4268829021620d2426c107020a23b240fc81f109a042442b4839908e220401482b70032044c060802b26d23fec41c8299011a022c47782a30ea6401c4798121055a25fc0b3910e91e74414164910291df022c47988ef02ce0484881500785321d7c3b382cf02ce25fc32092d290730a64045882910720a8c0b387532206443c3b382ad059d1ebe39d87aea00302240148019011604640cb4ffd803200ac0fc4f299e520ab4881818721713fee05f802902693ca6044808b221e061c860491b8d6a1ac448d492b8cd2023404582d31e5224aa7fbce5104d1246e48d830513893fae37887270a613f9e044808d0116430c0c391109227268c18289129cb710cc72d4fe3803200ac0ff4fe18b4e16c44b24fdf82ce26727ccc6690de53e2e3348f8a9f2b02240458f951f313f762d886f48ffb1cec3fe4fd98c060d0a7eac46b08453f4e14a929e9f9700a400c811a9f93137c2664fc3807201ac7dfd4630f11257e14c86210cd212ac94f88ec92b7257c255895a9f6b022404584d703393e960c38183219d3e7606080b505111ff63fe864c9f3344540c390c69f2b060c0c290aa9f2301640574f8d96922cc41b48b249f1716b410e88030ece0b320f1c1e303ca187a7c4c08528453e160ea82129f033b4417c80ac9eff02e42344f7b81ba11a27bcc437069615841ce4f758ac20e6a7b8c0e902c53d9e04384350e9d3d8e2808505212d3d6e0e381f09eaf01547a9c0d5049a02ba7a7c1a505c205da7a6c26d05113bb62d78eec902320443f94f4988e213327a1c5190a693d0679080d101160baa79fc3f907ee42b279ec27d24e91fee36787fa9e77050c84e4f338572196a798c59f07c53cbe138831c9e5b11c49374f25a8c60252404c04910113c86046827501a11bee1de847f0df601aa78fc0e301d2427a37dc6fb021d03ee07d83209e37072ca2c4f1980be150c0ff4f178a9616ec2de80b09e27072411c82209e2310ec2a983969e1b068c783c0f502693c169c681289e030694170827506390a3e06a80ae850f0a3c05d82869df7136405481a09de32b742bb8ad69ddf0d0c54185129ddb145c2994eeb8f9a14ca772c4d70a193b8635a868e823b03bc0bb4117823a006c08b4edf8b5e200a76bc27506491f6e06b846883131c6c0c4438f8a621d743ed4385870a007c1c74ed58de21b3c2f34ed181ae02ba767c2930e760a82764c61b0a953b1639986f49d8716a473a44d389c6134a75fc30105a139e62d88e789d730a4c18182b49d6f1bc439685a29d67149c01a4eb189be133a753c27506453a8e2278e9f8b62100274cc5270a4a00d274ac2f10d1d3a4613e82449d1b042c0c44e8b8e5a1bc2743c803052a1d9c1694e818e561ef273fc29505a539f60eb822e9cf3021c0408e789ceb021c0428e749cf3113c2004e758a32168a738c47109a1002e3c993ab260a002c9da4e6d810e10dc3a74e69803607e2733c4d9258e0bdc06880890339399602c80ac9cc7) (q (ReplayFast.packedGroup 6 0x26742f090688fe701843ce839f00ca018c1d483a320b240e48438489116e1adc35786b3133a41b40a088ab114a18bca1387f324b24b5c21d832b10363c12408c811284d22de2898027002e13541c348b1a0ee0ea483c41cd80c601840e69077206605748ee41cd873e032405b81cd08cd1e0684983a321151d261d19068839b294c8fd89c5039a1e043a44819816e005c882478180c23a4c1d18e8e8e931d2446b839f018e018c0308781206e420c0a083bb2126206488a927d116241a419a8c8a9163018406380c510420adc441827d065621bc7e5907e9033018406380b7004a16fc20c8289045e407c834893d10dd1e0603180610746270c81a474991ae008c00b802513461e04728874924f9073652991fb138a235c1cf841520de49f40e68023002e00943c0874985f2046a0e6d18923f6294c4e283f5080e105c20a839f20de07343a480c7016e22c41468061103122c68fd8a53138a10541cf906f11ae49f4011801711620bcc08d48b1882e23048fd839f20de105452989c511ae49f4011801702360be4458474b8c86195a3a4c5090a0e235c46f874b116e1d2246bc0c9018a4e8245bc507004a23643c0474b80c21d2c93e8335103341c41d79068839b0e7c8378415082e101c1fa8a5323f62714284850723120314032806300c2009488888b711be1d243a5927d065e0cd408e906520d24144818906b207e122421981cc8e970184933855a8e930ca413d874905ea09aa3a4c8c100c2018c40c87490e964134817904f118e10cc993474b80861d2c04c48c7828207023a4c061203e408421987489183031c0308025046e08b449e90190472406a45bc02523f644441cf906f082a105c2038a53138a031c03180610046005c645908924fa22dc17982f1022604dc460886f118e4114120904d091240ba3fec7fd1fcd2306032806300c241a4828903120d6122404384331e0a419416c8f71207d22de8fd839f20de105452989c5080e422493e80c719160094888841700c2008c00b811b05f208b4458901d00c2231c49e90449163230445b88b111ae1894334941f0b4e1d5a822c06300c2407c2449014927b08ec1209044918f24f413e88c6a03b4074823823d20b9422606380c50cda19ac1918074a0df009c00b862b071527161cf80c9018e02dc0308025212227141d483af0746425c84d908922224a0c286867d0d021adc645893d08ce41bc20b827d04d6231a941c027002e104c1c35281882a119a93cc04524ef08ec24746c58d8a13aa938c0c7016e0a22933c0c900ca01840138223025704ac2cb5257819202dc2048466a4ab296c98a524d8be20a8a924c3c3078e490a8fdc06123f640ac031910902ae050c41b920d892e20ca4bcc39f12f147ee1d888ef00c2018c81191dd8282122441b51db8f224eac95593b50012049a8c4c4fd14a545e61d29086a2af148c2a351558046005c26c811aa22b164c2c885230a95444e04193c4a223150c730456b8eaa0a9a2b3c56b0c1a159a883c13f22a944160c980aa92ff150c4bf4a69830e29a2881c1870306432a782c2ad1e0943ee2df80a9084d436e06380c5065e0c92812c7550541405e80b9013030a409280bc1870306405a862c1ef0b6e14da534c09714d2043a85cc023002e04dc08c89b8a04f004c0028e58a01f00fc0358ffb86e21bfc36b49b980c601844dc4e5d9cba025a7fbc5bd25653f862de868e93330a4c4cc4fcb85e20c726dec3471b79253e7e5894f092e26027e5c4950952253277dc8010541399e7768a89a0020a8241dc0c9016e2a22418c8311076260425b894c90771284252894e906320ec418849d106d2a262c3846a94a7224c44b8495111d271603180612076122484849c38912224a4dfc141206526e64d9902700c6018409c9032936704fc0a291069357008c00b81188e8f0c0c3bf832d0e8e205a4d1c017004a16ec2df8200933f0be477d499d818e02dc146499585de0cfa4c7c06300c2455c09f9076931701944c2c5230ad125fe00b802503fd25e606480b708d525de3438ff692db0bc41734965868e0e8c1ca495f838e08224adc04d01a601da4aac273049e0a22495c40f06aa0fb248dc1e126d12466179927086bb0d7430f491380ba0e3207cc0f9026924360698078823b063408e490788be143a47bc2f9033a376407783208f7b1cb43de48f391e623dc4e78109151123de082810b142d23ce4fc8a53020e3102477c06300c2055a46fc66d05de1a3a46dc6470d29236635b92b091ab013c03d48cb86d622ce28c85309103135c287486d8c46217c95186f304821f8c2f348698a46232a433c7310fa5024e2dc809310bf1bc439584048f93137c26547718f921dc242dc2f90b7e02a4133438186f20e0401a422580360892058c0590161215e31388f69093227c2e188a28fcb1d743f2482b8ae6227a32cc6450d6a19620e8c6c725920a820b3c881103e21f441586b703a2059c32d88d90c8a190c46a85cf11bd059e40f86b71e52030405f808d02ce219c10e865b0c860c9c436830523b5059e40f86b7018602fc045884902ce196c32184fb2312215c10e898b09c6270a42bc08d011645e2424c81f0d6e3fec4248857043a267242bc0c1017e023445991da90930bf44248f2910ad0746415887d03a2267c46d85b31e5221a414c816711de26fa415c1d11056) (ReplayFast.packedGroup 6 0x2040429261048a1784378872b08010b4e313867d0b4a021c040808505a616f42dd8963117e199474585c50b86168c4b3889d0bf6191c34b87390e874984122473985fa09f449c8f8b12450b4e39c86270cfa1694040808512c216fc46989b50cca1d0c122827d128a3a2c3328083010e02142e285c30b4626dc44e85fb1006191c3b3869705a60c4c49447438cca498239cc73910e216fc44647398b4a021404081ef048e1d0c96487390c4e0a842fb86709247248c1898966a0330c4c34b501584de50b27e5c02f003607fa7b3c1d504293d8e30d85689e9f0d1c1cc4f1b826629b40af4e4184720aba6d0c6af0d25367e02d811a9b370db47a14d618b4e16c42d78dc29a8f16cc5ec49b3936626fa4e2c579138935062bc85750afa3902692c3ad05092ee65358da30b863692535c5c90b8a367a3ceca6b0f392c8e06c828c8eef29ac3bb909894d70ec49244a69965227162be8b7a93870db41b58b22934715c42bc85771b4126766ce85731b35253e01c894e931f03f4190498181a634924bfc04f01da053408a49798862123a4b4c52b00690c9e193832505de0baa236c1dd08d9253e792806889ef110c27b4825945a28fc0f78a2e903b20746a084991ac1207624a849f1a8d1f7e0d483248a131bdc39744c3893612842538dee882716d429842cb859625c424f8968859712ac24c898082870a4c93441138ac20822055c7df0156044c1d8806300c2130c1cf83a907460ebc81c9035207a050c1658413202a40c44bc881d0a1240ea40ec06300c239cc261810124fa055c4bf8147030e40bc40e824105f2209246bc4d9034122de02088d686a7071c1a948318b5e14da3f7c1f90a951f7e4e180aa8597032405b82ca8827050c83780c9018e02dc645846708d60a2420988d8877f101c233432f8926049a16cc407070d0a1614283b9077e490a142d235078a48e212ec3bf1fd1094e0ab882082ef0bcc0cd40ab84a602ac19781130076018c0bb9165231220c20bbc32f0226051401d84510fbd02ae129832f0226051405b80170302061c0c1825d21fa46440558237004603140bb82c300c6459403291cd27ae0f6c36a922926923d3c78d91e484bb0f0c1974253873e032405b846b065e044c0a2803b04a61fbc390425389fa0cbc0898145018e031405b8023037607040c081870652094c881817704ba0bc416c90ef06560a14872425d82260cbc1298187028a04041cf825d02860ef487a425d80c642ec76380610b2a49f412e90fe84a706040a280610b2a040405b8063002e02b420b840b0832094c1de8fe922ba49f491b825d82ae121c41b4253816e060400b80ab0306051401d80c500ca018c011825304ba0bc40bb918f22da45ec8c6917322820d2498a80e3129e1b5a197c113116e0cba4bec187012d253e04281cb0d7d0cbe0308063206e04f4080832e927b043c388c6fd0e21235e0c38a6a91830fec04b48b7822601840319037027204040ab920c90830104534483d875645e227ac4db019203140318061004e008c26182230eca124c27a897c906304fc3efca5b00d1026612080988f130cdc5dc4207838e081a285c21d249d073639d82a68227142c1cf8027002e044c26a84d7070e008c00b811b00c2073481583bd226107361d883a32051044e1cf806300c2044c0ab88308227142c1cf8113019202dc8aa84648227044c26d85110f1207341cf8063129e0f0c8b2848712d11e2626d8511073e253c24189688a17044c3ef8789107a136c241850b0a02260241ec06109b6018c847903709fe121c28589808f13018c1d883c30f1245923efc7df0762044c3ef839f019202dc0318025107a44241de83c722ba459c8888467228e101c01e814b22c601a47b386d4907b1e24089481b8c9a4b8415148198e9e058c36a800300d11f7e3ef81128fe70ebc1dd90828fbf018c0308509206e1e2624388928a13120c449432f82ae20da16dc3b10786486216bc3bd078e48e20e6c4db00c601847b19037090e2602089c1cd0762294c0e68509073e044c1de83c3116e48d2089ca53039a14240318061022605744c78837094620fc32d86450c8620f42e48840822707341e383bd14a61fcc283850901360e7c031811322ce48e47ff813f02861a3c031916700ca473c16b83db24590b5e19790db0e960aea0a1c0c9016e4a02089c1cd077a294c8fd87f30a0e142404d9189073e032406380b708ce044c7f481431a5a322c19a928b0511050e031915d027e3fa403291cb016e0324233809b0f160ab4912814306520cbc0e0868f0e4210649cf8bdf21e9050e7f480b70192119c1fa809b018e0314012831d02861a3c92b85bf083248cc11790f5086e478c01c927682870bc416b881910de478c11d90f4822702dc1cf80c908ce0fd452991fb039a1fcc2838509013600948379111082a105c347811302860b6c17c886f04fa220a16dd1fb0046005c08d41438046005c17b811a8227026c34780c500ca018c01180170286237c17b832f066a047408991f52366453c8729185026e0ab401c87de8287018c4ce914f21ca46740a18039262a1b5c9e98789012e08dc11e8181030a475c17d82db23091fce284839f077a0f0c91b924125061432284c3b10fe6486c1e1850924311fce35986b705750736529839f00c207343f9908f076a420c45b86b700c2)))) (q (q (ReplayFast.packedGroup 6 0x160432e4bcb8b4e2f2a9efc4e11a954f6e0b082e6a6031514980854ca7af032c0d692caa3cb16ec8f253758c5616ec48c47c983d2408466745ef8cca200c96786f10e5a137c75887c902c217e42f785a30da6086c9ba53d583b607e2123c6630cce38ca0cfc6270d8e1bc49648199054a091c048819ea7a312a46d253cd8b6612a45e053c58aea3b529e1c2f311ad4f06080816103354ef62d98bfea77716cc60053b986aa0fc25e5c5b10b662f2a97bc6ad25ed4ede2d985af17f14ece317863519dd4ea613e93a783de26629d2d427204b49943fa85fb20494e862f88a88a5d707bc975539d8bee0a8a9ccc47309954aa626f92a8a72f0c0c360539580f205729c9c1ef15754e465f792f319b138d666c8d5b060638d29c7c4df1cfd4e360f7935ca70f07bc561538389c6137c709537f8cca1b1a9bdc2eb05ce09d411753798c220b9a9bbc16126eb0bf417443c187820eec1d79234a6c704047f3535f845209a29aec62725d537c6181927497af189c6f892c717ad436e86d822ea6b311cc5e85357a49637729aac1ef26a70c0c4cc534fa496377a9a0c4731bb94cf69258c3aa6771a3426b817905d54cd60f78aaea5cb13649725331a54222ca996c5190cca18940a18ba4a1b7149c86d53258e764c9248cc66d12314ca62d686f4a64b17c415053218ade4b1e0f792c6a63b180430285629b3719946cd531b852618fc2ff4eb38a9a151c1c18eb2a62340846605001a0020a9a981c49f18754c0630d8798a5f712642578d86a0bb417471e52f78c861a5229aca890a694bd624c8cc8a5e707bc810c2930541366e1b685ab0c4a1bd436390210e621d74201823d1b350d761ad835c839b073433852ed893212ac7064bc98b522f225c6c5ad0b562e32975cecf0ce1370e6e185b70b6a2f2a6e1cbf90b72370a5e4c5ad0b562f22971c29325a5369e24f8da69a9b20746a652e18932313296dc4951b6d1cce1b6810b0dea1d6c151873325b317f424052d581ae02b2969c1e905414b463088774a59b10fc1f6475b8eb61cec39986710bea1202817d02f090145562d59154a3af475c63852c78cca14642d492a10a6503f61ad80fd254e088a74ac66d1d294aee21f846aa57319142b652b78c72138c36952b5844610fc21352b1819a0c92957d2cd09a14aa62708e02a5470bd47704c6b8c42188c63552958d5a40f24abc0ab12ad254e0558952a52709b411a5291805e00c411a80cf044548de06580cd246d4a3606d8078a51700c400f8118a50f00bc190528588de1dba941c29305494a061be8f26a0d3198c834445d88ba03428e7c027239d49de31486b30d1d499e24f8dd6a39f032411148db8d5e236a3f6c6650a3a18c43f691cea4c34b5452552578cd23f4e3138fd2928b12043dec7330fa517ae4a285e90bd6168c3de84d0928b200c75b92cf128949369358e70a493191c2b6523d83ca075c2a35237846a48ce0198222a36746cc622520d893212bc6c451fb895647d624c8e10a3cb0df443451dd834603d40bc51d78606303a832c66320c92a4e24c8a92a39f1fd432651b38b8a31228cec6f30d8e1fd4964924d0c99463e2fc8eb6a2e716042919172a3131ccc24051858a2e15c42d78feaa2f73b1424051799bfa125470f51738c8a158a8b6c5c91ad1458e2e48df6941f12b450751558a3a3ada25ac49f096a35da8a7c4710f911e76823849718991dde3ce8776a28f4b243dd5141803e07fa78dcf1b02b944562bb9264a20b0a0c1354ee18c523b8287fc293118943ee2e18df8a1b7075c2a5509b88a23692844c5850ac941c625484951b1141be1bf8426a0db0e0c0fb854aa0d718843128c46a0d315dc832c6f30fea509a82ec4951c393ade3328eb691cf02ac473494b8156252a82cc6232041232e2bc88ca9afb375c24e8d7ca0a335fc827c49d1bb534ce25484951a65411e2548495184941160ee8273046940fe2b6858aa07b190c349503b81de046a6c5c4a9095612546c54a0f8952125450750339366286c818c49f1425408633285a9204140be2fe82a29d0f19a474350218a323ada80fc5af1c853e062828f810a0248f2609c62f0c6a304a80ec4ab203712546294f8188fe140489e4e678ae2399a47bc4d711ed25de34189769eeb02049da4d21834e34826cdc5a91b3534962238d248133010c04c483d876620f216bc3b105ad232e2d488ca9eb700f47ad4f4388763dd272ac0411ca9134e23984d29e6b054c15c479f80721e7a27bc1a709ed3cae0d3817892fb01044be4f2789b243ea776c5a91e853a2e2b88eec9cff0c0c3bf4e7581ae3e023bac2ef0ee9248e0418f35010a3caca378f270c26182c491417d8cda05f40189323019a088c0d2807489eb03140308595019219ac27a84fb0b35263e0d3898e8e971ab43a5490d809a24324b0c1a70cc124a635692d08d4f09cc35344118822095449480af003a007c11780cf07d916762b0859c928b17e426849398106021473f4929817602f4117803307d9248e2b0856d1139234e170833e911b198c33389a08e73021c4c4924b13350916122887485a7189c33486f0848b22842d282d3048a189c33e8087010a1ce473a85c50b86168c44e85f9111a236c46984db24de265a469c67d11b6136c2de926f119922fe2c08656911b23742de89b68e73169433286271d1509163328627010e) (q (ReplayFast.packedGroup 6 0x30045e3d09b24a635ba5d0c0151742510400a8ba10e961ab49ba8bc70c4e15bc2c3858116e22cdc2f786651daa11342e18d9297432dd42e28b70971b0a4c81082a303d204048198546935f170c71d4383a6020e0c1bd80c5018e0c943f649738b9238e21c1c4d90b760bcc980837d070623e46c545ef957609f458b45b989564c0a290c0bd09f1147e2e28cf0899f0c4ca094373864a4b2a0adc6630cca393a075c44307d9005600a80eb18be30f424c8c4a81d700540758c4702b630dc632906b08e231bca1a926e81d7056c00a906b01d650e41b984ab090b2e3461783dd0dea1cd499e437389563112075d2e1187d00560ad80eb16d2503c9f186270dea1cc41b9847120ba005459f83dd24de13fc1ff847f281907ae149929e802b503c1b9905d08e2189c9f186c725921bd439a8181058637044d78bf524de3384810829303da07ac94f8e13090a00521b9d40f0c4e4f8c37a87351bde37ec6d683dd26ad03ae075837308ef12ac5a243739bc2126470040eb82b60ccc07584ab06e511d60f485488807148c2a44373a3ea2f1c59b849927f22f84313866709321bd439a847124ba020c36392c903020b0c663829324d20a8494f852103da00520b4c4991b6103ae17981810b720dcc5988403169a0f7425c86270cce1b1c96482c302d2230c5d082930c6a408494f8047099e17e423a84771d6e043c0e480ea899f189c33386c72592408402382930dea1cd40a18521002905a61ee86270cce1b1c3fb92c90dea1cd4398851f052618d4150864d03d205a42b783610a92153430689910cfa058426784db0d29147e1ee86270cce1bd439a924b1975100e59883730b722d341ee8b510c4e0bcc2f743738b72199c313839f030214b4161897317aa37b46d483dd0dea1b1c3988735259232f4149863505460a840f681eb002a17e423a84771d6e1aec11e878306e6100a00ac6670ede497428f80e50029463e136833e8e27136c265416987ba0ffc20184ff047a463c265401582d21c4c00a45b9a39e16e42d58bd8a39f36ac2d68bc4a1b749ac7a450338d12066a5c6cb8d28522e5a7eac47124b93f2600e8033070d388e33386651c451e664c887990a8d091e33282469b7f11c47e44bc79b7e16ac2d68bc69b7f36fc2dc8bf29d93149c292941c9c4b36ec1b38d8c9b170bcc4c885bb0a8a151c1bd92bd2839351e2d38d46935b199c3328de4934f13642dd801f014a0e0c95a49a5a2c637f24c8c61b0a4e4dea3f6c2f305ce0ba425a829b0fd925c626c85bb0c5619b430f93e9053a4a9c1118423011250640628915818e0c920bbc11902ed23f671284711bdd23ee05f93d691f3022404780b501863f520adc15b06fa0cca25ac08b0042509a199c3331b1612d481948f580c20572475d23d0fd920cea0c82e486670ccc97d89148fdb50bca0e43339baa37bc2518d7a8457022c015937a82b716ec19987ef02b608ac47a88fb095623aa0adc5bb02b61fbc8f283330c92473c47e85c911f1056e26c85bb1066056a199d37509b216ec19986b112e247943f792b50456029401187ed1322046415e89b9106e127c41f499180c6018415d815c92e30ccc26c85bb106702dc41949159b2e125c70940b7816e436a419c7ef04574dd426c85bb05e64ad48e78089014a184434e822b05c90cce9ba84d90b76056c8f286b90fde4ad405283330c92473c01187ed02320afc4dc8837092a20ca199c5bb0fde136495a8089014a08aca2691e526ea0bcc32491cf27d20184031815d06660b940fc8ec88fdb189c4d689711322269c48a89a508e20a4c2b987eca39f13642dd92b5289a022405293e9283940ce6ee849d1b01056e0ad85bb0fdd056e8e7815b26ea1ae426c85bb05e64ad404480a50142256c11590db283a506401782e5023204c41998d8b2065473e2dd87ef02b64dd435c84d90b760bcc95a8089014a02844ad822b21b65074a0c802f05ca04c408c941b066626cc51550db8192473c235841e8457436c063822b2839513617986190c3a11e42a581730f31056e2dd815b0fdf00cc00f85250fdd056e9ba86b909b216ec17992b501120294050944d083e11ac06480cf019a5074a0c90db005e149c17282eb026a15142a58333031617440ad544d8b76136495a80a501124dd417991cf04465074a0c80cf019a00bc86d813505ca0bac199818b121a056aa21cc7109be3172a20c313125150fe49a943d88864bda628cc51094227eaa1cc6670cca3172a1bc6350c66302aa1ac4dd18a550cea198c6109ba3152a19c4e109be312aa18cc630b8a319aa17c0c7045d50a62dc8c34a84f0b9c174808d28315036a078627281a4a7aa10c08b011a0ba2a06c5fd05265032a0ec2f3283200d40b9937aa837506c25384bb1b0d506e50884a3143d48be2808505245d506614d829d0069505631a86331925504e173861127f54a7e313929ea5a34b449fa541188a2494a69cc66710064b3c36184d11a720f746a8540f8cce1994718540d99b2333465b8ced280f137493754038cce19946ac52b5a56a1092a00c42501ae11aa9ffc6110d2d4fee3589018a7f318cc31a8cc6a7ef043c98781baa7eb1ac41898692a7e3200c967925ca7df0f742f753e98c5619b414d85270c3d4eee2d393baa7cb169c2d98beca77b169c9de53e3a7c616ac2d68bcca7c72ffc2dc8dcca7c3) (ReplayFast.packedGroup 6 0x12a46548bc125d630aa4b8c4a908e2199c31286f50d8e1cc4964886d06da0f7493784ff07fd21b65dd8ca325e6308241dc10903d505dea2080150e9615bc2c2817716ce21b461e8bd31076378a475c2931ccd21b6312877d15a6262c5b1866512e105de3a5856f10da2d343be890f11d6189c5eb898b02ee2ad2475c5c3188521b6333874b0ade1df431288eb10da1b1c3ae8b3d089e3b544c88bf904fa35924c8c36d218a14c428b8bfc90db1df461a8c69172e0db4227886c91d711c4312874b0ade23ac4c5850124dd262e55992c7167125c6312836d266124562399406921f350c60b8bb11077188c963477d9792370a367c6ad0c863cca0f1c66d26f60bac017803308f2078a25bc19b1a060672225c44b1aee1284506417f896e361c24d8a10816f1994994401582fe02dc9ba86ad00290a2e367877c816f05fc05b8bcb002a50e41458c6318ae30c461f84710c4a51045c986ad183209f441d428ba88250e45e5828b186a2e5c6228c1d089e09f43128ed5090b15bc3a5428ba87e50e44878c3d182e2e3c617827d07ba113c24290031f623dec06e80cf0515243e356864311d6170c45f8c5a91d72b34238862511d523e62c3874a91d749bc44cc4db25ed20ee379926f0ef6136c19682fd2079201e35888988fdf09f493a87ed85fa24a23ccc27d162105fe05b879918c605fc3f78799002a05fc2c380b71796510c62287ed0f9212b44fd47ed816e31143128c71048e307437988151cfe303a3ccc7ed016e1e623f6c7ed016e50c23f6c17f0fda1fbe1be89a70b7600541798587260215140458a6a8fdb171405b8c49016e18942388c39286649ba3ebc43f12691e76986878c8f331714630463fa59e133225bc4970962287a225c49d096e284a0bfc0b702fe30a43ce8c3e82ff05fc25491b282ff30b42e28c2a816f005405b9441002a02dc35a93750f322e840bf8bcb0c7e1f24225463f848e1ad43eb86570c5a19148bc863f05264f623ebc4951c0d05fe123817f1742189c2d58803259e1f5c5a283dd0b8a4d3a3ebc7d707ba492c8a78b5e8faf17145b5417f802a02dc3cc8ba128821ad49ba824702fe373c6d58cb51b7618ec1498bcb0c7f137c238862705e649a436988030a2a0bf49678dbf02c24de431f47c9856e1aa20bfc6b526ea05fc35a86450cad1e6600a80b71742161c2c094410f3217142e18b828f3326942548bb882ff17142e18dca816f005405b874b174200542c3817f1a6634c424e8d3e82ff2e8400a80b70d5a4dd42c385810ade2f2c31387990cca1bcc3f1817f0f92113c254849524a22efa3e4cbcb0de61f8c22785e70f4709f455a4799a0e241422a8c27d1571112e6ed84a1143105fe559925308a2170c6b9417787ba189c33286f50e6a19c439d915525ee24a426d82fd099649d42fe8239054102de0bb8ba102fe02dc2a885c516d6148c2e28627048e2f2c37a87350ce21cec179844b07ba1dc492583610f921522225ccb9171a058422540b782fe091c0bb80b70b8a43ec3d1862717961bd439a86710e760bcc2e18dcb19d626447ea43838702151205bc17f02ee2e8417985bb134e0e0c0458171016e0df43f7854511d6186c764891505c902de2d382470c4e1e6405b8d911c5e2fc46ae845104fa4f1205bc247134e0e0c2d3808b016e1e641bd817302e216ec3eb861b2832151c48781e926b91f5e12385bb134e23ac17982e5064a031c75981e926ba173c66a47998c4e1bcc3f185c50f3211c42548cab21fe368a3cccdf91a922f7441d8d82816f269c26c85bb016e3b242a2444b8d8636e47ea8dde82ff091c0bb8ba10c4e005432582f30a5a05fc2a785230c8a15445e586f30ce21bd43f1873b0e6a112c1cf87991bfa35bc6008dcf1c6633bc13e844f0bce2e342bf81610fae39b473847998c4e1bd439a86f3102a191429187990fd9112e12388071796112c3ccc1610c7f189c338873b05e618fc33e86568c7f1e642a3829125a5154600a86451316148c2dd84d9134e47942a3854511f20deca0e81d50ac905fe123862712e22f2c37986710dea1f8c39d8735134a05fc6b78c011b9e392c7198cef04fa113c31f84710bce15440a1417f85e605fc9ec899182c226445c649718b76269c1c18161178e022c6c58970978f351c9dd93e509be36fca128bc6870716ec179838282ff36fc0bf4d8b86fa1514535ca531d9125c612386f30dea1f8c39a89a512e236fc6d28e4b0aea362a4b8ce2d1ab236345f6883b8aea3ada3f6c7ed1b7e356466b93971c0d201e9e88dfc8897189c37a87350de620543f68dbf1b7635646c68bed19ae3894225830326ba217c12092748fdb37946a2938f198105de00a8177179629ac33285810b0e15bc5d086270de61f8c2e28b211d6e2b123efc2eb1dae0b9a0bbcdb1134e00549ba86550c9e13642c385bb11f20bcc4c888070a960dec3f681770c3a506441d897082ef136417982eb26f609d401787df258a4e540bb4db1974200542c38a6b0b0215bc0b085a70cca189c6d886f50e6a38e45628dbf157138e633286270de61f8c71c8b211d6f494c2288bb89c73199437a87350b9e36fc5b24db18b8a43ea5e3d3d91cfe45b2535cba1002a16044d285870ade189c1238a6b279a1bca535c81514d62fb45da8c01271e2e9a535c7e3178e45b4a088a6a9b2700bc01984789b17))) (q (ReplayFast.packedGroup 6 0x92410b862707be38a470b81ed0aa10f7e00a819f016e1714124421787be4aa435a8b9518d2085c2d682b7067a310417e86250da5092670c84951be9067e0bb801508da092435a86290b8a067c0f6c5a51232370a0cfc5c50cc6188c35a82f30de61b1c40a92c90b42137c0f682fd0aa2376c256819f1445154633186f3102a137c0f682fd10064b3c35a86c30aa20584046918f2595168666b92f317d909262368177016e005417982470e8645e431186f10332200c96786c70d6a14642d0890f0f920adc1a1827b132211c47a4926f02c212545f38db903de136412449919bbe331423989148f931f2423884ad144e281448ac2930c821dba3e4cddf094228722d0c5190c461b1c2d0890f09ba2f9c963856f0f91243e7058cdb1bd20a4c32092848b43168426e8a27095a377a2d0ce0b092a37a2236c177016e005423694331426188c35a82f30e861b4c17e85c5033e3142236c0b71321085e62784a113f107b6360877f1995067e15b833c82ef00540bb819f0efa02dc123821708da1684954890f03da0bcc37993ef102a39fc672490f8efa36cc61986390c4e1b4c1818cb08b43371c7228e1918da11cc26e862724dd11b67158e03255218e462c86270da60c0c66942179aca17146b3419f802a05dc3be80b7048e067c10b862308da137c2d085c517c618e43698303174d168623684df0c460bcc13e85c50de6200c40a92cf1cfe32d460781ef24c6086c66585518d864ddc360446d8c4611b45e78c01122a2f9a236c6230ce21cec236855118e207bc8108cee8aa3188c40192cf07ba492c6cd8dde88db30e40f790211971085e00a80b702ee1df412382171422171462e81ef26ba283210bc21717e1067e3be82f30c461544487819f0c4617146a8863908e634e4369816105fa172417382e9093a35a4308861b08da422469a45519a7a354c6ae89151add05de00a874302ed085e311824718c207bc3388ecf19b505de10b8015016e091c0bb81610aa2168400a80b7048e293c2e28e16949f1b0c39a86f503db189c0f645a1802a171471445519c3238ac36187350dea189c636421782ee058405b8247042e16842a84a118b8a2fb22d0c623016e091c2d08803259e1b0c6df85c51bb5168605b8623048e1bcc40a85a11cfe28362e28cd68b4313842e28e068aa3188c0cf8803259e1b0c6df8d3e842f188c0bb8161016e091c10b8be713f62fc210bc623048e1b1c40192c9259e085c63086c318a9085e0f7902119b61b0c667419f8b8a35620bbc0150e86005405b819f02ee4aa40f68627042e0f7c2e286d3060633921efc6390c76332210bc5c51ac907b62e28c6882ef0fd41238d6718da39145fd8e191c56189c26e847310064b3c26684cb07be339c31386c7259219040a190210b4207b48898176833f00542a880b71422293c17984d9048e085c17e82e705d20a4410d8a0d0606067c2e28ba6941b067c2e28bb4842f02dc5088623141a085c36986390c762e8a10bc4df042d283652781ef05e61364123819b02022832527ca4f14d617148eb4a6b8b8a3072527ca132866188c3694a138c7218ec6054a11816e28444c8419f83de067a508c2f309b2091c0cd81011421092612480910339284650681ef03d62ea2506c6230399264662a84951891243e26f93de8e8f09f43a347438b4e4eda2a8c5a9276d1156332933082ef09f43a140b7a882005431481770d5a246405b84550b4a154458c87a3157a1ab431489190b4a189c3f745518aa2243c558849d156d243e13e81ef0c4e243c22885790bce284476a490f941a07bc31386710e76408457245518aa2500c4c84455a872169422a8c1b172a1fbc3128c4088ab1154509890f171d284e31194390fdd28463f185f31dd5283633386651b19269614988ed83de2a2447645518aa22ec24c8c62703de1b1c964875d054217ec14985330af23232145c27d24a60a2c19647e58fca179a487c4a917151e8e33386651c5115462548bae88ab30542548c16816f05dc35686291232169400a80b708aa05843a5856f0c4e24a417e87a30aa22d9c33386f50e6a1b0c5ad45518c4e199448792750dea1cd42a885011e91243e4878aaf0cca189c96386f51a9e1cd4361490f8c4e2ecc9638d568f47189c4d687a31a8a3cf45ec47a3921e189c3d1927488ab190c3148454816f2b6c0bb86ad0c5224642d2801513220584332892905fa02dc3128ad3159226944fdd26b0d8502de6208c3d18762e3c31186c30e6a02da4d2cf3d1721264631481770c8611564c88455017e030c4d244558d5a0bcc22a89fb01960c64279903c93f74b2c18d89a488ab0a7414d943d08aa0ddc1bf92a688ab1154064861b0c3a136421080a506be50624d2c4f325ed264617981e293170074527486d888613ca22ec45508b91ef624087bd116514d60f781d082ef14d44368177002a35f24b8c2a10ade401a29ac86d02ee00543be89711afe264462e898b0be617dc6d5836917da07bc29a498b8c46262a4c8c6230cce31144c5c6c725922f640f7931092e321b400a877d132225c41b486650c461b1c3ae898a932305dc436862318461d2c9908bbc92e3199431186c7259230bc65692f317890ffe1ee83fe90db05dc00a886d09522ca2436c77d12e22d9c25486650c4a1b1c964875d10da0db44c5c485116525c6312866712e2) (q (ReplayFast.packedGroup 6 0xa92115c0150cca1de422d895708ae117c2d086af05e608ac506876f048626440b087ef09c6136c267477991fa00523b7c2e726f6207417545a18aa2311a0f1c0150d5e0bcc2ff81e312a607b67728fb511f6266418c892883c70054357874b0ade17fc17984d70cda49dc3a186230cca14642d081ed03c60a44476877908e2143428984db083206740d08161020213343de87bb06d61dbc6038641184907b6332862311ce02ac48281ed1299168628c8665002a1d2c2b785ff0e86188c4a581e3052223b42d08c3c83c7190c31482f3135e078a5c6c5c517b92e2e0f793a4917b02ac45e494f8482253a40ec0251e4117066768d6d1c9e0c0c2e047c9817602e419245c197fe31bc67693a91ad9133e3e484cc8843005435b82f306260cfc26781711e52135c33682e504da08bc00e8025006610842e0868f0c022072210cf290d6e135c1218881253a1084429838a951311bc5a9474798e22e5c3a38c0e94d709c41924a278cc619946fe49fb86da27ea487cd5b17de336471a93a88493188c12484e30d8e49a49648a27121e300a124ce0908de09222a8d40f0aa10aa6a07862318be31bc6298c1109c614641544a4f83de2ad2465cd451bfa2f646228cc104fa4d523bcc5190cca188c6258c0d184e11bc320930b119517fe22d88fc8b4330ec60b8c0904fa11cc32085ff0ef216821efc5190cca35dc652847307bd26465f78c5f19b2363c0f7829306d6264247dc2f302e223ea31fc63f1005289e31c863b199928763228a1c943f1acc26b8ee509f6115c2894a1d8d66284e2c2865694231acc42949af802a1abc3218697063226ba506c2f3063605c417343df8c460f7a4fdc36b1ae909263118cd904924e424d7c17105e608ac00a8999848623f635788d789ae144a40ec31305ca1abc19f826d27ea1ba428947ef86321a8a3acc853178514d6238935889c711c49a0447786321a5a210c6af09ae090c21080a1110213b4068424388be115c06840b789c623f200ac243002a11dc05b881d1c6d11de00a82430eb24bb4933424384862dc423b8759048616a429a8bd5174a2fa431a8471265914d62d4866511ae4e3465e447795aa090e23b82430eb212ac62287ef198237f45ec8663271911de4d7875908ee0a444cc85a90cca188c29a49f98cca4fc24b4d3a10a6514a6294896891fb11cc37a92b70e6a0bf49ed84cc91af16a4332862303de1b1c964875d11ad11de23b8759168e12645aa447785e61d6423b89af093e27ec47e84df17c618bc33386230b6e27e24fdc759135e11dc17988fd09be266431785a90cce188c4fcc1ef0da61b1c37a82fd25921cd417382a102c217f426649af8eb202dc4d7447788ee1d624d7c49f203a30ea4ccc49f09562f424c8ca891dd90f7e0f7829307bd25c6677938d18e123f63ac84ab04862d423acc243016e00543ac8e470b8a390a3acc0b70486056c47e875917ea31940f7935d19c11d6605b82430eb2300c2e28bfe8eb3090c3ac8291016e23f4311815b12e214d405b85c518dd25c6148862302b614d463947598eb202dc47e86230486056c1798971132238c426f86f3100620549678dbf02c20b9c67682fd0efd264605b88fd0b8a25c6311815b18e607bc338873b204233c2487cc7325e633c247ec5b70b522ffa3acc0b70486056c623855197b607bc3f7935d1985090e12180150eb2154440ecdeb093238323acc551002a090c2558b488aa3090c00a80b716f511b6a248452848715441218e230c4611b49fc87591c2231346638e010b521464400c29328151d661218551093211b67118623016e005471e8e1318ca23f467087430a3211b22a8c2431c46188c05b8ded1bde2f546ea8de1197a14649fc84730aa230fa121c75909561d6412182f3099e058431180b7002a503c80e874310022f949758ccc900311bca078623100214644fd8e3090031b1c37a89150e6a1b0c66c47598486188c3f7880105e6133c4d680b70eb23772121c243016e2074487897123ea19942d486230d8e12649648be125e6331a4b8c243016e2074970890f816e2dca40ecded1bde2f5461f8dd50fde2072121c0150e86090c25582430c4602dca07901b0d8e4b243ae84951c3a2f940f788d79dda11fc15347ef8b6e16a45ec4243816e1fbc4008242903b07bc28c85770c664992400c623093e30ec6ed8bd10aee4b1a121c62305e637745ed8dfb188e16dc33281ef0eb209f4121475982c227ec6f342439986266481082fd0eb20ba40cc821b04851fbe40e8d3e8f9712cc24c8a1e8f93188c93547af8f5e12020f6c1ef03d91b9e4b8874a83db0a4c28c846f07bd074637387ca816f074405b801516d9074605b81ed18c6337c5f981ef0b6e388c149862303a116863f6832c8aa307bc1498efa83db02dc0f686650a3251042e286231c4e15445fb41ed816e07b43e485a10b8a2fda2d0c27d0b42171428c86650c4615466718e150aa2319a2d0cc5719a216849d347c98b8a358a2d0ccd10606389a2a8c1ef052611cc1efc641100240820f6c0b70c4619942d4851903da0f7c5c98be9174a2f84238846d922a1b1a1efc0b70b521994311874b0ade4b1c3f78c1883db188c6f08c3f1baa32f40f68473049319041498800842f029446b41ed97aa4bcc65e419f8eba3a2a0bbc5c5135d02de0bb86b5016e18a400a82f3033e) (ReplayFast.packedGroup 6 0xcac3e74c5f8d121a2c0ce4c5d806600ac012801d05e620ca62dc1d51cc1316607193f698af135c0bc4c558d121a341334b8b809a2e2a628c0571da10b364a9835500e90746238851906da104c1ee81d085330c1414c82cc8a3711cc41443658482004c003872f27a61bdc04c81f30b5e146c1b28fea989f1a1c342819a9897061c0c190c0988b35ac67e83051935167621d859c988712245d74c3f807e0d241fd8ffb00d930f62bb84549877060c0c390c8986b30d48574c319862428a61cc185222d30d60c29118986306148874c2fa15a428c8578c2d8876071c1a383a30f8930ae0d583ed006204d253ec3a308fe29f2613cc2716f615c45c04c2996f64e1c56e47fb8ff6179a613c5770ae62dda612c05127a920d641a80d0984700f403549bf829626fa610c0e9024d30760ed8e6098370bdc0ce4c19887e119a245c17d0915305e1a58433072d305601c806a982318d43198ca6981f02e40668466859f0a641674c0d835604ca605c0850106430a1f2d0a721420f948524747806600c43a3470f8e1e1baa604c05103fe07e42de8544980f1acc2894c018a4616042a34bff83ba09cc9b447d181da1f425fdc16d00a202ec9a24bf981b251125fbc04f02312fce0058397061b00341864a77875229da5f8c35501d525a65f885ed12d12fc6812864c8403017c0b2820097df18848324bed80be26ba3edc40b0fb52fa6359865696572cac2e18b2c97cf15842aa921c97c7169c2d88b3c8c130bcc173860905d2023448c85bf25952f86113801497af078410a4bd5890e26424b2c43912c92f4e216848912c91b6606d8061035a1b625e8c08d04e603425e7c43306960e520b5c0e502d52f261de83fb17590d3e280834e978f03d479546fb80761bea5e2c347074611fc1b74bc381ae10fc20580ad1783007c1f647718b621dc25dfc43b038e1f125dec10b1fcd2eee14a82ce91eb018c47a4bb5874e48fa5d9d2a108251fee3fd864c9763414c2b09076975f04e44c844cf8152133a508c4d514212ea635b8880974f16fc83648b38b5222ca54cc5bd15312e963138c6a92af19b44ab41438c4e050a462c665118922fe32288be8f8b15843e2811287730ee401f806a974301a400282089737014496e4b9785060a040684077809e01da5cac05d070d0c5e18b831501a12e4e35783150d2d2e462d385b11b99137e26f877e971f027c8824b8d8112023c21240ff8c1e184407f44b585e602fc060832509692e2e06980ae96170bdc6ec49ff860227fa54cc52703ea151a530c1a1033a03bca23481d903a35c2524c03502e6509a11dc55b04761242523cacf15960d9c5664a238436292a50fc681034108b6943822c94330c840ce49af811e26ba362c55b00ea1b142624a0f84da08c2506c68f28ae0672366c05f0a8908ee98486cd047613aa504c045148d280e0eb823293ef068c07a812e93eb069419049f1805e39a24f7c4f5033a0684045895701de4fb402e8075135f0d5401a49a587e214941aa854a9333049c004874e9323038c093427584ea08d2362d2ff0d8925c62cf822092af00cc0178321263203344a9c22300e92536313906a929709dc109490f8c763ae2482c4931ee1207669782ff19e116862d0881c91f70c0463b48ed95f22c2c17f8b20911322245248ae291cf0a547c54323817602e419147e980b21fa2465c1ab02b92226181830515f502ae0558888917b052c530481d9a020c1464f480186024b5c3b482d08fdf411c61d849d18451ef605488388ef3189c743476f86020c0c63e475985fe2822225ca0f08951d1e14f87e08bff017408c45c199ea0c1464845a186060c04644457b89ae49da2a8c0f101e6187a267c4d91a3912ee7db8ed48843027c0ce43e981a2027c47b437395a21264567430f9622126458942a995d6126457442a5861e2a62013c017004e01841c683d2816f02dc00a84d70d6e143447d851308ae13ec00a86b706264ffc21041e3a52e398c1f4929c816f02dc3a181e30c460a94154906918010aa631186650a322e342e28b9b17522fc431a8800854b02dc3a181e3002a0a9446584af06e60aa425d8c2b09b6116c28842a9a7661d0c15444bb8e8e30721b9c24712e10a960f182a506e615dc25785c5185a269465543738b8a2d42152c2a503c6192c00a84d710a619f422d851111f60bcc7da84fb019e110c1b992971e1a062c1efc2bb02b10aa62bb8b8a849309245df84bb13e1092625184a713dd078e00a86af09ae214c0f682490cca078c15484af0932329c9c68c2485530aa42bd84a31876269465d42a987be308a152c2a9054a14646ed84a714310a961528c3b197607bc80442a9893212cc51189f7140615dc4d242a58c66129c4fa81ef2229092612484af09322efa124cbd109462ef20f6d20d1afe128c6ed41e383c612bc24c8d8483c7374c2518d78816f1d0c0f181ed0b8214640ad862305e60a942a8890f04920a441498cf1016e3332152c15b0c46314c62f82a918e60a4405b422b86d611520f6c0150d66078c77288fb143d078e00a81e303da1abc5ed84d717ca125c3ac41ed83c600542ff88bd002a1abc17981ec83c71d0c31181e3045631bc67692f30e76503c338422b802a1de422d85a10d5e135c179866d04560a4430482a90d1e26440f7841909c614340ce81a109b6058408084cd228e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fc1cf83cb215e42b42ab834717e6082c21c8737216a1e540d58d6d073102fe0d49013017201e400f801b0562002485b92e719ca42b406280bf181e334c1dd8b28801306a480983cf01720024155c13700f900260b690a3055642d421e89050106002484f81a3034a42748558ec1055a348a155c2ab03564272155c1a7213e06b4855816d21460ab41558d23a62e05b485181a92026174410390a0920b06a480983cf02da428ca0492ab1a46427448290b5035a069c85582ab213d348e05c8d2299ff054403e490582da428c7608f1f034a42ac2438f04835342bc67f90ab034a427c04181ad216a06a484e8d790872241267fc0cb19fe42740d181ab213e42d4041814b1a72429c6c78d910e3a36326c8c43d0e9d363e1948c8a9a73052c67f909d035642d41958d391b1b14040e04d3999fe42740d1909f010606ac85a871d1a721d3a67fc13f02da0f6e1ed90a28497092c67f4d8b87662fca6bcc1a91e7534e621c90ae9a6b34d4855420b82da428c2ab8439041642d40d581ad213a2bfe15690aa83bf06a40d281ad213a3c7c19790b482db05b40ef901282db2bfc0658d3902da2bfc0d1909f035242ac05c80cb00d21b5436e934926fa4da45ff81c503aa42948508e410f5a3b6c853416d819600f40b64aff83be4274809814b1af1077e5ff80cb26d2077c05c801d268a42bc57f909d026e35e257fd0a50352068c0d590ab213e0bb485a82c909062bfa6c1cceb26891c1e3858795073513a6241896509d21c1c3c84d7d89260e6a6bccbff214a0214065936903aa428400e80b91af201e41cf90af087612244ff4d79a0264dc46bbc43b215d35ce5ff8085214935be12582889aab154c1d98d55073535b6244909c9ad706a409a4d39826e4da401781308e1b0d2c1cb45d78a9e35ac8598273214a021413790a7019e02ec7c48d570e9e1c349d5871d1ada175c2cf90b1215e0e6c1ce839f068e34e42334d6d819e032c3488699216a13e427e832b118d35ae1378d509acf098411c8ab09abb177485b4d5ba69a01b26a7c4931a9d35660a5806e93331e943d0938b1331355e04293b49aa7354468b8f3f0856021c53b874f0f4135462f090a69a9f04d484e4d498bc242ca0b6c16d21410d6e221835a872302141c84d47a14a3c0484f4d458ba2350e2ef90b69a7f158421d93ab27e60e5c009c013022534f61d6859c9a73101c8564d35a13a3cec1ed4d33835234c609990a91a5705441d890129a4701f4675c1512151321617c809f034131163328d2294170c0457e4a05988a34ac17f8cea903b3114181830119091d660db8759141506de0db8a048b43168440e4cfb992e0c1467d4d238cce19a46914d1ba20e41d2689cf3f2269340e681913b07f642ca681c3fd07ee42c2163c62b058d04a624481289a033ffc2b08f8299fb122429b4cf580aa046a653c0590c56329a677c05d0235329e1aa8ca682cb18ac00e816499cf18a41608ee699b32d245bd8c8189322d5a500c5550aa63dda4ffc16323b6271e0088394836f27fc50041b18362271a0d9c301060632020d8c1b1036e06cc51941b1962e06c451e49c793c6276c0da89c680ef036c03b49cd9396125c4e648fb860623ea4fcccc51a260bfc6a4495d9a36333c17f8d52915f2b2499a8b1891530eb41d0908a913f0364443c05300f110362068bf090fb0074019838a90ef0174a3b484982164b6494f48478b5627e2010c56f0042030401593690acd20d62d3882b82164a7a010c82b0041207e26b83e68cb316fc93945cf8b663cf2142c56f07660a12010c02111510c9e4ae910c80430c9c06080bf110e21f42e788470042121419288af06063e522e7cfdf0043040443e8887004202fc06180b5018220d42b7887705260a8c3a9874b0ebe22bc96085550ace227a193c56f064e207c32c8848864f008405f80c3016a03042b78835011a022c66c8313064e339c45188af0b9e227a61ad1031869059e06080bf02ce0c72673c6111ec53396850852f2159337e0c281ba99b74eac1cb4cd9811a022c66a4cd7811a022c17882e899ab0bbc1744cd38b763aca14fc03300620a7a668c5bb0a8931a62918c6887cf19ac1f348d385e2234c1334c9b85c6187a627cea5189e404263ec10b1461313e1d68ffe989b395c2b245378a6e2b424ddc05f13760e2a29bcc7d020231340ab85371e1a313a433d39316d914de5a1810b147110162da840510ce14da639c5fb0541070e03593eb0385313663e813719361a1433d8b4308fe31347eb8ff302a24b9c791851320222ebc282938b0e4231cc4c34c4d98fa2d0c23f81370d0a19ec66383cd079e3f147f6851302a2141478a8baf189a33269c5810b0e42261a663c62b0c52164a65ec62b00a207fc0eb81fb0d0e1a0c486860304cd1ec699b87b092d316bc4b44c67a70a2f3a60cc40b01ae30622dbc5b718cd32a69e9897c8f074cdc3c14ca7881e0e32652c4171cc9328e5e783f91cb9327e28b8fea88ab16a422a4a9f953e042c6f74a55951a042452a4c9b8c5618a45ae8c918aee2d5a510c4b3144131f631489e1168612cc5ae4c7788fe2d0a5e2c049178931ce626810b1ba931c60778f2a98df199428c814298db0bfc635c66924e931a65ff856c86b70d6c1114c6783de25a2632c6670d8d318e2de854698c31f9429b46c58cf219d413186c48f9f) (ReplayFast.packedGroup 6 0x42b421d8113807e139a064c0071a8642bc064811307d642c2089c01304e642942cf80c904ee42ac003827b02260cac1f2411383aa3c62064c16d202642b41d380c9002609cc852800704f63d9c6b390a08193004c21d8273019e001c0b690130a9e083c06490b1077e42b401f8347074e3962064d0a504f605b4809859f165a0e9c8568f192142098411c8ac08027019400480c921664d8485890af019242cc0328009022642d42208bd101a2004c8524113869610cc043800b00124ed49d581131a9e0e72089c16d202639b436a800b0012153c7c290a103fa4c52064c00704f63542003c007214d004e2cf88a2800f077c0d490b71d5e3aac85780070192074c1868467002610a40e083f5087605b4809826d214a044c2048415216242b42cf83a707c6342c1cb442986960d1c85883bf21590c361e490ad068e05b480983c9215a00fc1cf843b1cb1092e233801308d616fc46c41d383a606a485b80c9000e42bc0b69013061a42c41df90ad074e42bc0d490b7000e032418690b1077e42b41a3824a877f0f241df424b88761f145df81cb2142092c852430d810e42bc21d828d050e09b411b90a52846167c0e5873e819342bc0ef816d202642cc06487b283a7511485140c9a166001c004808f1cae428c18690ae800f42bc00381d32146032418690b2819310a406780c90186002c00486e9087e42d48588087276a4eac6a78f78861b05b469e901283a7074c346868906172ffca15826882273abc7558444800f10a4857816d2026077c18590b3075a1b2481380cf1d5e3aac08990a3061a42c422190b5000e42944aa828d088b1e24854430da15e05b4809830b21660f644828444861706a40ef8429019e032406190b702da404c0048eaf19161ba421f8289216a42c417a830b007e00f485690a10792150c12c8ee10b250c2e11b8c8b061a428c18590a1049642942cf93c88617257c284830a861b0d2c186839d0f1a4f1c3768bff0e6d0c3600580091a9d0c2e1a582371d5e257c0e38bbf0e5e07cc1cf93c70a5a164c4b892a3049e42920efc1df12da428a155c7090db909962e18b8683bf153c80a41a98352153c0ef85550351082e01e8d5a835342a40d4820b018e51ea105c16d2026019485180631a6906a60b690130012082c85181a91a1242949d193470daa35640b683c72025082e01080091cae42bca1590a102da404c1d9803d0852002c0048e5b00da42c436a8443266e42d46a7839a835305b480984291b1642ba0b6c16d216e06a42a990ae835306a485992e70416099461790a084cb06a485990af087605b485b92e7215a0e941a383970f264c1410590a301b63514853826527464292132c26d1add082e10585c7214a40547b390a704c2428411c8abe841742bc21d816d216e06a485992e7215a0e941a383972756159c5ff8d57214906a60b68d5c801b10b40a083a90912082c00689fe82db05b485381a91a91082e0a083a904c905b60b68d17215a06a485990af09d2354c85a820b216105b668b90ad01b20c2c84e82ab02da1224857416d835242cc1da843106164274857834702d906a61e780db055606a2185c00b001233ac0974265891205b2108c42d07420992106c489164d07f609b812f1e750706854812181ba322c3c485bf0511004e23384d508d5002e01890af001610a42198afe801742bc09090a30ac2002c85780131ad90486108820d061a42d413990a5010a09bc8538013213a09dc855874f0e3a508c0fe80cf00120cac2eb84f309f613f434881c102420c2a186c02f061a428c9b590ab061a428c009909d215e124c01782150bae4da2186c013213a42bc24985610017002c186839c841b00bc10a4013a15e08348518bf3202610ec85480f5213e004c13b90ab04e6429416480f705da020c01782150a9e260c9d88d2b13b12fce00980bb0036360a106cd7701ea427c04193b5001242bc6988d3e802708348588013072300c4111420d872242ac10890a3086e42bc2b08d3317e5004e2148211214603d484f808328464ed498293ab19b610fc85790b30ac2004c214820c99b703d484f80830852084485193b527560e4485590b1215e15841a58d33072d2bfe11190b087230844851839112db1584857439181ea0bf410890a301ee00bc11790a51aee0e42117c23512da08ba4c1c00919c91e3e042936c8aaf10ec2b08396849709b412544e98a0642bc21685570b9213a22abc50309b642bc21684470bba42dc288848313062bfa105d0ad215e0d1c216808f073e0024221820b00c2036472b8d09214642942b08cdb1aad082e85790ad2026155c2168dbd026e04fc606909c800f10ec042878f0416021421d931f0f2a1d3c36a83ad0012001a3c7d31f0f2a1d3c36a83ad0012153c003c78f1afa001c84e806b19cb04dc0994aff9a2e42b41d093ae920b110c2ab87b38f6642c239bd0a5038a25c22abc54f041715840efd015214506a697380db215e42b41a383a3215233fc84e8489087605b68ed83948253052c1dc4009a15e04a400440bf874229c2004c009216602fc84e81ab216a140c28883a90906361a094c009216610b405f909d0346427c041816d21464ed49d581ab216a0e7c2418f42817f122400490b3075205b485180bf0e161e547a140bf828205b4851812903be2bfa004c009216e06a4809816d2146)) (q (ReplayFast.packedGroup 6 0x3fc0ea805103fe148c60446cb83aa4d2a07fcbfb01fe3d9a218c4fb0d5e1a5a09dc49909562d5207fc1d51a7e07541e680610862008429e83810ac6177409d83cd01fe054c3e840ff879a1b2c07f413b879a10c497392ef1a7a1c1ca15813b061e336c19585dd23e10c3e1878b1e8e0f1aac7b346cb97f60e7c97387070d96442c89c8489026e2ffc8928085087627fa3e8c43125ce50ac2ef91f08e1b2b0c13e8b1e8e0f1b2c21892e7073e50ac7b3854f0bbe45448ff8c4309121c1a365c4310042075402880610fa110c697384310d961c348b547d181ea3502386d2e71a7a488a365d42b118e0e7c21887d10d9617848f946cb9ece153c2168d3d22d2021c365870c918f07540289369019e07fc1aa837d07d91f468b38d3d24391c1e21d870688634b9c3e88bff28564bbc6a18505001a479c9168085065610c499388c68fa31f44973913f248604e4071848917fe47a4042843b02c5350e6a392008fa34b9ca158bfb25de1f440a9813b1a8645ac2f091529a8748746a28d470912350a6a3c00d240d351600692309a870cac5894d41870207fa69fc05103fd34f60a88bfa99ff322c0678cfe9a7303cc6cf4d378d5e143269acd9f19de152a699c05703fd34be33186691a5d08860e5822092cb01b44b2803b000134c6313810b039934ae041874e94df121c61045598172033423541078ab2041c5374ab1957a2ad41b58ab09a470c4c17782e49a17198c9ae41d383a601e2682d2ad184133fe06e846a99d71d6c1514ce595de2bdc2558ae8852f1a2433e8512824b0a5c0924c7b8d620c4c0d44c478906121c8ac4391834e110c1c88764980b02a42df92b494f716c440144558c461152532c6212339296647d8d048b07160c8ab41418282408a52bc08904c10e0e54c838293fb27f43904a55980a295c0858c7a8ab3041c2ac473d8b5e169c39e49fda7163082083ca65020e29ea4e9d2bf19dd041e1828a58820b274c52a8107020a311a4e9ca1b13a6042c4fe4a6586020bfc5324cdba41617848f54b05960a29040858fd2997318943138ace994b169c6d54c938c6a32e2617c0f71ad51b0618286c08eff0c143bf4c0b8c6a18bc667473f807e1cfa454c3ab11511b1633686c497e70214a044b8f85ee2e3a4f7c66d13dd02de29680b6878b0f1467c4bd58d6e3b9205fc42d017d08ee99f823a8fa305343e84965807201b23edc43f0fb504f609e8bd4896b120c4b2416b830605aa016c02d0969241e26a890697a302046054bbf83464bf25cdc0d719492bfe0308b9a8bd7199c2f54a4985e629223adc6250eb527be33c89ee922b189c48a44b5803212d2429c4d510a5241e35b89069457016c96e407782a601da116c2e1017202ec4fa822d01de3212512c1a51e41203e0a0880e943f287c1d883a90746421a50fca1f077a0ed48474a1fa46a0f0c841427784ee50b250ac015140f16fc48c49d98a5a162a4e1c6210de50cf635b84d705ee3bbc19e43e789aa0f9a4d1c5bf1d2926763158fe09307161435546bf8a264b9c0ab436583de399a14bc5c50b923922092ce4d0b86393a081c1c70482010c040872f06ca4f4c37b86bf024a02640f882970b62040c94f444b8a5608d20bfc44b02fe35ec50a84a51ba925b6042936492ab01741c54905a0023a2a451d14b027e414a43dc53f0b19206631a87cf8c4250ea3e5cab5092a2ada387c04506de1c3c04b45338c4e1bc433887270e7631cc29947b3828e2022115c5a90455032621b80c88f631ec43d98b388f8b09dc55047bd805e00cc7e48cd307151ece7c687b106ce2ca23d8c9c31f191e4e35b88de897b10e42808483072a1ec425e47898c8e1a4a3acc2ff060a34da39fc3bd069e4fac0364737828e261c98788088df7039437d4709819a3dfa364c19d00aa066a2ebc0ef02f1142602a92d489d3015405644c38ede324a005cd41001512e6028807a888b189c93a441386da104a214c2f903350f9626183e5096612e46ea43e589860f94709440988b64a3a1f2c4c3095a37721edc3db1456286c24a8a2487c7069c43643db87b61f2c50a43db895640c219ec6b705ee0cf21dfc5bf08cd0e762de854a87271cec2d98670856b0ad4243877e861b06b427c42738b7e0052107c6670c4a436a0fec5bf0f79077e20793b8836f06dc3ac8303060a281a0e0c1870f9d06a617b833e831319fc50f416d88163b4400f92cc81930d24798400b93462672004c0d5049a3d32003c40f1f2100160ab82b8800335dc064909d02da404c09f81c10002428c002816d2026077c9b74005801600240428083214a427c17083208003032484e816d202604fc064909d02da404c7548ead000e429c0d4832900021b5436d86dd0e024df413f93e70b661d3c0418188800305b48098069000200120d4c1c103fa0016064909d02da404c3a793b526de206436a93f3000a01bc1048393215d001e0e090a9066207f400380dd216605b4809874f0daa06a20fec0850106351a0e0c0c9213a05b480990ab027e0f6c0b690130382077e01e90a103aa001c0e9c0bb26d107060b690130382002c00481fd26dd0706064909d215635cc85182ad10f506a61e18d58800f001c85740c98016002409a4013887e0efa003c16d2026001c85183b10b39001e0038d490026001c064839f04e64294042816d2026177c85b83c9215e) (q (ReplayFast.packedGroup 6 0xe0e3258ce481272c942be809308b62cba049c3730ae60e0c5e58b25088e15bc6608093144e17145498a8a944f2a5c24c8a8e8127024c3318665144e126470f409385261884338882b0e7640840f48cc50b8a37dc6d5809317b133165ee8daf1bf2024e6a4809294bb297424c8a5e998333142e28cc10932332a662cccf09323312592c64b1de20e0c2bb87430c42091c338873b1a4a32fa1c1c57d00420e0c17a813b08c21adc22c8b250c5616f46ae866b062e49f43514d5d8afa2c9409d85bd08b62f8c6ae8adb0b8a2b7a6aec247055215f4310867109661cec9718582964b15f409d845b0706192c0108b25184e116423083170e0d2c966b0864b048e3bc42bb8b49147e2c945784b2fa3ca2cba65fd2f5197d0e0e1c184b29ab74e1460b4383894e15f432582bb004215bc62585230b7a0e0c2a292e71903057c076815c989715dc6408b48940b072c2cf896c82eb0bc4018801b1066225c113817501a1207640e8a049863312c618482988e220a2476c88911d92c96149882a907b200c92c85011cfd0ede35b864720310a16142883d21060edc847457d8afa2c926acc62b0b760f9a6a9c68b052e1fa46ec4d5189b6111c2884d4f83d235261b08402882b10541c24d478a521592692cb49177a28fa4cec2f9133933461bd8cd0994b16c46524d2380ae016c0d04d0989ae1adc9614cf38b7a23625fec5a70b662ff2675c5a70b623722669c6630cca392a259c573169612645ac44a789662d0c25389de8967126425989e0995715cc56c4c8d8ae62d2a597c573165e2dba637c0bb019e11a21f8c67f033905a62558168827704ec1f8498581fe2612597c4ab169528865978a211bad31660ac815d009e4a32290c0b90a41127e095823a87e32d0c24f8b4686ff0fc41bf80a725692fb61318d3304cd2c96593849916492e5e3578a8310df21bc2894b2f894e126450b4b2d89de21ba408c5a716f11fee26b86b70c5e204428982fd088e23ec13d87fa965304e462c4ae589aa144a565c2f914b302a426c819c91f71adc0d4433d9e520cf45ea48119a4a20423acc8fb191a23ec3ac8cf291f7296417f88fb19552a0e277850c94a7191c294861e9493292452983f907ee43a2529d21107fa43aa524d0ed243e0fec909416782ce0c5a515c9f5064213bc6d04a258642306a1f4c4ed09de0c541f4433785f20cda183c30704c5186630c856c937326e459249fb8c22348a4dccb2f09322c9a374cbd511fa13bc37449af8c661f3a00bc01714550e0e00b83829357005c512433d802e0cf23dec0170f7914a600b85289213005c9b048f5802e2fb2477c0171d3120ce00b8832918f005c5cb4317802e0c5a452c0171491226e00b89ae854b005c1524243802e090a1f4c01707d1117600b845c9133005ca0c4897802e509a449c01719a50e0600b8380911f005c684488b802e3c8243cc0171e8121ce00b8a82843f005c10f46e9802e1ba2068c01701a121be00b925a806b005c01a4843964a2ca42d78b2715ca2cb4565846f0c8231ba410cc0f11011ea62df92b289eb0cb410d827b10b5121626d8060866f16fc0548268859712141654335889e487a165c89903a1094e0488196818f0db45da40ab898e3612032cd8113f63672031c5df06590186333926c804b0b84991402381ba395a00bc01700ca008c15b8892804742e447a8820802f008c00b89aa8047005c41089b9057e005e4528873002e226c031806110f2055c31a82930202210a00bc01700ca13d447a8337066a008c129889709ae26749384017802e009406388a500c20b2c47780ab10e621e41ea845b0526222c2d887a8908715dc40d47a986c221cc0808ceb111d094e255888e818f0afc0638820804b15bc0318061004a055c4528873020221e448487fc804b00945298065004f0afc1a14025914a008c44784b31041005e4398879114a02ac03180610c6a0a4c6a387f50eaa1ea41e98361002e0df4447888b0b6233ac463810104a5005e42186351a8e1fd43aa8017004a226c0ff92f310de220c01348438c6a351c3fa875510862ef44474d4780c219342b783d686871adc17b83429a4b136c5ea4bb3885a0e52032c06511272084447849b1125231e084902e9157170c56d406580ca02aa44ac8c722b5220e17c80a90b7e09aa41fc2f90b7a15ea032c87900ca018c03082bb10e60a4c5298a1102ae222c08085b1253e199c44a4837a6263082011c06300c2008c00b811b02ad16762da85171765019644790b900ca23d424c883680cb019485c806300c2057441f40c780c601840118017023226ca062c6450cb5019605587dd115621e444180c7018a0c941cf830300ca018490490730b3a46da3a4c74920cd2ed63119184921318cc31a8908915322a484c8bb5248518c6318863515e522a669288a921251d6e3ad82a30bee17f48bd4d458a4e07542a34d4190ce2b52193cd41064d350e0c28183000135060c38183217d34f67eb8a699a7a15dc5344d3d938a2cba635c505248903fe0ea805101fe074a605c3fd008a0e841a382110f060dc2604c081010e43321cdc43b07352fee17882e4963f18cc60549ff84fa28b21f2c5b118d50f6e1f283da918f121c244922a81ff03fc7b346cb8b92099207fc6cb01fd1f4621d93ac8d971b2c7b34431886213ca365c0510d951c1e35788d081ff) (ReplayFast.packedGroup 6 0x1e064d280748707135c23d8a2485530aa409d83830c56135c3c085bd03da23645c78bd51896184c220839d18c60f2423347818706024c0f687f70f0231146a747f7812618d432687f70c422f2c5f78c648f031e0479484d718f62e5c5c9826d13f51e0626b86b70f0231ea1c1c093135a0e0c1b98d790f9e18cc65d4d7986e60e0c518809314ca29fea1b87ce94cb042c53243838b4e0e0a4d6c0930c4218d432687f714fe32944d686c694ff024c31a864d0fea1d546bc8bbd14fe35e404986350c9a1fd43aa8bbd0fee18849bf8a4294ff169c2d88a7e9af32b6c2d380930c6a50e43e747af82161ebc5de4bdf9f7e2f7a6bbc90d1a2e09826bac68d04d531966328b6a9983169c6604d739b260782548c3fd07ee434a529c66b14a52a1e80a81a890c7218c7c5428f80ae0a3a28dcb43169a2cc428d8b44862b1ac418a88d0950b2a445428473150d2046319881096b72d3424c8b5a951311c45444d0fa5b63702548c47108de2a422cec36d0b3927fe4ff8a329a0f04ec5b98b5d092a2d3a656c13502ad1f3632687cf0fea199c2f98669195a1f3468784131a0d35be6f7836d1b81301626c8c049adb169c80f4d6786ba10924fcd2cf2731067e0cf86c680cb27e403247ff8c461ffa6b1c94b0d2d142628485129a4f4bfc34b4d1f863a1a5a689d323034a069c3494cfb87aa0b5c421476f8b6a19c20d9c76f036633ea681c623193d25161b68945082533de73e832585ca0c94671c2e5034a0baa2d0c5c1098612642d04cd1892e2a3265fc3c90a25232e4658f1a996b4aec2124caf819e4ac2505ca0b12bb17148b145538aaa154c8e2476f9a4e358c17f8ce28987257426183050ede33da505d0fb1bf90f061e08a0b247e0ea491c4a0b876a0e8c92149f9995e32d46f945c193f2282c2e0487990f237ea65ac36706d63712657c36906d636b25f3d24717cd32b633386691a3d21e61b68dcc859b19dc33a8075059a21e250cc8fb0d7b1af42ad47f389b2105c2ac8a188f03144c28680dd0882119a16bc2d70fe61e0261dcc35202e0e9c61ccc3b18720002318cd031a2644ca124c2490c6132ae018838a88a311442268b369823422c09f916097cf35d42278d96862f0c5c35148b19162414a1c4c05f0711031635a80c49743415c1d19054973f15542a991ba94bb15542a9905693e72f9c45142ab85563d6a458d1bb075a46fa454c6ed26d60cfa11ed19521aa08f48d64879884e24d240dc27f0e9a4e7c9f98ba0867700ec01c8000850b0a14454423b84760cea3c0c2d70f0118c64f984a517c917c6220850c8a9316642af83a10b290b6e16d88b080fb036c03e422b8c4608aa253c4a71b1235fc24a8d94894f129c83884971c21129e8278dec870716c465a41ed83da0e0c57a43df88b64a021c1c383103607b466886330c6232ec8f284af18210e0e40d83830cca07b4253809307be17c40f685ab195e126465643df8cca15245cf862107be1bcc3e787e310f250522a4c62b0cca16f417c881f0b4e152243cc633182221e4657481b812607b4332881b0be216a465f481b8126129c0f68383197e19942d487cf07be32aa2f8c7cf0c6617c452e9437105632ea1efc7cf0c960f7c40d9436995718cc3108c11045632ea40dc10114c90e0e1c181ed99562b6c14981ed0c6a024c40d8d5d9486042c5a64d5589b61442665c90d04d507b66aa8635012619343fa84a719561d54665864b07be07b26aacd55195647ea6aaccab1699354e6d38da89a9f2f2c40c44098b760df422d8409280a0f4a668c09319a135264868d1704d534963b9869299cb11cc5924cd18cca169c3e743df89ae0f7c786819b032e1a04429850d0a2606ac73a801b0269333e1c0839c99974d8c56d4cc58cca16a440c4cc18b5e2de2655c5a70cca024c40c4c9184d24a4c1354c8d92b623540d04bc99e4e226c0fe4b9f8b5a16ac5cf41758c462f22014c02902e92a0e3578a8282cf0c4c0b347bd80561ef2449cc2b1125312e35b88d6804b06940124c3d89ae301a4f7c67713dd30ae2928cd09813020c60442b58c720ad25ecc43b1aa92f262d48c3c974701145e44339807a0ce23dec01d0f791bee0a486fa965f110c6154b258c4e4c6a53bc42d14ed215e33488569067508441948799746113492946198c1e18623abc01f014e017495a457d8fc2244a1edc51307b515ce18d831910f1152658f87ce8a2b05847ea8b6488f7135c58580ef1835024e04982a886e7199457a4093812615dc5a4849906e5100e17981a086e73244049c57d0ae60dcc049813a86e7169c5bf91e517c5024e54b847b012615bc31083730eae0a4c29182a3204204040f4840322ae318c6a9447b812615cc5bf8665191a32ac14986350ade188433881eb0e76040423d902124d207a428a8c630a8e354c2a448498cfa1a04131428f84ae0a3a41ac15d190235aa3ccc7991569204631a8aea81270dcc0498c8d0ae629045bf8af30526199441a4093902215f48f2813b012618845f18849152e19c439d902103d20a5c2c14a978cce2a4e3328b66909315f440891e517c618842b78a3115d22bd43328ec510912a3e35b8512902315dc5a48b79147e2bc4408810b144f19940f544b38d6e214a049c4b30126289c6254a8b8cce19944d684991c0d289e29186470ade158a424cd311a9e21222dcc5b915a9)))) (q (q (ReplayFast.packedGroup 6 0x18444cf82f914b203bc047833710b607d4a2d8bc919162e3c190408f83fa0be44cf8a5901de511c0fe808f133e0be452c80ef188a030c2a18f270ba2133c21f80a909b216f431580fd056e161c95186b5049608ea07ec1fd011e267c17c8a5901de31140fb81f50186150c26780fd02c23c9c2e8843f0a76136431587a90b7a17b48f283df09ee0a7c14088c703460574090859b0d3614040bb429f933e0be452c80ef09b21ea442d82830c92187c171829e8bdb133c17c8a59133e03bc793843f0496216c1418d0906650a0e33692370ec9092e14186c5049507f6047862b01520be42de8337133e296407781fd0bda23bc2a5837d06f627bc01a8d0904520c843f99237107107f64cf82f914b203bc05484d90b7a085a061c811011f023c05a80c31e5207f2408cc2b05f228344cf80ef14b107f60fe84cf06fa11aa22ec6270cd216c453d86710ece117227ac99f0202507c3a987550ece1dec27a8a4a8eb718943ad445d8e762042052c5bf08ba02945e44c7b88ba07f260cc47312292f763318df0930b2db45ab8495169119d6315854b0cea187a403cfcb1a46201c4c281fe900f201c0fd496d97ba298a3acc4830eb122a62c98d3c8eb30e8c25a87910e0a12fa15ec64b02ce0af2376c1fb18523d92362c6ed0eb2007c63d803100661b14454812a8d8b007c63d86ed09921d643368033183201d42cb8275086e13ac36281cb0b3e4ba411b896c9833007c01880331153226c2ca83a30abd1bb63ac801f18f600c4019946f0dda4dac9b484eb0ab601d4067889b126a16542a4855f07ea10ec60c927909211d6600f8c7b0cf219ac339866d0066324c9b5844911521d62649c6130c1619ac2b68bb898f719ac336890d00f202f406d92f105993196359865a98a319149f04243844e08a44d3824317911f3e33893250f9d3126930941e988f189c7cc4a9d8f922a72530ca61163131160fb81f500690bb644c82ec9883343c6d649d987fa0e84372878727560d1c10883710a9e2762081c1c702060822583c1a1033a03bc5fb413384d209ac1368b22826304cc09880b9160d0f861f0886898671a0433e828728b6223c1344c138b02318a118c0150461280e00a8a02833f16bc0cf4bef83d2215a592c62b16492f760858cc2839b189c0e6425f80ae39d4628825f24f9271e1fe927f0421124e21583f71ca50cbe9b99337092610e44e3832e9797364c0ed4141828e052c0a044a1893612845a34895988e22525ddcf2f04e2513a5d4cab704fa2c4a3e2c9290f8a4bda5cbc0cf29052e4e00d8caa87db0d741f64b8f84e22fea3e9c7d31631234e31188d296b7036c2894b258b76497a58fc271125129fe356864314fe347a586c27712512b0680b8a4d075a30d253fc4ef25ed29968dd84392381239e31388e694c309f455e49f79916216a4edc9f718bd27564ea827d13b5295e61c8c35074229366a18fa5223528c64a58928944b30e41d18c34941b2a6401a81f71125149e2de852703ea152a4eec6290cd61ab432c44bb9f7612ea3f3c7e7125126164ab84b692d313642dd8a0c920f16cc2d38ac091a718943138c40907b042c5a7482397b6042c52644a9892a12a459347fb8c6e18e45ac47d396220dac586462f996a118a2fac9dd06da277a2cec6230b3917b617b81a88a63145c3118531193e1f4c2fa91888b7337441b68dfe82d305a46a945b78b8a2b6a2bbc08d0112099a251c22918b9115e0468a56883b014c1c543e982ce07b218bc843094612bc5a140a589b2029483742eb82e60baa18ac2f914c1059e2bb8166850b208400b4217a51617fc95a41e381b64b920d4c111042d059e09d875f07d2078c11f875f1e52192c29680b7062e13b427783830142059c06883150b1612cc0d48843121a106420e8284862f3ca435b8ba9120e115c18b41e38ebe3ca435b83e909b216dc05485bf18362f540d388f703c6234c14082428b6f0fa43af852d1896116c42184af0b7216dc5ee85af0ff516e62d787fb18910fa60ba81e907d225a42dc43e98bda1d7c29687cd047f0fa4140823e8bdb05d40f488230bda20f42d792650c5e324a41ec5b5163e49922f6c5ed0bf64f72411c17503d216bc60992650a322b6a410c03322810fa67948bd511f631ec1f44811a83e4f045dd4807925e29823fec1a710411f360fd81748f7348b42b091c88eeb145c592475f8aee1d7c3ba87b9198a16a43328a6515d11ee63af8cc514611dd63af85a90cca29fa3afcadb15ea18d46ae87fc8e7b00c40bc46e986da2d3215ac75324b21d7c15a448186da1202351c17503d918fe2d785b118650da629683688c5b19cc33b866b09e2144c22d87d700ea1164411451b8cc620f228ac6670c7d0dfe00f837e87c30f344c2423f9e521ba2116c23f0e790096116802482eb2044154817501260f841898d610f990f861548d6102ea024c35886970c5a0f8462287ce87c305d404986b10d46136c34b86470c5a18443ba864d0fea1ee45ad851b0b86145459d41a985ee1ac40d4869729620f84300881f100d14ce2d7853293f70a4c14a8ae085df0c4c17786b1067d05d60498a2513f62d045a88b8706da05d2512c9fb05522df24fdc2a91ac22fba1b4c369108501ce230807301bd26b614f835c934b269424c8ca48be317c428949a58b4e16c46da415f8236057a3fbc5511a69) (ReplayFast.packedGroup 6 0x62c8b8883700d904560fb8079073e092c1e59053237604548a58489059246f41428bcf21aa1e445cd92ab03160b12164d0532376452c24482c9068904560fb81bf022a101c1a04115a37a01e40fb80ed23760f2c829805d073e092c1af8b9b022a4354142848307410d7e03c81f7237646f41e59053073e060443b835f0743232c8e0435f89060d7c1a741f7a37e14140fb439d87f243520fbd1bf037e07dc09191bb001b00348a5437da66e4dcc1ca8011024d0cbe12581bf09d20fd420791bd08560e7422941f784960df407681f70ee647020fbd1bf037e07dc0c0832f2296048c45e9052865f07dc0c091bf00f20e7c125832f237507de8df81f72296121c27f8b5483ef46fc21784ff03ee46e403c839f049606fc09190530742114c1fa8e6521aa020460a8c870da90e86125839d8fe21e920fbd1bf00f20e7c12581bf073a470427f842f03ee452c091905307721cfc36f81810e4605fc72941f7885e13fc125848703ee45c40748a6f101e1c2c0c0872302fe114a0fbc24b03ee05fc4cc845283ef06040c581f721a90e761ce914b035629b21ced1bf0a0a0e840bf8079073e0e743d28aa2873b0e748df43ab8bba470a1d0d1bf049606044c38721073b4eac5e991ba86fb05744f143339a0a02fa197c503065e4caa0bfc1bf07ea0ff427490d480f30ccc3ee84f12382192c03c91b9049614043ac91ba80f306fc02e91bb02fe4704241807882ff0ccc3ee817f23760df48df83a9164e12248a581ab09f2141422189511b3246f41a585c90fa10df63ee8ce9035631621bdd03b22e10b261258417080e435416491bc86bf4d6c5e74079964e0ec403c414d89120d7c0a6914a86bf120c24491c128fe452a1a2c1bf068310fc234407980f2414a166c14d07e50b261d88284858b30848b8428598ce3052133cfe30509092e09b81bf0496414c133914b02721f6488f429f87fa1c3a133c267028e447a133c24b20a606fc091424b80ce051488f834111450816a318d0c83ef0ff42368a08837f06fc16241cf885646f20dfc20520a600e40e7824b037e46fc03686d727a60a7c8dc81f707ea0fe413341f7817225f40fb8096853f08148298039049601b436b93d3037e46fc05c83fd141225f40fb4205837e46fc06c820484cf2fc48de41cfa3820a7c86a82672362036404081bf237e092c05c8c870daa073a162d0d5053f035413391b084d3296c60a4267837e17848df424b837e46fc121c3a9237507de0fb911e8477061c5528bae840b17848d841fd8a8626ea0fbc181030a175c8b841f58a0247020e7d053182a04dc0e741bfa37610ec06d905301ae435401c808101723dd49cf936f291a04dc0df88a283bf3c348a541cf914605140dfc7c7223d06be3118ede82ef1ab432192f715421a5a0b7ceff1dfa1a3a095c6290d5a2852090d2e913e211e207ec2ff09e9030e44584308047184c5d3808f0b7a008c631854506fa030c9e58417121a156c2cc85e507dd030e33c80c300f2227c05d816f04cd030e309860b0cd60fbc06184070b2a16641d585631771030e03a92ef093d008e33b83f50b7a08dc01180c30a86094421385d10b2a157c248843b1c09030e3368023208a19e430b86130c1618541fa85bd046e19d41be8d49098a030c13584910256010c20389790b31030e20b824d0b3217842ad40238c262e9c33c808f0b7a08dc01182691e2e0b140ef8d1709d6165c26281c926cd008e33c86770c26182c04785bd0a862e3406180fd04ce3474213843f01ba17442ca80d10046122c2758271099215b4224856105924efa07ec08f046e03f49e5854302fa248c0bb812101fe06fa0bbc55b1f5e3ef47d5939b01fe0d1c1d0931f1ed61e542ab41218c26182c335856d039e06fc486858710a6282c09284ab02ed03f69e593070ba201d42758597040a0482061c5bd0cee150c047817d12460fd406680c30062254c11181ad083e17442af84eb0b36165c064843d0f2d030e2de86770a862e34309808f0cf219ac62280c3279606bc07e833f035a1b1428791e51a6a282c0e78f8102ed06be3098615260e0d7a090c437140a132207ec5432796033405c80cb0cee2e34335866d15ca03f40908c7f035e122c275855b0892166c2cc832b0ba506be48691e50b0e07b4092412182fa03f4336866b063e06ba07ec66b09e1030e2a18677011e0fd42de84270ba212442ca855f091610ec0229112811f18ac17c80a9011e267c52c80ef0186281c32c896913ea255c06580cd059a08d44fb40c3933e0be452c80ef0116023c054818107ea08dc29680c301fa0cdc42d81f703ea31144778bc928b62e5c1a28c2b06f6008c2e8856d288e07b409b812119fe0e7c2c382bb17022ec4807879f21d10486047867301fa216c19b8b9705f22964045945b03ee267c07781f51792008c06188ef188a15b461583df107e164207ec0c30ce6267c17c8a5901de022c31580fd188a0dec267835d05c648dc07d40fd933e0be452c80ef0116023c44189a711de0e741bd803504520482061c0c305f22964045899f01de18345d380fd073a0dec01a82291106023c090d45b064103f6061899f05f22964077808b188a0dec26780fd246e0c8207ec99f05f22964077808b188a30ac32781f5018618345d386110c1e023c315822702e2090c05286b914a61642061c60d174e)) (q (ReplayFast.packedGroup 6 0x2440208187012e00448e080ef22e2069c1f58909237211fc0a6914b165213f41f1414d978e05fc5df82f31bb231ba077c0972382000c88f81870022039405581ab021e1bf43d980ee821f1c840a6409787b2004c001911f0496061c28080110376045439091b92756025a009d1bd0006447c829803b0496004c8df83c300d61b5436d870500d31f0c99b842f09fe092c8dd84830bba0e6c2ae85c9176612fc32684e5069a34ac95740138006447c829803b049601a436a9337002646e404bc4b52375004e8298003223e00ec12581bf0026470c8dd848317b1011611b9195048246c4048823d04da06fc14440118006447c00880e3229603940224011802246fc001911f0082092c08783550486025c8298bad0f3e0fd411b81df00be08041c3854307ad077e11b8091037e077c7a6823c812f46fc087801106aa025c1fa8053070e0f341d54097a37e46ec001911f0082025c375872314ed043e00891bf0006447c020824b037e46f41fc80970dca1bf408781f520a607dc1cf888683ef000c88f8041237e46f41fc80970dd61c8c2158453092a328c8dd41f587862eb2008d1bf23720ed48df91b90496000c88f8a090dca1bf423f880900220a7a0efd053232a092c4a791b082ff47749e18bbe829b092c0dd84fd087e140427991c0822b0d5402983cb05b102ae001911f0156414c37d80ef87d646e2055c00302b2452c88f80e504960fcc8dc88090df24dcc62191ba80f312d43ce880880ab0ee49e78492808b3c348b84003800646ea006c03f00d9000e001805521aa0034162914a801b02ac0018045001a46e41d1824b09122c9c22d91bf066645c40778f2b0a210156055800d23720e8c0228055237e116c08a8078815706fc00184e921aa011427e824b022a452c24480ab14ca048c6389170824727f466f4115801a46e41d18003049625fc8298c150daa4cdc25a91c1178e077a055c003001a46e41d1804509fa092c2448a710f224aac3828c21097e45c435180ef1b3d015600691b90746000c02284fd037e10b40bf805508a6414c3d2812327562f4c8a54079841a452a006c00d237e46ec9739053076200348df92e720a6000c5cd90d5237601741258c150daa4dcc08d80ed01de452c8b88489184100368dd8003049606fc21683a9001a1e943d0939f015646f403c90d5182a414c091914b09120df203cc40f09d100368dd814d075210b4223805d008a13f4125800d20a601e408a845321aa46f41fa8c15172a0e3436d83d70e0a150c35184bf090603ac8e0400da37606fc091800c829b0ea42168003037e0d548de80ab0f4a0454829888706ee39941ce8a76822b011427e8079073a114a055c3a90006011427e824b27564e7c5e7814d20a6305419790d480f3000c5cd91bf037e13a402284fd0786026202ac003008a13f4125817f07724f3c7294003808a092c03c91b9000646fc27e818103761c849cf83b920a64eac8dd814d017d000e03c91b9008a060427e824b0006414c01f81bb0e424e7c1de806a800701e48dc800321aa062c8b88193008a3db47b791bb07460154205845b083246f493e91c1090602aa02ac0792372000c86a819300aa060402281bf015e08dc27e824b037e3db47b781bb0e424eac39484b52382097c220927d232a119c12a804b079e46b48e181c9101501e600190d50302011403c8115039f4b9c8294115a37613f412581bb0e421c049cf8115232a0ec461141158fd2105c7b68f6f04a2097c8d68a6517e501e60c0804509fa092c0dd8721273e01e482988b100dd02661fa840f039e114a001c00320a601140c084fd049646ec1d882688007000c03cd1bf008a06fc0c084fd049646ec1d4842d00f2048c8a54079837612241be871c800746ec03c91b9059a452c0c0824b008a13f41e581bb0e3e4f4c390938b0e3a020424481270006025c1fa8b9506aa46f4219874e80f306fc03c914b013204540efd171008a13f412583bd182a1b6c3808cde822b048c829409983be01e614280990f2201e48dd40998302011427e824b0e0206ea03cc347074610ec1ca4045849601e41cf81f7022a46e40fa809903020b241fa840b21aa01145d69053079e470c8dd8347012e1b949d58f10859307dc1a281f4813307d40fb81bf0132102c27440998132414c0df807903ee46ec091914b09120f3c51c8d0716aa1aa40da8b12813301e486a81f703ea10fc04c8079073e092c0fb81f5087e06fc23483f51f8608dc0dc4099873e43541258c150dae4f4c0df919508d20fd47e18099046e08f48d894b1111d07d608a91b9037e07d40919053007e01e41cf82c90daa39b48de42c581da33d20fad1bd022a46e40fb8079073e452c0fa83cf2376414c244803f179e1e5436f82c483eb46f408a91b900f20e7c8e181f500aa013c02d90d520a646542978c3e83eb452c0fa8285891246ea0fad14b237a04548dc8079073e092c14291bb179e1e343c893d3255630848b881f50302062c86a8045118107d61258079073e46ec5e78791255630848b881152372049c00181f507ea0fec4c090d483eb01e41cf8bcf0f221c143c686ff022a46e41a4824b06e21d7c2eb84bf034e07d2142d14b237a04548dc8079073e092c829803f050a0b2436a937318420dea164d053058b092c0354285822a46e401f8079073e092c0c08ba321aa) (q (ReplayFast.packedGroup 6 0xb6e16d825e873716bc0f541df97420ef41d891ca818b1f7406281df018a1f749fe42559c3637e424b8da28277189c39940ab951602ac35181e9134a024c31086f30fea193412a9436815704ec24c8b4d0276169c33280aa8277024c09d8ddb0cca169c40c8cba827704ec2578b27096607b21cad41f16010aae155931486fb15cc5fd437ba29a15848b2437788aa2d321bac6710ffe1cec63943718dc62c021b7cd2d0e910d7e3228a12869b024c32643418c4e111442b867104f607a43a28a2304c50cce4df82d993be0b644f5849913c10b661a6834113ca17d416c845513d10b662b7874b13da0ccc1af82d8847b198c37988150d8e1d8c11e43338c8a0cca1a6c34113ca0d341f489ea86bf15bc5f4434589ae26721a0c9e1068227ac24c89de86830d044f688f906890d3616c8a11068b097c4f0849713bd0d0616c89e113be125c12f8a1d066717244f3432f892e097a16cc9e313be12544f042cd963606d452042c987c2160a162c2f908410a9e2918c12853f28641a1428982a63f62142c3cd1aed09d62d583fe84d316cc7484249873e0922132c2b70679097e4dc884322e62caa12ac6210f9d008e33980228497189c363875b25920d8423a82a684870a6c5f6423d852639fc68592c1087a0d4a108ccdd1c760c0c6af420d8c563fda100c961193507de2d984ba83eb09f459041df808a09920e7c5e3253d06fe75281ab9ffe0e9c7f9417f9e4a25920bdc1050ebe23ca0b5c1eb19c1053626a89a2827b2ffc9778262822b00ac00c900d03f1044e52a82a6821f19ac3498c2f0c3d03d6366854681cb14942a540c98622265205fcac7155607bc57840a785e209ac42480a7045200d2057c62b19e502ae04989ae813310b44e3409784fa2b2203cc07907d2025c2c9839f0b16298403c828701320aec2a781fb2332418c01e806d0daa4cdc8f780ab0735026604b8593073e162c2a78a6103f60a1c1e683cf057646648f691f123de012c6058211068e438c3c688131715025e5308097050e0262055c4991691026615d91f2812f024c03cc2870e1a07ec61482bb233101a62fb86e680b350b4323891a80ab450c09f9048809b140463540458b9217145bf4013809e054c08c401181763132007c2e104e900361d8848900d60df436a4003801a003c8df8503002646f421a80870006447c12593b5101a4e2c0c0818322e20034001911f23ba04f48a5400f802246e400991bd0006447c006804522e2003c00991bd002246e40068003223e11fc1a4824b073e12f48dd400f810e10d402a90531e1a003a022c0e50306131c3d9871102d500460088013237a003421a80870496140440640118006447c0c0818717364352006c013237a10dc006400f8006447c23f8013237a092c8a5815901c6256c00790d4801b004c8de80870006447c00691b9009a43540208011008a139c0e74045808a01a48294045809a43540088003223e004c8de808723760ebc99791c327a617440228e54809b00348dc91c1037e3db47b7804d073e090c8df84410fd22e6c20b8058809b004c8de80870006447c02690530076139a026c00d237247040df8f6d1ede01348df84410fd22e6c20b83cb00b30be41df927d08c9013600991bd010e092c0df8505263e2034391818101323992007c3fb1081003600991bd010e01548298003223e003400790d507f632a4997400f873e2432006c00d236e004c8de808700aa414c1a48003223e11fc024824b276a4cbc73686fd0f0e4f1c38e836f07ea0fec86a804d13022e2c0c082370b9a20248d8800f1ea625c48d64055877a044a006d1c1037e06b402a8441111646b402c91b900f2414c1de878f001901e6001911f00b246e402491c1035a06fc02a84411116004c8de807910e6022c044917121aa0fec8894079802646f48d6859f237206fc8d88079079e17448ca8f130e8205ec7f880c880f346c42ef91c280b301540e7805900d30ec48dd40598006447c01d91c100aa01b49cf81ad037e11044458d572359015600991bd0006447c12581bf237e004428290d500d2414c01d8055078601b48dc86d50dbe178402c93490e4646c404c80af1ea60a3c11b91ad232a07244b84069a37e004c8de8003223e46ec03491b907ee053403c4069a37e17748e183cd00d101e61fb8bc480d3004448690d48023000c88f81870021004e04b90d50026013405591c10006447c0df91bb090601a405683f50816103c8df91b9017e1e0c5e24069815647048dd84830026000c88f806922e20394125818100f246e408a91bf048613fc59383cd23862e7c2b385111c1d004e05591c107b2004a055c0ab012e435420791b9081646fc1fa8003223e46ec0a68bc48157110c5e080f52372025c86a81bf015a0604001911f00d245c4072824b10121bf439b91bf021e06ac05540f580d2025c86a8003037e3e4420684291cc903be0728183127a0c22034c069238203bc0c08f2b00624a72077c0ef237e025c86a80692382110c49591b90006447c23f804901ea452c2828b2881eb01a48e080f50ee505363c387a514ed01a607791bf07b2092c27f814d03761c8438e8751048601a20a6c09721aa0f6407791bf002613fc2178003223e092c0c0898107ea103c8dc804908fe0ed422987a50f0e1d441ba875f098103be04b930721a9025e001911f037e) (ReplayFast.packedGroup 6 0x1f0438d807e831b001c422416d892a216207dce8d11fd0336311876e80ff3a3449d40758c4a29ea003c8a708560634003400f8606020c0438eb1284a137a003c007001e0052003c00700ea003c0438081010a0c7c066807f117224cc480830323be43c413e91f704da51b203fc00f00ea03340418081010a01fc46e891d05fe10d416740cd8106247c4a4894312061e143a288170d8224fa003c083000e136c06680fb123e240c3c287690efd03ee007800709b6033407d818f10fd03ee041808508ca22e2066c00f00ea03ea003c075001e03ec0428007019a01d403f891f063e240418191e080ff003c03a80cd010a05b404181910c72200403f4191927e01d400780cd02da063e18081e282db020c04288bb1172119446e40cd80ea003c066816d031e233c27088c8831f003c03a80cd02da063c58084e1124d063e0078075019a05b4041808505a21dac39681990e8a198c0c7819083c7020c04282d10ed606640408268832302040428269128d063e04380850b5a168c2f4867082db020c0408085129223740b68932819b01d40078251115a1384066416d886a0b4207dc081010a252446e8933089223fa003c235001e03ec3538075010602041188a03046602ec0f292b9113a063c00381910ac205b48604191941e1a9c04180070ac245d42f0916e800f08cc0f292ff0106021c04080852196462c20880070d32152c214418fa2ee15848c940fb810602145e891810fb645fc03a800f0a0603360418081010a250c4d88b01119e10d475f40758c5219ac3218075287a02964d6822280ff23942d9877880eb003c35686430106021c04280751a4e45f203ac00f00ea1ab43358629031e064414140758d5a190c0438081010a349c86f400f80fe4bdc066807501f630240408087010a437c00780a521e20c8c4d540a5810e03ec0408075001e01fc0529100819b003c03a80fb1812021c040808521be033c066933881f703ec03f800f25ee0c7c0408075010a01fc97b90e1001e029486e40fb80fe003c97b80fb1d4e08d403f92f7001e01d4041808121a2029486340fb801e48da052c69904a226c426e89a080ff01fc0d6845280ff003c03a886d253618a404380811d96302419080fb131e00bc30f84f30102021c04290df019e112c109889c801f0e4400781711595003e1c88acb072204ac00782e114d6216a007c4a302e601d41c8812b001e023c26c827300fe02ec5f0833711ea07fc1bf842080ff05cc03a83910c52285403f8f27179201740c4407f80fe05cc052812b0cda003c26c8629142a09cc203890903c6107c42d82e3180a0d7409a86450c9e194444e85c713e63c6c16c400f811e09cc03f808701020214267883921be30241b08229044e05c40078c7b21e249ec8808699138225644db85a71d8614642bc838e872301d40408087085e021486f82291812003c1c88453925213c21c8c42f010e020403a808521be08a4604800f252a43c4236839112860c0c48b442fa87e10ba109cd290426435a214c9b720b22702128c93f131a0c04493407588a601d40548083010e0214a1f917d1e6e3ce41288475054e22742e18963135210a473c447580ea114c0548083010e02146b08475132e17ac4da44758152188c0418087010a3584a1f8f391006416496789751ce2266a236c9b108ea259a1c8c46d072111d60418087010226844c68ea31d021b0a03ac0750d5a114e054842f8106021c0428453085e11b44d089c10b6217aa236c08701023a8c2e2879b259e1ce2229c9a90b8a26c2217c967072317144b1407583220be4314807505070914347418d831a01d417c842e846b48dc948832080eb021c04080850cda248c03a8ebb05063b2a03ac92312ae19b40548391001e08d403a80cf12690e4649192f9010e02147848f970f4e0e447cd418d8d66021c0408085031a248ca0b8ebb1f2e4c1c1c88880831b10ac122847508da135c359857b05e630f422c850d090206340d38f0708a60f3c3a584fa8903135c359850d05e62874240819317163b4400d877308a7055c0a0845313ad120644e80830102021486186a72182158486544758d66214c236c875085e0bcc2368475124a248424b892688eb11d449f8937092e24ea23ac081010a1122236c083010e230c45c89390eda1cd473888cc88cb22d431d880088a70204042882f104e20b4224c939086b1dac218c19904d10a0e948828282fb05f4491442f848a15ea216ce710f6e3a32215c0c5114d10a63988fdc820715840814395872a2b520b5c16b15a91086054862f1e4d107e06e84630b7e18ba209c8330e7a0ba2207d47d04d5103694f82951611102e251801487ff017c02883d287fb35b45c8808f27790fee7738ee90d1d0fe606282be87ef276468643f383aa34ca1f7c36d10610fa6606850c856f0ee408b41098cce3392062c0c5056e0b6408484a50936097c2508a1d07c72d2c2e18b4c87c318f43208af287731bbc5834109818a0adc16c8b4307c604245a18a1107c104260628ad1056e0b645a18aeb166604245ab85b107722d7c47c83de87c712b45aa4109818a2ccc5a18ad1056e0b6435a810916b2191432b858507bd042608485710a2e2a244a243e1818a0adc16c83df8962097a1dfc4130bf212021dcc66310750eae13b8a86874f2b5424a8ace87433f2ca23439d888e))))) (q (q (q (ReplayFast.packedGroup 6 0x3b8a096c089025a04f40a281471cdd051631583a0827b052c096c62b0c5227ac15e8a20823f05140c583d5011218ac314858b025a0afc09e811f02ad04f631586050c0204f2096c6290c56162c3028601025a04f662d856c825b18a431580890b16153c0fd823700161a1c33d8683025a3b8c15d82bf065204dc19f881b027a3b72096c6290c5602247e5800b0d0e19ec13782c1029204b419f41498c5618a478a847f0292286c0b38a1684df02240ab825d8c563f2c00586870cf618a415d8d6b067d062e0a2839f011218ac3148e931d1e3a941a38fcb0b16153c0c58e7304ba39bc29b84830ee63a8212ec62b029e0e820c5c62b1f9607ec00586870d06122429b83991cde1e441d08e611b3e4aac09b840f1842062c73b414584be331c0a2408981123f140bdc05f001618ac343868303f62084728838d082e103a044c1e90c56181430086291d1202247eb858b0a9e3f1c2b686850d0e19ec341817b07f610ec0a48dbc8113002c7d085e30c5218ac7788e5f0111068e5bd8b4f06da2cfa044c629012600669ae8af68017068c00c825f0c5618a4044858f00163a9444f8ff307463ffa044c089263906fe3e68c288357164c80841a38032331c00c825f03460ec47ff41a380320f1c12f408d80ce02340d5403f807e00f47a84145837e0236046825d1d2502361d283b31d1d02266638019828a0064046802b011225dc7ce417b80b60b1a0a2c28102f60514342862903460f3c5478d068347180433d862906fe1a5c0c7c0ab170a17145c4417b82f609bc314862b0d0e1a0c03c8279061505ee3008605050218ac314903e828b1a14343817b077218a415f82d9028a11920bdc1170d0a1a1c33d86290d0605ec15f83fa82f718ac314817a828b3a2434286870cf61a0c225814503460fec076818e88cb11947444453857e3d2a140c475050111462b48c268503114424080ab08a60a04245931d2859122e0558fff0c0a180431485691f0615845c044818c5618a498e8c2688a302ac228447581b203741eb446d8c52341a228cb9728b61814300867b01a209c4008869708a109ce3ca82728897112c78744658d0a1a1c33d8683028a04fc1fd87c71e1d114e31586290dd911463148124889704fc744444998523b62147c4d7051d0ad61818293056a0a8a21ac5db26a50b3e3798671102a0b3a0c8c66d03220052073c6230ce21cec37988150ec218dc28b81431fce243c73f80e70baa04e42468162869b1fb42e7428f8cda0d32119c6270b92001a011c0230d6e0d1447d828f046510c6120827e885b10b45a6442f81562e12216c5af0c4610b439d86710cce084a216cadb085a042c521442d95b63f9c57a442b95aa292c58044298a6a1332210c0ab15b9107e055841f0c862e1220fc6430c8e170c5c044138b862bd2208c0ab169d05a60b48c40872319ac6b98d62871f114412f4383921a180c62a437f866220d20afcc8102bd0dc63f08d66814b19ac0524365a0421b8c63c40c994ba03221a9c89506a62d621aecacf092a2b42167ce7f087a0a4c39d86d120420b3c96043538aa61ee21a6c2f324ed0c8e2c0864517d10c86301889f0a990c4633593d48047135401180ae847b18ac3fb4007800e08f2186c00712610c06003880c85ff001c99942d1800e139a167c00706a5058e00381628507001c35d4273800e4c7a136c0070e9d09a6003937084a3484c2a191a082ab26cc0aa89ea83eb07d4562424589da030a11ac0c50b1508ce2de80230f0108c6657830c84271a4410941a5834a069c94a422b89de14420ccc19916a6125c5a24213968a06642bc822b16cd079606286ce80d319bc03441e3852a218a0ccc0ab16d606645b441af881622920cccad304be1ab43a588f906be15bc5a28b6315da2d942d7829306ca2ae4549859d10562cd44ee8a3a83230bcc2bd418f896e045a0bed21d02fa036c911818d8752097a0bed21d110e485c0b6c3a304bd03ee2078d3e8193416c2b09092810f318c6678590810b0dc456a4083907a2b72040c2f701960c440b880c9033606743048f5719a901fe99181790036104a03ac4d70d6e306c3fe8382801f02a45854007800e003c1a680070c6a18cc485400f8fea228433285a71386001e003842b1109001e00388710102021400784310e31003e0c68083010222447468874800f003c003842b00ea239442581b515a901d603a800f085601fc5a381b5127501fe04180811d1a01fc38b891125922ef203fc083010e02042164075801e001c430816d10a9003e0418087001e1c5c38a92c9259e01d4003885d11e225bc0858fe71221003e0038083010201fc007885d11e23a344b7407f800e10ac041808110a201fc472400f800e21140418087001e01d673884d108e625aa007c8910f821d149678667001e091445386290106020404286251d1a238492788e305e20f9c53d88e8801f001c04180870102003c4d0886b12f639c43e0871b01f5003e0078075031e2d1c4c98083010e020473887c10e363a3456a4075911a01d42e28083010e266c269898880eb4b3c03a85c5035e26d203ac7c10e8a4b3c45386b3000e05f42158083010a17144a38ebf125a0bc4592896300ea25d20c7c0070b8a2192007c0070856063c428886b10ba003c427418f8856063c0da8948831f06d42158083010e020447289411d62) (ReplayFast.packedGroup 6 0x76a096c00b0d1d04a6005861e80c707340f580be801f002c26b86b705ea16fc07f800f0cb202a4565875712ae07fc648403b8076031458a8ad315da018c1098b6b01cf16bc331862701cd018e576819916c60c0c33186270076018c11985cf0b4a10d42d881e9180204a40478b34825317245f541198aea097a066c63b0526198c2da8c47060a03343b082b30e8a17149e48298820b113412f406395da04640cc8ad30466018c08281290d662da2094c03b025216bc5b14129917e2d942e48198823f0dac12f406380c607b208cc0631629039e07382ce820b2d840318105162212546a54105836a28ea07fc00b0299018e062803b81562da201bc7550ef6018a005c03700761a1434382b7001619ec31483da807700dc01d86850cf6054c082800b81fe002c01b86850c561a1c33d86290d060f3c98e8c271ffe3c8c67e816e81ff002c01b86850cf603fc1e781058a2611b207fc037026200dc31586050c0218a40a88fd70ac6309a046c1510261002e01b800b0d0e1a0c07f8ccb011903fe65e8036811b00dc4868037007602340a9825f01561a143438629034203fc08281451d6a061c6688536820b002c76c8ee30482000207fc25f0c522f6c24b8be4811b02ac01d803700161a1431586870c521a0c25c895b191a09ac0828449006e054c08b403b807611b2036cbaf0dc225f201dc03b006e18ac30286010c5201b41e78fd708a200dc03683cf1fae0f2c7e280ff011a3d2a036c62b0c5222a201fc3b504bd00ee342867b0a2500de08f800b0c5618a4096854f025200fc7418f871ed24e8c9a386d5006e0e7c4e285931f8100de005862b19f201b40378f45006e00ec09b8fcb02323b8a01fc629025204b42a7811f007e002c31586870d0605240fd8fcb046e2fb400e81c5027a17847be820927e64d1c3a686d504fe0ca40b2839f138a06aa0b2c06d00de00ec09b811919cd04f601f8164825304f4a3a803f03ae394402f805b006e18ac0fd8237025205943418685084e18ac31485e11d9a3fb477a87b1073e05fc041c0ab010504a60058fb91d063af47d38205025104f6096854f023e00fc00581491f723a0c7a28f69038e04f47e08cb30789052601f8165023e00fc0a485e11ef905260968629029200f42a7862b12be4d1c36a806d138a062a0a4c03f0bc23d7209ec12d0a9e18ac3148593073e052408f800b0bc23a0c7a2813d1ed1051631586290289052608f803f1d363df47ae813d8416257a096c03f001618ac314812c823f00fc005862b0c52047c096c58b184e059c7e0411f827a00fc0b2812d0316047c09e803f02f605220c5c03f0c5618a41cf8593189d05ee314862b00f20ca40fd854f0bc23fe47ae803d00da1b5436e933726fa305c2189005194e3b320a4c13d0a9e00fc2f081491ff1059e2f09010823f04f401f811f02cb178474d411f827a00fc08f85e11ff1047e09e854f007e18ac30286010c52158c2c9839f023e05242f0813c829318a47f6843b1b7a04dc15f8fce823f002c3438683023e09ac65385e11eba401401e8d5b00d904f6005803f025a3f047d68fb902923af409e8f45007e002c7dc8e831f5a0eb412f83d3194e3ecc1a5818a8293002c7e08fb9027a3d1431586870c521a0c048826b028b02ac614413d801618ac314811f058e0fcc0fd8fa7006e3af411b83f6825b002c2ef803f0bba3ee208fc05f058d0236297862b0c523362044c0930afd01ae23f9256807f00fc2b78480807f05140968089023e04f41e4803f00d60e7c03686d5266e4d1c0b3839f12be02340b28f7280d70224096806b028a047c09e83c9007e05240ee936a8293052436a8c948293002c343868304c60f241cf933702ce05247c781651f25059e1cf8f551ea205961a3817a82934cdc1cf800b039205247d68fa7068e3d3c141848901c235ac7854149873e18ac314823900da1b749be827f065201e209ec39f1eca0f547ff803d00da1b5499b8c1707d6402a08fc12d027a0f542a7806b08da116c0b2894b023d04f62a7813c828b3a9431586050c0218a481f812d011239ec005862b0d0e18a4341846d08b63a245ff8263037e0aea096c0890c5618a42c98ea502ce3d92046c95f1eed01ae046854f011218a4096839f028a39ec7b28f55079200fc7a881491ec201ac36a9337182e3d3c7ac84891e06341c22d8b2e80d718a4035813708a5052621c8273096905160a2812d1d4a023474983c91d1e0d1c1cf854f087609cc1cb4145825a0e7c005862b0d0e19ec314803d028a3eb47ed806d0dba4df419f8148828b00f4096839f0289062e01e839f0a9e325436a933702f710ec1cb412d8112097c096825f0112002c31581671d063a4c1d18e8f070a101c20b83f51d2e39ac21980430482123a0b3c25f001618ac34386290d060ef41d88fe91f5a0e1420b83f504d63b1c1208bdf026e0922096ce7b07623d52046c13d1d4a0224096803f01190526157823700f102367ff808d028b10ec168413d8c5618a42c5403f807e3a3c0258e7a825b18ac314812d07921622096c0891eca3f947ff8ea5007a002c7e086850c561a1c33d8683025a10cc8058ca706aa101c7698913038205ba096cea507620b42044c17b0111047e5008d008113022412e811f0202055c096411f823e18ac3148c27023e15bc30286010aca002c3158c5b0bbe)) (q (ReplayFast.packedGroup 6 0x69462b8a2b080605e202fc181144a06940bc4049802e03140128287009201cc02f825e80931f7401280c5011a22bc60388d30d662b9426b851109b6027401880eb009200bc5c5803b0cce0a1c3be807300b602640b0834d11a614d428a40738fba031415c86b315ca301c34684d70a22027401880eb009200bc276802517161f74115864302a601cc04c80c304fe01fa046c6b315ca301c26b851109b6027401880eb009200bc0128b8b0fba00ec33388bf11f2016c04c8161011a10a49678cb914f62aca046c0c50076199c65c834d03050126012808d104a23e4024825e811b00945c587dd018a1d2c00b805f04be161c04680a4813b031401282970a2213b426d8c0709ae1acc5728b8b0fba08ac00b803b0c8619ac62b8135002602740198099150a039441280a507b2099c26582910f764b241508a2e81331acc00b874b018a009401d866709fa28945268c39064e30d412f858706be234c4578a31013102763ee8c0700261444062874b045604d462b84d7004a1acc5728b8b002e00ec333864309fa03ac04e839f0b0e0d7c46980a5149a30e41938c35115e09bc04ccc310132000423f834d156902662b08098814b0a1c41280ef014a467c8d480b3229103be143919b23464514059c489175102964128a911469027660386b315ca1f741158c5709ae00945c5825f00b62894024405f80be46941d191a880bf0ea41da91a280b7054c46a4049946e125c51c40178e960094321866b13e24ba40fd8543002e012c23c81a0802f0124012874b03f623e412f80c5050e150c2a089f10cd617441b7801703c215ec6078179037230ec4ff40178e96174401280c503f60a1c47c825f0a864ba41b789f11ffa190c335868d1a6e13bc09a80572532005a02bc15702822752024c0250c86015c0908272804b19ac359802500be0124056813c809300943ee874b014a3f2c97b8929035a017c7f1866b0c86012497784db0a0e208409a929d016603bc02d8b2d063223dc0628d9f0009016e7e588210ade00ec12f80f100b6055c23c831502f20272078c1ff026218642c640ef87920e22059d2f7004a1d2c052805f0a0e24a497785bf142210942c68f190a564922052c05f25ee141c276874b004a190c35985bd0a860594052805f25ee141c35985bd02ca23e42768929018a28a423340a5814a109204ecfcb0426055c04e405f8092012c012805f0e96150c0ff86430cd60922025ca1f07a6097a024c0250fba1d2c11b86430cd61acc27e80510ba22b946038511052e08ac26b8981049207fc47c853b0a86097c25c82b1070608f409b8151017603c41618697040250fc52b804b00920ea41da915d231a43d40598e548093012491d8437060101261d1804908fe03bc8c840f1817603140bb404b8c6228d2012c0250096035406e80d901721acc3ee874b11fa2b9411280e984be301c3598ae5143e4afc4e98c57026a2b040ab81411399012e0128b1f018a0a32012c04b0502190c13080251a6e13bc122402580960a043598b5b0e9615bc025828104c200ec33386b301d203c4230825f01ee22fc6b08929004a0b143d88117092e0ddc5a4411796ae28e45998b4302762b4207bc0f108c21d2c06280bb00960a04359858d0b7a059453f40f18096037a074c04b08be037a04ec117187605044e889cf139607444e4404b80961a243468263015a08ac04e80e909da144204ec04b015a08ac34484d50d1a098c26b898101760274078816302f6477409a802f01ee08ba0bdc04b09aa135c4c080c50fba02b404e80f10009058e3ee80c502f60012078c7dd04561d2c4c086430cd633d4078816282f71f74115874b0c8619ac6178163844a097c0bd8a1e81d3222c49440ad8a0e4bda025c4570c8634dc27784ed01d202ec061804b066e02b450e8467187902b635984571a6e13b427780e90176012c32180c3066e19ac1a284db02c6111c3a5856f0122234c6b0803b0cce02b423981df1676170c59e41df8cce49bc42f86e916f1060e58d85c31639058e35988d7009502b65ac8b57166616745a1404b88ae190c69b84ef09da03a405d86b308ee012c12f86b31422142427787dd018a2604056801b026a0012074c0d101ae301a025c6b300962e6c289404b83ca190c1cf8d3709da03143e286b31a26243409b84ef0fba08dc01d8a1f03be2f0c06b80c3030604040a7822d00960e8c8429041206a10cc074848902c5012e8309043211a413481b9083039603a41a4804b086e0bfa116c667077a0ec48f191a3231a45743fc803d055608b40f54183826e13f40ab813501c20a0c1de83b12262468c8c6818324a90a0e141902b2086420c23f8183146d0a0e1d1905f210a40a482581cb069610cc02382fe85031a246ba427f835a4c8c18c8d20844b161c06283d3044a04d467780048017002c1b840a580160292139c00b062109be005839084cf002c1f642018016080202cc00b00b1043e005810e84bb002c403424980162f2a120c00b12d1084e00582668417002c2be42058016207a0f6c00b1a11078600583e6802f002c00b41db801628520e0c00b0f2506fe0058c1c8357002c3a341a1801630920ccc00b0cb1062e0058bd682ff002c57f417b801632720b7c00b0aa1059e005891882cb002c74a414d801623620a4c00b11bd051600581e0827b002c49741318016) (q (ReplayFast.packedGroup 6 0x11c44a24201883e1a5a0d3c1ad01ee16842e741419faa00ea007c00f018a020a094c41f27f5020e0418128801f2f54080800e8037110c49a400f9616312c26b80c505ee066c0d3800f0512116c5c58ed1003604d40a0815704010a265858c4b01ae1adc26b85f1067a031417b819b121a0afc233815708324be40f64283a442131c8c3427f8c460dd2139caf30ae22bc20d1c11915e500de7f38303006d03be22084f281d7068c07584dd01dd01be1cf806e81130e7c044425f86c6097a137c3b104bd099e1d9825e84cb0ef412f4261875e097a12ec3bb04bd09661e1825e8493127412f423b85e20df2008c0cb0021016633580588257005c095421785e6085a008c0c1002104e609c823a833f188c0cf42458b5e31820b5c16b01562b52121c1eb02c908fe574849515dd08d65898b5f06062baa117d1f72306131c8fc422d929a1bc2115c3d10782097a112c77704bd00c6335803081930a5414980c883c7078c04c41e18b7e078209ed2750279085e14e82ea84272d1c040cb11036a0202106c2f10485080e1b68410815702ac54f4019815600620aac0ab02a9080605589ea83cb02ac206416b815605aa0efc0ab12d907460558b80838702ac41141c181564e1a0dec0ab1add06e60558be6835b02ac69741ab81561c32092c0ab0249069605584e282b702ac0ad41a381564e0a0d0c0ab1999060e0558d1882f702ac6294175815636b20b2c0ab196d058e0558bcc82a702ac61b414d815636da09ec0ab1a7504ee0558dc0825302ac522412181562a0208bc0ab183d044e0558cc2822302ac5b9410f81562e22084c0ab17e903ee0558bb681f302ac60140f7815635c2078c0ab1ba103be0558e2081d702ac71f40e9815633c2066c0ab1bfd03260558c88818702ac68840b7815629e2059c0ab161102c60558aa6815f02ac59f40ad81562f92052c0ab16b902760558b98813302ac561409781562bda049c0ab152902360558a62810302ac546407f815602dc9ba8b7a80fb02ac1fe40778156147c676407597fe085413b8c5c80e7243430180fa80e34084371811280cb40843718b9c80bf0b5c12f40558b4e2d32021c1111791009e26c8173042d008e1b3825e801f135c00780af0b7a023c0138043038201d44ad802304060cc414f4027801e023c26b820d0b7a0314013858305520492013c00f09ae02bc02183150dde095c02a400f8086003c377847b17ee2c2a007c00f018a010c0134055868623ec02186bc801f017c007862d17a9003e26b814d04b60964062800f0086276c0328b0b08f617fc16c805500ee346a032c04307f1017e06284d700860bdc646805f057e135c1a1820304b6053202fc0c5001e010c17b84d70d6e09740ba8385033a1ff423d8c8d05b229a42c98065025e3042021c26500be01c40078043062e0192021c07100be003c1c286b704ca04dc26b84fd046e0bdc0c0832914d2164c0de87210e3e4e7c9e98073161643e404a80430072469c144908a80e73fd4486813d21164c548d3407180be097c26b85bd015e083404781c100ea008c04f80a3121a1b1454d838708ce152202fc4d717aa01cc13284d7151e118422c84b300be01c4049823f046e309c7788b7b1612153c59f8af7019a2e2202fcf290d6e135c04082a500bd01c65ea84d700e201ce31680ae80e301c4259823f04ca02ac039407783d205d40d1407396f616e42e2887880e30e7c09b84fd03020ca40de8721273e01bc0c0813709fa0ca40de872127560cf426b8a8f08c212cc1cf86b700fa01cc0388077015e08d42a79083182e1f5c842407d873e1adc26b92e707d632fc8499095182e153c1d580c880ef08dc845879f038643e401e813d234d01c609b880500e205444de913722c248e46219451037901ce2af8ff500e226f202fc6b709ae23ec2f888c6806306ac1c5402583d62ba200bc6430d6603143ee801700be00c41ab8359004a4b9c03984d70a0e33bc087800480e71d2c00b802503ca4b9c02f866b0c8606ac0188a83026a055c1e48cef051e14fc20a402580be00c43ee80c5002e08ac09a8c3d02f21d2c012803b0cce1acc5728cef016200141e6825f00e6031465c8a2d069a28ca039ca4d075230d202fc92905fa017c01280170e960f2461e86b306be161c1b0803b00e60314469803b0cce173c024405f92520bf43a5856f018a009412f805f187a111c03b828b1626125c5884077956e125c55a405f804a005c0f2892925ee13bc02f874b018a190c33586b300ee01f42c64077802e4bdc26a8507070e014c03b407d8a7214fc11e812d0d7e0bec16a80f9025101de97b84ef002e00943598ae5016203a2039caa9155628b455a85350f5d017e00b86b3117e0e1400b86b3117e2e4c26a8955002e079435992f709de04d435f401f83de025a00bc6b3003e0d7c01280c50e96161c00b856f0076012c223845b12520bf433388d300920a2c5548aab157a2afc5598ab70a2e042453d4049915e2b8c58c8ac911d62c6a00fc929003e1f74650825f002e0314012836f1752125c3cc401f8096005e3ee874b00920f3c03e89bd00ee036c12f890d02a2006c00f805f00e6065c01286b3015a17c4233807f1ab2209400b407f8d164ad200bc025018a097c22380170e9615bc35985f108ce35642c688d105fa28b414580ef16220dac53940738c86) (ReplayFast.packedGroup 6 0x3c453d80b7259e04040564083819a10840598083010a025c06485a1011a189c11981a701f1023631380fb1f1610ba042c083010a01f407b408581061684059842100d6021404684f502c9023617c806b08b9021617c80cd01fa08cc22e80f081070c3c2108627019a02cc33488030ece10bc04180970a160262041c421003603f404b407780ee1abc07f408181560e52030c01b09aa1abc0a483b70b76049200dc01b09fa341a021c083253d006e00d8111085e010c5d28009015e00ec1ee866914f64b3c04640438d5e0024042866b068a010c0a980cf24ad010e01d8009085e02142e181d1129a108429185bd0cd21bc45f7872b0a96160c1b0810504e9006e00d8111001210bc042808100c2058c16992570e56040401d83dd0c4e06940e1884702c2065c048804280c30204357842f001201844734081822e10bc004809d0d5e19a44a685cf00c30bf4030401b80360442030c5c301461a5a00dc01b085e1084004821d001e312417e85c30e0e074200dc009013a006c0b1404380c2354474f4009801202cc057812900860214040800b0cfa10bc01d866508420c3c052862724ea11cc93782fd09b6170c3c481d081030a1c021808505763e8c7cf86710e76108404f8096808709ec17781aa801302cc094803b08420024217866501a2010c1ee80e48087002421080850cca0bc40218cd901ca1994004816b0842189c04082130cca108431386f50e6212a4074836109fe09d2074c5bd0511020633286f50e6a323c040816a8087107c29690590436010c17e82e505d21a9414e8f2a81a300242108627085e199404280e507ba0342072c085019e090a068c6af083e1a540d28484811b1abc20f8695034a1c4a03bc421085e023403b80cd8b4e10ba03bc15b00ed023658880cd0226169c119407780121084046810b00ee4a7a05bc1eb01d102c61b0875a811b02c40468233016d033e0ba810b02410306816913f04ce44e205ac02f05364af40eb8ce302f102b6179842f0282066a00dc03b0036003c05a81d111b61c1c26d82fd085e0f7414a8c49054608743a989f90159006e01d83f50d5e189c161842f07ba170c0e8864711b61c1c693801b05fa0a1c0d583e523b2087407d40b58b8610ba051c64703a1027e0418fe680d701ac26c80858b6202ba035c4110076027c21080a3129a0214344800b041e058433380b324ae01ac080825310bd028e26b803b0cce253440192cf010a027c0518829085d028e2278b46813f13640574085813e135c01d84d9010a04ec26e814c810b16c433f84db083e1a4c17e894d09ae00ec333868900161a3404280a309ba3534580834115a9028e01d86670d12002c346817b03060d0458940858cce19c439d88030ece028c26e8d4d08560214084823924e9028e0bd8b13015a09f4222409f89ae03ac01d408785e60024005801500fe1a2433e808718be1b2476888d6810f002c4a6842f00fe16940b0803b015e0f74332924d0821002e336800b03da341a005c30f010e16cc04b8009035610443128bdd0016043a045c50d0be213ea03fc67d001201fa043c0090131009e1b6827e801700241798205002900260c7866d004e0c4c18c80090b7e02a426c81990d3a021c17082df10b6002c5cb8c8b044620e2043cacb0013063c0138313010e063c013808b0d420c6c18c800905e619b426b84ed1f6a034404f8c85033a0b7c10584d70d3e21bc28986d90b2633ea045c18f0116135c69b408b831e009c189808785fa10bc21080090076010e66c80af0cca188c1ee80431a9a2c441b68770808716a433286230d8e1d7402181bd088a177c459404387ba199431182030ee1009e013818f0d620802013c087044e08a4051824f049a022c0c7841f0d4a19b40cc8acb031205cc10f8043004d028e043808b11060bcc0c7866d09b202a42df822919ae2b2c69182e3114a107c005408b885e063c21080090076336428c85a90cca188c20f81a50d4a136c363926f02ca30640a640878012063c17982e50c22021c34b867d0419021e17982e50c22063c043867d0d2d021e0c782f3040a0b94308861d05d205c410b80090cda021c15d8279060e2c8c0df81891a4a0552043c0cf09e61a9203bc29300ed01f62e2842e801310bc2e28009021d00662e280cc8013002401d841f01de4fd2004c2bb00320bcc2de842f00122e5c13181e10c8e31a2004c01905e616f403e800904d501f62de803b01de006405a808f126a0bcc04582050146027c23480d102e20c6c44b80e506f206e4141921e80130bcc2de8019007603bc05a83070452023c49a808b040a1084217807d04f63dec00480c105fa0b9c35281730c1a191c04340c18c4e199409e844507ba0cd46a64009801208a400c82f3007603bc045861b053a0b74171808707e21e2205ac2f3040a02ec5f0831904761844352401983d210bc332842100fa0062045c5bd011602d4060857725a20a32077c2f30b7a03bc1b084db040a1084313842f011e05a433283dd1e5a1dc45a340ef825210bc0e083dd011e0bcc2de82050cca01f40778091051206e4200872b04590a2643481e18b860742077c1c1011e006c17985bd040a0aec524870901dd070604780ae828305840a041258512070417a81e1024907060e88cd9001e10840e089048513336461381d10a2e003c057803b0822)))) (q (q (ReplayFast.packedGroup 6 0x4d1c37b80b70b0e00a404e800b00060ae40a7801f12be024478e85cb04d100a604e81f3046e2982007c09d0012019c001800f09fa1acc00b80ab00e6198c02a82b9026e214c03786db0e020f5c2c38d611a6206ea007c00d0016003c05680c3013a021c0428011886a342a007c0090136019c001874b06a2161c2c2800f0022012a007cf5f22921e2c4c285af26ba067c56c400d801209ec005800f00520174006802f0066262c6778137187a01bc36d870100921d2c05686630186032c0ee807506be19f44248d4500c501d6004800b001e00a402e800d005e33bc4c58137187a01bc36d8701006601243a580cb015a030c0c080750181032e0c0919706720d3c8e380c923a501d6056866300ea27ec0e740c1a3aa46ac13b833924610126004809d06c209ec2b785870b0a0e344418a610f321d0c024827d0a622afa006c009001600a400780b70b0a085402e8003232e473401e8c950daa4dcc0608137029e45342448127001a0384219889b23a1030616c85ff01da04fc8a640b780ce0f5a014c0670095003e033804b0016000c13d809b001e00442ef91d48023002432986552222161c0df81d9016e34e2007c00903aa316c9c085bd0a7a3d9c322823d02de0be408a8380801700240058021001e1614040400b8012002c010800f0b0a161c00186531df23f8c4108fcb0052448c008902d08f205fa014c7e7001100460058011046e003c01080c1019600a489240cb8012161c0eb83ff03fd03060a5806e8053072c36a9349268e08842e18208801700a400580ac80530024010800f223a004411b85851dee00a4816803d192a1b5436b93470dee02445869122812300f40e382071eb60e6c0f9402980120084007911d0b0a0f3489c9135005230b48914029961a0022005c0090042003c2c28587001617245bb400b801200840078055018600442c280030caa15bc7798ef70b5e002c2e4802916de12545ac40299676267c07f8b04802302740048021001e16142c38287225229840fd911d115e09f455f8aa90f964e4c00b86ca801f0024007874b0159003e004809d01860154348913f00423bdc001800f17d2287430682b9187a004489485e30052092c1394029813a0a4c01b882b1465004604e913f0042000c008945b202a09cc53583d7224644bc0a882ad2215003e04e8029001e44f427080c3162e022615a8aee801f0274348913f001e148414685df225100a6004913f0e9602b4061809d162600dc5754021804244fc89c826f205a00a448680011a2e44a47798ef700a6448c0fe81032239014e0048d150176014c0e9942d0b0221f2014d13502da44e2010c2612271004600480210c8a148c2b2809d00222fe40604011813a002401085230c8a153c296913f050e2e5c2de8c6300220b24a25902d06760244044402180420f5c065402180120274065913f00422c8c5fc80d9050e2e5c58f827122462a64897855507a20e04014881c8197027406083210b7a0a1a02ac055168e002461e809e80ab02740618b110c4e2ba402a851a813f027c51b40c9813a08c2063c09d1625030e1ae8072816f150c105860703f501ce56a8ac70012031435988bf016e30f403986250c76030c31f8d550da503162e48ad8818700243598ae4816f2b1c18180b3813a2b22039c09f14a1000e00480030fba02b44c1804480c300f49a8400380120274001864518a2196c33e8681016624340398133001202740018c510166191432d867d0d0201cc8d08c65050e350403091f080e701cc0fd40b3a0f209bc90c4003a43209bc83c890d00120984137907902da1f74876809d2446484c68b91f11f9a3f442c682510a86040c00185c7050a01140fa40af913208a45fd40ad96a22d7c055849516e902ae123800901562d040568b7d015e28745c180c716a102be5a8832f16bd02b600480ab16821acc45f8b830b622d445af8af907c211bc1238b870a3a050c56f40ab80122d445af8a11065d02962d885af1961027e04f809d162206d45a340a384922d1a04fc009002e2d44567809f00122d24191895c813f027458880e715d102760628008813314e411e4097955a07bc58140638e86018a049c11915b1024639286df19290236a008462810f2c445898495162d021611f8aea8107020c0b6826520fd020e83e826f2449020602286cb170501fe839826f241101f61438895175208ba03cc32f16a901de004828f02ce118a035d06304ca47b2030c2491751010e51f8b19036a2db200dc0090fba0314917824909850066920826f212d003e06592de80171bc436387270f560efa004c4210822029400484950221002600780090016006c03084b301860cbc0c1400f821e198c004800f019a07ac04b400b801619a406682950085002e3138009003219ac00d841f0d62066421781e30032006c00580b28033021c00c8009001e341a00cc1ad019a0792004c421001203342178665003217ec0214019882210bc33280cd003217f4237929f0012042c049401980120064085894d019a10bc33286c7012624540ef4019929a033421786650ce21cec7f381a1031e2534066842f0cca0024338873b00361254197801901021abc4294019819a00242178665031e0cbc24a816b003601dc2048078801701fc005400981060b0c005807f001210bc33284210c4e01ac066801900fa) (q (ReplayFast.packedGroup 6 0x16402e8033003a00ac003889903ae00bc05c933b0a1a0034002866d05da258409880ef1e360fa402b806a80bb00240924059817a008c02580050a82001c02a807700ba0164046405d8d1a02d202cc0bd24650156293801d005600bc47780b90cfa1a0407880ed0a964af49f480150cc1008e00e802b005e0014006800700663f242a1853f0046117c02a80f7014e00540af82d907be027a02ac02f01720154097802906650156017801d000e3f24011845f03b6046c05c8cac80473f2400680b9005e037c02c8cf5083604a4656813a801b001400380dd01aa012c43e85430a7e0244178935e800b017c7e4800d153200740178007017216ec0c1811b0046001407c4023805e003400e8007153200ac08780bb112600cc44c868102b5001e0188007021e02f405d92f1017200bc09a942d004600de27c816106a5003643e805e800f02ec0b480b90176030405e802f0046015409a84f9006e055c005800d0202140c0034059811e028404880de80ab0154011846301ae00740178033017a02e405d80c112a604d427c803702ba055c07b811b0482066408e803b005e02e409a80bb006602f4060822302c201f2011c0f100b202e405d80c108be3f24011405995ca3f2402540558062163201bc02900fe26fc09e4031803202ac43e8031006e04940418161024a00ac017801d0a5202e4019811317fe0bb462e8660806f012c05c80bb01e60024093846302d2076c017801d0236001609a8004806300c4015802f003a14a405d8059249100c6015802f003a14a407580bd006604944a981450225008e0b08082803303ac015802f003a14a42b1400d803209640c690908017032c0a6889516a9001e0058003000e016c2cc8023001a0894077804b0f7e02644aa400d852e0032011c0070286008c012c079168d008e00384a904922d0a006c5a5000e002c01b8023015a0154058800c8047169400380030016016c1128023015600dc077856f0062040c01282fd0f62059c14585bf156100967f78089004900c602e8b930062046a044c0071fde12a40f58aee80630e140958030806f001c3f78ad48047001c001800b00b60894011803701122b3a01bc023000e000c005805b044a00dc044c58d10f616f404884a902ee47f201bc5a5000e2ba40f5887b1fdd008e00380030016016c112800f0ade16943d885bd0122291c00b8023156a05ec0fb401795ce289c59e400f8b761632006c00300b6012a003c003001a00dc00380f101e603dc056800f2131001e01b8117015a005c1eb806f0242030c65c8ae51ac21724039800715e5005e08b80ad0186021c00b808916a902762d88b36802f02b402a8037001a002c00184ad092a0b640a780172072420404e80c9212d045e004800d006e3a7408b8985010a16bc0f583a715a10276243850116a900de01b800a810f0274043407d813a01f2021c09d0085005e04e82348013005c0044057813a015a0c2c34d0011060e0c8800880d301a4004417f813a2ea20bdc09d0f3105e645f800882ef02742f7417597d200220b9c09d042105c604e82cc800b0274002412b825600220b7c2a7001105ae04e8c3282d302740bb800882cf02743e94165813a2e5a0b1c9dd0011058604e88ec82b7027467b415598a200220a9c09d19fd053604e81b2829702741924149859600220a1cc3d0011050604e8888820f0274083413fa2e6002209ec09d036d04ee04e81b0826702742e0412d98020022094cc070011049e3ee8008805b02740164125813a1f22090ca1d0011045e47c8008822b02743ef4113a5720022088c09d22d9043e3a580088213027478041039252002207fc09d271103f632f800881f71aac00440f9a512002207bc655001103ce356800881e31acc00440ef8ca60022076c64f001103ae322800881d302746b240e7813a29d2072c09d1ad1038604e8b1881a3027458840cf813a2c3a066c09d1465032e04e831e8183027418e40b7813a2c72055c5810011026e2c28008812b027464c4091813a0a1a03ac09d162d01ce04e8b1a80df161c00440678cba0022031c65b0011018604e8aae8093027464b403d813a31d201cc09d15f500de001809d1e6900a604e82b8803f027454e400f818602740428037010d003605b800d0016003c004809d0b0a161c001865301360ae409b814f005246d48a68287007206fc00f803d26a21b5436b937327a60124070948b09124732024c0090006195404d8067009233d40c9819504b604b2024c23721b202540c08cef009500e604e91b5050e08dc079804904ae436401c8d9f26a206047924049813a46d4143823728b6007c01e93510daa1b5c9cf934927a601848d7804903922eec161945880c308dc12690d9012a06040c2817922e901268e3861d046e46bc5fd81c91aae1eb48ba898f087a474a014c0090b0a161c00186530136405462d818b233e00f49a886d504da39b421e920306b6481200fd197202a467a007c09d001216142c3856f001a003c00f856b0ef61f8c2f385af16322ddc19685c905fa24a4056401f95b22b5c2d787e51d15003e04e8003001e1bdc36b821900c1003e04e81c7007a15bc006800f03e608dc14381f6801f071c2d7803d0ade003400785af0bce1f8c3aa8623273a3b52007c09d03e208dc14384ba801b0024006800f007a071c64a86d50dae) (ReplayFast.packedGroup 6 0x12a200fc01300162f8c00d8acf159a2b6c00e8ad70156170c56c401d829200ea00dca9726b900060048cb90016024400087cb157500060c2827d1e8e1fac0fd8fa900de09940008e8480270dcc0094019819a0664067401380262b1a00ad2a515b2026c08f4013801615bc00980ab08262bca009c53315e1002e0098663003607a400c801d0016001c2d78015027e2bc200ac0130cc6006c0f480190016001c2d7801d002204fc070400b8032004c00d81e900160044010400f8c4e01841c990208017003c00f801500322ba400782f3021e00b400e801f0026006c0f48663027e002c5788d61004e2b9a003c09f0c4e19c40e6873b2042001a007c0190c4e004c00d81e90cc6003c33888570e764084570400f8032004c00d81e90b5e169c007802b002203a2007c00f004a16c40148019003607a4047813f00460d92015c5af001e00a40128019014a025427a8c82801f00a400f80190026006c0f48663021e07ec4f88ffd001e00ac2d98065004603ac29180f503f207546a3402b8c4e19c442b873b204201942e7803c801f189c33185a50cfa1bcc40a8179001d00a60a08012804b004c0a0801b03d2006403880130cc6189c39d86710b4e1d543bd85db065a02da011c0130cc60064313873b0ce2169c3aa877b0bb60cb4088400f8b921fec5ac800f25ad006e00d801f82ea03ac00ec10f0101006e009801b003a007c00c802302de023c2e48ceb046617140724023803a00640098cc1046600862e280b6803f004c2db89070c4e007400d80130466005403080b7109a00e200ec00d0025006e00d801315de28f45a38ad50216198c0f585a50b5e169c021812d12e5006e04f80190036007400f849514bd007e00982330b4e290a00ec0cd003706d424a80c6803316dc009c10f0159002e0058821021e16fc4cf80a9035239840d7801f081d00362e28af4800703dc001400b8052000a003cc7d158d00061588ffd25d227c402880010069000e00580eb01f6026c03180f10006054c00382da80170114005400782ca004a001c0eb01f6026c03180f10032001c093800d0036063400e927b00050076486818d02da09840019217242a47b406d85d1090611ac0bf843f0502347200dc007001a483c01f825d000605f44de804f2256006c63b400da5ce000c2828024800f001c00d8b590b86129a003c0eb00c6055400389bb024e0e74001855919d2001c340867d015a006420b826b003a09bc83d800d20c500768f7800d243500661c784630005004e06c8603121a05aa007c0ad09c22dba006c17f09c205da005c1270159001e003907704ca483a003c16d04de41d2002c0d115d22bf40bd8c6c8003002c00280db000e003c0008021030e010400e801900f604dc05c85d9005e00cc01588990062006c006801301c62ebc09c87030952299a006c187000603dc019841d1f92014c05583f526ea01b41bd8a408017001406d800101a6001c161800f004200bc05c8033003a00ac44c80310036176485e8baf0e064d0c18490cf003243f40b690f7083a150c02988ef03ce003408490f2800302e400280d301b6001c00785d9005e00cc00e802b113200c40058001031a141400d814721762b545a38cc9175d003e01780b9000a036c019801d00562264018811b001e0494205400b805e02e400280db000e00cc00e802b113200c40118505168e0f7c00d818d007e00640698037083a3f242a188ef07ea01ec029815903ce03dc9ba800b2212061c51e400b824601b40058109223100de8ae81392261008e017801d000a001c05c80db006600ac44c80310032034c06c803f031a14140114031801204a43468c570229008e17e802f003a006c56a8b4707be102c08d8023006e00c40299130806f00dc5a34007817605a40034037804600c4893912106560ab402440318272042c4c890e528a21732011d15d217644247e483f5116d003600280d301b2036c00690d921ce42f4156832b01a212a4024400d800a036c010801d00f604dc006801b865e028a006c041030e001406c80db038a00341fa8fc900262644071830d2716097c39085cd23f9004e8b2816d22bd003603688b722a212a419580d08017002c0068505116d00360c6912c801706348774007800a007403d800d02a200bc009801b017202ec06080d301b6002c572812902863f2462b8007020e008c010922914fa489a011c03f031a4892005c0bb017a02e406084f9001648bc2548132801b001400e807b01b602f405c802f026a056408d814309f2003200dc00501b6006407b80d9017202ec060816119b5006600d810f000a034c06d80bd017202ec019801d00f605440928023003250b4115841d1f9216ec0188ae5006d00c605e80330cfe088c21140238032043c00d8005003a01ec0928033005602bc44c815101b602f405c80bb285a08ac20e8fc90f7a16ec0ad81830d022b9427c83530046013408c809303462ff46698255060607ac068810b01cd008e5ba85c902e5006e087800501b602f405c80bb006600bc07e80f900ce13e433e86810c2208ac09a841d247a052c006400f80b6049a006c12725e2006c0054007986a06345264005800a00c42c68005000e00c405c802f00560074477802300960154006854b0d12003c23180090115003600380050046012c02a8527003a00bc2a080770236))) (q (ReplayFast.packedGroup 4 0x3e008800f0012002c0098163147a290c2e184a901362902009c00b0ade2b9c59c8017166e2cf414984a908aa026c23e88c51675004600580090ade00441b6845516e22a5c2ce84a901362dfa008c0091309003e085800f15e21e8c0f5400f80120214085818103d61994216400d800e00240434007800e008405640078002001c00680ac800f02b465c83030526198c2e782330b92001c96085db1755001e2d78303038e176c4af832d0e5e1dec37b875503e6011c7f34001802600040568007002200040568663001615bc567800f15ae172400a400f800202b400580ab0189001e05980d1000202b433180130526001c00d882a800f03fc00080ad0cc6004c007823701a2002c001856f0032001c070836d07de17243ea80730e76026c9418105021a10143da8244800f009400540018026002c001866b0002001c066801f0166215c01c812b019e034401280e1003a02da012c0ab00e6170c05b401f816619bc2d88019001d001e000800b000e006e2d380b6800f03440598181001201d400385f3095201a403780e0800300240098001003e2b5400d8025004f169c5b8401b80122b540b1809d003500967118006803f000400f8163004a06d451740258002007c0b1809f0026002c14981b50952026c03781711cce28fa011cad700de) (q (ReplayFast.packedGroup 3 0x42d7800300de2612001c0011982002c00380090002003c254802680030034003800919720004005800300220014009809b00de02fc43380150cd2025c09581b5104900560c2880303d62afc55e8bb508fa1dd2009ccb9000a002465c84a91576388c0c24005813e04ac00240119972001c001809100120004005856f00260054527817b16622d24227806f002100560048001001612a403787cb03de2612009c0910002002c2b78d41166e05dc03781050023118c25d40038012002c001806f0156003c2548b6f0b862dc2007c0ab07c5000e335800b0006003c04f8b4903322cc45a6856f08aa170c1b4809b1695) (ReplayFast.packedGroup 1 0x58001159e000c056800915aa008c5678005023e026c4558ad8800b16bc0048ad5159e15bc254809b15b250e468140038b6e000600580070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36383 : (runProg 6 (evenMask 217) (s36383,get4 s36383 0) p36383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h3 h8 h15 h16 h20 h23 h28 h30 h44 h46 h55 h56 h64 h80 h84 h90 h91 h99 h106 h107 h109 h117 h120
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u108 := (R u44 Z2242 44)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s36383 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R Z6648 u99 99),(R u1 Z4 1)⟩,⟨(R Z915 u90 90),(R Z4800 u91 91),(R Z7716 u99 99),(R Z915 u90 90)⟩,⟨(R Z1948 u46 46),(R Z5309 u117 117),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2949 121),(R (R Z5789 u107 107) u109 109),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4136 u20 20) u84 84),Z6851,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1210,Z5010,Z1210,Z1210⟩,⟨(R Z2161 u46 46),(R Z5424 u91 91),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3203 126),Z5984,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z440,(R Z4315 u91 91),Z7024,Z440⟩,⟨Z1557,(R (R Z5108 u20 20) u84 84),Z1557,Z1557⟩,⟨(R u44 (R u16 Z2461 16) 44),Z5519,(R u44 (R u16 Z2461 16) 44),(R u44 (R u16 Z2461 16) 44)⟩,⟨Z3422,Z6172,Z3422,Z3422⟩⟩,⟨⟨Z652,(R Z4594 u107 107),Z7340,Z652⟩,⟨Z1754,(R (R Z5185 u20 20) u84 84),Z1754,Z1754⟩,⟨Z2694,(R Z5670 u106 106),Z2694,Z2694⟩,⟨Z3620,Z6440,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3978 u20 20) u84 84),Z6725,(R u65 Z24 65)⟩,⟨(R Z1046 u23 23),(R Z4870 u107 107),(R Z7760 u28 28),(R Z1046 u23 23)⟩,⟨Z1972,(R Z5352 u90 90),Z1972,Z1972⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z5816 u107 107),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z288,(R (R (R Z4175 u20 20) u84 84) u117 117),Z6887,Z288⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5047 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 Z2249 44),(R Z5442 u91 91),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3256,Z6018,Z3256,Z3256⟩⟩,⟨⟨Z503,Z4375,(R Z7100 u99 99),Z503⟩,⟨(R Z1602 u91 91),(R (R Z5126 u20 20) u84 84),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u57 Z2525 57),(R Z5561 u109 109),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3471,Z6224,Z3471,Z3471⟩⟩,⟨⟨(R Z704 u80 80),(R Z4647 u109 109),(R Z7526 u28 28),(R Z704 u80 80)⟩,⟨Z1819,(R (R Z5212 u91 91) u106 106),Z1819,Z1819⟩,⟨Z2738,Z5700,Z2738,Z2738⟩,⟨Z3689,(R Z6494 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4046,Z6771,(R u1 Z40 1)⟩,⟨Z1088,(R (R Z4916 u20 20) u84 84),(R Z7824 u99 99),Z1088⟩,⟨(R u71 Z2012 71),(R (R Z5376 u90 90) u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3034 57),Z5855,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4214 u106 106),Z6919,(R u71 Z325 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5069 u20 20) u84 84) u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u44 Z2268 44),(R (R (R Z5469 u91 91) u106 106) u117 117),(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3320,(R Z6064 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u44 (R u16 Z553 16) 44),(R Z4439 u109 109),(R Z7181 u99 99),(R u44 (R u16 Z553 16) 44)⟩,⟨(R Z1657 u80 80),(R (R Z5147 u20 20) u84 84),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2599,(R Z5610 u106 106),Z2599,Z2599⟩,⟨Z3525,Z6352,Z3525,Z3525⟩⟩,⟨⟨(R u16 (R (R Z783 u8 8) u15 15) 16),(R Z4719 u117 117),(R Z7594 u28 28),(R u16 (R (R Z783 u8 8) u15 15) 16)⟩,⟨(R u44 Z1835 44),(R Z5254 u117 117),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2821 u117 117) u120 120),Z5736,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3741,Z6526,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4095,(R Z6822 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1123,(R Z4961 u91 91),Z1123,Z1123⟩,⟨Z2074,(R (R Z5396 u90 90) u109 109),Z2074,Z2074⟩,⟨Z3124,Z5918,Z3124,Z3124⟩⟩,⟨⟨Z387,(R (R Z4255 u90 90) u91 91),Z6979,Z387⟩,⟨Z1487,(R (R (R Z5088 u20 20) u84 84) u91 91),Z1487,Z1487⟩,⟨Z2407,(R Z5492 u91 91),Z2407,Z2407⟩,⟨Z3372,Z6124,Z3372,Z3372⟩⟩,⟨⟨Z599,Z4531,Z7270,Z599⟩,⟨Z1712,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1712,Z1712⟩,⟨(R u55 Z2632 55),Z5636,(R u55 Z2632 55),(R u55 Z2632 55)⟩,⟨Z3574,Z6390,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4759 u20 20) u84 84) u107 107),Z7657,(R u65 Z853 65)⟩,⟨Z1888,(R Z5278 u107 107),Z1888,Z1888⟩,⟨(R u56 (R u55 Z2888 55) 56),(R (R Z5761 u106 106) u109 109),(R u56 (R u55 Z2888 55) 56),(R u56 (R u55 Z2888 55) 56)⟩,⟨Z3824,Z6584,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,Z6664,(R u1 Z12 1)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z4825,(R (R Z7734 u28 28) u99 99),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1953,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1953,Z1953⟩,⟨(R u121 Z2953 121),(R (R Z5794 u107 107) u109 109),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4142 u20 20) u84 84),Z6860,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5015 u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u44 Z2198 44),(R Z5429 u91 91),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u126 Z3207 126),(R Z5990 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z456,(R (R Z4334 u91 91) u107 107),(R Z7046 u99 99),Z456⟩,⟨(R (R Z1577 u15 15) u23 23),(R (R Z5113 u20 20) u84 84),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨Z2488,Z5537,Z2488,Z2488⟩,⟨Z3428,Z6188,Z3428,Z3428⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4607 u107 107) u117 117),(R Z7359 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨Z1761,(R (R Z5192 u20 20) u84 84),Z1761,Z1761⟩,⟨(R Z2713 u120 120),(R (R Z5676 u107 107) u117 117),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3641,Z6452,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3988 u90 90),Z6740,(R u65 Z28 65)⟩,⟨Z1054,(R Z4882 u109 109),(R Z7777 u99 99),Z1054⟩,⟨Z1977,(R Z5356 u90 90),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z5824 u109 109) u117 117),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z293,(R (R Z4184 u20 20) u84 84),(R Z6891 u28 28),Z293⟩,⟨Z1352,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1352,Z1352⟩,⟨(R u44 Z2253 44),(R (R Z5450 u91 91) u117 117),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3261 u119 119),Z6029,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z4399,Z7123,(R (R Z518 u3 3) u15 15)⟩,⟨Z1606,(R (R Z5132 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u121 Z2547 121),(R Z5577 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3491,Z6245,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z748 71),(R Z4659 u117 117),(R Z7547 u99 99),(R u71 Z748 71)⟩,⟨(R u44 Z1823 44),(R Z5221 u91 91),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u62 Z2777 62),(R Z5710 u106 106),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3708,Z6503,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4056,(R Z6796 u28 28),(R u1 Z44 1)⟩,⟨(R Z1102 u30 30),(R Z4929 u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2035,(R (R Z5381 u90 90) u106 106),Z2035,Z2035⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z5864 u117 117),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4219 u107 107),Z6924,(R u71 Z329 71)⟩,⟨Z1461,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1461,Z1461⟩,⟨Z2313,(R (R Z5475 u91 91) u107 107),Z2313,Z2313⟩,⟨Z3326,(R Z6076 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u44 Z561 44),Z4467,Z7210,(R u44 Z561 44)⟩,⟨(R u1 Z1666 1),(R (R (R Z5151 u20 20) u84 84) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2610,(R Z5616 u106 106),Z2610,Z2610⟩,⟨Z3545,Z6360,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z817 1),Z4740,Z7603,(R u1 Z817 1)⟩,⟨Z1856,Z5262,Z1856,Z1856⟩,⟨(R u56 (R u55 Z2830 55) 56),(R Z5743 u117 117),(R u56 (R u55 Z2830 55) 56),(R u56 (R u55 Z2830 55) 56)⟩,⟨Z3763,(R (R Z6544 u28 28) u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z4116,(R Z6832 u99 99),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1127,Z4968,Z1127,Z1127⟩,⟨(R Z2080 u120 120),(R (R Z5404 u90 90) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z5942,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4271 u90 90),(R Z6993 u28 28),(R u1 Z398 1)⟩,⟨Z1497,(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),Z1497,Z1497⟩,⟨(R Z2426 u15 15),(R (R Z5499 u91 91) u117 117),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3378,(R Z6132 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4554 u106 106) u107 107),Z7281,(R Z620 u15 15)⟩,⟨Z1724,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1724,Z1724⟩,⟨(R Z2663 u99 99),(R Z5643 u117 117),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3591,Z6406,Z3591,Z3591⟩⟩,⟨⟨Z864,(R (R (R Z4764 u20 20) u84 84) u117 117),Z7680,Z864⟩,⟨Z1898,(R Z5285 u109 109),Z1898,Z1898⟩,⟨(R u57 Z2935 57),(R (R Z5767 u106 106) u109 109),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3830,(R Z6602 u99 99),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,Z6682,(R u1 Z16 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z4842,(R Z7742 u28 28),(R (R Z964 u84 84) u91 91)⟩,⟨Z1960,(R (R Z5325 u90 90) u91 91),Z1960,Z1960⟩,⟨(R u121 Z2957 121),(R (R Z5798 u107 107) u117 117),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z247,(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z6866 u99 99),Z247⟩,⟨Z1235,(R (R Z5021 u107 107) u109 109),Z1235,Z1235⟩,⟨Z2206,(R (R Z5433 u91 91) u106 106),Z2206,Z2206⟩,⟨Z3211,Z6000,Z3211,Z3211⟩⟩,⟨⟨Z477,(R (R Z4339 u91 91) u109 109),Z7056,Z477⟩,⟨Z1582,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1582,Z1582⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z5549 u106 106),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3445,(R Z6196 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z687,(R Z4622 u109 109),(R Z7378 u99 99),Z687⟩,⟨Z1770,(R (R Z5199 u90 90) u107 107),Z1770,Z1770⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z5686 u109 109),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3647,Z6464,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4002,Z6753,(R u65 Z32 65)⟩,⟨(R Z1073 u117 117),(R (R (R Z4906 u20 20) u84 84) u91 91),Z7789,(R Z1073 u117 117)⟩,⟨(R u55 (R u7 Z1987 7) 55),(R Z5366 u90 90),(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u57 Z3020 57),(R (R Z5833 u109 109) u117 117),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z298,(R Z4190 u90 90),Z6895,Z298⟩,⟨Z1360,(R (R Z5061 u20 20) u84 84),Z1360,Z1360⟩,⟨(R u44 Z2257 44),(R Z5458 u91 91),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u126 Z3294 126),Z6036,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4418,(R Z7145 u99 99),(R (R Z543 u91 91) u107 107)⟩,⟨Z1637,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1637,Z1637⟩,⟨Z2581,(R Z5588 u106 106),Z2581,Z2581⟩,⟨Z3501,Z6260,Z3501,Z3501⟩⟩,⟨⟨(R u16 Z770 16),Z4671,(R Z7578 u28 28),(R u16 Z770 16)⟩,⟨(R u44 Z1827 44),(R Z5237 u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z5718 u107 107),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3725,Z6509,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4071,Z6807,(R u65 Z64 65)⟩,⟨Z1108,(R (R Z4942 u90 90) u106 106),Z1108,Z1108⟩,⟨(R u56 Z2047 56),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3104,Z5874,Z3104,Z3104⟩⟩,⟨⟨(R u71 Z333 71),Z4228,Z6929,(R u71 Z333 71)⟩,⟨(R Z1471 u30 30),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2320 u46 46),(R (R Z5481 u91 91) u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3339,Z6092,Z3339,Z3339⟩⟩,⟨⟨Z580,Z4487,Z7243,Z580⟩,⟨(R u1 Z1677 1),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u55 Z2614 55),(R (R Z5621 u107 107) u117 117),(R u55 Z2614 55),(R u55 Z2614 55)⟩,⟨Z3550,Z6370,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z828 1),(R Z4747 u117 117),Z7618,(R u1 Z828 1)⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R Z5268 u106 106) u107 107),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u55 Z2837 55),Z5752,(R u55 Z2837 55),(R u55 Z2837 55)⟩,⟨Z3780,(R Z6551 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4123 u20 20) u84 84),Z6837,Z182⟩,⟨(R u71 Z1163 71),(R Z4983 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),(R (R Z5414 u90 90) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z5960,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4283 u90 90) u109 109),Z7003,(R u65 Z421 65)⟩,⟨(R u126 Z1535 126),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2448 u107 107) u109 109),(R Z5508 u91 91),(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3385,Z6148,Z3385,Z3385⟩⟩,⟨⟨Z628,(R Z4562 u106 106),(R Z7322 u28 28),Z628⟩,⟨Z1735,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1735,Z1735⟩,⟨(R u56 Z2667 56),Z5652,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3609,Z6416,Z3609,Z3609⟩⟩,⟨⟨(R Z885 u20 20),(R Z4775 u107 107),(R Z7692 u28 28),(R Z885 u20 20)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5291 u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2941 57),(R Z5774 u106 106),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3854,Z6620,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3907,Z6717,(R u65 Z20 65)⟩,⟨(R Z969 u91 91),(R (R Z4864 u106 106) u117 117),(R (R Z7749 u28 28) u99 99),(R Z969 u91 91)⟩,⟨Z1966,(R Z5345 u90 90),Z1966,Z1966⟩,⟨(R u121 Z2961 121),(R Z5806 u107 107),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4164 u20 20) u84 84),Z6876,(R Z270 u8 8)⟩,⟨(R u57 Z1248 57),(R Z5031 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2245 44),(R Z5437 u91 91),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u55 Z3231 55),Z6008,(R u55 Z3231 55),(R u55 Z3231 55)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4344 u91 91),(R Z7061 u99 99),(R (R Z490 u90 90) u106 106)⟩,⟨Z1594,(R (R Z5121 u20 20) u84 84),Z1594,Z1594⟩,⟨(R u57 Z2512 57),(R Z5557 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3455,(R Z6208 u99 99),Z3455,Z3455⟩⟩,⟨⟨(R Z700 u80 80),(R Z4631 u109 109),(R Z7512 u28 28),(R Z700 u80 80)⟩,⟨(R Z1789 u3 3),(R Z5206 u90 90),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2729,Z5692,Z2729,Z2729⟩,⟨Z3670,Z6476,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4020 u109 109),Z6759,(R u1 Z36 1)⟩,⟨Z1077,(R (R (R Z4912 u20 20) u84 84) u107 107),(R Z7801 u99 99),Z1077⟩,⟨(R u7 Z1995 7),(R Z5372 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3030 57),(R Z5843 u117 117),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4199,Z6901,(R u71 Z320 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z5065 u20 20) u84 84) u109 109),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2261 44),(R Z5463 u91 91),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3315 u120 120),Z6052,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u16 Z547 16),Z4427,(R Z7153 u99 99),(R u16 Z547 16)⟩,⟨(R Z1653 u80 80),(R (R Z5142 u20 20) u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2589,(R Z5599 u107 107),Z2589,Z2589⟩,⟨Z3517,Z6271,Z3517,Z3517⟩⟩,⟨⟨(R u16 (R (R Z779 u8 8) u15 15) 16),Z4704,(R Z7589 u28 28),(R u16 (R (R Z779 u8 8) u15 15) 16)⟩,⟨Z1831,Z5246,Z1831,Z1831⟩,⟨(R u62 Z2792 62),(R Z5724 u107 107),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3735,Z6514,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4087 u107 107),Z6813,(R u65 Z68 65)⟩,⟨Z1115,(R Z4953 u91 91),Z1115,Z1115⟩,⟨Z2061,(R (R Z5391 u90 90) u109 109),Z2061,Z2061⟩,⟨Z3119,Z5902,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z366 71),(R Z4240 u117 117),Z6966,(R u71 Z366 71)⟩,⟨Z1476,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1476,Z1476⟩,⟨(R u126 Z2394 126),(R (R Z5486 u91 91) u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3353,Z6114,Z3353,Z3353⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4511,(R Z7258 u99 99),(R (R Z595 u80 80) u108 108)⟩,⟨(R u65 Z1695 65),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u55 Z2625 55),(R (R Z5628 u109 109) u117 117),(R u55 Z2625 55),(R u55 Z2625 55)⟩,⟨Z3568,Z6378,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4754 u20 20) u84 84),Z7637,(R u65 Z845 65)⟩,⟨Z1871,(R (R Z5273 u106 106) u117 117),Z1871,Z1871⟩,⟨(R u56 (R u55 Z2881 55) 56),(R (R Z5756 u106 106) u107 107),(R u56 (R u55 Z2881 55) 56),(R u56 (R u55 Z2881 55) 56)⟩,⟨Z3800,Z6572,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4130 u20 20) u84 84) u91 91),(R Z6843 u28 28),(R Z190 u84 84)⟩,⟨(R Z1177 u119 119),Z4989,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),(R Z5420 u91 91),(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨(R u126 Z3199 126),Z5968,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4294 u90 90),Z7014,(R u65 Z428 65)⟩,⟨(R u126 Z1546 126),(R (R (R Z5101 u20 20) u84 84) u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2452 u107 107),(R Z5513 u109 109),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3412,Z6152,Z3412,Z3412⟩⟩,⟨⟨(R Z647 u109 109),(R Z4584 u106 106),(R Z7333 u28 28),(R Z647 u109 109)⟩,⟨Z1741,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1741,Z1741⟩,⟨(R u56 Z2678 56),(R (R Z5664 u106 106) u109 109),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3614,(R Z6424 u99 99),Z3614,Z3614⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4793 u90 90),Z7702,(R (R Z911 u84 84) u90 90)⟩,⟨Z1928,(R Z5299 u117 117),Z1928,Z1928⟩,⟨(R u57 Z2945 57),(R Z5782 u106 106),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3861,(R Z6634 u99 99),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,Z6653,(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4804 u91 91) u107 107),Z7718,(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1949 u46 46),Z5312,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2950 121),(R (R Z5790 u107 107) u109 109),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4138 u20 20) u84 84),(R Z6856 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1222,Z5011,Z1222,Z1222⟩,⟨(R u44 Z2194 44),(R Z5425 u91 91),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u126 Z3204 126),Z5986,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z446,(R Z4319 u91 91),Z7037,Z446⟩,⟨Z1560,(R (R Z5109 u20 20) u84 84),Z1560,Z1560⟩,⟨(R u16 Z2463 16),Z5520,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3424,Z6178,Z3424,Z3424⟩⟩,⟨⟨(R u16 Z653 16),(R Z4595 u107 107),Z7344,(R u16 Z653 16)⟩,⟨Z1757,(R (R Z5186 u20 20) u84 84),Z1757,Z1757⟩,⟨Z2695,(R Z5671 u106 106),Z2695,Z2695⟩,⟨Z3632,Z6442,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3979 u20 20) u84 84),Z6731,(R u65 Z25 65)⟩,⟨(R Z1047 u23 23),(R (R Z4872 u107 107) u117 117),(R Z7761 u28 28),(R Z1047 u23 23)⟩,⟨Z1974,(R (R Z5353 u90 90) u106 106),Z1974,Z1974⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z5819 u109 109) u117 117),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z290,(R (R (R Z4176 u20 20) u84 84) u117 117),Z6888,Z290⟩,⟨(R (R Z1311 u28 28) u30 30),Z5050,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u44 Z2250 44),(R Z5443 u91 91),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3258 u119 119),Z6020,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z509,Z4379,Z7102,Z509⟩,⟨Z1603,(R (R Z5127 u20 20) u84 84),Z1603,Z1603⟩,⟨(R u121 Z2535 121),(R (R Z5562 u109 109) u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3472,Z6226,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z742 71),(R Z4648 u109 109),(R Z7539 u99 99),(R u71 Z742 71)⟩,⟨(R u44 Z1820 44),(R (R Z5213 u91 91) u107 107),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2744,Z5701,Z2744,Z2744⟩,⟨Z3690,(R Z6495 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4050 u20 20) u84 84),(R Z6772 u99 99),(R u1 Z41 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z4917 u20 20) u84 84) u117 117),(R Z7825 u99 99),(R Z1098 u30 30)⟩,⟨(R u71 Z2018 71),(R (R Z5377 u90 90) u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3045 121),(R Z5858 u117 117),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4215 u106 106),Z6920,(R u71 Z326 71)⟩,⟨Z1447,(R (R Z5071 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2306,(R (R Z5471 u91 91) u106 106),Z2306,Z2306⟩,⟨Z3321,Z6068,Z3321,Z3321⟩⟩,⟨⟨(R u44 Z555 44),Z4443,(R Z7205 u28 28),(R u44 Z555 44)⟩,⟨(R Z1658 u80 80),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2602,(R Z5611 u106 106),Z2602,Z2602⟩,⟨Z3530,Z6356,Z3530,Z3530⟩⟩,⟨⟨(R u16 (R Z784 u8 8) 16),(R Z4720 u117 117),(R Z7595 u28 28),(R u16 (R Z784 u8 8) 16)⟩,⟨(R u44 Z1836 44),Z5256,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u56 (R u55 Z2826 55) 56),(R Z5739 u117 117),(R u56 (R u55 Z2826 55) 56),(R u56 (R u55 Z2826 55) 56)⟩,⟨Z3750,(R Z6536 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4096,(R Z6829 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1124,(R Z4964 u91 91),Z1124,Z1124⟩,⟨(R Z2077 u120 120),(R (R Z5399 u90 90) u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z5926 u99 99),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4259 u90 90),(R Z6982 u28 28),(R u1 Z389 1)⟩,⟨Z1490,(R (R (R Z5089 u20 20) u84 84) u91 91),Z1490,Z1490⟩,⟨Z2413,(R Z5493 u91 91),Z2413,Z2413⟩,⟨Z3373,Z6126,Z3373,Z3373⟩⟩,⟨⟨Z605,(R Z4539 u117 117),(R Z7272 u99 99),Z605⟩,⟨Z1713,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1713,Z1713⟩,⟨(R (R Z2660 u99 99) u119 119),Z5637,(R (R Z2660 u99 99) u119 119),(R (R Z2660 u99 99) u119 119)⟩,⟨Z3575,Z6392,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4761 u20 20) u84 84),(R Z7660 u99 99),(R u65 Z854 65)⟩,⟨Z1894,(R (R Z5281 u107 107) u117 117),Z1894,Z1894⟩,⟨(R u56 Z2891 56),(R (R Z5762 u106 106) u109 109),(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3827,Z6592,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3877,Z6666,(R u1 Z13 1)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z4837,(R Z7736 u28 28),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1954,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1954,Z1954⟩,⟨(R u121 Z2954 121),(R (R Z5795 u107 107) u109 109),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4146 u20 20) u84 84),Z6861,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1232 u120 120),(R (R Z5017 u106 106) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2200,(R Z5430 u91 91),Z2200,Z2200⟩,⟨(R u126 Z3208 126),(R Z5992 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z459,(R (R Z4335 u91 91) u107 107),Z7048,Z459⟩,⟨(R (R Z1578 u15 15) u23 23),(R (R Z5114 u20 20) u84 84),(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z5538 u117 117),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3430,Z6190,Z3430,Z3430⟩⟩,⟨⟨Z683,(R (R Z4608 u107 107) u117 117),(R Z7363 u99 99),Z683⟩,⟨(R Z1762 u106 106),(R Z5196 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z5678 u107 107),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3642,(R Z6456 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3992 u91 91),(R Z6741 u99 99),(R u65 Z29 65)⟩,⟨Z1060,Z4887,(R Z7779 u99 99),Z1060⟩,⟨(R u7 Z1981 7),(R (R Z5359 u90 90) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5827 u109 109),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z294,(R (R Z4186 u20 20) u84 84),Z6892,Z294⟩,⟨Z1353,(R (R (R Z5058 u20 20) u84 84) u91 91),Z1353,Z1353⟩,⟨(R u44 Z2254 44),(R Z5453 u91 91),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3263 u119 119),Z6030,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z4402,(R (R Z7130 u28 28) u99 99),(R (R Z519 u3 3) u15 15)⟩,⟨(R u16 Z1614 16),(R (R Z5133 u20 20) u84 84),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u121 Z2548 121),Z5580,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3495,Z6248,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z749 71),(R Z4660 u117 117),Z7559,(R u71 Z749 71)⟩,⟨Z1824,Z5222,Z1824,Z1824⟩,⟨(R u62 Z2780 62),(R (R Z5713 u106 106) u117 117),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3710,Z6504,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4059 u90 90),Z6798,(R u1 Z45 1)⟩,⟨Z1103,(R Z4933 u117 117),Z1103,Z1103⟩,⟨Z2041,(R (R (R Z5382 u90 90) u107 107) u109 109),Z2041,Z2041⟩,⟨Z3071,(R Z5865 u117 117),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z330 71),(R Z4220 u107 107),(R Z6925 u99 99),(R u71 Z330 71)⟩,⟨Z1464,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1464,Z1464⟩,⟨(R Z2316 u46 46),(R (R (R Z5477 u91 91) u107 107) u117 117),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3328,Z6080,Z3328,Z3328⟩⟩,⟨⟨(R u44 (R u16 Z564 16) 44),(R Z4474 u106 106),(R Z7217 u28 28),(R u44 (R u16 Z564 16) 44)⟩,⟨(R u1 Z1672 1),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,(R (R Z5617 u107 107) u109 109),Z2611,Z2611⟩,⟨Z3546,(R Z6362 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z823 1),(R Z4741 u106 106),(R Z7605 u99 99),(R u1 Z823 1)⟩,⟨Z1857,(R Z5264 u117 117),Z1857,Z1857⟩,⟨(R u56 (R u55 Z2831 55) 56),Z5746,(R u56 (R u55 Z2831 55) 56),(R u56 (R u55 Z2831 55) 56)⟩,⟨Z3775,(R Z6548 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z4119,Z6833,(R (R Z163 u3 3) u8 8)⟩,⟨Z1128,(R Z4971 u109 109),Z1128,Z1128⟩,⟨(R Z2081 u120 120),(R Z5406 u90 90),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z5954,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4274 u90 90) u106 106),(R Z6995 u28 28),(R u1 Z405 1)⟩,⟨Z1498,(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),Z1498,Z1498⟩,⟨(R Z2427 u15 15),(R Z5502 u91 91),(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3380,Z6136,Z3380,Z3380⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4555 u106 106) u107 107),Z7285,(R Z621 u15 15)⟩,⟨Z1726,(R (R (R Z5171 u20 20) u84 84) u109 109),Z1726,Z1726⟩,⟨(R (R Z2664 u99 99) u119 119),Z5646,(R (R Z2664 u99 99) u119 119),(R (R Z2664 u99 99) u119 119)⟩,⟨Z3594,Z6408,Z3594,Z3594⟩⟩,⟨⟨Z869,(R (R Z4766 u20 20) u84 84),(R Z7688 u28 28),Z869⟩,⟨(R Z1919 u109 109),(R Z5287 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2936 57),(R Z5768 u106 106),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3833,Z6608,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,Z6713,(R u1 Z17 1)⟩,⟨(R Z966 u84 84),(R (R Z4859 u106 106) u107 107),(R Z7743 u28 28),(R Z966 u84 84)⟩,⟨Z1961,(R (R Z5326 u90 90) u91 91),Z1961,Z1961⟩,⟨(R u121 Z2958 121),(R Z5800 u107 107),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z267,(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z6867 u99 99),Z267⟩,⟨(R u57 Z1239 57),(R (R Z5025 u107 107) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,(R (R Z5434 u91 91) u107 107),Z2207,Z2207⟩,⟨(R u55 Z3228 55),(R Z6002 u99 99),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4340 u91 91) u109 109),(R Z7058 u28 28),(R Z487 u90 90)⟩,⟨Z1583,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1583,Z1583⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z5550 u106 106),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3446,Z6200,Z3446,Z3446⟩⟩,⟨⟨Z695,(R Z4623 u109 109),(R Z7380 u99 99),Z695⟩,⟨Z1773,(R Z5201 u90 90),Z1773,Z1773⟩,⟨(R (R Z2718 u84 84) u120 120),Z5688,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3649,(R Z6466 u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4010 u106 106),(R Z6754 u28 28),(R u65 Z33 65)⟩,⟨(R Z1074 u117 117),(R (R Z4908 u20 20) u84 84),(R Z7797 u99 99),(R Z1074 u117 117)⟩,⟨(R u7 Z1990 7),(R Z5367 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),(R (R Z5834 u109 109) u117 117),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23),(R Z4192 u90 90),Z6896,(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23)⟩,⟨(R Z1363 u28 28),(R (R Z5062 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2258 44),(R Z5459 u91 91),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u126 Z3302 126),Z6040,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4419,Z7146,(R (R Z544 u91 91) u107 107)⟩,⟨Z1639,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1639,Z1639⟩,⟨Z2582,(R Z5589 u107 107),Z2582,Z2582⟩,⟨Z3503,Z6264,Z3503,Z3503⟩⟩,⟨⟨(R u16 Z771 16),Z4672,(R Z7581 u99 99),(R u16 Z771 16)⟩,⟨Z1828,(R Z5239 u109 109),Z1828,Z1828⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z5719 u107 107),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3727,Z6510,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4080,(R Z6808 u28 28),(R u65 Z65 65)⟩,⟨Z1110,(R Z4946 u90 90),Z1110,Z1110⟩,⟨(R Z2052 u8 8),(R (R Z5388 u90 90) u107 107),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3106,Z5878,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z361 71),Z4231,Z6953,(R u71 Z361 71)⟩,⟨(R Z1472 u30 30),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2321,(R (R Z5482 u91 91) u109 109),Z2321,Z2321⟩,⟨Z3341,Z6094,Z3341,Z3341⟩⟩,⟨⟨Z586,(R Z4498 u117 117),Z7246,Z586⟩,⟨(R u1 Z1678 1),(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u55 Z2619 55),(R Z5624 u107 107),(R u55 Z2619 55),(R u55 Z2619 55)⟩,⟨Z3563,Z6372,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z830 1),Z4749,Z7624,(R u1 Z830 1)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5269 u106 106) u109 109),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u55 Z2839 55),(R (R (R Z5753 u106 106) u107 107) u109 109),(R u55 Z2839 55),(R u55 Z2839 55)⟩,⟨Z3782,(R Z6552 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z185,(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z6839 u28 28),Z185⟩,⟨(R u71 Z1167 71),Z4985,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R Z5417 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3195 126),Z5962,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4284 u90 90) u109 109),Z7004,(R u65 Z422 65)⟩,⟨(R u126 Z1536 126),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2449 u107 107) u109 109),Z5509,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3386,Z6149,Z3386,Z3386⟩⟩,⟨⟨Z631,(R Z4563 u106 106),(R Z7325 u99 99),Z631⟩,⟨Z1736,(R (R Z5176 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u56 Z2671 56),Z5658,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3610,Z6418,Z3610,Z3610⟩⟩,⟨⟨(R Z887 u20 20),Z4782,(R Z7695 u28 28),(R Z887 u20 20)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5294 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2942 57),(R Z5777 u106 106),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3858,Z6622,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3923,Z6719,(R u65 Z21 65)⟩,⟨Z1023,(R Z4866 u106 106),(R (R Z7751 u28 28) u99 99),Z1023⟩,⟨Z1968,(R Z5346 u90 90),Z1968,Z1968⟩,⟨(R u121 Z2962 121),(R Z5810 u107 107),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z271 u8 8),(R (R Z4166 u20 20) u84 84),Z6881,(R Z271 u8 8)⟩,⟨(R u121 Z1279 121),(R (R Z5032 u109 109) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2246 44),(R Z5438 u91 91),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3234 u64 64),Z6010,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4364 u91 91),Z7063,(R (R Z491 u90 90) u106 106)⟩,⟨Z1595,(R (R Z5122 u20 20) u84 84),Z1595,Z1595⟩,⟨(R u57 Z2515 57),(R Z5558 u107 107),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3458,Z6212,Z3458,Z3458⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4635 u109 109) u117 117),Z7514,(R Z701 u80 80)⟩,⟨(R Z1790 u3 3),(R Z5207 u90 90),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u55 Z2731 55),Z5693,(R u55 Z2731 55),(R u55 Z2731 55)⟩,⟨Z3671,Z6484,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4022,Z6761,(R u1 Z37 1)⟩,⟨Z1079,(R (R (R Z4913 u20 20) u84 84) u109 109),Z7803,Z1079⟩,⟨(R u55 (R u7 Z1996 7) 55),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u57 Z3031 57),Z5846,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4203,(R Z6910 u99 99),(R u71 Z321 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5066 u20 20) u84 84),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2262 44),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3317,Z6056,Z3317,Z3317⟩⟩,⟨⟨Z548,(R Z4431 u106 106),Z7158,Z548⟩,⟨Z1654,(R (R Z5143 u20 20) u84 84),Z1654,Z1654⟩,⟨Z2590,Z5606,Z2590,Z2590⟩,⟨Z3519,Z6272,Z3519,Z3519⟩⟩,⟨⟨(R u16 (R (R Z780 u8 8) u15 15) 16),Z4706,(R (R Z7590 u28 28) u99 99),(R u16 (R (R Z780 u8 8) u15 15) 16)⟩,⟨(R u44 Z1832 44),Z5247,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u126 Z2815 126),(R (R Z5728 u109 109) u117 117),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3737,Z6515,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4088 u107 107),Z6816,(R u65 Z69 65)⟩,⟨Z1118,(R Z4955 u91 91),Z1118,Z1118⟩,⟨Z2067,(R (R Z5392 u90 90) u109 109),Z2067,Z2067⟩,⟨(R Z3120 u108 108),Z5906,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z367 71),Z4248,(R Z6972 u28 28),(R u71 Z367 71)⟩,⟨Z1481,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),Z1481,Z1481⟩,⟨Z2401,(R (R Z5487 u91 91) u109 109),Z2401,Z2401⟩,⟨Z3355,Z6116,Z3355,Z3355⟩⟩,⟨⟨(R Z596 u108 108),(R Z4516 u106 106),Z7262,(R Z596 u108 108)⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u55 Z2626 55),(R Z5630 u109 109),(R u55 Z2626 55),(R u55 Z2626 55)⟩,⟨Z3569,Z6380,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4755 u20 20) u84 84),(R Z7643 u28 28),(R u65 Z847 65)⟩,⟨Z1876,(R Z5275 u106 106),Z1876,Z1876⟩,⟨(R u56 (R u55 Z2882 55) 56),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u56 (R u55 Z2882 55) 56),(R u56 (R u55 Z2882 55) 56)⟩,⟨Z3805,(R Z6574 u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R (R Z4131 u20 20) u84 84) u91 91),(R Z6845 u28 28),(R Z191 u84 84)⟩,⟨Z1182,Z4990,Z1182,Z1182⟩,⟨(R u44 Z2140 44),(R (R Z5421 u91 91) u106 106),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u126 Z3200 126),Z5974,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4306 u90 90),(R Z7016 u99 99),(R u65 Z430 65)⟩,⟨(R Z1547 u90 90),(R (R Z5102 u20 20) u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2453 u107 107) u109 109),Z5514,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3413,Z6160,Z3413,Z3413⟩⟩,⟨⟨(R Z649 u109 109),(R Z4587 u106 106),(R Z7336 u99 99),(R Z649 u109 109)⟩,⟨Z1744,(R (R Z5181 u20 20) u84 84),Z1744,Z1744⟩,⟨Z2680,(R Z5665 u106 106),Z2680,Z2680⟩,⟨Z3615,Z6428,Z3615,Z3615⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4795 u90 90) u117 117),(R Z7705 u99 99),(R (R Z912 u84 84) u90 90)⟩,⟨Z1931,Z5302,Z1931,Z1931⟩,⟨(R u57 Z2946 57),(R (R Z5784 u106 106) u117 117),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3862,(R Z6636 u99 99),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,Z6654,(R u1 Z6 1)⟩,⟨Z917,(R Z4812 u91 91),Z7724,Z917⟩,⟨(R Z1950 u46 46),(R (R Z5313 u90 90) u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2951 121),(R (R Z5791 u107 107) u109 109),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4139 u20 20) u84 84),Z6857,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1229 u84 84),(R (R Z5012 u106 106) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 Z2195 44),(R Z5426 u91 91),(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨(R u126 Z3205 126),Z5987,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z452,(R Z4322 u91 91),Z7041,Z452⟩,⟨Z1566,(R (R Z5110 u20 20) u84 84),Z1566,Z1566⟩,⟨(R u44 (R u16 Z2472 16) 44),Z5531,(R u44 (R u16 Z2472 16) 44),(R u44 (R u16 Z2472 16) 44)⟩,⟨Z3425,Z6180,Z3425,Z3425⟩⟩,⟨⟨(R u16 Z654 16),(R Z4596 u107 107),(R Z7346 u99 99),(R u16 Z654 16)⟩,⟨(R Z1759 u106 106),(R (R (R Z5188 u20 20) u84 84) u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2700,(R (R Z5672 u107 107) u109 109),Z2700,Z2700⟩,⟨Z3633,Z6444,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3982,Z6732,(R u65 Z26 65)⟩,⟨(R Z1049 u23 23),(R Z4874 u107 107),(R Z7769 u99 99),(R Z1049 u23 23)⟩,⟨Z1975,(R (R Z5354 u90 90) u107 107),Z1975,Z1975⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z5821 u109 109),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z291,(R (R Z4182 u20 20) u84 84),Z6889,Z291⟩,⟨(R Z1312 u28 28),(R Z5053 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u44 Z2251 44),(R (R Z5444 u91 91) u106 106),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R Z3259 u119 119),Z6022,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z4383 u106 106),Z7113,(R (R Z514 u3 3) u15 15)⟩,⟨(R Z1604 u91 91),(R (R (R Z5128 u20 20) u84 84) u106 106),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u121 Z2541 121),(R Z5565 u109 109),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3488,Z6240,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z745 71),Z4654,Z7541,(R u71 Z745 71)⟩,⟨Z1821,(R Z5215 u91 91),Z1821,Z1821⟩,⟨Z2772,(R Z5704 u117 117),Z2772,Z2772⟩,⟨Z3691,Z6500,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4051 u20 20) u84 84),Z6794,(R u1 Z42 1)⟩,⟨(R Z1100 u30 30),(R (R Z4919 u20 20) u84 84),Z7846,(R Z1100 u30 30)⟩,⟨(R (R Z2024 u99 99) u119 119),(R (R (R Z5378 u90 90) u106 106) u117 117),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R u121 Z3046 121),(R Z5859 u117 117),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4216 u106 106),(R Z6922 u28 28),(R u71 Z327 71)⟩,⟨Z1458,(R (R Z5072 u20 20) u84 84),Z1458,Z1458⟩,⟨Z2308,(R (R Z5472 u91 91) u106 106),Z2308,Z2308⟩,⟨Z3322,Z6072,Z3322,Z3322⟩⟩,⟨⟨(R u16 Z557 16),Z4447,Z7207,(R u16 Z557 16)⟩,⟨Z1659,(R (R (R (R Z5149 u20 20) u84 84) u106 106) u109 109),Z1659,Z1659⟩,⟨Z2607,(R (R Z5613 u106 106) u117 117),Z2607,Z2607⟩,⟨Z3531,Z6358,Z3531,Z3531⟩⟩,⟨⟨Z811,Z4732,(R Z7598 u99 99),Z811⟩,⟨Z1837,(R Z5258 u106 106),Z1837,Z1837⟩,⟨(R u56 (R u55 Z2827 55) 56),Z5741,(R u56 (R u55 Z2827 55) 56),(R u56 (R u55 Z2827 55) 56)⟩,⟨Z3754,(R Z6538 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4107 u117 117),Z6830,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1125,(R Z4965 u91 91),Z1125,Z1125⟩,⟨Z2078,(R Z5401 u90 90),Z2078,Z2078⟩,⟨(R u62 (R u57 Z3129 57) 62),Z5930,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4263 u90 90),(R Z6985 u99 99),(R u1 Z392 1)⟩,⟨Z1495,(R (R (R Z5090 u20 20) u84 84) u91 91),Z1495,Z1495⟩,⟨Z2422,(R (R Z5495 u91 91) u117 117),Z2422,Z2422⟩,⟨Z3375,Z6128,Z3375,Z3375⟩⟩,⟨⟨Z606,(R Z4540 u117 117),(R Z7273 u99 99),Z606⟩,⟨Z1718,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1718,Z1718⟩,⟨(R Z2661 u119 119),(R Z5639 u117 117),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3579,Z6394,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4762 u20 20) u84 84),(R Z7668 u99 99),(R u65 Z856 65)⟩,⟨Z1895,(R Z5283 u107 107),Z1895,Z1895⟩,⟨(R u56 Z2897 56),(R (R (R Z5764 u106 106) u109 109) u117 117),(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨Z3828,Z6594,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,Z6668,(R u1 Z14 1)⟩,⟨(R (R Z943 u3 3) u23 23),(R Z4839 u106 106),(R Z7738 u28 28),(R (R Z943 u3 3) u23 23)⟩,⟨Z1955,(R (R (R Z5319 u90 90) u91 91) u109 109),Z1955,Z1955⟩,⟨(R u121 Z2955 121),(R Z5796 u107 107),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4147 u20 20) u84 84),(R Z6863 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5019 u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2202,(R Z5431 u91 91),Z2202,Z2202⟩,⟨(R u126 Z3209 126),Z5996,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z460,(R (R Z4336 u91 91) u107 107),Z7054,Z460⟩,⟨(R (R Z1579 u15 15) u23 23),(R (R Z5115 u20 20) u84 84),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R (R Z2503 u80 80) u108 108),Z5541,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3441,Z6192,Z3441,Z3441⟩⟩,⟨⟨Z684,(R Z4619 u107 107),(R Z7370 u99 99),Z684⟩,⟨(R Z1763 u106 106),(R Z5197 u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z5683 u109 109) u117 117),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3644,Z6460,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3995,Z6743,(R u65 Z30 65)⟩,⟨Z1070,(R (R Z4904 u20 20) u84 84),(R Z7780 u99 99),Z1070⟩,⟨(R u7 Z1984 7),(R Z5362 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,(R (R Z5828 u109 109) u117 117),Z3018,Z3018⟩⟩,⟨⟨Z295,(R (R Z4187 u20 20) u84 84),Z6893,Z295⟩,⟨Z1358,(R (R Z5059 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u44 Z2255 44),(R (R Z5454 u91 91) u106 106),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u126 Z3291 126),Z6031,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4407 u117 117),(R Z7138 u99 99),(R Z540 u91 91)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5134 u20 20) u84 84) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R Z5583 u117 117),Z2560,Z2560⟩,⟨Z3498,Z6252,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z751 71),Z4666,(R Z7568 u28 28),(R u71 Z751 71)⟩,⟨Z1825,(R Z5231 u117 117),Z1825,Z1825⟩,⟨(R u62 Z2781 62),(R Z5715 u106 106),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3713,(R Z6506 u99 99),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4060 u90 90),(R Z6799 u99 99),(R u65 Z62 65)⟩,⟨Z1105,Z4935,Z1105,Z1105⟩,⟨(R u56 Z2042 56),(R (R Z5383 u90 90) u107 107),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z3093 u28 28) u64 64),Z5868,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4223 u109 109),Z6926,(R u71 Z331 71)⟩,⟨(R Z1469 u30 30),(R (R (R Z5077 u20 20) u84 84) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2318 u46 46),(R (R Z5479 u91 91) u107 107),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3331,Z6082,Z3331,Z3331⟩⟩,⟨⟨Z574,(R Z4478 u107 107),Z7222,Z574⟩,⟨(R u1 Z1674 1),(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2612,(R Z5618 u107 107),Z2612,Z2612⟩,⟨Z3547,(R Z6364 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z825 1),(R Z4742 u107 107),(R Z7613 u99 99),(R u1 Z825 1)⟩,⟨Z1860,Z5266,Z1860,Z1860⟩,⟨(R u56 (R u55 Z2833 55) 56),(R Z5748 u117 117),(R u56 (R u55 Z2833 55) 56),(R u56 (R u55 Z2833 55) 56)⟩,⟨Z3776,(R Z6549 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z4120,Z6834,(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u71 Z1158 71),(R Z4975 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2082 u120 120),(R Z5407 u90 90),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z5956,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4276 u90 90) u106 106),(R Z6996 u28 28),(R u65 Z415 65)⟩,⟨Z1499,(R (R (R (R Z5094 u20 20) u84 84) u91 91) u109 109),Z1499,Z1499⟩,⟨Z2435,(R (R Z5504 u91 91) u117 117),Z2435,Z2435⟩,⟨Z3382,Z6140,Z3382,Z3382⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z4556 u106 106) u107 107),(R Z7313 u99 99),(R Z623 u15 15)⟩,⟨Z1729,(R (R Z5172 u20 20) u84 84),Z1729,Z1729⟩,⟨(R (R Z2665 u99 99) u119 119),(R Z5648 u117 117),(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,⟨Z3595,(R Z6410 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z881,(R (R Z4767 u20 20) u84 84),(R Z7689 u28 28),Z881⟩,⟨(R Z1920 u117 117),(R (R Z5288 u109 109) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2939 57),(R (R Z5770 u106 106) u117 117),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3835,Z6610,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3882,Z6714,(R (R u1 Z18 1) u3 3)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4861 u106 106),(R Z7745 u28 28),(R (R Z967 u84 84) u91 91)⟩,⟨Z1962,(R Z5340 u90 90),Z1962,Z1962⟩,⟨(R u121 Z2959 121),(R Z5801 u107 107),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z268 u8 8),(R (R (R Z4158 u20 20) u84 84) u109 109),Z6872,(R Z268 u8 8)⟩,⟨(R u57 Z1242 57),(R Z5027 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2243 44),(R (R Z5435 u91 91) u109 109),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u55 Z3229 55),(R Z6004 u99 99),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4342 u91 91),Z7059,(R Z488 u106 106)⟩,⟨Z1588,(R (R (R Z5119 u20 20) u84 84) u109 109),Z1588,Z1588⟩,⟨Z2507,(R (R Z5551 u107 107) u109 109),Z2507,Z2507⟩,⟨Z3451,Z6202,Z3451,Z3451⟩⟩,⟨⟨Z696,(R Z4624 u109 109),(R Z7491 u28 28),Z696⟩,⟨(R Z1787 u3 3),(R Z5202 u90 90),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u55 Z2722 55),(R Z5689 u117 117),(R u55 Z2722 55),(R u55 Z2722 55)⟩,⟨Z3651,(R Z6468 u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4012 u106 106),Z6756,(R u65 Z34 65)⟩,⟨(R Z1075 u117 117),(R (R Z4910 u20 20) u84 84),(R Z7798 u99 99),(R Z1075 u117 117)⟩,⟨(R u7 Z1992 7),(R (R Z5369 u90 90) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),(R Z5837 u109 109),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4195 u91 91),Z6898,(R u71 Z318 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5063 u20 20) u84 84) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2259 44),(R (R Z5460 u91 91) u117 117),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u126 Z3303 126),Z6046,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4420,Z7147,(R (R Z545 u91 91) u107 107)⟩,⟨Z1643,(R (R (R Z5140 u20 20) u84 84) u109 109),Z1643,Z1643⟩,⟨Z2585,(R Z5594 u117 117),Z2585,Z2585⟩,⟨Z3505,(R Z6268 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u16 Z774 16),(R Z4679 u117 117),Z7583,(R u16 Z774 16)⟩,⟨(R u44 Z1829 44),(R Z5243 u117 117),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u62 Z2789 62),(R (R Z5721 u107 107) u117 117),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3729,Z6512,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4083 u106 106),Z6810,(R u65 Z66 65)⟩,⟨Z1112,(R Z4950 u90 90),Z1112,Z1112⟩,⟨Z2057,(R (R Z5389 u90 90) u107 107),Z2057,Z2057⟩,⟨Z3115,Z5890,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z363 71),Z4236,(R Z6961 u28 28),(R u71 Z363 71)⟩,⟨Z1474,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1474,Z1474⟩,⟨(R u126 Z2388 126),(R (R Z5483 u91 91) u109 109),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3351,Z6104,Z3351,Z3351⟩⟩,⟨⟨(R Z593 u80 80),(R Z4500 u117 117),(R Z7249 u28 28),(R Z593 u80 80)⟩,⟨(R u65 Z1692 65),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u55 Z2620 55),(R Z5625 u109 109),(R u55 Z2620 55),(R u55 Z2620 55)⟩,⟨Z3564,(R Z6374 u99 99),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4751 u20 20) u84 84),Z7625,(R u65 Z840 65)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5270 u106 106),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u55 Z2842 55),(R (R Z5754 u106 106) u107 107),(R u55 Z2842 55),(R u55 Z2842 55)⟩,⟨Z3783,(R Z6560 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z6840 u28 28),(R Z188 u84 84)⟩,⟨(R u71 Z1169 71),Z4986,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2100 57),(R Z5418 u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3197 126),Z5964,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4286 u90 90),(R Z7009 u99 99),(R u65 Z424 65)⟩,⟨(R u126 Z1541 126),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2450 u107 107) u109 109),(R Z5511 u106 106),(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3388,Z6150,Z3388,Z3388⟩⟩,⟨⟨Z637,(R (R Z4575 u106 106) u117 117),Z7327,Z637⟩,⟨Z1738,(R (R Z5177 u20 20) u84 84),Z1738,Z1738⟩,⟨(R u56 Z2672 56),Z5661,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3611,Z6420,Z3611,Z3611⟩⟩,⟨⟨Z897,(R (R Z4789 u90 90) u106 106),(R Z7698 u99 99),Z897⟩,⟨Z1924,Z5296,Z1924,Z1924⟩,⟨(R u57 Z2943 57),(R Z5778 u106 106),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3859,Z6624,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3974,Z6720,(R u65 Z22 65)⟩,⟨Z1032,(R Z4867 u106 106),(R (R Z7752 u28 28) u99 99),Z1032⟩,⟨Z1969,(R (R Z5348 u90 90) u117 117),Z1969,Z1969⟩,⟨(R u121 Z2963 121),(R (R Z5812 u107 107) u117 117),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z285,(R (R Z4171 u20 20) u84 84),Z6884,Z285⟩,⟨(R u121 Z1280 121),(R Z5035 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2247 44),(R (R Z5439 u91 91) u117 117),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3244,Z6011,Z3244,Z3244⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4367 u91 91),Z7090,(R (R Z492 u90 90) u106 106)⟩,⟨(R Z1600 u91 91),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u57 Z2518 57),(R Z5559 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3469,Z6215,Z3469,Z3469⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z4636 u109 109) u117 117),(R Z7515 u99 99),(R Z702 u80 80)⟩,⟨(R Z1791 u3 3),(R Z5208 u91 91),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u55 Z2732 55),Z5696,(R u55 Z2732 55),(R u55 Z2732 55)⟩,⟨Z3675,Z6488,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4030,Z6762,(R u1 Z38 1)⟩,⟨Z1082,(R (R Z4914 u20 20) u84 84),Z7809,Z1082⟩,⟨(R u55 (R u7 Z1997 7) 55),(R (R (R Z5374 u90 90) u106 106) u109 109),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u57 Z3032 57),(R Z5848 u117 117),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4206,Z6912,(R u71 Z322 71)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R Z5067 u20 20) u84 84),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u44 Z2264 44),(R (R Z5466 u91 91) u106 106),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3318,Z6058,Z3318,Z3318⟩⟩,⟨⟨(R u44 Z550 44),(R Z4434 u107 107),Z7164,(R u44 Z550 44)⟩,⟨(R Z1655 u80 80),(R (R (R Z5144 u20 20) u84 84) u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2596,Z5607,Z2596,Z2596⟩,⟨Z3521,Z6276,Z3521,Z3521⟩⟩,⟨⟨(R u16 (R Z781 u15 15) 16),Z4707,(R Z7591 u28 28),(R u16 (R Z781 u15 15) 16)⟩,⟨(R u44 Z1833 44),(R Z5248 u106 106),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u126 Z2816 126),(R Z5731 u109 109),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3738,Z6516,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4091 u109 109),Z6818,(R u65 Z70 65)⟩,⟨Z1119,(R (R Z4956 u91 91) u106 106),Z1119,Z1119⟩,⟨Z2069,(R (R (R Z5393 u90 90) u109 109) u117 117),Z2069,Z2069⟩,⟨(R Z3121 u108 108),Z5910,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u71 Z370 71),Z4251,Z6973,(R u71 Z370 71)⟩,⟨Z1484,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1484,Z1484⟩,⟨Z2402,(R Z5489 u91 91),Z2402,Z2402⟩,⟨Z3357,Z6118,Z3357,Z3357⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4524 u109 109),(R Z7265 u99 99),(R (R Z597 u80 80) u108 108)⟩,⟨(R u65 Z1704 65),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u55 Z2630 55),(R Z5631 u109 109),(R u55 Z2630 55),(R u55 Z2630 55)⟩,⟨Z3570,Z6382,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4757 u20 20) u84 84),(R Z7646 u28 28),(R u65 Z849 65)⟩,⟨Z1879,(R Z5276 u106 106),Z1879,Z1879⟩,⟨(R u56 (R u55 Z2884 55) 56),(R (R Z5759 u106 106) u107 107),(R u56 (R u55 Z2884 55) 56),(R u56 (R u55 Z2884 55) 56)⟩,⟨Z3806,(R Z6576 u99 99),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R (R Z4132 u20 20) u84 84) u91 91),Z6848,(R Z192 u84 84)⟩,⟨(R u56 Z1197 56),(R Z4992 u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2145,(R (R Z5422 u91 91) u107 107),Z2145,Z2145⟩,⟨(R u126 Z3201 126),Z5976,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4310 u90 90),(R Z7017 u99 99),(R u65 Z431 65)⟩,⟨Z1553,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1553,Z1553⟩,⟨Z2454,Z5516,Z2454,Z2454⟩,⟨Z3415,Z6162,Z3415,Z3415⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4590 u107 107) u109 109),Z7337,(R Z650 u109 109)⟩,⟨Z1750,(R (R Z5182 u20 20) u84 84),Z1750,Z1750⟩,⟨(R u56 Z2683 56),(R Z5666 u106 106),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3617,Z6430,Z3617,Z3617⟩⟩,⟨⟨(R Z913 u84 84),(R Z4797 u90 90),Z7707,(R Z913 u84 84)⟩,⟨Z1937,(R Z5303 u117 117),Z1937,Z1937⟩,⟨(R u57 Z2947 57),(R (R Z5785 u106 106) u117 117),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3864,(R Z6644 u99 99),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,Z6656,(R u1 Z7 1)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z4813,Z7725,(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1951,(R (R Z5315 u90 90) u91 91),Z1951,Z1951⟩,⟨(R u121 Z2952 121),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4140 u20 20) u84 84),Z6858,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5013 u106 106) u109 109),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u44 Z2196 44),(R (R Z5427 u91 91) u117 117),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u126 Z3206 126),Z5988,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z453,(R (R Z4332 u91 91) u106 106),(R Z7043 u28 28),Z453⟩,⟨(R (R Z1574 u15 15) u23 23),(R (R (R Z5111 u20 20) u84 84) u117 117),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2482,(R Z5534 u109 109),Z2482,Z2482⟩,⟨Z3427,Z6184,Z3427,Z3427⟩⟩,⟨⟨(R u16 Z663 16),(R Z4603 u107 107),(R Z7357 u28 28),(R u16 Z663 16)⟩,⟨(R Z1760 u106 106),(R (R (R Z5189 u20 20) u84 84) u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2706,(R Z5673 u107 107),Z2706,Z2706⟩,⟨Z3635,Z6450,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3983,(R Z6738 u28 28),(R u65 Z27 65)⟩,⟨Z1051,(R Z4875 u107 107),Z7771,Z1051⟩,⟨Z1976,(R (R Z5355 u90 90) u109 109),Z1976,Z1976⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z5822 u109 109),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z292,(R (R Z4183 u20 20) u84 84),Z6890,Z292⟩,⟨(R (R Z1314 u28 28) u30 30),Z5056,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u44 Z2252 44),(R (R Z5445 u91 91) u107 107),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3260,Z6024,Z3260,Z3260⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z4387 u107 107),(R Z7121 u99 99),(R (R Z515 u3 3) u15 15)⟩,⟨(R Z1605 u91 91),(R (R (R Z5129 u20 20) u84 84) u107 107),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u121 Z2542 121),Z5571,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3489,Z6244,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z746 71),(R Z4658 u117 117),Z7544,(R u71 Z746 71)⟩,⟨Z1822,(R (R Z5218 u91 91) u117 117),Z1822,Z1822⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z5708 u106 106) u107 107),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3696,Z6502,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4052 u20 20) u84 84),Z6795,(R u1 Z43 1)⟩,⟨(R Z1101 u30 30),Z4924,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2030,(R (R Z5380 u90 90) u106 106),Z2030,Z2030⟩,⟨(R u121 Z3055 121),Z5862,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4218 u107 107),Z6923,(R u71 Z328 71)⟩,⟨Z1459,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z1459,Z1459⟩,⟨Z2310,(R (R Z5474 u91 91) u107 107),Z2310,Z2310⟩,⟨Z3323,(R Z6074 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u44 (R u16 Z559 16) 44),(R Z4455 u117 117),(R Z7208 u99 99),(R u44 (R u16 Z559 16) 44)⟩,⟨(R u1 Z1663 1),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,(R Z5615 u106 106),Z2608,Z2608⟩,⟨Z3534,Z6359,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4733 u20 20) u84 84),Z7600,(R u1 Z814 1)⟩,⟨(R u44 Z1838 44),Z5261,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u56 (R u55 Z2828 55) 56),Z5742,(R u56 (R u55 Z2828 55) 56),(R u56 (R u55 Z2828 55) 56)⟩,⟨Z3756,(R (R Z6542 u28 28) u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,(R Z4108 u117 117),Z6831,Z141⟩,⟨Z1126,Z4966,Z1126,Z1126⟩,⟨(R Z2079 u120 120),(R Z5402 u90 90),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z5934,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4266 u90 90),Z6987,(R u1 Z396 1)⟩,⟨Z1496,(R (R (R Z5091 u20 20) u84 84) u91 91),Z1496,Z1496⟩,⟨(R Z2425 u15 15),(R Z5498 u91 91),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3376,(R Z6130 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z609,Z4551,(R Z7276 u99 99),Z609⟩,⟨Z1723,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z1723,Z1723⟩,⟨(R (R Z2662 u99 99) u119 119),Z5642,(R (R Z2662 u99 99) u119 119),(R (R Z2662 u99 99) u119 119)⟩,⟨Z3589,Z6404,Z3589,Z3589⟩⟩,⟨⟨Z859,(R (R Z4763 u20 20) u84 84),(R Z7671 u99 99),Z859⟩,⟨Z1897,(R Z5284 u107 107),Z1897,Z1897⟩,⟨(R (R u56 Z2904 56) u64 64),(R (R Z5766 u106 106) u109 109),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,⟨Z3829,Z6596,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,Z6680,(R u1 Z15 1)⟩,⟨Z956,(R Z4840 u107 107),(R (R Z7741 u28 28) u99 99),Z956⟩,⟨Z1957,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1957,Z1957⟩,⟨(R u121 Z2956 121),(R Z5797 u107 107),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z6864 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5020 u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2204,(R Z5432 u91 91),Z2204,Z2204⟩,⟨(R u126 Z3210 126),Z5998,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z462,(R (R Z4338 u91 91) u109 109),Z7055,Z462⟩,⟨Z1581,(R (R Z5116 u20 20) u84 84),Z1581,Z1581⟩,⟨(R Z2504 u80 80),(R (R Z5543 u106 106) u109 109),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3443,(R Z6194 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z686,(R Z4620 u107 107),(R Z7377 u99 99),Z686⟩,⟨(R Z1764 u106 106),(R (R Z5198 u90 90) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2716 u84 84),(R Z5685 u109 109),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3645,Z6462,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3999,Z6750,(R u65 Z31 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z4905 u20 20) u84 84) u90 90),Z7788,(R Z1072 u117 117)⟩,⟨(R u7 Z1986 7),(R (R Z5363 u90 90) u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3019 57),(R Z5831 u109 109),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z296,(R (R Z4188 u20 20) u84 84),(R Z6894 u99 99),Z296⟩,⟨Z1359,(R (R Z5060 u20 20) u84 84),Z1359,Z1359⟩,⟨(R u44 Z2256 44),(R (R Z5455 u91 91) u107 107),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u126 Z3293 126),Z6032,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4408 u117 117),Z7140,(R Z541 u107 107)⟩,⟨Z1633,(R (R Z5136 u20 20) u84 84),Z1633,Z1633⟩,⟨Z2576,Z5586,Z2576,Z2576⟩,⟨Z3500,(R Z6256 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z754 u80 80),Z4667,Z7573,(R Z754 u80 80)⟩,⟨(R u44 Z1826 44),Z5235,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z5716 u106 106),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3715,(R Z6508 u99 99),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4063 u91 91),Z6800,(R u65 Z63 65)⟩,⟨Z1106,Z4936,Z1106,Z1106⟩,⟨(R u56 Z2044 56),(R (R Z5384 u90 90) u107 107),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3102,(R Z5871 u117 117),Z3102,Z3102⟩⟩,⟨⟨(R u71 Z332 71),Z4227,Z6927,(R u71 Z332 71)⟩,⟨(R Z1470 u30 30),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2319 u46 46),(R (R Z5480 u91 91) u107 107),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3335,Z6084,Z3335,Z3335⟩⟩,⟨⟨Z575,Z4486,(R Z7241 u99 99),Z575⟩,⟨(R u1 Z1675 1),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,(R Z5619 u107 107),Z2613,Z2613⟩,⟨Z3548,Z6368,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z827 1),Z4745,(R Z7616 u99 99),(R u1 Z827 1)⟩,⟨Z1863,Z5267,Z1863,Z1863⟩,⟨(R u55 Z2836 55),(R Z5749 u117 117),(R u55 Z2836 55),(R u55 Z2836 55)⟩,⟨Z3778,(R Z6550 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R (R Z4122 u20 20) u84 84),Z6836,(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u71 Z1161 71),Z4978,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),(R (R Z5413 u90 90) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z3181 62),Z5958,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4280 u90 90) u107 107),(R Z7002 u99 99),(R u65 Z418 65)⟩,⟨(R u126 Z1530 126),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2437,(R (R Z5505 u91 91) u117 117),Z2437,Z2437⟩,⟨Z3384,(R Z6144 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4559 u106 106) u109 109),Z7321,(R Z625 u15 15)⟩,⟨Z1734,(R (R Z5173 u20 20) u84 84),Z1734,Z1734⟩,⟨Z2666,(R Z5649 u117 117),Z2666,Z2666⟩,⟨Z3596,(R Z6412 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z882,Z4772,(R (R Z7690 u28 28) u99 99),Z882⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5290 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2940 57),(R Z5772 u106 106),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3837,Z6611,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,Z6715,(R u65 Z19 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4862 u106 106),(R Z7746 u28 28),(R (R Z968 u84 84) u91 91)⟩,⟨Z1963,(R (R Z5342 u90 90) u106 106),Z1963,Z1963⟩,⟨(R u121 Z2960 121),(R (R Z5803 u107 107) u117 117),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4162 u20 20) u84 84),Z6875,(R Z269 u8 8)⟩,⟨(R u57 Z1245 57),(R Z5028 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u44 Z2244 44),(R Z5436 u91 91),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3230,Z6006,Z3230,Z3230⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4343 u91 91),Z7060,(R (R Z489 u90 90) u106 106)⟩,⟨Z1589,(R (R Z5120 u20 20) u84 84),Z1589,Z1589⟩,⟨(R u57 Z2509 57),(R Z5552 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3454,Z6204,Z3454,Z3454⟩⟩,⟨⟨(R Z699 u80 80),(R Z4627 u109 109),Z7496,(R Z699 u80 80)⟩,⟨(R Z1788 u3 3),(R (R Z5204 u90 90) u117 117),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u55 Z2723 55),Z5691,(R u55 Z2723 55),(R u55 Z2723 55)⟩,⟨Z3663,Z6472,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,(R Z4014 u107 107),(R Z6757 u99 99),Z35⟩,⟨Z1076,(R (R (R Z4911 u20 20) u84 84) u106 106),(R Z7800 u99 99),Z1076⟩,⟨(R u55 (R u7 Z1993 7) 55),(R Z5371 u90 90),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u57 Z3029 57),Z5841,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4198,Z6899,(R u71 Z319 71)⟩,⟨Z1439,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1439,Z1439⟩,⟨(R u44 Z2260 44),(R Z5462 u91 91),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u126 Z3306 126),Z6048,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z546,Z4423,Z7150,Z546⟩,⟨Z1650,(R (R Z5141 u20 20) u84 84),Z1650,Z1650⟩,⟨Z2586,Z5597,Z2586,Z2586⟩,⟨Z3506,Z6269,Z3506,Z3506⟩⟩,⟨⟨(R u16 Z777 16),Z4691,(R Z7588 u28 28),(R u16 Z777 16)⟩,⟨Z1830,Z5245,Z1830,Z1830⟩,⟨(R u62 Z2790 62),(R Z5723 u107 107),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3733,Z6513,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4084 u106 106),(R Z6811 u99 99),(R u65 Z67 65)⟩,⟨Z1114,(R Z4952 u91 91),Z1114,Z1114⟩,⟨Z2058,(R (R Z5390 u90 90) u109 109),Z2058,Z2058⟩,⟨(R Z3118 u108 108),Z5898,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4238 u117 117),Z6965,(R u71 Z364 71)⟩,⟨Z1475,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1475,Z1475⟩,⟨(R u126 Z2390 126),(R (R (R Z5484 u91 91) u109 109) u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3352,Z6108,Z3352,Z3352⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4506,(R (R Z7250 u28 28) u99 99),(R (R Z594 u80 80) u108 108)⟩,⟨(R u65 Z1694 65),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R Z5626 u109 109),Z2623,Z2623⟩,⟨Z3566,(R Z6376 u99 99),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4752 u20 20) u84 84) u90 90),(R Z7636 u99 99),(R u65 Z843 65)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5272 u106 106),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u55 (R Z2851 u23 23) 55),(R (R Z5755 u106 106) u107 107),(R u55 (R Z2851 u23 23) 55),(R u55 (R Z2851 u23 23) 55)⟩,⟨Z3793,(R Z6562 u28 28),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z189,(R (R (R Z4128 u20 20) u84 84) u90 90),(R (R Z6841 u28 28) u99 99),Z189⟩,⟨(R u71 Z1172 71),(R Z4987 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2102 57),(R Z5419 u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3198 126),Z5966,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4288 u90 90),Z7011,(R u65 Z427 65)⟩,⟨(R u126 Z1542 126),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2451 u109 109),(R Z5512 u107 107),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3390,Z6151,Z3390,Z3390⟩⟩,⟨⟨Z646,(R (R Z4576 u106 106) u117 117),Z7329,Z646⟩,⟨Z1739,(R (R Z5178 u20 20) u84 84),Z1739,Z1739⟩,⟨(R u56 Z2677 56),(R (R Z5663 u106 106) u107 107),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3613,(R Z6422 u99 99),Z3613,Z3613⟩⟩,⟨⟨Z909,(R (R Z4790 u90 90) u107 107),Z7699,Z909⟩,⟨Z1925,Z5297,Z1925,Z1925⟩,⟨(R u57 Z2944 57),(R (R Z5779 u106 106) u117 117),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3860,(R Z6632 u99 99),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3976,(R Z6724 u99 99),(R u65 Z23 65)⟩,⟨(R Z1044 u23 23),(R Z4869 u107 107),(R Z7754 u28 28),(R Z1044 u23 23)⟩,⟨Z1971,(R Z5350 u90 90),Z1971,Z1971⟩,⟨(R u121 Z2964 121),(R (R Z5813 u107 107) u117 117),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z287,(R (R Z4172 u20 20) u84 84),Z6885,Z287⟩,⟨(R (R Z1282 u90 90) u91 91),Z5040,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u44 Z2248 44),(R Z5441 u91 91),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3247,Z6012,Z3247,Z3247⟩⟩,⟨⟨Z493,Z4371,(R Z7097 u28 28),Z493⟩,⟨(R Z1601 u91 91),(R (R Z5125 u20 20) u84 84),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u57 Z2524 57),(R Z5560 u109 109),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3470,Z6216,Z3470,Z3470⟩⟩,⟨⟨Z703,(R Z4644 u109 109),Z7517,Z703⟩,⟨Z1818,(R Z5211 u91 91),Z1818,Z1818⟩,⟨(R u55 Z2735 55),(R Z5698 u117 117),(R u55 Z2735 55),(R u55 Z2735 55)⟩,⟨Z3677,(R Z6493 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4042,Z6768,(R u1 Z39 1)⟩,⟨Z1083,(R (R Z4915 u20 20) u84 84),Z7810,Z1083⟩,⟨(R u71 Z2007 71),(R (R Z5375 u90 90) u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),Z5852,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4211,Z6918,(R u71 Z324 71)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5068 u20 20) u84 84),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2267 44),(R (R Z5467 u91 91) u106 106),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3319,Z6060,Z3319,Z3319⟩⟩,⟨⟨(R u16 Z551 16),(R Z4435 u107 107),Z7165,(R u16 Z551 16)⟩,⟨(R Z1656 u80 80),(R (R Z5146 u20 20) u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2598,(R (R Z5608 u106 106) u107 107),Z2598,Z2598⟩,⟨Z3524,Z6284,Z3524,Z3524⟩⟩,⟨⟨(R u16 (R (R Z782 u8 8) u15 15) 16),(R Z4716 u117 117),(R Z7592 u28 28),(R u16 (R (R Z782 u8 8) u15 15) 16)⟩,⟨Z1834,(R Z5249 u107 107),Z1834,Z1834⟩,⟨(R u126 Z2818 126),(R Z5734 u117 117),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3739,Z6524,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4092 u109 109),Z6821,(R u65 Z71 65)⟩,⟨Z1121,(R (R Z4957 u91 91) u107 107),Z1121,Z1121⟩,⟨Z2071,(R (R Z5395 u90 90) u109 109),Z2071,Z2071⟩,⟨(R Z3123 u108 108),(R Z5915 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z386 u80 80),Z4252,Z6976,(R Z386 u80 80)⟩,⟨Z1485,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1485,Z1485⟩,⟨Z2404,(R (R Z5490 u91 91) u117 117),Z2404,Z2404⟩,⟨Z3359,Z6120,Z3359,Z3359⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4528,Z7267,(R (R Z598 u80 80) u108 108)⟩,⟨(R Z1706 u99 99),(R (R (R Z5164 u20 20) u84 84) u107 107),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u55 Z2631 55),Z5633,(R u55 Z2631 55),(R u55 Z2631 55)⟩,⟨Z3572,Z6383,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4758 u20 20) u84 84) u106 106),Z7654,(R u65 Z851 65)⟩,⟨Z1885,(R (R Z5277 u107 107) u109 109),Z1885,Z1885⟩,⟨(R u56 (R u55 Z2885 55) 56),(R (R Z5760 u106 106) u107 107),(R u56 (R u55 Z2885 55) 56),(R u56 (R u55 Z2885 55) 56)⟩,⟨Z3823,Z6580,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4135 u20 20) u84 84),(R Z6849 u99 99),Z194⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5008 u117 117),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u44 Z2151 44),(R (R Z5423 u91 91) u109 109),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3202 126),Z5980,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z436,(R Z4311 u90 90),(R Z7019 u99 99),Z436⟩,⟨Z1554,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1554,Z1554⟩,⟨(R u44 Z2459 44),(R Z5517 u117 117),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3417,Z6164,Z3417,Z3417⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4592 u107 107) u109 109),Z7338,(R Z651 u109 109)⟩,⟨Z1751,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1751,Z1751⟩,⟨(R Z2690 u20 20),(R (R Z5668 u106 106) u117 117),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3619,Z6432,Z3619,Z3619⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4799 u91 91),(R Z7713 u99 99),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1945 u46 46),(R Z5308 u117 117),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2948 57),(R Z5788 u106 106),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3866,(R Z6646 u99 99),Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36383 ok36383)
