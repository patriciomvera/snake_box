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
private def s28342 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123154631229492) (lf 90117) (lf 90117)) (node (lf 837765199679471754) (lf 15435874394) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1008921229322190992) (lf 8486421118188385828936) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800671) (lf 936845487771353136) (lf 8523800671) (lf 8523800671))) (node (node (lf 42334217805837) (lf 8412417942723020161048) (lf 42334217805837) (lf 42334217805837)) (node (lf 16644571321) (lf 1116987273641639980) (lf 16644571321) (lf 16644571321)) (node (lf 139652943691934) (lf 123152416637012) (lf 139652943691934) (lf 139652943691934)) (node (lf 3375389) (lf 8191048000041778364428) (lf 3375389) (lf 3375389))) (node (node (lf 85772108734596) (lf 85767947206684) (lf 85772108734596) (lf 85772108734596)) (node (lf 6644392003) (lf 1144037459110920244) (lf 6644392003) (lf 6644392003)) (node (lf 136355080093924) (lf 1130485978969063432) (lf 136355080093924) (lf 136355080093924)) (node (lf 3211601) (lf 936849889374634032) (lf 3211601) (lf 3211601))) (node (node (lf 12819095707) (lf 12885426230) (lf 12819095707) (lf 12819095707)) (node (lf 58829979639883) (lf 136347495776310) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023651) (lf 1130514567211335702) (lf 2023651) (lf 2023651)) (lf 10469212171))) (node (node (node (lf 1597579) (lf 918836583665713163) (lf 1597579) (lf 1597579)) (node (lf 130304007577765) (lf 16643981418) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641470487) (lf 1117002666804461640) (lf 52232641470487) (lf 52232641470487)) (node (lf 17249018081) (lf 1130531062570352702) (lf 17249018081) (lf 17249018081))) (node (node (lf 1187979) (lf 1116976278525083672) (lf 1187979) (lf 1187979)) (node (lf 105015911211163) (lf 102258474139700) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181475939) (lf 1026943867054456918) (lf 7181475939) (lf 7181475939)) (node (lf 3309863) (lf 5682272796012252938260) (lf 3309863) (lf 3309863))) (node (node (lf 1677910037) (lf 85767679016988) (lf 1677910037) (lf 1677910037)) (node (lf 97926090784102505085681668) (lf 900825483422728246) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315742797) (lf 1130517864806744072) (lf 7315742797) (lf 7315742797)) (lf 3514795)) (node (node (lf 2885984291) (lf 126456320278586) (lf 2885984291) (lf 2885984291)) (node (lf 12249124497688531386436) (lf 102260621869114) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023543) (lf 1130525562596212762) (lf 2023543) (lf 2023543)) (lf 425995))) (node (node (node (lf 9463472261) (lf 1144019866924613643) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 1008900880973873196) (lf 1450033) (lf 1450033)) (node (lf 8120868889) (lf 1117004865827668044) (lf 8120868889) (lf 8120868889)) (node (lf 3383707) (lf 5460866824533992112136) (lf 3383707) (lf 3383707))) (node (node (lf 14027202705) (lf 1143997876692238360) (lf 14027202705) (lf 14027202705)) (node (lf 69823350956087) (lf 109958276907060) (lf 69823350956087) (lf 69823350956087)) (node (lf 107598678076773038304034852) (lf 1144040757645852762) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424565) (lf 1044936278552674324) (lf 3424565) (lf 3424565))) (node (node (lf 101165338640520) (lf 1035913683316555804) (lf 101165338640520) (lf 101165338640520)) (node (lf 15503794371) (lf 112156226453558) (lf 15503794371) (lf 15503794371)) (node (lf 843855) (lf 138001058463756) (lf 843855) (lf 843855)) (lf 3359091)) (node (node (lf 29140078338083) (lf 13422477384) (lf 29140078338083) (lf 29140078338083)) (node (lf 8707854107422429315212) (lf 9372062984415078187066) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1693419988264583272) (lf 1130496976098770982) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 15435874315))) (node (node (node (lf 110511187370117) (lf 7114244107) (lf 110511187370117) (lf 110511187370117)) (node (lf 12550824099) (lf 918828887621337132) (lf 12550824099) (lf 12550824099)) (node (lf 15101304989) (lf 1117004865827848268) (lf 15101304989) (lf 15101304989)) (node (lf 3260687) (lf 6272559594774731063308) (lf 3260687) (lf 3260687))) (node (node (lf 1220629) (lf 136349911810076) (lf 1220629) (lf 1220629)) (node (lf 1144019871287591070) (lf 139646433132596) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15504007335) (lf 1144040757645885542) (lf 15504007335) (lf 15504007335)) (node (lf 3375425) (lf 828759099465662500) (lf 3375425) (lf 3375425))) (node (node (lf 1946378261) (lf 136350985551916) (lf 1946378261) (lf 1946378261)) (node (lf 57729796874249) (lf 136347495612470) (lf 57729796874249) (lf 57729796874249)) (node (lf 974947) (lf 1130507970007253012) (lf 974947) (lf 974947)) (lf 3506557)) (node (node (lf 11678310562) (lf 737364) (lf 11678310562) (lf 11678310562)) (node (lf 53331750412361) (lf 105560230510656) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105595) (lf 1130507971483648042) (lf 2105595) (lf 2105595)) (lf 94567328825388)))) (node (node (node (node (lf 155659) (lf 102258474139659) (lf 155659) (lf 155659)) (node (lf 24741897609229) (lf 125359358771296) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 1008916274136907848) (lf 6107603027) (lf 6107603027)) (node (lf 14093884496544902398014) (lf 134703329247300) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 95118293082253) (lf 10201235480) (lf 95118293082253) (lf 95118293082253)) (node (lf 1531963) (lf 94565114265644) (lf 1531963) (lf 1531963)) (node (lf 6510338129) (lf 1117018059967332436) (lf 6510338129) (lf 6510338129)) (node (lf 3178785) (lf 7674584201973245181964) (lf 3178785) (lf 3178785))) (node (node (lf 1252047977019793426) (lf 7084387479601361141788) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 15235326147) (lf 136347495776308) (lf 15235326147) (lf 15235326147)) (node (lf 136355080077512) (lf 1130494775062216712) (lf 136355080077512) (lf 136355080077512)) (node (lf 3211609) (lf 936853188446388286) (lf 3211609) (lf 3211609))) (node (node (lf 14966841503) (lf 704566) (lf 14966841503) (lf 14966841503)) (node (lf 99740291233317385855918090) (lf 864793388808405050) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056403) (lf 1103472078994309146) (lf 2056403) (lf 2056403)) (lf 85765531074571))) (node (node (node (lf 873787397950750852) (lf 102261695397899) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 6936768500368374268044) (lf 918828887084269612) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167513) (lf 9150593976835685220424) (lf 5839167513) (lf 5839167513)) (node (lf 3162371) (lf 1103509465208782916) (lf 3162371) (lf 3162371))) (node (node (lf 1302667) (lf 900803494129762328) (lf 1302667) (lf 1302667)) (node (lf 9224227824150619963546) (lf 139646432886836) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7181459491) (lf 125351439925334) (lf 7181459491) (lf 7181459491)) (node (lf 3309867) (lf 6272586620770541846548) (lf 3309867) (lf 3309867))) (node (node (lf 1677893641) (lf 85769021194268) (lf 1677893641) (lf 1677893641)) (node (lf 112713432342723) (lf 105559156588598) (lf 112713432342723) (lf 112713432342723)) (node (lf 892973) (lf 666609718516678668) (lf 892973) (lf 892973)) (lf 3457381)) (node (node (lf 6644129827) (lf 112163071557696) (lf 6644129827) (lf 6644129827)) (node (lf 114912724082885) (lf 1008908577555529786) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147447) (lf 1130496975964553252) (lf 8121147447) (lf 8121147447)) (lf 12482723851))) (node (node (node (lf 10000375941) (lf 1008918476045942860) (lf 10000375941) (lf 10000375941)) (node (lf 106114751766673) (lf 837764095804915756) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120770585) (lf 112157300277324) (lf 8120770585) (lf 8120770585)) (node (lf 3260681) (lf 828752500516749320) (lf 3260681) (lf 3260681))) (node (node (lf 1812111379) (lf 10469408796) (lf 1812111379) (lf 1812111379)) (node (lf 1432213954964701238) (lf 1008918473160097844) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 9003074085041039229092) (lf 1026943867457142880) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359031) (lf 828759098526138390) (lf 3359031) (lf 3359031))) (node (node (lf 50031738724379) (lf 11543167020) (lf 50031738724379) (lf 50031738724379)) (node (lf 15436677314) (lf 1117004865827602486) (lf 15436677314) (lf 15436677314)) (node (lf 8523702351) (lf 1103496267310956556) (lf 8523702351) (lf 8523702351)) (lf 3408249)) (node (node (lf 10773348923200854310916) (lf 13422641224) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6376005711) (lf 918839882871832640) (lf 6376005711) (lf 6376005711)) (node (lf 1153058410315284664) (lf 138001058676774) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 16643981323))) (node (node (node (lf 109961364447364) (lf 7114276875) (lf 109961364447364) (lf 109961364447364)) (node (lf 1387172460461703188) (lf 9150503889449974857772) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 69825498701915) (lf 123151745466452) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227925) (lf 7231790286609372577804) (lf 3227925) (lf 3227925))) (node (node (lf 46732801155093) (lf 8412490002516081475612) (lf 46732801155093) (lf 46732801155093)) (node (lf 175926223028272) (lf 126450683002932) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047274597) (lf 137998105485324) (lf 7047274597) (lf 7047274597)) (node (lf 3178821) (lf 8560172045895129923620) (lf 3178821) (lf 3178821))) (node (node (lf 86322065875085) (lf 13422362676) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490495625) (lf 126450683035702) (lf 13490495625) (lf 13490495625)) (node (lf 1007699) (lf 1130525562193559572) (lf 1007699) (lf 1007699)) (lf 3408255)) (node (node (lf 58827831877675) (lf 868436) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510223433) (lf 105560230543424) (lf 6510223433) (lf 6510223433)) (node (lf 2105589) (lf 1103509463463952426) (lf 2105589) (lf 2105589)) (lf 94567328989228)))) (node (node (node (node (lf 548899) (lf 9328836662) (lf 548899) (lf 548899)) (node (lf 11068532857727317475340) (lf 139653010145376) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14161559698) (lf 1144024264971288648) (lf 14161559698) (lf 14161559698)) (node (lf 1153061709118619870) (lf 138003608961118) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 112711552835717) (lf 126454038577176) (lf 112711552835717) (lf 112711552835717)) (node (lf 32439015923739) (lf 9150593961442522431532) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564942032) (lf 136347495776340) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326241) (lf 8191120057635816423436) (lf 3326241) (lf 3326241))) (node (node (lf 86871620378770) (lf 9371783744745506291740) (lf 86871620378770) (lf 86871620378770)) (node (lf 14161633475) (lf 918836583665713206) (lf 14161633475) (lf 14161633475)) (node (lf 7181459531) (lf 1130500272620437512) (lf 7181459531) (lf 7181459531)) (node (lf 3391835) (lf 999913478834339920) (lf 3391835) (lf 3391835))) (node (node (lf 158333969596440) (lf 15435874358) (lf 158333969596440) (lf 158333969596440)) (node (lf 927853687049044106) (lf 9371810782835944980538) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1728691) (lf 1130500273828397082) (lf 1728691) (lf 1728691)) (lf 85767678558219))) (node (node (node (lf 2483101701) (lf 900825483422728203) (lf 2483101701) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 1026915279751774252) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8120885321) (lf 1035937872572366920) (lf 8120885321) (lf 8120885321)) (node (lf 3227907) (lf 1130525565817438282) (lf 3227907) (lf 3227907))) (node (node (lf 1695903) (lf 1026904284635758616) (lf 1695903) (lf 1695903)) (node (lf 12685107373) (lf 1008911876090232884) (lf 12685107373) (lf 12685107373)) (node (lf 15504007363) (lf 1144050653250650198) (lf 15504007363) (lf 15504007363)) (node (lf 3522861) (lf 828752501322055700) (lf 3522861) (lf 3522861))) (node (node (lf 84122774184073) (lf 1035913683047989276) (lf 84122774184073) (lf 84122774184073)) (node (lf 112713432342661) (lf 1144019866924613686) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676941) (lf 1130485979237498892) (lf 15906676941) (lf 15906676941)) (lf 3441003)) (node (node (lf 15235063971) (lf 123158187999296) (lf 15235063971) (lf 15235063971)) (node (lf 112713566560397) (lf 1026922976333479994) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798679) (lf 138001058660388) (lf 7986798679) (lf 7986798679)) (lf 13422911560))) (node (node (node (lf 13221666949) (lf 1144026463994478603) (lf 13221666949) (lf 13221666949)) (node (lf 864788446912544912) (lf 864785693569187884) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909840411) (lf 1144026463994593356) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 936849886690279432) (lf 3195149) (lf 3195149))) (node (node (lf 10403094675) (lf 112160655638556) (lf 10403094675) (lf 10403094675)) (node (lf 140200686117039) (lf 1144026463994478644) (lf 140200686117039) (lf 140200686117039)) (node (lf 1892455) (lf 9371981940512506298464) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 828753601236353050) (lf 3359035) (lf 3359035))) (node (node (lf 10404369013426299748362) (lf 112161729380396) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 5436416069) (lf 123151745450038) (lf 5436416069) (lf 5436416069)) (node (lf 860241) (lf 1130488178797658132) (lf 860241) (lf 860241)) (lf 3539321)) (node (node (lf 125355869642914) (lf 13690945612) (lf 125355869642914) (lf 125355869642914)) (node (lf 778319) (lf 1008911876090396736) (lf 778319) (lf 778319)) (node (lf 1040507) (lf 1103496269055787046) (lf 1040507) (lf 1040507)) (lf 94567328546860))) (node (node (node (lf 221195) (lf 123154631311456) (lf 221195) (lf 221195)) (node (lf 34638307680279) (lf 1008900880974118956) (lf 34638307680279) (lf 34638307680279)) (node (lf 12913288357932669026382) (lf 139646433149012) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3227927) (lf 8559955859918876213260) (lf 3227927) (lf 3227927))) (node (node (lf 83418980840614172431630340) (lf 85767544537116) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 141300197695665) (lf 123151745499188) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258185) (lf 138000521404464) (lf 7047258185) (lf 7047258185)) (node (lf 3195211) (lf 882806693175001126) (lf 3195211) (lf 3195211))) (node (node (lf 103914386137229) (lf 737332) (lf 103914386137229) (lf 103914386137229)) (node (lf 128107132035269) (lf 1026943867054456886) (lf 128107132035269) (lf 128107132035269)) (node (lf 679987) (lf 1130493676490096662) (lf 679987) (lf 679987)) (lf 10201686040)) (node (node (lf 10994736881380117200906) (lf 15033172054) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123709085573321) (lf 9371954901322555981888) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007277) (lf 101166881923120) (lf 2007277) (lf 2007277)) (lf 105557411659787)))) (node (node (node (node (lf 1335429) (lf 139646432886795) (lf 1335429) (lf 1335429)) (node (lf 130304007577771) (lf 139653278580836) (lf 130304007577771) (lf 130304007577771)) (node (lf 5704818709) (lf 1117002666804428872) (lf 5704818709) (lf 5704818709)) (node (lf 1148555360443547838) (lf 1130514569895690302) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 7527046280383705464964) (lf 83568521281560) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11585104749883086422042) (lf 1035922479409578028) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140752589668560) (lf 125351037190230) (lf 140752589668560) (lf 140752589668560)) (node (lf 3162407) (lf 936849886958714892) (lf 3162407) (lf 3162407))) (node (node (lf 10604437650) (lf 9371810766343270563868) (lf 10604437650) (lf 10604437650)) (node (lf 46734412161093) (lf 1026922976333217846) (lf 46734412161093) (lf 46734412161093)) (node (lf 109412288167125515646877738) (lf 1103489669972656136) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3539291)) (node (node (lf 158336117375000) (lf 105565599039546) (lf 158336117375000) (lf 158336117375000)) (node (lf 44535388921925) (lf 918836584605384762) (lf 44535388921925) (lf 44535388921925)) (node (lf 958549) (lf 909811794976522266) (lf 958549) (lf 958549)) (lf 85769020735499))) (node (node (node (lf 4630618117) (lf 105559156588555) (lf 4630618117) (lf 4630618117)) (node (lf 12819243183) (lf 837764092583657516) (lf 12819243183) (lf 12819243183)) (node (lf 8120967253) (lf 112155958083660) (lf 8120967253) (lf 8120967253)) (node (lf 3326211) (lf 1103509466014089296) (lf 3326211) (lf 3326211))) (node (node (lf 11879456909) (lf 1008889885857857560) (lf 11879456909) (lf 11879456909)) (node (lf 12684992669) (lf 918844280247222324) (lf 12684992669) (lf 12684992669)) (node (lf 57731139018789) (lf 1144037459110920282) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260721) (lf 828759098391920660) (lf 3260721) (lf 3260721))) (node (node (lf 828746454143238280) (lf 85769021243420) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 918844288368394372) (lf 109958276907062) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 876647) (lf 1130494775330652172) (lf 876647) (lf 876647)) (lf 3408241)) (node (node (lf 12013887651) (lf 136352327729216) (lf 12013887651) (lf 12013887651)) (node (lf 8707854109071898132676) (lf 1035930175990972474) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16712130791) (lf 1130514568150859812) (lf 16712130791) (lf 16712130791)) (lf 1138772))) (node (node (node (lf 145137145552900) (lf 126453166162004) (lf 145137145552900) (lf 145137145552900)) (node (lf 3691421747) (lf 900814489111822380) (lf 3691421747) (lf 3691421747)) (node (lf 12765696389844702937114) (lf 9150611993433217990732) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326221) (lf 5534689831825006821388) (lf 3326221) (lf 3326221))) (node (node (lf 12013723795) (lf 123155772080156) (lf 12013723795) (lf 12013723795)) (node (lf 864796144299262110) (lf 125351037141044) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7986798631) (lf 1117018059967381604) (lf 7986798631) (lf 7986798631)) (node (lf 3522875) (lf 936849887898239002) (lf 3522875) (lf 3522875))) (node (node (lf 837756402579759242) (lf 123156845821996) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4899512329) (lf 139646433132598) (lf 4899512329) (lf 4899512329)) (node (lf 7047094321) (lf 1103478675661520916) (lf 7047094321) (lf 7047094321)) (lf 3391869)) (node (node (lf 161631833481250) (lf 13691076684) (lf 161631833481250) (lf 161631833481250)) (node (lf 1695947) (lf 1144019866924777536) (lf 1695947) (lf 1695947)) (node (lf 2089211) (lf 1130531060959739942) (lf 2089211) (lf 2089211)) (lf 918828887084204043))) (node (node (node (lf 1269899) (lf 1144039658134208523) (lf 1269899) (lf 1269899)) (node (lf 11437512784544503578662) (lf 1144008871808499756) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123160269275294) (lf 136347495645268) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162395) (lf 7010456379322219577356) (lf 3162395) (lf 3162395))) (node (node (lf 702645114753925252) (lf 837755296490635292) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1153027620096901296) (lf 136347495645236) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 136904835916005) (lf 138003608412254) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375437) (lf 1044936279760633894) (lf 3375437) (lf 3375437))) (node (node (lf 990895282651873420) (lf 868404) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1663051) (lf 125351439925302) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 134702523662358) (lf 2007267) (lf 2007267)) (lf 837753097467133963)) (node (node (lf 6862972516324592599178) (lf 16643981398) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123709085524113) (lf 1035933474525855808) (lf 123709085524113) (lf 123709085524113)) (node (lf 1941693) (lf 909823889604427824) (lf 1941693) (lf 1941693)) (lf 9328820276))))) (node (node (node (node (node (lf 155653) (lf 9329000500) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 868442) (lf 1417261) (lf 1417261)) (node (lf 1008921229322158224) (lf 9150503904843137646664) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800639) (lf 1130525564072607792) (lf 8523800639) (lf 8523800639))) (node (node (lf 9887652997285959254020) (lf 9150287705672744402968) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 136352328261784) (lf 1144008871808516140) (lf 136352328261784) (lf 136352328261784)) (node (lf 1843297) (lf 1117015860944044116) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 8559982881516640485388) (lf 3440925) (lf 3440925))) (node (node (lf 1237015) (lf 85769020948508) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 125351439925300) (lf 1614019) (lf 1614019)) (node (lf 128108541542600) (lf 1130488177992351752) (lf 128108541542600) (lf 128108541542600)) (node (lf 3244369) (lf 1044936280431722544) (lf 3244369) (lf 3244369))) (node (node (lf 14966579355) (lf 13422362678) (lf 14966579355) (lf 14966579355)) (node (lf 58829979607107) (lf 139646433312822) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023635) (lf 1130517865746268182) (lf 2023635) (lf 2023635)) (lf 10470121500))) (node (node (node (lf 1335443) (lf 102260219002891) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 17046683754) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510272597) (lf 1144024264971337800) (lf 6510272597) (lf 6510272597)) (node (lf 17249018049) (lf 1130514570298343492) (lf 17249018049) (lf 17249018049))) (node (node (lf 1302673) (lf 83568655515672) (lf 1302673) (lf 1302673)) (node (lf 102816351084699) (lf 5771804724) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778806339) (lf 123152416637014) (lf 6778806339) (lf 6778806339)) (node (lf 3162411) (lf 6272568606372032331796) (lf 3162411) (lf 3162411))) (node (node (lf 1677910025) (lf 1008892084881096732) (lf 1677910025) (lf 1677910025)) (node (lf 97926681079912863791333380) (lf 918839882200645686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742765) (lf 1130525561388253192) (lf 7315742765) (lf 7315742765)) (lf 3375461)) (node (node (lf 2886000675) (lf 12483117114) (lf 2886000675) (lf 2886000675)) (node (lf 12249124497688531386380) (lf 1008908577555513402) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523817079) (lf 1103509462390210586) (lf 8523817079) (lf 8523817079)) (lf 1138740))) (node (node (node (lf 10000343173) (lf 1035937874786959432) (lf 10000343173) (lf 10000343173)) (node (lf 4362477613) (lf 94565113970732) (lf 4362477613) (lf 4362477613)) (node (lf 8120967241) (lf 1144026463994544204) (lf 8120967241) (lf 8120967241)) (node (lf 3178761) (lf 5534689829625983565832) (lf 3178761) (lf 3178761))) (node (node (lf 936845489248239752) (lf 1143997876692271128) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 69823216705591) (lf 1144024264971190324) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108474425509) (lf 136347495776346) (lf 128108474425509) (lf 128108474425509)) (node (lf 3473717) (lf 7674755343157132083220) (lf 3473717) (lf 3473717))) (node (node (lf 101165338624136) (lf 9371981903129110954012) (lf 101165338624136) (lf 101165338624136)) (node (lf 15503843529) (lf 1026932871938015286) (lf 15503843529) (lf 15503843529)) (node (lf 1040463) (lf 1130507969470382092) (lf 1040463) (lf 1040463)) (lf 3424627)) (node (node (lf 29140078338053) (lf 123158724870216) (lf 29140078338053) (lf 29140078338053)) (node (lf 8707854109071898083468) (lf 900825484228100160) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 141303956300009) (lf 1103478676869480486) (lf 141303956300009) (lf 141303956300009)) (lf 15436177510))) (node (node (node (lf 83572548509828) (lf 139646433148939) (lf 83572548509828) (lf 83572548509828)) (node (lf 12550824083) (lf 8265060173910305767468) (lf 12550824083) (lf 12550824083)) (node (lf 14832738461) (lf 1144026463994724428) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 6493920523659648335884) (lf 3293455) (lf 3293455))) (node (node (lf 29139004465171) (lf 7527046286976412385308) (lf 29139004465171) (lf 29139004465171)) (node (lf 1144019321196232862) (lf 6040502324) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 16577781927) (lf 9372063008604333998182) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 7231916400593078714404) (lf 3408193) (lf 3408193))) (node (node (lf 1946378253) (lf 139649520484396) (lf 1946378253) (lf 1946378253)) (node (lf 7047028745) (lf 139646433148982) (lf 7047028745) (lf 7047028745)) (node (lf 974931) (lf 1130514567077117972) (lf 974931) (lf 974931)) (lf 3539325)) (node (node (lf 126455515504802) (lf 15033172052) (lf 126455515504802) (lf 126455515504802)) (node (lf 53331750395977) (lf 1144019866924793920) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056429) (lf 1130514568553513002) (lf 2056429) (lf 2056429)) (lf 94564040146955)))) (node (node (node (node (lf 286731) (lf 105557411676171) (lf 286731) (lf 286731)) (node (lf 26941055082509) (lf 126458870415456) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 1026930672914825288) (lf 6107619411) (lf 6107619411)) (node (lf 141304358953151) (lf 138002266783818) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 112710479126669) (lf 10201251864) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638576115755) (lf 1116987273641672748) (lf 34638576115755) (lf 34638576115755)) (node (lf 794705) (lf 1144039658134208596) (lf 794705) (lf 794705)) (node (lf 3211553) (lf 828753600296828940) (lf 3211553) (lf 3211553))) (node (node (lf 1252047979033067543) (lf 7527109337371195686940) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1663171) (lf 139646433312820) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 1130496974085505032) (lf 7315742795) (lf 7315742795)) (node (lf 3227993) (lf 909834889216999492) (lf 3227993) (lf 3227993))) (node (node (lf 999903581552459926) (lf 737334) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 99740291233317385788735498) (lf 864793389076840506) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056371) (lf 1130493676758532122) (lf 2056371) (lf 2056371)) (lf 864776894657298443))) (node (node (node (lf 1089541) (lf 102263910383674) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486564) (lf 94563637559340) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510272585) (lf 9371954905720602493000) (lf 6510272585) (lf 6510272585)) (node (lf 3187075) (lf 1130531062973005892) (lf 3187075) (lf 3187075))) (node (node (lf 1433739) (lf 8265042148516679974936) (lf 1433739) (lf 1433739)) (node (lf 9224218816401005428890) (lf 900825483422728244) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15504023779) (lf 1144039658134208598) (lf 15504023779) (lf 15504023779)) (node (lf 3326251) (lf 7010456383720266088468) (lf 3326251) (lf 3326251))) (node (node (lf 204821) (lf 1116978477548601372) (lf 204821) (lf 204821)) (node (lf 125907571876035) (lf 1026926274868150326) (lf 125907571876035) (lf 125907571876035)) (node (lf 7315693645) (lf 1103463281961631756) (lf 7315693645) (lf 7315693645)) (lf 3506533)) (node (node (lf 11208532131) (lf 12885590080) (lf 11208532131) (lf 11208532131)) (node (lf 130306155323595) (lf 1116994970223034426) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523800679) (lf 1103478676735262756) (lf 8523800679) (lf 8523800679)) (lf 12483387450))) (node (node (node (lf 11074117765) (lf 1026932871938015243) (lf 11074117765) (lf 11074117765)) (node (lf 864788446912544912) (lf 7379562415175108132908) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12691900407449651839000) (lf 1117004865827684428) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3293449) (lf 828753600028393480) (lf 3293449) (lf 3293449))) (node (node (lf 5570207763) (lf 10469425180) (lf 5570207763) (lf 5570207763)) (node (lf 106115691405487) (lf 1026932871938015284) (lf 106115691405487) (lf 106115691405487)) (node (lf 9003056068993060733092) (lf 9150612004428334268512) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408183) (lf 882806692101259286) (lf 3408183) (lf 3408183))) (node (node (lf 10404224881745549475850) (lf 102266124582956) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 15436726472) (lf 1144026463994478646) (lf 15436726472) (lf 15436726472)) (node (lf 8523669583) (lf 1130525561656688652) (lf 8523669583) (lf 8523669583)) (lf 3424633)) (node (node (lf 125905692565667) (lf 136352864600136) (lf 125905692565667) (lf 125905692565667)) (node (lf 663631) (lf 9150503900445091135552) (lf 663631) (lf 663631)) (node (lf 1121531563521933496) (lf 1130507971215212582) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 16644137080))) (node (node (node (lf 109961364504713) (lf 9329000538) (lf 109961364504713) (lf 109961364504713)) (node (lf 11363716796102272647188) (lf 9371864818334892130348) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 69825498701911) (lf 125351037157460) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277077) (lf 7453151215494289850380) (lf 3277077) (lf 3277077))) (node (node (lf 46732801187861) (lf 774704904928591900) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691389105) (lf 7114244148) (lf 106115691389105) (lf 106115691389105)) (node (lf 8121032807) (lf 137998776573974) (lf 8121032807) (lf 8121032807)) (node (lf 3195205) (lf 828755801064947750) (lf 3195205) (lf 3195205))) (node (node (lf 103914386186389) (lf 13690830900) (lf 103914386186389) (lf 103914386186389)) (node (lf 15638077641) (lf 7114276918) (lf 15638077641) (lf 15638077641)) (node (lf 1007667) (lf 1103509461987557396) (lf 1007667) (lf 1007667)) (lf 3539327)) (node (node (lf 10994520700901422022666) (lf 16643981396) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 12396644407632502292552) (lf 1116998268757950528) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2105581) (lf 1130531061228175402) (lf 2105581) (lf 2105581)) (lf 1144008871808172043)))) (node (node (node (node (lf 9518817198302440800260) (lf 6040240139) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 11068532859376786243596) (lf 126459138850916) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5704933445) (lf 109957203279944) (lf 5704933445) (lf 5704933445)) (node (lf 1153061709118619838) (lf 134705745166440) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 112711552966797) (lf 10201415704) (lf 112711552966797) (lf 112711552966797)) (node (lf 11585104751532957909034) (lf 9371954890327439704108) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709958095056) (lf 139646433312852) (lf 123709958095056) (lf 123709958095056)) (node (lf 3195173) (lf 7453277316283856453644) (lf 3195173) (lf 3195173))) (node (node (lf 86871620378770) (lf 864776896402423836) (lf 86871620378770) (lf 86871620378770)) (node (lf 15235375299) (lf 102260219002934) (lf 15235375299) (lf 15235375299)) (node (lf 7181459499) (lf 134702523547656) (lf 7181459499) (lf 7181459499)) (node (lf 3440987) (lf 1044949475108126800) (lf 3440987) (lf 3440987))) (node (node (lf 158336117080088) (lf 868406) (lf 158336117080088) (lf 158336117080088)) (node (lf 113263389532298) (lf 900822185693216826) (lf 113263389532298) (lf 113263389532298)) (node (lf 9224480056518695862450) (lf 138001058578458) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 85767946993675))) (node (node (node (lf 4630585349) (lf 918839882200645643) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488437388) (lf 94565113954348) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839069209) (lf 9150620998433449492552) (lf 5839069209) (lf 5839069209)) (node (lf 3252619) (lf 1103509465611436106) (lf 3252619) (lf 3252619))) (node (node (lf 1695919) (lf 83569997938712) (lf 1695919) (lf 1695919)) (node (lf 12685107357) (lf 1026926274868150324) (lf 12685107357) (lf 12685107357)) (node (lf 15504007331) (lf 1026943867054456922) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 7231862348601457147924) (lf 3178801) (lf 3178801))) (node (node (lf 101715094462613) (lf 85769021210652) (lf 101715094462613) (lf 101715094462613)) (node (lf 125907571875973) (lf 918844280247222326) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676909) (lf 1130488178260787212) (lf 15906676909) (lf 15906676909)) (lf 3457387)) (node (node (lf 11476983971) (lf 125357211287616) (lf 11476983971) (lf 11476983971)) (node (lf 130306155323589) (lf 102261695660090) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986798647) (lf 1130507971080994852) (lf 7986798647) (lf 7986798647)) (lf 13690830859))) (node (node (node (lf 13221798021) (lf 5772050443) (lf 13221798021) (lf 13221798021)) (node (lf 105564995960976) (lf 9150449846254446313516) (lf 105564995960976) (lf 105564995960976)) (node (lf 50033349713947) (lf 1008918473831350348) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 7674728314962298044424) (lf 3244301) (lf 3244301))) (node (node (lf 12013707411) (lf 10469670940) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117023) (lf 5772050484) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047274595) (lf 1117015860944126048) (lf 7047274595) (lf 7047274595)) (node (lf 3391803) (lf 7453250302382673575962) (lf 3391803) (lf 3391803))) (node (node (lf 102815008792731) (lf 11543412780) (lf 102815008792731) (lf 102815008792731)) (node (lf 57729796874309) (lf 125351037141046) (lf 57729796874309) (lf 57729796874309)) (node (lf 860209) (lf 1103472078591655956) (lf 860209) (lf 860209)) (lf 3187075)) (node (node (lf 125355399856260) (lf 123158993305676) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027448523) (lf 1026926274868314176) (lf 14027448523) (lf 14027448523)) (node (lf 1007723) (lf 1130517866820010022) (lf 1007723) (lf 1007723)) (lf 94561624227851))) (node (node (node (lf 352267) (lf 1117015860944044043) (lf 352267) (lf 352267)) (node (lf 34638307581975) (lf 1035922479140995116) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202833862863) (lf 123151745499220) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277079) (lf 5682272791614206427148) (lf 3277079) (lf 3277079))) (node (node (lf 86321931657363) (lf 85767678754844) (lf 86321931657363) (lf 86321931657363)) (node (lf 9445602264933595545776) (lf 125351037190196) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500738633) (lf 16443179131) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244363) (lf 909828290939273254) (lf 3244363) (lf 3244363))) (node (node (lf 846763051944411276) (lf 15033172020) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 114912455598217) (lf 123152416636982) (lf 114912455598217) (lf 114912455598217)) (node (lf 111830139851395718072385586) (lf 1130494776001740822) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 774702701744422923)) (node (node (lf 102816082665643) (lf 15301640278) (lf 102816082665643) (lf 102816082665643)) (node (lf 123709085556937) (lf 1026926275271098432) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007261) (lf 1130507971886301232) (lf 2007261) (lf 2007261)) (lf 105562444922932)))) (node (node (node (node (lf 1597573) (lf 139647305891894) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 15435907174) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308434414017740820) (lf 1144024264971305032) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249067257) (lf 1130517868430622782) (lf 17249067257) (lf 17249067257))) (node (node (lf 7527046286980976582794) (lf 83568655499288) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105016045559987) (lf 1116987273641803820) (lf 105016045559987) (lf 105016045559987)) (node (lf 140752589652176) (lf 7114276950) (lf 140752589652176) (lf 140752589652176)) (node (lf 3211559) (lf 7453340366678639755276) (lf 3211559) (lf 3211559))) (node (node (lf 1253401) (lf 900805693018800156) (lf 1253401) (lf 1253401)) (node (lf 55530505183301) (lf 102261695397942) (lf 55530505183301) (lf 55530505183301)) (node (lf 1941613) (lf 1130511267736879112) (lf 1941613) (lf 1941613)) (lf 3211615)) (node (node (lf 1297089473536032792) (lf 12482936890) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 44535388921869) (lf 8486421110491804434490) (lf 44535388921869) (lf 44535388921869)) (node (lf 958517) (lf 909811795379175450) (lf 958517) (lf 958517)) (lf 1144000075715018763))) (node (node (node (lf 2483200005) (lf 1008911876090232843) (lf 2483200005) (lf 2483200005)) (node (lf 11745452199) (lf 918828887084285996) (lf 11745452199) (lf 11745452199)) (node (lf 6510256153) (lf 1008918473160163404) (lf 6510256153) (lf 6510256153)) (node (lf 3416479) (lf 1130531063778312272) (lf 3416479) (lf 3416479))) (node (node (lf 14026940557) (lf 1026904284635775000) (lf 14026940557) (lf 14026940557)) (node (lf 1564735) (lf 109956800512052) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280644) (lf 125351439925338) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309873) (lf 7453277320681902964756) (lf 3309873) (lf 3309873))) (node (node (lf 84122707067016) (lf 1144000075715526684) (lf 84122707067016) (lf 84122707067016)) (node (lf 1026930679425286276) (lf 1144024264971190326) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1040491) (lf 1130496974353940492) (lf 1040491) (lf 1040491)) (lf 3441009)) (node (node (lf 15235113123) (lf 139650862661696) (lf 15235113123) (lf 15235113123)) (node (lf 8117504253868195217548) (lf 9371981919621785370682) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114783975) (lf 1103496268921569316) (lf 17114783975) (lf 17114783975)) (lf 1138778))) (node (node (node (lf 1188989885655097348) (lf 7114227723) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 3959857203) (lf 900814489246040108) (lf 3959857203) (lf 3959857203)) (node (lf 12765696388194831515674) (lf 9371972922318135263308) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162383) (lf 5682263784414951669772) (lf 3162383) (lf 3162383))) (node (node (lf 14161207443) (lf 125354795368476) (lf 14161207443) (lf 14161207443)) (node (lf 1144019871287689390) (lf 126450682986548) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 15638257891) (lf 1144039658134257764) (lf 15638257891) (lf 15638257891)) (node (lf 3244351) (lf 828753601907441700) (lf 3244351) (lf 3244351))) (node (node (lf 837755303000948874) (lf 125355869110316) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 57729259970569) (lf 123151745466422) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657384043480219696) (lf 1130500273425743892) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 3416479)) (node (node (lf 161635054706722) (lf 136353133035596) (lf 161635054706722) (lf 161635054706722)) (node (lf 14966972619) (lf 105559156768832) (lf 14966972619) (lf 14966972619)) (node (lf 2056379) (lf 1103478677137915946) (lf 2056379) (lf 2056379)) (lf 94563637493771))) (node (node (node (lf 1400971) (lf 1144040758518464614) (lf 1400971) (lf 1400971)) (node (lf 11437512784544503578646) (lf 94564040491052) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 139653010940062) (lf 139646433181780) (lf 139653010940062) (lf 139653010940062)) (node (lf 3195163) (lf 7231817308207136849932) (lf 3195163) (lf 3195163))) (node (node (lf 85772108734610) (lf 864776894657511452) (lf 85772108734610) (lf 85772108734610)) (node (lf 1597507) (lf 139646433181748) (lf 1597507) (lf 1597507)) (node (lf 128108608659657) (lf 1130480481410842632) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457357) (lf 7453277332776530870314) (lf 3457357) (lf 3457357))) (node (node (lf 8117414155484147122316) (lf 16643981364) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 50032947060803) (lf 1144039658134208566) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007251) (lf 138001058545686) (lf 2007251) (lf 2007251)) (lf 864774695634010123)) (node (node (lf 783720904639398026) (lf 17046683734) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1008921229322191048) (lf 1116998268758081600) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1810621) (lf 1130514568956166192) (lf 1810621) (lf 1810621)) (lf 9328836660))))) (node (node (node (node (node (lf 286725) (lf 139646432870411) (lf 286725) (lf 286725)) (node (lf 26941055131685) (lf 16643981402) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229187940496) (lf 109956934828104) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 69826975096895) (lf 1103509463866605616) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 9887797112474035109892) (lf 10200973336) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16644513944) (lf 1008900880974168108) (lf 16644513944) (lf 16644513944)) (node (lf 6510338129) (lf 1035953265466703956) (lf 6510338129) (lf 6510338129)) (node (lf 3473693) (lf 7231862344203410636812) (lf 3473693) (lf 3473693))) (node (node (lf 47832447000599) (lf 1116978477548355612) (lf 47832447000599) (lf 47832447000599)) (node (lf 13624713411) (lf 1117018059967332404) (lf 13624713411) (lf 13624713411)) (node (lf 1117020816129425608) (lf 1103472077786349576) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3342673) (lf 7453340386469849055280) (lf 3342673) (lf 3342673))) (node (node (lf 12819095703) (lf 13690830902) (lf 12819095703) (lf 12819095703)) (node (lf 99739700883462732043010058) (lf 1144050653250650166) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023603) (lf 1130525562327777302) (lf 2023603) (lf 2023603)) (lf 85765396856843))) (node (node (node (lf 1597587) (lf 102260353220619) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 139654620758136) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167561) (lf 8486511190180933402696) (lf 5839167561) (lf 5839167561)) (node (lf 17248821441) (lf 1103496271069052996) (lf 17248821441) (lf 17248821441))) (node (node (lf 1433745) (lf 1143997876691976216) (lf 1433745) (lf 1433745)) (node (lf 9224227824150620029098) (lf 7113982004) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181492323) (lf 1117015860944044118) (lf 7181492323) (lf 7181492323)) (node (lf 3195179) (lf 828744804740546580) (lf 3195179) (lf 3195179))) (node (node (lf 204823) (lf 1026906483659014172) (lf 204823) (lf 204823)) (node (lf 97926681115941660810297348) (lf 105558753935414) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 893029) (lf 1103509461182251016) (lf 893029) (lf 893029)) (lf 3391845)) (node (node (lf 6644097059) (lf 136351925076026) (lf 6644097059) (lf 6644097059)) (node (lf 12249124496039062568972) (lf 1116994970223018042) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8121147495) (lf 1130531060154433562) (lf 8121147495) (lf 8121147495)) (lf 442379))) (node (node (node (lf 11074084997) (lf 1144024264971190283) (lf 11074084997) (lf 11074084997)) (node (lf 167130062790700) (lf 1144008871808253996) (lf 167130062790700) (lf 167130062790700)) (node (lf 6510157849) (lf 1008918473160179788) (lf 6510157849) (lf 6510157849)) (node (lf 3211529) (lf 828744803935240200) (lf 3211529) (lf 3211529))) (node (node (lf 1204243) (lf 9150593950447406153752) (lf 1204243) (lf 1204243)) (node (lf 1432179870104240182) (lf 112155823800372) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 128108474179749) (lf 139646433312858) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506485) (lf 828752501456273430) (lf 3506485) (lf 3506485))) (node (node (lf 1269787) (lf 1144000075715657756) (lf 1269787) (lf 1269787)) (node (lf 13826064578) (lf 1035940071326974006) (lf 13826064578) (lf 13826064578)) (node (lf 8523702375) (lf 1103489670241091596) (lf 8523702375) (lf 8523702375)) (lf 3252619)) (node (node (lf 55528894341157) (lf 125357748158536) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695823) (lf 900825484362317888) (lf 1695823) (lf 1695823)) (node (lf 141303956185273) (lf 1130500274633703462) (lf 141303956185273) (lf 141303956185273)) (lf 868363))) (node (node (node (lf 900803498022609028) (lf 123151745499147) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 102266595197074) (lf 8412634126500250615852) (lf 102266595197074) (lf 102266595197074)) (node (lf 1826911) (lf 9372062994310682837068) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 828743704692031500) (lf 3326223) (lf 3326223))) (node (node (lf 29139004497941) (lf 774704903452196892) (lf 29139004497941) (lf 29139004497941)) (node (lf 1581121) (lf 123151745466420) (lf 1581121) (lf 1581121)) (node (lf 1108013067185963174) (lf 1144050653250650218) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3522881) (lf 7674638258362913259556) (lf 3522881) (lf 3522881))) (node (node (lf 1946329101) (lf 442420) (lf 1946329101) (lf 1946329101)) (node (lf 14027399365) (lf 123151745499190) (lf 14027399365) (lf 14027399365)) (node (lf 974899) (lf 1103496267847827476) (lf 974899) (lf 974899)) (lf 3359103)) (node (node (lf 15436464295) (lf 15301640276) (lf 15436464295) (lf 15436464295)) (node (lf 5436448841) (lf 1008911876090445888) (lf 5436448841) (lf 5436448841)) (node (lf 2056413) (lf 1130517867088445482) (lf 2056413) (lf 2056413)) (lf 1008900880973791243)))) (node (node (node (node (lf 286739) (lf 9328820278) (lf 286739) (lf 286739)) (node (lf 11068532859376786292772) (lf 15033253984) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107586627) (lf 109958277005384) (lf 6107586627) (lf 6107586627)) (node (lf 141304358756543) (lf 114361558278224) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 95118293049477) (lf 123155503644696) (lf 95118293049477) (lf 95118293049477)) (node (lf 34638576115739) (lf 1144008871808548908) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025212113) (lf 126450951569492) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244321) (lf 7010528436916257636364) (lf 3244321) (lf 3244321))) (node (node (lf 1252047979033059346) (lf 837755298638151708) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1728707) (lf 1144050653250650164) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 1103478674856214536) (lf 7315742763) (lf 7315742763)) (node (lf 3277145) (lf 936856486981271620) (lf 3277145) (lf 3277145))) (node (node (lf 6509797401) (lf 15033172022) (lf 6509797401) (lf 6509797401)) (node (lf 113813212455107) (lf 864793390150582330) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859795) (lf 1130494776270176282) (lf 1859795) (lf 1859795)) (lf 85767544340491))) (node (node (node (lf 872488965) (lf 1144016568389681163) (lf 872488965) (lf 872488965)) (node (lf 8707655931444491223180) (lf 94563771777068) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8120967255) (lf 8486529204579442917448) (lf 8120967255) (lf 8120967255)) (node (lf 3195139) (lf 936859781019861066) (lf 3195139) (lf 3195139))) (node (node (lf 1695883) (lf 83568655761432) (lf 1695883) (lf 1695883)) (node (lf 9224227823600260169882) (lf 105558753935412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369789635) (lf 136347495776342) (lf 15369789635) (lf 15369789635)) (node (lf 3440941) (lf 7231817312605183361044) (lf 3440941) (lf 3440941))) (node (node (lf 1677893641) (lf 1144000075715477532) (lf 1677893641) (lf 1677893641)) (node (lf 125907840311491) (lf 105560230330422) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315693613) (lf 666609718919331852) (lf 7315693613) (lf 7315693613)) (lf 3539301)) (node (node (lf 11476967587) (lf 12885606464) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082829) (lf 1144016568389910586) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800663) (lf 792723702625468452) (lf 8523800663) (lf 8523800663)) (lf 12885426187))) (node (node (node (lf 13221601413) (lf 112157300195339) (lf 13221601413) (lf 13221601413)) (node (lf 105564995961004) (lf 864785692092792876) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232909905995) (lf 1144026463994560588) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326217) (lf 828759097586614280) (lf 3326217) (lf 3326217))) (node (node (lf 1812127763) (lf 105563585773596) (lf 1812127763) (lf 1812127763)) (node (lf 106115691405471) (lf 112157300195380) (lf 106115691405471) (lf 106115691405471)) (node (lf 9003074083391570215076) (lf 9371972933313251541088) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424567) (lf 936849887629803542) (lf 3424567) (lf 3424567))) (node (node (lf 10404368996933625331722) (lf 105564659515436) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 15436726466) (lf 5772050486) (lf 15436726466) (lf 15436726466)) (node (lf 1648386739964526670) (lf 1103509461450686476) (lf 1648386739964526670) (lf 1648386739964526670)) (lf 3449251)) (node (node (lf 125905692565637) (lf 13690896460) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989323) (lf 9371864829330008408128) (lf 6375989323) (lf 6375989323)) (node (lf 1153058410180968632) (lf 1130511269750145062) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 17046683659))) (node (node (node (lf 1138699) (lf 139646433181707) (lf 1138699) (lf 1138699)) (node (lf 1387172460461588500) (lf 94563772039212) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825364451415) (lf 7114244180) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326229) (lf 7674512144379207122956) (lf 3326229) (lf 3326229))) (node (node (lf 46732801122309) (lf 9150359765465805717532) (lf 46732801122309) (lf 46732801122309)) (node (lf 141300197744825) (lf 136347495612468) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274569) (lf 137999716098084) (lf 7047274569) (lf 7047274569)) (node (lf 3227973) (lf 828759099599880230) (lf 3227973) (lf 3227973))) (node (node (lf 103914386186381) (lf 688180) (lf 103914386186381) (lf 103914386186381)) (node (lf 14027399305) (lf 136347495645238) (lf 14027399305) (lf 14027399305)) (node (lf 811091) (lf 1130531059751780372) (lf 811091) (lf 811091)) (lf 702645114081869848)) (node (node (lf 10994736873683535806474) (lf 17046683732) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912858317001) (lf 1144019866924826688) (lf 114912858317001) (lf 114912858317001)) (node (lf 2105565) (lf 101166881873968) (lf 2105565) (lf 2105565)) (lf 3624304651)))) (node (node (node (node (lf 1138821) (lf 123151745204235) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 15301689444) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933397) (lf 1008916274136924232) (lf 5704933397) (lf 5704933397)) (node (lf 9445881521099733975230) (lf 1103489673596534846) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6346382602072256233604) (lf 136349643374616) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11585104751532957909018) (lf 1026915280154820652) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140752589668572) (lf 1144050653250650196) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227941) (lf 882806691430170636) (lf 3227941) (lf 3227941))) (node (node (lf 10201784466) (lf 864776897476165660) (lf 10201784466) (lf 10201784466)) (node (lf 1613893) (lf 102260353220662) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 138001058430984) (lf 7181262891) (lf 7181262891)) (node (lf 3473755) (lf 8560226106682844512324) (lf 3473755) (lf 3473755))) (node (node (lf 1297089473536032792) (lf 16643981366) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 113263322349706) (lf 8265042167208377647162) (lf 113263322349706) (lf 113263322349706)) (node (lf 991349) (lf 1130507970409906202) (lf 991349) (lf 991349)) (lf 1008892084880637963))) (node (node (node (lf 1409392645) (lf 105558753935371) (lf 1409392645) (lf 1409392645)) (node (lf 11879702699) (lf 1116987273641361452) (lf 11879702699) (lf 11879702699)) (node (lf 8120885273) (lf 9371981927318366765128) (lf 8120885273) (lf 8120885273)) (node (lf 3260675) (lf 1130531063375659082) (lf 3260675) (lf 3260675))) (node (node (lf 927837191354318986) (lf 1116976278525345816) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12953559213) (lf 105560230330420) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 123152416637018) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 7674584206371291693076) (lf 3211569) (lf 3211569))) (node (node (lf 101715094462601) (lf 1116978477548617756) (lf 101715094462601) (lf 101715094462601)) (node (lf 125907840311429) (lf 109956800512054) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906480301) (lf 1103472078054785036) (lf 15906480301) (lf 15906480301)) (lf 3285391)) (node (node (lf 12013854883) (lf 126456722931776) (lf 12013854883) (lf 12013854883)) (node (lf 114912724033677) (lf 1144016568389943354) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986667575) (lf 1103489671851704356) (lf 7986667575) (lf 7986667575)) (lf 13691347020))) (node (node (node (lf 7231862348606289805445) (lf 6040485899) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105564995944592) (lf 9371810775139363586092) (lf 105564995944592) (lf 105564995944592)) (node (lf 12765696389844703002698) (lf 9150593979034708475980) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260685) (lf 8560172030501967134728) (lf 3260685) (lf 3260685))) (node (node (lf 14161191059) (lf 10469687324) (lf 14161191059) (lf 14161191059)) (node (lf 140200551866543) (lf 6040485940) (lf 140200551866543) (lf 140200551866543)) (node (lf 7047274535) (lf 9372063005305799114848) (lf 7047274535) (lf 7047274535)) (node (lf 3473723) (lf 7674611231267590848538) (lf 3473723) (lf 3473723))) (node (node (lf 102814874558611) (lf 11543429164) (lf 102814874558611) (lf 102814874558611)) (node (lf 44535120437257) (lf 7114227766) (lf 44535120437257) (lf 44535120437257)) (node (lf 663601) (lf 1130494775867523092) (lf 663601) (lf 663601)) (lf 3219847)) (node (node (lf 125355869642884) (lf 125358016593996) (lf 125355869642884) (lf 125355869642884)) (node (lf 1712335) (lf 105560230494272) (lf 1712335) (lf 1712335)) (node (lf 1007707) (lf 1130525563401519142) (lf 1007707) (lf 1007707)) (lf 837764092583575563))) (node (node (node (lf 614411) (lf 1144037459110920203) (lf 614411) (lf 614411)) (node (lf 65425170161703) (lf 94565114216492) (lf 65425170161703) (lf 65425170161703)) (node (lf 140202833862815) (lf 125351037190228) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293463) (lf 6125012663782550487052) (lf 3293463) (lf 3293463))) (node (node (lf 86321931657349) (lf 1026906483658752028) (lf 86321931657349) (lf 86321931657349)) (node (lf 1153027620231151800) (lf 126450683035700) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8121032777) (lf 138001460928574) (lf 8121032777) (lf 8121032777)) (node (lf 3293515) (lf 936849888703545382) (lf 3293515) (lf 3293515))) (node (node (lf 990878240020267148) (lf 15301640244) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128106595131529) (lf 1117015860944044086) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023669) (lf 1130496975025029142) (lf 2023669) (lf 2023669)) (lf 83572212269080)) (node (node (lf 102815948431523) (lf 15435874390) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724066449) (lf 9150611986836148224064) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007229) (lf 1103489672657010736) (lf 2007229) (lf 2007229)) (lf 112155286732811)))) (node (node (node (node (lf 1204363) (lf 864793387331960843) (lf 1204363) (lf 1204363)) (node (lf 103915728511141) (lf 136354877866086) (lf 103915728511141) (lf 103915728511141)) (node (lf 7986733143) (lf 1008916274136957000) (lf 7986733143) (lf 7986733143)) (node (lf 17249067233) (lf 1130525565012131902) (lf 17249067233) (lf 17249067233))) (node (node (lf 7527046286980775231620) (lf 1026904284635496472) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015911276715) (lf 1144008871808679980) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859683) (lf 136347495645270) (lf 1859683) (lf 1859683)) (node (lf 3227943) (lf 8560172032700990390284) (lf 3227943) (lf 3227943))) (node (node (lf 1677910037) (lf 918820093004709916) (lf 1677910037) (lf 1677910037)) (node (lf 55531042054213) (lf 1116994970222805046) (lf 55531042054213) (lf 55531042054213)) (node (lf 893035) (lf 1130514566271811592) (lf 893035) (lf 893035)) (lf 3277151)) (node (node (lf 1335331) (lf 123157785346106) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 918836585679126586) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040053) (lf 1130514567479771162) (lf 2040053) (lf 2040053)) (lf 11543085067))) (node (node (node (lf 4630683653) (lf 1026926274868150283) (lf 4630683653) (lf 4630683653)) (node (lf 12819226795) (lf 94563637575724) (lf 12819226795) (lf 12819226795)) (node (lf 8120868937) (lf 1035940071327039564) (lf 8120868937) (lf 8120868937)) (node (lf 3482023) (lf 1103509466953613406) (lf 3482023) (lf 3482023))) (node (node (lf 11879456905) (lf 83569997955096) (lf 11879456905) (lf 11879456905)) (node (lf 35738356244535) (lf 109956934729780) (lf 35738356244535) (lf 35738356244535)) (node (lf 107598678076773038304280612) (lf 1144039658134208602) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375413) (lf 882806691967041556) (lf 3375413) (lf 3375413))) (node (node (lf 101165338640532) (lf 9150593952646429409308) (lf 101165338640532) (lf 101165338640532)) (node (lf 1026932878649892996) (lf 112155823800374) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 876623) (lf 1103478675124649996) (lf 876623) (lf 876623)) (lf 3457393)) (node (node (lf 8338730055520019054755) (lf 112163608428616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707800064226900869260) (lf 1116994970223198266) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139654621749478) (lf 1130525563267301412) (lf 139654621749478) (lf 139654621749478)) (lf 15033524320))) (node (node (node (lf 145140366778372) (lf 139646433132555) (lf 145140366778372) (lf 145140366778372)) (node (lf 3557187603) (lf 900814490588217388) (lf 3557187603) (lf 3557187603)) (node (lf 104576584825607806998102042) (lf 1035940071595622476) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211535) (lf 6051198665889813790732) (lf 3211535) (lf 3211535))) (node (node (lf 12013756563) (lf 126454307012636) (lf 12013756563) (lf 12013756563)) (node (lf 1144019871287689374) (lf 7114227764) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 16577798375) (lf 9372063007504822370404) (lf 16577798375) (lf 16577798375)) (node (lf 3277119) (lf 7231889378995314442276) (lf 3277119) (lf 3277119))) (node (node (lf 837756402512576650) (lf 126455380754476) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7047094345) (lf 125351037157430) (lf 7047094345) (lf 7047094345)) (node (lf 958563) (lf 134702523645972) (lf 958563) (lf 958563)) (lf 3441021)) (node (node (lf 161635054829607) (lf 139651667968076) (lf 161635054829607) (lf 161635054829607)) (node (lf 1827023) (lf 1008911876090413120) (lf 1827023) (lf 1827023)) (node (lf 1007725) (lf 1130500274902138922) (lf 1007725) (lf 1007725)) (lf 94567328809004))) (node (node (node (lf 1663115) (lf 139646433312779) (lf 1663115) (lf 1663115)) (node (lf 136902151184537) (lf 1008900880974135340) (lf 136902151184537) (lf 136902151184537)) (node (lf 1144037465621381278) (lf 1026943867054456916) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244315) (lf 7453178237092054122508) (lf 3244315) (lf 3244315))) (node (node (lf 83572884127876) (lf 85767544553500) (lf 83572884127876) (lf 83572884127876)) (node (lf 5033730115) (lf 123152416636980) (lf 5033730115) (lf 5033730115)) (node (lf 136904835915977) (lf 1103463281693196296) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490125) (lf 7453340383171314171946) (lf 3490125) (lf 3490125))) (node (node (lf 990895282651824268) (lf 17046683700) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 58829040083011) (lf 126450951569462) (lf 58829040083011) (lf 58829040083011)) (node (lf 2007219) (lf 1130507970141470742) (lf 2007219) (lf 2007219)) (lf 83572212531224)) (node (node (lf 837765199746654346) (lf 15033172058) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8265082710607389065360) (lf 1144019866924957760) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9445858999802391134396) (lf 936845487368699952) (lf 9445858999802391134396) (lf 9445858999802391134396)) (lf 6040223755))))) (node (node (node (node (node (lf 548869) (lf 139647305891892) (lf 548869) (lf 548869)) (node (lf 26941055131661) (lf 17046683738) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 109957203263560) (lf 5839167571) (lf 5839167571)) (node (lf 8523604031) (lf 138001461477438) (lf 8523604031) (lf 8523604031))) (node (node (lf 9887797121270128132100) (lf 112160387203096) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 136352328261784) (lf 1035922479141044268) (lf 136352328261784) (lf 136352328261784)) (node (lf 794719) (lf 125351439925332) (lf 794719) (lf 794719)) (node (lf 3522845) (lf 7453223273088327909388) (lf 3522845) (lf 3522845))) (node (node (lf 1252030384833749010) (lf 1144000075715231772) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 14161584323) (lf 1144039658134208564) (lf 14161584323) (lf 14161584323)) (node (lf 136355080093896) (lf 1130493675550572552) (lf 136355080093896) (lf 136355080093896)) (node (lf 3490133) (lf 8191210149419573297200) (lf 3490133) (lf 3490133))) (node (node (lf 14966579351) (lf 688182) (lf 14966579351) (lf 14966579351)) (node (lf 99740291179273090748661770) (lf 864793388674187322) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056419) (lf 1103509462121775126) (lf 2056419) (lf 2056419)) (lf 85771235524636))) (node (node (node (lf 1597603) (lf 1026922976333217803) (lf 1597603) (lf 1597603)) (node (lf 130303739076749) (lf 900814488306352172) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120885333) (lf 1008916274808094792) (lf 8120885333) (lf 8120885333)) (node (lf 1157564758855778496) (lf 1130525565414785092) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1695889) (lf 900803493995544600) (lf 1695889) (lf 1695889)) (node (lf 9224227824150620029082) (lf 136347495350324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7181459523) (lf 1144037459110920278) (lf 7181459523) (lf 7181459523)) (node (lf 3244331) (lf 6125012668180596998164) (lf 3244331) (lf 3244331))) (node (node (lf 1677910025) (lf 1035913683047972892) (lf 1677910025) (lf 1677910025)) (node (lf 97926681115943860034904068) (lf 105558888153142) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 893005) (lf 1130531058946473992) (lf 893005) (lf 893005)) (lf 3424613)) (node (node (lf 3422904355) (lf 139650460008506) (lf 3422904355) (lf 3422904355)) (node (lf 12249124497688531337228) (lf 1144016568389894202) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8121147479) (lf 1130494776941264932) (lf 8121147479) (lf 8121147479)) (lf 1138742))) (node (node (node (lf 13221568645) (lf 112159514853452) (lf 13221568645) (lf 13221568645)) (node (lf 106114751783085) (lf 7084387488397454164012) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120967193) (lf 1026932871938097228) (lf 8120967193) (lf 8120967193)) (node (lf 3227913) (lf 8559964864919107715080) (lf 3227913) (lf 3227913))) (node (node (lf 1543675923) (lf 94568469331996) (lf 1543675923) (lf 1543675923)) (node (lf 1432213955031851066) (lf 112155958018100) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 9003074085041039229124) (lf 1144050653250650202) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522869) (lf 828753600967917590) (lf 3522869) (lf 3522869))) (node (node (lf 50029725442067) (lf 9372062967922403770396) (lf 50029725442067) (lf 50029725442067)) (node (lf 126457663258818) (lf 112157300195382) (lf 126457663258818) (lf 126457663258818)) (node (lf 7181492303) (lf 1130514566540247052) (lf 7181492303) (lf 7181492303)) (lf 3375481)) (node (node (lf 10773132750418740527108) (lf 126457259802696) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436465227) (lf 900825485704495168) (lf 5436465227) (lf 5436465227)) (node (lf 1153058410315284712) (lf 134702523793446) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 1138794))) (node (node (node (lf 109960827576452) (lf 125351037190155) (lf 109960827576452) (lf 109960827576452)) (node (lf 1387172460461703204) (lf 918828889097732140) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332690034775) (lf 6040502356) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 7010429357724455305228) (lf 3195157) (lf 3195157))) (node (node (lf 46731190542357) (lf 774704903854850076) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362592305) (lf 125351037157428) (lf 4362592305) (lf 4362592305)) (node (lf 1908841) (lf 137997837049864) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 936849888569327652) (lf 3547567) (lf 3547567))) (node (node (lf 1279038238836817932) (lf 12885426228) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15638012101) (lf 125351037190198) (lf 15638012101) (lf 15638012101)) (node (lf 1007715) (lf 1130517865612050452) (lf 1007715) (lf 1007715)) (lf 3383707)) (node (node (lf 1400875) (lf 15435874388) (lf 1400875) (lf 1400875)) (node (lf 6510223437) (lf 1026926274868363328) (lf 6510223437) (lf 6510223437)) (node (lf 2056381) (lf 1130525563669954602) (lf 2056381) (lf 2056381)) (lf 1026915279751708683)))) (node (node (node (node (lf 548883) (lf 5771804683) (lf 548883) (lf 548883)) (node (lf 11068532859376786292748) (lf 136354475212896) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107586579) (lf 1117002666804412488) (lf 6107586579) (lf 6107586579)) (node (lf 140204310257855) (lf 114361558327376) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 112710479093893) (lf 125354526933016) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638576050203) (lf 1008900881645305900) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345490641) (lf 1144040757645852756) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277089) (lf 7453250294686092181516) (lf 3277089) (lf 3277089))) (node (node (lf 87421443301523) (lf 837755299711893532) (lf 87421443301523) (lf 87421443301523)) (node (lf 1859779) (lf 864793387331960886) (lf 1859779) (lf 1859779)) (node (lf 59930564976683) (lf 792708309462679560) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359067) (lf 936859785516154954) (lf 3359067) (lf 3359067))) (node (node (lf 6510092317) (lf 15301640246) (lf 6510092317) (lf 6510092317)) (node (lf 927853687049044106) (lf 9150449853951027707962) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859763) (lf 1130496975293464602) (lf 1859763) (lf 1859763)) (lf 85771235786780))) (node (node (node (lf 1409359877) (lf 1144016569262653498) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486540) (lf 1008900880973856812) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510272537) (lf 9150611991234194735176) (lf 6510272537) (lf 6510272537)) (node (lf 3219847) (lf 1130517869235929162) (lf 3219847) (lf 3219847))) (node (node (lf 1433759) (lf 1008889885857841176) (lf 1433759) (lf 1433759)) (node (lf 12953559227) (lf 105558888153140) (lf 12953559227) (lf 12953559227)) (node (lf 15369789603) (lf 139646433312854) (lf 15369789603) (lf 15369789603)) (node (lf 3457325) (lf 7674539170375017906196) (lf 3457325) (lf 3457325))) (node (node (lf 204809) (lf 1008892084881113116) (lf 204809) (lf 204809)) (node (lf 125907840344261) (lf 1116998268757737526) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315497005) (lf 1130484879725854732) (lf 7315497005) (lf 7315497005)) (lf 3178857)) (node (node (lf 12013838499) (lf 12885639232) (lf 12013838499) (lf 12013838499)) (node (lf 121509793849541) (lf 1008908577555562554) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523800631) (lf 1130500274499485732) (lf 8523800631) (lf 8523800631)) (lf 12886040640))) (node (node (node (lf 11074183301) (lf 112159515033676) (lf 11074183301) (lf 11074183301)) (node (lf 97318457409680) (lf 864785692495446060) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232909905947) (lf 112157300310092) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178765) (lf 882806691161735176) (lf 3178765) (lf 3178765))) (node (node (lf 10134659219) (lf 109961632350236) (lf 10134659219) (lf 10134659219)) (node (lf 140200686117051) (lf 1117004865827602484) (lf 140200686117051) (lf 140200686117051)) (node (lf 9003074085041038983332) (lf 1035951066711900256) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522871) (lf 8560172038198548529174) (lf 3522871) (lf 3522871))) (node (node (lf 10404369013426366930954) (lf 109962706092076) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1646665) (lf 6040485942) (lf 1646665) (lf 1646665)) (node (lf 892977) (lf 1130485979774369812) (lf 892977) (lf 892977)) (lf 3473785)) (node (node (lf 94569074278532) (lf 13690912844) (lf 94569074278532) (lf 94569074278532)) (node (lf 647243) (lf 105558888316992) (lf 647243) (lf 647243)) (node (lf 2056315) (lf 1130514568285077542) (lf 2056315) (lf 2056315)) (lf 17046790270))) (node (node (node (lf 106507) (lf 123152416636939) (lf 106507) (lf 106507)) (node (lf 34638307680295) (lf 94564040474668) (lf 34638307680295) (lf 34638307680295)) (node (lf 12913153249393756520526) (lf 136347495612500) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3162391) (lf 8191020978444014092300) (lf 3162391) (lf 3162391))) (node (node (lf 83418980732527781374738436) (lf 9371720694350722990108) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115557171377) (lf 139646433148980) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121032805) (lf 138000118751274) (lf 8121032805) (lf 8121032805)) (node (lf 3342661) (lf 855785095410728998) (lf 3342661) (lf 3342661))) (node (node (lf 121506572230797) (lf 704564) (lf 121506572230797) (lf 121506572230797)) (node (lf 15638012041) (lf 139646433181750) (lf 15638012041) (lf 15638012041)) (node (lf 811059) (lf 1130488178931875862) (lf 811059) (lf 811059)) (lf 10200743947)) (node (node (lf 10994736881380184383498) (lf 737366) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 123709085573325) (lf 9150593972437638709312) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105533) (lf 134702523875376) (lf 2105533) (lf 2105533)) (lf 102258474123275)))) (node (node (node (node (lf 1204357) (lf 126453166161974) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 136354743648356) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734814781461) (lf 109958277021768) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153061709118423230) (lf 1130511271360757822) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 7526974222789667537028) (lf 139648178307096) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11585104751532957843482) (lf 9371972904725949218860) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1153045214564942032) (lf 123151745499222) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260709) (lf 909828289194442764) (lf 3260709) (lf 3260709))) (node (node (lf 10604445847) (lf 9150449837458353291292) (lf 10604445847) (lf 10604445847)) (node (lf 55530505150531) (lf 102260621656118) (lf 55530505150531) (lf 55530505150531)) (node (lf 58830516477995) (lf 1130507969201946632) (lf 58830516477995) (lf 58830516477995)) (lf 3490139)) (node (node (lf 158336117375004) (lf 17046683702) (lf 158336117375004) (lf 158336117375004)) (node (lf 1679437) (lf 9371846811632964010042) (lf 1679437) (lf 1679437)) (node (lf 958565) (lf 1130511268944838682) (lf 958565) (lf 958565)) (lf 1035913685531148316))) (node (node (node (lf 2483134469) (lf 105558888153099) (lf 2483134469) (lf 2483134469)) (node (lf 11879702695) (lf 1144008871808237612) (lf 11879702695) (lf 11879702695)) (node (lf 6510256201) (lf 1144024264971468872) (lf 6510256201) (lf 6510256201)) (node (lf 3318163) (lf 1130525566220091472) (lf 3318163) (lf 3318163))) (node (node (lf 9731940489) (lf 1143997876692221976) (lf 9731940489) (lf 9731940489)) (node (lf 12953559197) (lf 1116998268757737524) (lf 12953559197) (lf 12953559197)) (node (lf 55531981545509) (lf 1117015860944044122) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244337) (lf 828753600833699860) (lf 3244337) (lf 3244337))) (node (node (lf 101715094446217) (lf 1144000075715493916) (lf 101715094446217) (lf 101715094446217)) (node (lf 1026932878649893058) (lf 109956934729782) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 130307430383788) (lf 1130493675819008012) (lf 130307430383788) (lf 130307430383788)) (lf 3309935)) (node (node (lf 15235080355) (lf 12885770304) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323533) (lf 9371954898024021098554) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114800375) (lf 1103492970386636836) (lf 17114800375) (lf 17114800375)) (lf 688139))) (node (node (node (lf 1122313) (lf 123151745449995) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 7527172396562072010796) (lf 1466419) (lf 1466419)) (node (lf 12765696389844703002650) (lf 1026932872340865100) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293453) (lf 8560226073697495678984) (lf 3293453) (lf 3293453))) (node (node (lf 10403111059) (lf 10469720092) (lf 10403111059) (lf 10403111059)) (node (lf 140200551866527) (lf 123151745450036) (lf 140200551866527) (lf 140200551866527)) (node (lf 6913024039) (lf 9150621013826612281444) (lf 6913024039) (lf 6913024039)) (node (lf 3506491) (lf 8191120065332397817882) (lf 3506491) (lf 3506491))) (node (node (lf 711654513434574986) (lf 11543461932) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 7047028805) (lf 136347495596086) (lf 7047028805) (lf 7047028805)) (node (lf 7315726385) (lf 1130496974890811412) (lf 7315726385) (lf 7315726385)) (lf 3375485)) (node (node (lf 1368103) (lf 126457528238156) (lf 1368103) (lf 1368103)) (node (lf 14966989007) (lf 1116998268757901376) (lf 14966989007) (lf 14966989007)) (node (lf 1007675) (lf 1103509463195516966) (lf 1007675) (lf 1007675)) (lf 864785690750451723))) (node (node (node (lf 1155211) (lf 125351439925259) (lf 1155211) (lf 1155211)) (node (lf 65425170161687) (lf 1116987273641623596) (lf 65425170161687) (lf 65425170161687)) (node (lf 139653010940110) (lf 7114276948) (lf 139653010940110) (lf 139653010940110)) (node (lf 3326231) (lf 6272586616372495335436) (lf 3326231) (lf 3326231))) (node (node (lf 702645114753925252) (lf 1116978477548339228) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1153027620231151792) (lf 7114276916) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 13282196222757368004680) (lf 138002266234954) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3342667) (lf 999900283486847014) (lf 3342667) (lf 3342667))) (node (node (lf 990895282651873428) (lf 15435874356) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 128107132035209) (lf 1144037459110920246) (lf 128107132035209) (lf 128107132035209)) (node (lf 2056437) (lf 1130500273559961622) (lf 2056437) (lf 2056437)) (lf 83572212285464)) (node (node (lf 102816082649251) (lf 868438) (lf 102816082649251) (lf 102816082649251)) (node (lf 123709085556881) (lf 9371972915721065496640) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941725) (lf 882802292242808880) (lf 1941725) (lf 1941725)) (lf 112159514787892)))) (node (node (node (node (lf 1335435) (lf 900822184887795723) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 139653412798566) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376054807) (lf 109958277054536) (lf 6376054807) (lf 6376054807)) (node (lf 17249067201) (lf 1103509464806129726) (lf 17249067201) (lf 17249067201))) (node (node (lf 18120032266) (lf 83569997676568) (lf 18120032266) (lf 18120032266)) (node (lf 105015911276699) (lf 9372062976718496792620) (lf 105015911276699) (lf 105015911276699)) (node (lf 6913040483) (lf 139646433181782) (lf 6913040483) (lf 6913040483)) (node (lf 3260711) (lf 8191264172823892541452) (lf 3260711) (lf 3260711))) (node (node (lf 13745439023113) (lf 9150503880653881835548) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042086981) (lf 1144016568389681206) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315742821) (lf 1103496267042521096) (lf 7315742821) (lf 7315742821)) (lf 3318163)) (node (node (lf 2617548835) (lf 125356808634426) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 9371864826031473524794) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007269) (lf 1130517866014703642) (lf 2007269) (lf 2007269)) (lf 11543863340))) (node (node (node (lf 4630814725) (lf 105560230330379) (lf 4630814725) (lf 4630814725)) (node (lf 12819226791) (lf 94563771793452) (lf 12819226791) (lf 12819226791)) (node (lf 5704851481) (lf 112157300260940) (lf 5704851481) (lf 5704851481)) (node (lf 3547567) (lf 1130531064717836382) (lf 3547567) (lf 3547567))) (node (node (lf 14026940553) (lf 1116976278525362200) (lf 14026940553) (lf 14026940553)) (node (lf 69823350956091) (lf 1008916274136809524) (lf 69823350956091) (lf 69823350956091)) (node (lf 107598678076771388835266596) (lf 126450951569498) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391797) (lf 936849887495585812) (lf 3391797) (lf 3391797))) (node (node (lf 828746454143238280) (lf 9150611967044938924060) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13893181635) (lf 112155958018102) (lf 13893181635) (lf 13893181635)) (node (lf 1040487) (lf 1130500272888872972) (lf 1040487) (lf 1040487)) (lf 3482023)) (node (node (lf 1351717) (lf 13422461000) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132620) (lf 1144016568390074426) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2039929) (lf 1103509463061299236) (lf 2039929) (lf 2039929)) (lf 15301959780))) (node (node (node (lf 145140366901257) (lf 9328869462) (lf 145140366901257) (lf 145140366901257)) (node (lf 3959873587) (lf 9150485875051465343020) (lf 3959873587) (lf 3959873587)) (node (lf 15101305037) (lf 9371981929517390020684) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 6124985642184786214924) (lf 3244303) (lf 3244303))) (node (node (lf 14161240211) (lf 10469851164) (lf 14161240211) (lf 14161240211)) (node (lf 9371810785588751483038) (lf 136347495596084) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15638257831) (lf 1117019159479009382) (lf 15638257831) (lf 15638257831)) (node (lf 3350935) (lf 7674611236765148987428) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 11543593004) (lf 1286173) (lf 1286173)) (node (lf 5436416009) (lf 7114244150) (lf 5436416009) (lf 5436416009)) (node (lf 958547) (lf 138001058529300) (lf 958547) (lf 958547)) (lf 3473789)) (node (node (lf 1324114369164140578) (lf 704596) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1712209) (lf 1026926274868330560) (lf 1712209) (lf 1712209)) (node (lf 208915397509228) (lf 138001058709546) (lf 208915397509228) (lf 208915397509228)) (lf 94563771711499))) (node (node (node (lf 1155085) (lf 85772107743256) (lf 1155085) (lf 1155085)) (node (lf 12886417560) (lf 94565114232876) (lf 12886417560) (lf 12886417560)) (node (lf 1144037465621381278) (lf 1035951066443415636) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3277083) (lf 7674539165976971395084) (lf 3277083) (lf 3277083))) (node (node (lf 85771907383428) (lf 85767678771228) (lf 85771907383428) (lf 85771907383428)) (node (lf 5570650179) (lf 1117015860944044084) (lf 5570650179) (lf 5570650179)) (node (lf 136904835899593) (lf 1130484879457419272) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178833) (lf 8191210146121038413866) (lf 3178833) (lf 3178833))) (node (node (lf 10671579287) (lf 12482723894) (lf 10671579287) (lf 10671579287)) (node (lf 58829979623499) (lf 1144040757645852726) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056439) (lf 1103489670912180246) (lf 2056439) (lf 2056439)) (lf 83572212580376)) (node (node (lf 837764100167843978) (lf 15301640282) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 941365585509941392) (lf 9372062987713613070400) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2089087) (lf 1103496269726875696) (lf 2089087) (lf 2089087)) (lf 9328869428))))))
set_option maxRecDepth 524288 in
private def p28342 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x179c2f285d9004a033c1ca8d5502ee373c0b085151272027c228865b1baa18ac23e86890906065a81ac5db00da01c40398d8d1b82060481a50638a2a373a473c63b1ae6417c2ed88e71b8201ec11e81fd04023fdc00c8023035a3f746d38d8d00e2405c68485550aa602dc0338dd306ee3762473c63b1ae6417c2ed85d900e6027c32d862b0d120b6c7de82e511ce1acc69c8203040a15542a980771b4e374c6ec804b205e0254684815f20c3048c0c8505f879e41767c28dcea0b7027c811810c8da31d9c3684e3b8aaa154c71d50598bb22fe429f8bfca0af166c1338fa90b8134de1028d36a0ab17645c190538a7e2df2828c02f00b1413e3aa86509e6715cc2ef8f330e81413632d809e8c831904304504b80960252824c073034640e40f6869b208f1d543525021a0421a7281bc3dd206d41160b1809f010a410e32d87530c9d2eee03b804101292ee62ed85d9177614ec5dc50418bce179481f8065026205da81fc5e70bca0104021817a9f9b0f4c7e6503d8cbe027a81dc19d040140e60d181da9f9b01dc7e650378bb2120281acfaf047a40ce01182009f8701e47e148e780e6081c359463b8c76239a818c0590006041a817c0451eb11ad604182450ca21d5435a502d8086018a807c07d07a602d2473cff71f9e08fc2f385e50bb6176416d82e303c20b9405480b103120604013819d035605e41ca900f1b2234fc6d78ddd1c0637ec0b184510412239a807d02d201e404410282071a6d40b62f385e502f234ec6d48d8f1bc6379c105816308a2239a31dc23f0e7a18ea815c5e70bc2176c2ec82f905b540a6811809ea03f407c04f50278e8a19c2812c5d9136e14ec4dd50238ce240863a2865ea03f19847bd81068c6f18dc35d501d8a2a360280dc07100e6363a80cc7530cdd405e0188123202b01647e0c09f1f82190a31dc63b202708fc0f0467f8e6a19fa808c073079e1454806c1ed201718bc3524ff18a7e288a4d0c5db0bb207a44d38545134118ee0118fdd004e00642f385e3047e01dc805822b03ae176c2ec82bb05b63ef417182e5012a02c40c4818502be0e5431d8d771aea36146b88073201918ee2f385e304563fc480785150c76264a807c0731bf636e4718900d840a0f44359463b8bb617642e7851512be268c5018a2304be16bc13c86cb0c761b4c14a84511b7a08147014ff19b1e379c6f18071019a0f442288ff0a017176c0d98200a013176c2ec82eb05b5401e11e82e29fc308e47f050058bb61764359900385ca0b6a800c23f05c53ffe7ea86989ffb1d4c34c4ffb8eaa19ea7fcc11b03213fde2f385e30bb608bc119807b047a3fca7fac2331fe706b41004ff1829a19ec317c62f1fdf197404f4fed8c563fae34481929fc703347f14fe98322027c7e086889fcf176c0acc07902b13f96066809f1fc7196c32e865f0c5618bc31986890cf619c40c9814d08ce04227f0c5db1fbf17641714fdd83023eba7edc6730e6a1a7a7ecc10700b23f5e3378fd58ea6190a7e9c68b1fa31d543334fcf8bb6075603d81d49f9b0eb41c94f6980fa3da27e5c04100c53f26350809f0c6e198a7e1c5db1f85075611e81fc83a3074400c81d49f8f01e47e14fc5834607627e1c0d702b91ace122809f0d663f063a9865a9f7f012404a4fbd8bb617647ddc0a3014a0b8a7dcc23f0e7b06ac0f0463d8c7a1cf27dbc30306913ed600d8027039d3ece0238f4a9f6302dc03346418eca19043abc7570bbd3ebe2ed86cf80f2057216ec3dd09010b6e16e80af05b518fe31f86ce9f473e8c3684fad836a06dc2c94f97856e3e5a7d5c5a31f493ea63a486bf8eb61afa7d3c5af0c111b8637086c98ece1b227d2c5d10c113e8e3b386bc9edb09a4360c5df1eda1b027d0c10504f51d0e3a185728e1f1c3c3b386809f3f17642db86129f3b1d9c3874f9b8bb60a9c154826103f53e663a686c09f2f118c7cac08b02f13e4e15b85fc9f2308f40fc4405847607ea1fdc3fb014e10127c7c5af058209e20d7c1af035a3e0a7c6c2a71f0601ec0d6823d03f53e2e16782a69f1302f40314f8786160e3a7c2c07d07b20c2c1ca45cd8c421732155c5db05620aaa7c1c5db05553e0605180a708f13d9e7b385ca9eff176430f8f7d856a17f27bdc7350ce53de61a384db09ba164a7bbc18702313dd605680289ee714947b8c59709823dbe2ef87271edb1d343ae41b1835e06c42c94f6b87b20d127b4c3db07293d9e2db84769ecb171c2dc834c9ec7117c1df4f618c4617327afc5b90b953d7601280fe9eb7117c1e14f5986ee019a7abc59d0b6e17227aac5d90bb62efa7a9c0bd00cd3d461ba8066871f01f41ec838e891f123c24685fc9e9f0f5c20180a308f93d3668e84511a453d1603e83051e8911ee1ea836506060d1a23bc47b016211da7a0c3d51e813d2e05f837300cd3d261ea836d068d3d1e05f837300c93d161d483d3071d3d0e1ea836d06893d061b684029e7f177c17487590eb61b8a79ec463057217f279dc4630bf93ce62ea837f0a423cde22a8f358bbe1c3c799c7670ead3cc60d981f89e5f16542e084bd0e921c963ad87249e5b1754297820d1e57177c357873f0ebd3ca622f85fc9e4f17541bf845a9e4b0fc41fc80b49e4714f404f4f218a523c7e121855a9e3b175c12f82bd05253c6e2ea84670816115278cc52707413c5e1f283e918a9) (ReplayFast.packedGroup 6 0x3fbc3aa8651010634e48748dc505ce1aca831cfd9028a18247c29062a20300b40178d392102355287ac03306b6016a84ec3d1015e427487a873d21f73e146dc50f5a13a438481880b1015e02a40f08027072a378c0399016a13b438481881450c1201d428a903b2107405c6d4503b815e1cf2818cfd9028a18247e18d7321c235d47c2901c9fb3060c7e180af21ea40c46c290f91fb243ec04f865f0e8a1a7405780a90bb63f140ec903b1ae93f667e18181206235f487a81450c12179c2f082f71aee0b9c405909c8ceb19d438f86a103b200340028fd8a06343d40c180af0152176c84181230cea1c7c3508fc503b240ec6f346758c9619d48185083a10643d42ec8607132d408681081dca10743d40c08183015217642ed90831c3a048c02c86430c8e19243a987450e6a19bc3469105020e042c5b780c508d64402883c5d90bb62dbc15f8b16a20b1a3c33980a90bb6048c083810b018a119c880c15b02be064a87fc7350db943d687a81450c1206047e185e70bb217842ed8d7d21fe0bdc87682e7213a20741618840a13b3f0c0c08d7d05ce060c6c290f90bb2176c3598203210e35d40f4909d172143fe7e181831b0a43e40a28609016202bc05485db21f6027c32d87530c9e43fc698802d220204a46a780d102b6057c0428083072e080c1c990871b02440e28a8d74a2033f0c87f8d31005a060c6c290f9015e43ec80a50ff9f86060c6c290f9015e43ec04f865b0ea6190c8408d4f21fb00bc0948058a1f701cc0378d7521d234c287cc3cd21ef3e146c050f5830209cc841812300b2190c3a9865b0302060c70e8f851c3201d4879c3cd013d43c61e690ef9f0a3862876cdf304e635da83cc5d90bb608e483c4ff3965a2e32354c71f0d5136be2ed8daf1bba01ec7f950dd835a4372376c7450dd943ae0d6822ea1d301dc2ed821703f9439e821809ea1cb012c10d81ad039d41962ed9065020e01e4062815aa1c737741478df2a1c301ec85950df8172092a6a0c15f02c6412c6a050dd8bb601ec10a81fea1b7419c0c850d98106016c86bcfd50ca543560668106a1a70a3c0f550d18816119c22b50cf88ce3332860c0af2181433603981eaa14b429404f50998b2a4262865cfaf01a205f2864c235040142ce2ed90b2a18f0ed471b46d38ed21d6c36950c58322041c861d0270d1943060518252a17f17942ec85e108ee12041f8849aa12f17942f09096a17b1c1436f8658a1770f5485cc303068942de02780fca16b0dac1a5504b80ee02e410f904aa16706cc11d8200a163120c23b509d9f864272857c21f049d42b611b81e0a15717042ef87490eb61d62854c0170082429e0be815aa14b1cd433050a38bce178409b82f4a143028c816509f819e0452099c5e70bc204cc17a509d8306181c6c2509b846e1cf284cc5a30b81425e243841f08ca125465150958ed21c463ad87108e971d343a54fab9b2a3f0c6be46098bb6268c2ec8a230c120b0c4c946098bb6268c50185d91446173c4fb85ad08da18243b4875b0da63eaa849c59b04b609a2847c2011bc12cb617285db165a423c7aa50918bb64242524c5d90bb6292454e82bf14a142465c68b2d8bb22cb415e82c317f92cb62ec8b83057e2cb2847c2c1163542362d6846b0c11422e12d8266a1130f3c70c508780f2176c0ff81fd004602bc7d7508581a205727e1c17f1f85420603c85db2101420e03c85db005a00bc6a18d61210303440b4815aa0ff097c16182949f570a5412d89788ecb1d9c3b28faa8ccf199c3aa8644a0fb363c28a8d9ca0f710247994f4d9e9a340a82ec3cd20b941e60c082e2a0ef03447ee4fbf814602a47df5069a0d234bc0b08d32a0d305940b18d50a0cb041c06680c71aa138ee8348e3a8d471d4c3514e3b8bb2258a315ce3b0c5534de8328d371a7538ee83b836f06da38ea83bcfbd00d541d605b8062a00b06242404fb19f0a38bc05f836d00d51dbe1e783cb1f0a351c717836d0d3301047d8462b91ce1a64315876f079e40d23b7c8e70d3218ac3b78d0b00e626823b7c5db00f608f40fe82010406008c7ee900500e2340a315c5db0c5601ec11e81fd04023fdc01180271fba41d483880710ede048c6b75075878a0f2c1e783d1072a38bc71880bb0c67062405a462b8bb218cc31583cf1f0a360409188970a92224a7f8cf851bc518ce039876f024635d2315c5d9013e196c32f862b0c66190c34e89a11aea048c02c8897112600142a281da9343027c32f86330d3a176481c900509a226847f85073943614ec50f507180f608f42ed81fd04064012837c7450d3941b66ba8d571a1641ae08f8106a0d314ec4af50658416081c6d446998bb617640c282db1f7a0b8c17280ab016608f434c487f826a018a34ccfc32036179c2f286991b1e41940888017019e018c6ab81771a160584094887ea0cb3f0c6c7811b026a04cc6858d5720ca4144833c68d1fab1d1432346999f86419c834811b026a04cc68186991aa23f5482850699f86044400b8025019e018c1ca8d511a06367409485151125419e08b811b02661a64315868920cb17640c8819902c2120c23e84871ad11a662ec865b0d32027c81c85470a96288a81acf851a39239e31d85db0bb2417c81a88e7030a3f0c6c682db05c60b9405580b3047a37048328111023604cc6aa81611fd141967e18d8d20be)) (q (ReplayFast.packedGroup 6 0x198c6a084d1016202bc05485db1bc20804013834c9a8335041738fe30d75350603883d11a813f8e2288dfa9f9317842f38301030a0bdc1e88651015e02a42ec85db1b1a36546c88d8f0c0e0b9c1008841033a3502148c5e10bce0c040c28cf505ee0f443288073052236346ca8d9103460b9c6a04cf587a2194467a86091b1a3f247c2907c9f93194405880af0152176c10090e9004e0674699806f005a3c8e04f8b298cc6196c26887530c862ca267ac3d100e2027c14882ff0cc21cd438e865b0ea6193c1808185015e02a42ed8cf50c0e18042288de303fa43a410191091a8d33d603880af0152176c6f081fd21d2080c8848d428c03121c23842ff816202bc05485db06f20e5401382011fe10a461e88071013e198439a86dd0cba1d5437886a5060206147c2807107a2173c2ec85db1c4e372c8478cf51c32114428a8bb303da33141c4838b0522180417f4e278b9e17642ed8607051e2ed41648bbf08a2113c289850d1b9e33dc675c27504de3cca1f0c51517650c062a383e10ca202bc05485db1ade35cc6c280711e4643e41808d750402009c33189a781621a86268834c8cc73f240ed430187c235cc2a38d8521f23c8c3288d6f00e233ac2e785d90bb63e146c084510a2a33145d986010522027c32e87550d4a1bc40f6838907160bfe29782ff06023cca32bc3cf013d151e1f081871ae606246be8547165a1aec79186511ade01c432b86a10e3e198c04f838121ed195e2ec85db03b20af416089a68a8f0f840c38d731e4619446b78071031235f432b81db0a8e35dc7c28d81079e027c32d865d0ea61d5432786a51c4e35d4147851503e1151e79186511ade01c46be85e70bc2090417b90910a8e3502791c0af0152176c0ce81a3040235d232bc3e1030e06246be86511ade01c42f385e10d421c7c331865705ee3c8c8484657830e0f843288d6f00e235cc0c48d7d0d421c7c331809f0d3a1d1436d86a70cae389c6ba81a3051e0b1c2a481f09c4f19440c38d6f00e202bc05485db03fa43a410191091a6136c628a8de09a83027c32f87450d3a076c29c84d120b12ca61a3834f00b9244615f897e91cf080c0f546bb8bb2176c88382bd05822ed235cc5d90bb62ca45f682c317150f8648886b907c21aec8048dc88d771ae448883e11b8a239c815454186060ce21f0c12307c21a3434787450e6a191c34e86610a810f8609183e10cde19cc3a987350c86198434f854180b20004002809f0a82076a1f0c1230322057c0cc905f1a82062432880a3015242bc03880cd02c63f8c08486b70d7636c43a2871f1a9636f432386630096025c02c805f013e00cc1f090c71c4d42be2438da0a0bf176c6a081230ca202bc054910b0c86191c3a987450cde1a3435b819903223f8c6c88245040608140fe8d8e9fc7057c0c480cd02c2058c0848db11c06352c6b4824504063efa6d8c5d908ce11ac5034d418312048c32890091b2638440668d411b62442c32187530cde369e20f81089a8319446c98071024635047f1809f079a3e1470546b99b4e048c35c86749b4f1ae408186510316244409180af1b1a372c06690d5215e43143388d3902be05843a28d550db63efc6d38dc11c2f0a3c16246b9820619440c58911024602bc70b8d8d1b9642bc69c86b902be05846aa8fbf1b4e417c3288d8d1b96370414785e70bb217842ed82f72122443629d8b909b4f080c874821b1b8a369c018824500b23f5435b46b9a15e34e43288d8d1222048c05780a90bb606446e6868f051e1cd46e086b903fa43a410182451b8942be3288d8d00e2244409180af0152176c0b181911b9a1a3c14787351b8219540fe8203005a020a82fc071015e43a48258dc11b4e0a3c0d08dcd02c235547df820303d61a943aa905f1fdd373606680711b9a052a70bc651024602c42f385e50bc209cc6ca908f00e2033470b815f02f244340c882f70d1a1d143188647215e441602d8013069e0bec1a250af814602bc01890af1b65385e1398e16922317642ed82e5220a0b6c4888273221a385e8478e170ca2040c0c591138bca17642f09111893611da70bd10f0ca2365406680710206062c09180b10152176470b805b0c861d4c314801305f60e5423b8e190906444a70bc0a3015200ac01680331a86444470b51138ca23654038805b0c86191c3a987450c521a34009819305fa444c70b508f815e02a42ed819d0346423a887c34f221e0d6470b5113814602a40b081631ac2350c0249111876a025a887c0b1217144362ed85d905b609cc09180b102be443c0c9868d0e8a191c886834f06b242e470b510f8ca2176c2ec82db020642c40c5510d8246017a6e6c5d90cf61d543458b97a162064a488c2e50bb6176488282db024619446c68dcb00e2033415e82c11222057c0a5867d0cf62e9c3a287550ce21a2c0848423032524463288d8d014602a42f285d90bc2176c488816102c6063c6aa8d39176e012404b849b076a0fcc6e68359172d44160918651220a363403890d50ce61cd4330905f013d442e0188058a21300b40b18082a20b048c33a503180e601d47f84fd98cc2027a328d0311fb2060c3288dd521c2379c039903b1b7a405c84ec3cf20c73e14718505d8a2a38c2328cfd9030202c405780a90bb642746e5905d2202418c6e090870402080c011802702b60e540af8dcf00ea) (ReplayFast.packedGroup 6 0x2ca614786071185239e2aa8dfa918738bc2f285d90bc2176c24b8489176d1c762ed807b216608046e78027033a06b46dc809f00622ca2353c45107a201c409985d90bb6029c0888de3013e198439a86dd0d4e0b8c87d46a788a238bc1478607058e0b942aa82531bf50446056845107a201c409985d90bb642cc1008dcf004606740d68db9013e00c432d865f0ea61d14321869d00b2076408d811105c6151c1398e188ca33f54353463185d63842148c291013d18061718e188a9337ec6f182bb0bce17842f185db01760bdc6a3822f0603081c18043898bce178c2ed807b03fa080405a81ad071111c608d81128717081471d4389817608ca148c65f04ef3f5402e42719bce34ec6f284511f9a378a099c1331f0a4162099c2710ca20a44870901b0bb2176c0998189030e09dc7c2838908e219ec3aa865d0716027a238c14d029e03341478d7c87130a4432890e12036239c318809e84ef04cc0c482710bb2176c0af827707123e141c5d089051e2ed42a48bb28713057c13b8291026606240c382710ca2438480d809f0cb619743a987550c8619ec35286f11f0a0e240668151051e386488781230716001c02d43899afa36041c1838a84ef0a440998189030e43844738fe282670a4413b909d04e21944870901b013e04cc804818507123e14328829121c2406c04f865d0eaa1bc432d87530c8609c46bd812308e20e2c705447181620bec0038345069e016a1c4c29121c2377a099c6610e6a1c7432e87550de219ec80d818b0266053c0a6800f031a0a3c7c2838b1c31063633087350e3a37846f386070c0104ce05180a902be04cc0c68f8502c2058c70c8d611a8614540248389072e025a0c6c5d90bb60a3c5da8bb31f0a181c82e41338bb237848638de70c0e11c40c7818d17da04cc46146658cca027a323c28f0b9e17642ed851508a2114c1c18bbf03de07c41c38cf90c0635022a3cd8508a23602138c29119ea06240c382710a8e191c7c29089051e3f246e6c3cf1b01191e87088e68a8f09c467a81870ca20a44870901b013e19743aa867b0d4a3e14318854702960034066901d03e1151e67a82710c62196c3a98689031211942ec828f0a8d18c632f87450ce2196c3a9868903120a448708dcd1bc109c667a818704e20a4487088e7028e05240af82770ca2406c058816102c60f3c7c28d811ac6351c091904b1f7e36e41018031034207ac35387450c62191c8824d4f869e0d12473c3cf1fe109c667a8189030e057c328829121c2406c04f865b0cba197c3a987550e8a190c34486a50ce23f8c7c281470292057c0c3818904ee194414890e12036173c2ec816102c6239c09190c521aa102c23b84830332353c28685130a2a386467b82709a9f048c328829121c2406c0f88b2d000a443c02d48e79a9e34c482588e69fc7194414890e12036027c32f87450ce2196c3a9868904ee37847f88d751fc6412c8414cf58ca20a44870901b0bb2176c84e8cf50316027c32d87530d12417c7f290031b093f9682f829121c2194467a909d203611447c28d8102463f9282fc6510522438480d909d172e027c32e87550d4a057c0a491090292057c328829121c2406c13b909d172e027c32e87550d4a11447c2816102c6358c6a3904b1f7e080c87c4cf5852242748708b970ca2406c0c290fb051e027c883865d0eaa19ec352814b001a07ac0f8820319ea194414890e12036027c33087350dba09dc05180af0c0e417c163509d87a24272883c15f052243845cb818521f60a3c328901b013e197433087550e6a1a9436e910722133e140b081631c6235a46a585151f7e080c0f75107a1f60a3c30382c70bca17642f085db031e12545db50fb9c3a3e142288e18972f3fc42288de68a8f151c0918b96a007048c8018190a1f3194414890e1203607ac0f781a10a2a43ea87bc203049d431e0b08d5691cf35d46988d711f7e068447350c582460422857c0a3015e093a82fc2e50495416614890e10ca240ee83e8608871714541c5502b851a3cca6e6c651052243846e68d8e9fc70a4487086511b1e179c2f28d3b02f2058c49d8de71b9b061c6ba812321aa373415e819092771764303845112753f260918dcc9e47402470845439faa1c0a13bc2910a8609dc31d8df29a8306a40d3852f1e650e0e147800f002205441c181f084ef19442a18d91052243846ee828f016202bc05485e70bc609dc70181871aee048c6e6815f02c2058c6ad8d3f207608ac7df4277a1c2377414785d90bb6181c5da84511bf60e5401381e084e309dc1388f328a870a4487080b10152179c2f085e30c760bdc6a0854305ce3784791802703560e541158e190a2a257a2a1c2910c7617842f382f71a82150a791c2911b5f02bc0f045438ca20a44870901b0d66176429e854317f9350612190248a8f38740c38d7c86030b9c1478a4685ff068c3314291860206142a386510522375470e8da105fe379c147909d05fe379c0d186511b4201c404f865d0eaa1a940f88cf58a2a418a17fc6511b4201c405880af0152176c1008027033a06b41ca8dbd1c6200c41e78f2285230c040c285e70bb2178467a82f705223f2417f8d411b96373c6e286071fc535066a085e10bce061417b80af015217642ed819d033e423c1008daf0c0e378c7f1c2e708a22fb26a0c3d100e217842f3818505ee))) (q (q (ReplayFast.packedGroup 6 0x3f8c2ed807902660574068802500463f0c2ec86571b02358c6f1802f023e01cc35d809f078a0f442408e308d77196c3a986430d75195e1c990e11fc6176c03c813302ba034401280231f8601d432b81110c124384881865b0ea6190c28a8d57005e047c35dc05b069e19d60f0854981660d121c9c6750bb601e4099815d01a23f0c2a483930cea40741e7908700ea176c03c813302ba03440628fc3013e196c32f87530e8a190c3388d510d7644046b98d55023e016235dc075013e197c3a2869d0cb61d4c32782030222182435985390d76198c0ee837f000a067c13980871ae2086c6984d519aee356c7f28dc48ceb04447f18d9d1b1a01d41e781110c12027c32d87530c8619d46b782730a722eda33ac1110cea033c87e8d508ceb01ec0888675221601646c5802b006606b401483031b2d19d609984708ce70b9c0c846019bf614546ee444d889a3cca2a4cdcf1b02358c139811f0ce90e562ed8079026605740688fc31aae35d408f9050872704443048393072a1454877439587263f2411a8de0872704cc2f285e31f7e19cc87082371fc215247f183df00fa0e4c1ca860109ad19ce7c28fbf0266400c7f082350bb601e4099815d01a203147e181110c1240747f88dcf1b02358c0d18273023e041c33987350d3e14e40ef501d8bb601e4099815d01a203147e181110c1201d41e785151b82355c80e8d74a00704443048d8d1b3a3f8c03a83cf21ba362c0cf85390cc53f862f385e50bb63f827f1c11120753efe7f18fbf016643848018549822218240998d9f0a9241f27dfc1111fc602cc05681330bb63efc803c3d51b3d3f8e05681330bb640847f19006a04302cc05681330bb6401c7dfcfc302ba008c06280d104023e147df501d84e6047c80f4fbf878a04443048fbf00e6027c32f87450ce214546e78d811fca358a7dfc3c5016602b402b8fbf1b8235d403a8273013e408c8365007878a02cc05681110c12176c7c2907d1b3a43740a381fd00ea362c6998203013e00c41cd9043010d400e2ed80ad02663f8a7f2c27320d53f8603c8fe702ba03447f080b49fc7057401190ac9fc302e40be4fc9822204cc2ed8d951bc23d5603c8f549f7f044409985db1b3a378c7aad03302b92e2e1738b8a9e47120470e46b98d761ae271fc2e70d71044608885d9140e14ec5014e2786d6137c1a54d7d8bce178435d82f70d7135061cb83fe9a7314545014ced87ba33b467a8cf7976a33a267ac3d51c352ed62ec85db176933b61ea8de499d714442858f3299d3176c6f38f85051e0f847184bbfa18606625dcc3dd1bcd2ed6147860717692ede810809e973f04cc7f0493b82c624ea378c7550de12e7603d823501692e6e03e83929347027c32d87530c8601740028662928714e466049419b82051c69c48e7823202cc05680710bb6008c06280cf040205440a6828f218d20ae04f90230211044608885d9026620ac240482f80fa0e52353c5d90bb61a9a415c3dd02211a9e5dc853f177d191e2f285e300fe0e6c1df85d90bb62e745cf8545173518c613984d98a2a2c6a26bc23701690e0e14785150bb6268a0d3c67b0d4a1bc40d3437b86aa0faa0f7c2e71719069603881a48353029c059824e834f0a3c03885cf0bb2176c22983830a2a0e1c0f8882b03de2efc1cb852f001a06840d481a70406180c0a5815f01023ccc6748ced0096027213ac19d0cc509be1398674834b0334139905a82233e140884147846a43a2088c1111c620f3c0a38e1d034a3754791863a834b04440d28de700e209bc4d08e0284df04cc2ec85db047218c416f41a5826617642ed9006828f04441e78071013e19743aa867b0d4a1bc40a390e10c8e379a0a3c111079e01c404f865d0eaa1a946ea81471bce145414781a303e1051e0888dd5079e01c404f86610e6a1b742298cf90b9e051c70185550a9e154c71b8e3f06f60294059836b07fe0e5c0d284d705923d5413a826f0a223cca26bc3cf013e19743aa86f10a7614fc1c380110cc506962a78071051a069426c84d71e650e262da8f3286f704cc1ea8388828f01ec32e87550c5a196c3a9864f022201c42ed823521d207f41008d4b04060674016850d01060dec0a380128a9301f42a44601860a02e41e1454987a6030405a45138a7614fc5dc814912810b1e2ec82c68a1b00b404342c7928a14e44a141119f0a11441e88071022215246f18cf508a215246f1811107a201c414786070a1a08dc6fd809f0cc21cd436e82c68a1b11442a48de307a201c4227c09f08a2373c2ec86070bb60a3c5df85130a1a33dc22785cf0cc21cd436e8ceb05911526088845107a201c411e82351c3237ec303809f0cc21cd436e8549058f0b9c163454987a201c40888451046a37ec05590b31b9e08f470c80b30d4e33dc22785cf051a069426884d5216a38d20d2c09f0cbe1d1434e866303ba069413a854f1e6504463538451026617642ed811111ce18046f185d90bb60a3c303882f016a03042a448e787a201c404f84510222378c09985d90bb6180433087350dba0a3c30382c705ca1c741738dfa8e3b029c129411188a20f4403881110e391a9e22883d100e21a9c04f86610e6a1b745db8de311ce33d670c823f0472373c4d08dfa91cf11447178e27046e239a5dbce2f046a239a353c45107a201c409985d90bb61a9c38e8de30c02) (ReplayFast.packedGroup 6 0x151e2f085e702660bdc138818a860301c46ee8d3b02c60b9c0cb891512261a3c1c090a484e317842f3813305ee01c42ed81a703d60104138828f089e35f422882e7171a0e0404f86610e6a1b7470b860506023842227ce03089b114435c427180fe17842f382f707be37741388e3e860304d483a41eb8bce17942f185db045e05e40f5828f089a113c22883011a95113e2ed8b8a889b176c69f8e0302c6114448641eb9bba34ec6f3816305ce114448941a78222176c6858d111e9a0a3c5c5414f816e01c40c5828f0346113432e87550cf61a940f582031776069c0af814f029603342a3444d87c243cc71b43e1878e027a0d3c0b70bce17945dd8177019e04c4089418b8bc2179424b8ddd1bce3794173845109122f92099c5db026602a4057818b1b3a01d481d90dd028e07f410083cf1b1634cc1018019006e0e540888d03073a0e6c6cb8f4b1b3d062e09980af015204442ed80710316345c6e5908f2112069c6f0820116523884163c4d50cc5069e0c590890266372c8478e190222345c0518515034e0db422681111a2e01c46a1809f0cba1d54352806703da01141048db2834f04cc0c58dcb1c3214542bf9089211e044468b80710162028c05485e50b0e178c04f865d0eaa1a940f68203034e010404c89a1077213941818369068d069e70d8e190bce17942f18d43077e05e41cd81631239062e09980af015204442c3857f0bb6062c68e8dcf034e360413982c71bc608040138b2909ca38d47a48b40858f17642ed828f163e14ec58d41a78316044468e8133015e02a42ed81871c62181c0d3828f1bc608043178e0a834f38c40888d1d11860f7c70581351f61062e09980af0152179c2f285870afe176c0d3818b21ba051c1008179004e0b1c49d8071022234246808d0719f609cc1e7803702c6240c822837f12010b1e2ed8133015e02a40c58201004600640fe82030bce17940a3817921ba079c2bf81a700e2161c2f183e1077e2ca42728603058e239c1398dd30c8e2502163c5e70bca05e416182c7029241a435c90a301f1062e099818b034e028c227911306da113422785e70bca176c0bc8b45051e1454596890f171a41a485190a0968b173c2ec85db19de370469d8d7504e6058c48088f912060a2c483418b834e062a49dcb2909ca3d220d3c133014602bc05485db030e069c47d836d20822d1400c8041040224ea5a2c0a300cd24ee49d828f19ee176c2288d4b0a2a058c487493b9a7624ec6f348fb8222179c2f28f4d1a462ed4685814702f224ec67d41a78266061c05180af0152179c2f085db168a069c100862f05ea094a0d3c07111f62df467483cf034d2df62288bb4968b17842f28497022217647a68d231a422c5e30384891971239e2ed8d8311ce34c247dc5e10bca125c2ec85db1bca2e5c6f3848916ca32e41618bae91cf058c1cd890a8caf12245d746318bb62c6c58b837f1621113e0888d0b051e113a0c5c18b026704442f285d90bc6176c099807b028e08d410080190c6236546ce8d031b1a34cc05e80b5206e21fc59488fb200e36841df8da50736181c26a8c5e8c63176c099807b046a080408886311a2e02f405a8b2919ea1544710463180e2176c099807b046a080400c81fd0406051c86e903710fe239c05e8631016a23ec59486571c6a2d062a88e2e8caf178c2f283bf0cae180c1398dd30aa23762301c6030a724152594c0bd003226861b7806691f702f41a1806691cf04441f08d1c90ff03041ea80b487c30f3c1f0462f817a18ba301cb6916fa0dfc5a2428d851a180c79946bb8bb2176c48388f9057e23ea335c0c107ae02d2318c5db026601ec11a86310401195e2f185e5077e17642ed85471b0634c41cd8b9918a20b0c5a0463180460462317c01910fd0f860888d211a0e33ec01b839b072b439c0434133a03604442ec813320760e541f08d171c3202f428a862f090213660888d1721f6195c1b680670086010481f906912710f862ec85db051e0f846e78d8104e62c7c30382dd1c610f8614785db0c5e0f8426c85d909021812317c3dd0c5d1816228854704e6375226cc28f0bb61362227c1110bb634243188d00872b40ec09985d91bc237046ba827305ba0e52226c04100cd0e562ec8de7172e181c5b7428b851a114c3018cea831b1814145844c826704cc81d9037031a02f42278e1921f6145432b836d20820e5449c81631a85195e70e85e50bc2125c70d84891969113e81b903b2036195c83183d1089e2ed232bc28f0bb60f3c28a81a7176518be1ea862f1c322ca4718462f8bc2179424b83c50cae387467481a78c5e069a32bc45119da122428a8cb4831b04442ed8d171a3a0a3c28a8bb3206e3d32099cde3079e363c80d8133031a027a29ec13100c50e560208f52831b176424083cf1bce11440c641339bc60f3c04f8bb90cba1d5433d81331bc10e4e2288e1082671144473411f8e6a19aa088cf85023e04cc2ec85db20020e4c088853d0c110e4e08f86bb047a0e4c03980751bc50e4e08886090726047c32b86bb047a180404f865b0ea6190c1ca85151342373a35dc5db02663f7c08f4657872604446c88d9d079e04446ce8075023e41c47f14393973e047e1c990ef072604447d58d950bb601e4099815d01a2358408f90510c861d4c32d80750bb2027c1e283cd1e450e4e7c2839321c2)) (q (ReplayFast.packedGroup 6 0x176c7f3815d02be031426c450b80ea027a26cc65b0cbe1d4c3a286890ce2041c13986731b89114e7e18d7705ce027c32d87530d1206640c8848702be36140c18fe684e307bc2f385e500c641d40518270889f034409b90a11f5d0c0635c81450c120e0403a8fc300f204442ed8d091a22340413982e7013e196c32f87530e8a1a2433881a719fe03440ad827f02be3fe20d3c0c7023a041a0a7c14f02660c0470c814521c2069a226c231070702e41294301829e04cc0a28609215a009c1808f430266053c85680231f5e060c7e181450c120c0400c80a30bb601e40ad85e50bb2178424b83831b0238c4243841f16b62ea41618ca68707018c08d815f046e094c17283cf00ea3fa2180c14f21c2044468e85151a150b7603c81830cd50b1e2ed90c884eb044468a414f8266053c70c81111a2e07bc05e80790bce17942ed806304ea051c11a82010046056c0be81371c0d09d60a281a79b6218220cbc1970d71053e099814f03de02f403c85e70bca176c03181a7028e08d4100802302b605f48518252834f04cc0a785e70bc2069c17a82c7029e02f413a41ef808607ba163c0bd1f86179c2f1825504624204020813d20e909d603c85db04a609d4057908483df01e42f385e50bb642a20d3c14f034e046c09b81450c1207bc7e182c683df179c2f2817d03de3f9a163c07f00820a2c16e8dcf1bc638d40d180730ede0b1a16ec07522060f3c28a8dc11bd609cc26a8bb6851702f44d042758bce17941298255015e087c138c17d1fcd07be0c181450c123f0c03c85e70bca17642ed817d02b603140f78dcf1b02358c7188d4704e6181c0b2890683df01d488183cf013e197c3a28671020e09cc28a8dc0832f0dfc6bd819704e637220cbc1971645069e05e80790bce17942ed80631f96005c02190a6829f05143048fc300f204442ec85db1a123474680807504e60f3c28a8d0b210e43740a382350402080c6838cfb004600dc1ca8faf06fe060c5b786071a4504ce09990e1029e40ea0c5c237049d053e09990e10222179c2f1814f0316345c70c8df31bc214540d380bf03de019c0218045008240fc1158d3720d223aa0f7cdf30222345c1bb844e834f062c0a78270831717842f3814f05ee04cc87085d90bb6062c6fd8de305ce07ba0c5c5e10bce053c17b8133034e062c05f828b051e09d4301428b8bc2179c17b90e11bba0b9c16e8de7079e406c2ec809f0cb61d4c344830100ee0a2c23b43019bba0b9c16e8de70bce17942ec817921620c0216ec5d908a20b720c5c133029e43842f085e705ee062c2f285d92221062e226818a84eb17942f185db0086010481f804720d20f04486890f06fe242a0d3d0e10222069c688414f8266044413a814f1a2d09d60998111070634740a7c2752226053a1c1c14f02660e0c8898275817a08dc87085e70bc6093c84d827504610e0e08890e10706342a0a7c13321c204440a78d171c32378405e851509b1053e09990e1029e38c46f1828f0c0e230c09990e11bc6044468e85e70bca17642f182752136351c0bc82311b72058c10488ee829f04cc47d80bd046e438480d85e70bc6426c0a782750462093a13ac0bd0082180a0a7c275078e053a13ace3716fa37920a7c5e10bca125c0a782751bce0a3c28a81a1201607c213ac5e10bca125c2ec8451162d053e2ed8da91b7a0a3c22886568267053c6c68d9d00ea04cc6ca8d910c12176c173903b00f60f3c35982030a7209d40ff428d808e3d1a0a7c14f02663864038908908a6381c6f98dcb013e19743aa86a50222345c13880bf06ee142c0338de1002a0a32285c1111a2e179c2f281a30a2a07b41018205040e36cc6a18045177641d409b817688a737cc227c5531c410a3605f85e70bc6176c1bb902f00ce0064020823303fd09c66f985551c3506960228066832f176431882bf1695053e09985e70bb2178417b814f034a373c6fd82e7032e38c40c38d81212209cc29d8b30834b053c05780a90bc2179c09982f70bb609c42328187034a07f40f582030d7201c414682e721220e04359428d8d72114c2ec85db1b8a33c4876828d165a3ce4227853b163d113e35c85d902920afc35d809316950a3635c84530b9e17642ed828d212106962f085e705ee113c35c84530b9e17642ed82e721220e0488185150a22142c6778dc104e606945878b310b5a40aa227c5db0c02438c7f942718bc2179c09982f704e2113a226c28f089a0b9c227444d8bb614545c6414f8bc2179c09982f700e217640a78dfb05ce151c0cb8e3109020f14226419780e217642ed83d10c0e027c5f68b910cb605243a98689090e065a2a3cdfb05ce17842f382f70bb2176c6f181ef851e44345c6414f8266053c0f7854704e10a36288850b161e0a34598454785ce01c42ec83cf0902113603d85db016607f410186b28517120c05b8041032e06640af811b012e0fcc03242718bc2179c09982f70516113405b80410c0609c2226c1110bb23d3469182e705bb181c5f6428b8bc2179c17b85e502f2173c2ec85db05ce113467c8d4b02c6244c484891905162452138c5e10bce0bdc22685551c6d07be2f085e705ee176422682dd1c0507ae03d85e70bc6176c7fa81fc829f40dc0a741a78222176c6858515051e07ba0a7c1330bc2179c17b854704e207ac0d3814f16fa3752301c36d00cd) (ReplayFast.packedGroup 6 0x1bf435c474d819e044a3a2c01b1eb91ad603786b4872b01bc1ca46418ba219023a1c07321a51d0603790d88c570904315473f8b3a3d9239bc59d1ecd1cd62ed8f8c8a1b01bc28647338bae41fa394c04f039d1c9e2e88fa68e43176c7c545198ba6146222ec5d508b911662ea845888ab175422a44bf8b2e12fa0a5c0710295021e037808683db01cc0f6414d80e205320a8c07102a1020e0378082870f01d41c3438580ea0e12042c06f01091c7e1f38f1884d7166c13542698b3609a2136c59b04d9106e2cc841a84cf166c13341f180e607c22e0c5950b810a4e2eb829288b7175422d44578baa115a14cc5d705310a5e2eb8296852b175c14a44c18b2e130225dc597097512f62cb84bc8e2f1d343a146cd8e9a1b32386c74d0e4d1ace3ad86b28e171d1438546958e8a1a52334c7450cd11b9e3a9904c8c531d4c31446e58dce1b9236cc6e70db11b1e37386c68d631b9c35846878dce1a1a383c7210e2d1c1639087068dfb1c8437e46fb8e7e1cca37bc73f0df51bbe39f87288ae71d9c2b946df8dbe1c12375c6df0ddd1b7638f87368db71cd4386468f8e6a1a3a316c7550c591aee3aa86ea8d271d5434945df8ec6177a35cc7610bbd1ace3ac85de8d5f1d7c2ef46398eba177a2b9c7410ae5004e31c80128c6b18d4009462d8c5a004a314c62900251a9e05b8fca8d4b0f54713469d8b36422a33dc5d521a119e62e8908c880b01ec202467180f63e422e6c59d0b9919be2ce8f5e8cc316747b0465f817e3d0204ec0770139026603b80988993167c264439180fa0e42100c07b040107e603d81f883f701ec0fd41fd80f607f232ec07b1e6107fe03d81fe8c33176430c46178bb2185a309c5d90c250a9e2ed82a68c23176430846158bb218522e3c59d0b8d025e03b8096812b01dc04a409b80ee026a263c59f098d133e2cf84ce8997167c26544cd8b3e13322e5c59d0b9517262ce85c8855b176c15642a98bb60aa2152c5db0549055e03c815682b701e40ad413386f204ca088c1112069196e1858f6a8caf01147a9464f817e40ba323c1111a4518c60888d208c5f044468e46058222346a300c1111a21173e0888d0a8aef044468445478222341a29ec11119f5144e0888d268a2318742fe450f825e064a285c11b213d114e86d805882eb1cfc357417382ea17ec0b943938a6a08aa180c2e704890b1e13990d484e3012407b41479c2e051c7e2418d851e3f1416481478d3a1d1436d4133813e41e404f823900ea179c2f285d90bb60b8c7de80a9030a06241c990dd028e3f3c163817904060064099850b031a09c4304418d813e3ef411c85d90bb60b8c1c98fcf01520b1c00c8075030a062486e8147040604cc2858301031904ce08881331a010c0604f82390bb2176c171818920120c021c9c4530726280a285c5870afe2684272439388a6182404f82390bb2176c1c94453813e402428a8dde889f11ac53d439385c60624804839286030e4c6c942718bb209c435385d90292144c4a24271998a07be29f8cbe832f1b7c37b418d8a76250a0aec0451f11053e021853c826704446818f4d1a0e33ec066803702c6020c0a6864f0ea619e204fc09f1c16027c7038133029e027c13a815d03de05147e186090bc2179c17986b90702065c1388faf015e028c0c180630236142c0c642719f8609c20aec13303de027c7e1815d0146018c180908102790c062f285e3077e3d2c1e0415d8266027c7e180790bb60574138c0d1027a09c20d3c06f041600dc041409f8266051408883010bc2179c0a782f702663f0c08885e5013e34746fd8d81089e0b9c0d381831c62125420f848717b9069e7e18d811ac6031c0888d1d04e2046c0f785e70bca3f9c0af817d032202dc34680670e8a19c4084841f217e38c204fc14f034e43842f085e705ee04cc04f844f04e2046c0c68453015e060c1e7850b8bc2179424a850b05ce01d403c85db09b2056c0af8fe88a1717642ed8e03083e121c5ee8ba9057e329a26cc02303c1114e1e781331fce057c0a785e10bce0bdc870809f04e2046c0c6807508a60b9c7f44453826607bc2f385e51fce05f405b8067029e43843009097217e380a0c6c075029e04cc7e18dcd08a5027e03a8fc30222344468082e7031a33fc063811d09b2060c69183cd013e196c32f87530e8a1a2433881990212119c35c44d9822201d42ec8fe702be064434787350cc2027c1e283cd0902348a0c6c1111a16344467385e70b9e17642f185db2102034467d822f1f5e081c5248a4f03062954523850f0a2e063469141a78266051408881a706033eac68b8e1903de113c03a8d61018e04741808fe70306387487883e1883e20aa180c5e51ac204740888d170bce057c0be80b700ce0c041b68e1a860301d41f0848b1fda196a0d3c1331f8617842f3814f05ee04441808d1d1b9e37ec6c081ef089e09cc17382711ac6069c08d866f0ea62c9434484190332388c2458f4b1c5d0c0609985e10bce053c17b86b9028a182403a83810602113c138811b08a613640518511013d1366099814f0afe17842f382f70d72051430483810602113c138811b03de0dfc2bb8067069e13641bb85c70501136603a84530a16196c32f87530e8a1bfc33885110306151c0af84d9018e359c6b4848507d5151e03c85db02b6419406282730212107c6ea451180f2)))) (q (q (q (ReplayFast.packedGroup 6 0x36c08c492587ee125a47ac2b902f22ed406886ce8e2b1bec38a488191ea380c44080e91249380e07280eb116123d644e88f501ce2b626fdc1e3003e02d26f9c5db055e17f26f3c5bb0c2137963128f7c9bbb010c0344dc5894212ea6d4c461092d339e2cb88491ee21acc10587390ab51f8625587e090bf1bf4395484f8a5e0204424c6af0dee0e9a3a9c46908a91c7e3a9871e908f0ae429a8093045d0cce195833300511dd62cd877490233bac28a8ef28e771c3439d47c389d61f0a406c6391f32099a400cb8d00b91ffe2dd86128fc313ec26347dd8b66129479947bd8576184a3d3c25f0586367a3bbc0ab003e0782364c3f30935052623183be81ef379c07b87cb02921eac36487dd084e1f82364c7a70ffe02ac00f81e105d601dc03c877702e61b243c1477781c2371405680ab015201e43bf8ce7109e21243de46c98d9236a414787768fff0ad403b807b045e08a42998dd48ff713bc2d48f2e8ff312f43dfc6ef0d851e3e12c8268829305243d5477f856e36f20bdc0e102f51df627787be82cf059c2ef477780ee01e46f28da88eeb1b0434e414981ee1f2c0a48dc50f061b240f487c68edb128425e46c99bba058c6ee807700f605847304149856e02b405580a900ee01e46de817319ce038436490930d8e211c2eb859502911b2640084390ff103de13e8df301ed052629785de820b0dfc22a40f784fa041407b8777101a10a44084105820a05243ba80eb0ef9052607380e50ff104163b6878701d21e3a07bc7830f56007413e801501ee02ac00f81e11bce1dfc12f807b00f21fec13486bd0d921ffc082827310be052475347ff9d460a3c75047fb80f21ffc3fd8149020a3a82364c25f0d921b4414a814910be16d47d0477f84be01e43ba877f04d2052435e8ea11d4e1b4413982949be701dc00e801500f203f40b94deb802a007c0e74de59bca09cc75081651ce5379e054801d0231379603b80791d4e059473a4de1977208c26efc6af0dde12ea6eec07700f601e473b81651d51376611780ab0142094a6eac015003e074a427c51d0a4e213a6d8c5d70d651fa628e85290fd1367e2eb8d9e9b5301dc03c8da91b61374e29386b88ea31b1c3a84dcf8cae0be26e6c403077d372e12d8f6c9b8b007400a80fe9b8311a422b450d805a016c86b850c9093097c2ca85d708723db43fc4847909210e44234dbd80ee01e423081789b7305940b08e7e9b6702ac050824e8ea31d442e04db19d56059473c4da982c2058c7334da5809a02626d0c9e5139a0c6c4df4d9f8a4607a43ab86d1052506e60dc81bb0b25365e69982b9012d365605184009b2703042004b4586062d126c8c0491b1f02e410b80989b1b08d41274d5587aa0ffa3b2c5251aa91d1e3b287469b17102422b4d85894212fa6c1cd75016a01e47c14d8187360e64734474f84863cfa31ec63d0e9d049e0938e589afb14541c34d7b88123ce26bbd0d7010523be01e88ee9aeb01ec11e80b48ccf0d6420c866700b535ce06380cd1cb5199e33380ee9ae30374367409d899a14c4299809c9adf068410281ec9ad305fc6b3c0d702311cc61ec8730821740a40854d6383020a8411e82d88ce30a84338425581720262126c255014a09326b0c463012605f26adc97b09de25d26abc2f9162e126a6aac49f0979354639284bc9a97118424a41018c4617f207dc101002e03ea6a1c5250ead34fe05d84008e630c2c1a341678d0e059a19ec4bb0e1a1cc219bc33700360cf269bc6af0c7a156a699c0bb013134c618283389a4f096436382669a471c1435c4d218a3e33ba22ec46d08b9347615f829699e3149c67844918c4a124213dc259058209ea68dc6af0df6146268bc4af0051345623484589a2308f416f4d0b87ce342629383a29a0f12bc25680289a070ac42fe4d018486083a67fc0eb02cd33ee37d86ae99f31d5c12d86d1053133de37b871499eb096c14c4cf180ea01bc6784cef80ea01cc6774cf187ce0e8a677c4a10a3133b6204845a99d701d41e786e699d3005c0e74ce788c63e5c15b80b500ee05e2628c04d012d2f965cd882f060a3d6a5ddc04f03a52ee62cf81d2976b11840be4baf88be055c00b80969753010404b44998a6a0f02249c4990bda124a524c0831492064a5cfc0bd008e3d42229c2e708a52e5e01c839f010d2e4602480fc861f00c402e430d861e0c342c94b8d9ffe076a5c5c40908a92df60608252968b0d9c1a34b4187921b9a598c18501691d8e01680588e53013c3b1872885df0bbc2fe4b2d80b6435c04246e18dc20ba2594c48308f12c8e1e583ea963f08e41294b1b859a02d258bc239031219aa53dc0cf0231295601283449493413c3454a4787ba0d324d0c3dd06952516334865292830d7c245805f1277419c0c94919860624561ee83449227096c149490f873e0212486c0bf1eb1242e1ea83449213099c35f86e305d1241e245819291870d9c1a24227898a230a112c227044a17f2481cffd09aa40e2480c487083e064c861810891f71b9c7f548ef883203ba475c1af039d047e08f863491cf15cc35e422d808a018a114c22d0bf208a2461c30306ce0cea3b7cf6f097d1d9e7ce84548ec7008c07f47619faa017a3afc4c503a11d7605d83b501311946181833a8613194402e430786120c1c2c9475b8c363d5a3acd0a102251d561b781a48ea7) (ReplayFast.packedGroup 6 0x38bc25f5091884e2d72847c1c51ee309641334d55863e14842cc86b90c723dc437e870d074a08246aa431386220c4a791cf230bbd423621384391941299628f8a649453148c2908a28a117349c2ef4c5798ae14b42958a6698af2a542978c5694cb148c2908a64924310b4490508984b2420261cc42d18712f765e88bdca10b109c57247058846312a2b4c31f01d61ae42b482690e0a106e2b8841aa10702ec04b5081837e099a362c5850e4115a636286c70e0a177c2b4841aa03b148480e5035a06a2c2a497c427125d41fe2e984a10a3e3dbc25e507d8622037c7ba882e9a07176c68150798b5a11b43205075905e0f4c1e1507181620b82836c46b1931040615a8100960b16542cb8b04a0d7186c7d55069846a0802832c023004a0804059882ea08b02bc0589044a0c7009400d80fca0bf008c367505d880e1c5a82cc25904d541561978d849fc717447f143f587ea02d2828c59d0c4217f27d1c42d18d5379e30e8de69b97187c30848279f46244a395c5d70b36372a38ac41b0e0a1caa2afc8270aba157c28c871508b5209e3ab8d1b1f3a209a826cf3519d941161008027105d40ce8198adca087109c21e8c16a08310e481fc427194540ee19787e0a06f05fc06b8156a06b0b045524fe18ba23f82499c427126540ce29d8ae09d531acc31c87491f323aa42e0502f8ada346a815c49f09d214946ef42f189f20bc2814cc93084632ba811c53f17f1408629f8c8c915310ec454501d894a346a80dc42d08863012805c4090ea53ef67de842515c91c4e7cc8712a013006c0e94f8d9f1a0502803c4ef1e5d400e124823282031674080500184b21f727fcc539191d3fd60d684cc9fe7139427e83449fe30fa461b4fed89fa13927f5c4370846305a7f4c33107853f9e19a81cd09993f962ca859915bd3f8e2778fe18d661d2484c4fdf884632b268dc5d31a353f2e11a82529f93165c7b84c0b98d610ac6054fc5981a3efe2158c6c978b10dc2118bc49f7b10dc2118abc9f6306cc11d82009f5716dc30a4fa981a203fa60cc4370872108c60c48a9886e108c4544fa79c4622d47cfc42d11593dc62e9851f1ee133e62eb8cf89ee3128468d4f418a4a3362554c5a30b522aa2765c4391d43108c5764e3189d238c247ac46111e903c601e80f09bc317c46f04d558a3e3dc2043c037010d2ebe0608d548e8311845d7445d8816117239bc02d0e8117362e68736870b0f1c1c2447d830611f26cec18302ad365e01a8f409b0b118c7504cfb8a3e36120c5c0bd03151d96274876499eb0b043934cef8176365a390c2af0e41212e03880751f0a36720adc5db02b600940ac80b1105e060404f483d8c363b2a419c61b1f3d197611d865c904f15b422d482180e201cc67a47e785420bda3d9c5d10baa21b2356c07510c23c6c434420f841e1e8214cc59b0bae1aba107c7c50a360a64107859b0bd601d403986ad19de14ec29c85190f8215b43d98de70fce119479c88668fcf17ac6f384650a663ce43f147d989f2171a3d9c7eb0a6621e2356c51b0ba6166c67d420f8ba6166c03a806f00e63cac10785550d5e1bdc1d142998b3617ac28d807500de01cc14c85330a6221343ec85d319f614ec29c851910a21f042b785bb0c261ab4358cf2b041d1ab615d82431066367c41042998d5a166c2f5851b00de01cc42585350fce21dc2e986b1041e090c41e8cfb0ba601c403a80730a7614e428c88790f8215bc3ab85bb0da2184c14c82cf104d1ac62e98f2a8d5b1ab43ce85350f651ab628d807300de071410886ad1f321ac42cd82670ad6177a410c821059e21427d0c2cf0c253e5e11b81e481e310640784f918046005c0e94f8d822e29ec0a1409b8176026a7c5c20506013e260d181de9efb013c07f4f71863e36127b5c51d0a4e149462b4e278a5229d2711ce231c4d30ce2788c3299af13c427684f519ad3d9e6188c350a7230da618c53f0a7630c27b2c0bd04a53d864e28c3389ea285a616c31f063a26f25f7c4e909e213bc6194ba9985e13ac61648e9816e2ea2472c043019e04c407c48e391c623a418f88e4872b0f2c1ca44b3896600a21c2c2fd07320e12202c1b308092f5e01f835309720c8a23ec3db08f9231e46388db038a23225e8cbd717a2109c5f74bd7884610b45eb4f5f830a0b827aec429085e10d46414f5b80d601a4053801b06893d6629584ba9eaf09647994f5388c605f234ac6530d2a07227a8c19f0cc53d3629284c09e97073c2664f47856605da7a0c165010919f6334867c928b00d44a240878416021a178c4ab098d0bbe17882ee9e77067c0ec4f3183d23c72791c6c704d93c662e08fa904d11d1e3a390989d9716dc2e347518ea21e3a1c5c38b0b9d3aae099862e9d5315941344ea789561322752c07120893a8e0918eca928b05944a2410b84e6042a750c53501260f0a73fc6bf04cd39ce0e2852d09812516042894501dd391619186bb0c8938fe2998f7e9c6f14cc2fe490984b2242271ac8e704cd38c63b28e2f8f7e099a713c1251c89388e09181291d4904360ef8fdb02191b96160872705d21b943b54d6185723582125c2150495388615782f69c3b14cc2674de18bea378270dc2b1054d38660cf81da84ef0fac13b87029c2f010405b80649c231bb43794e0b87620c141c84e0785663cea0a8c45102a10c4e18985929c07)) (q (ReplayFast.packedGroup 6 0x2b5a077c13f01de28148a691310b361ae437e83a508123f7c0a589db06fe3ce424283a10832452a20ec2591ed9052e8a683a51fbe10242cd91310c723e6435c870702be0a2462a887315223ce45ba8f7104b2070c0e08f6d194a10740a543a5a29a166c89886b90e0e320c6488c4106fe4362077c0ef074a103e21c89e0874b31cc2138c9681df04fc17680ef08720e92206c4ab09950e9681f8a6313a6109c89f8a7d0b36175421386b90e0e102479380710c723e640af828916b6096479982671eda12a40e1814a823f109c62240ef8566057c29783a5139a129c4f4837f088e166c2ea86391f320a2422c87db147a09642d48f711eda00ec2b1856d081a103c68d80ef0342047a2b1c59b0baa18e47cc8f710076096435c87071eae12a40a5445986fe166c2ea86390e963e6435c87070dfa158c12c85a904ce17040df863509ce0c5426584cf0b023fd42f5814508b21194308456386fe166c2ea86b90e0e3c6c5a644a7939a0e9429789e906fe27b42cd82b30ac50e9629785d50b360d3c0af84b50512215c5388c8118760dfc35c86390dfa1c1c7cc8b5104b216a41348267038607040a5856d081a103c68d862904121ba419283a48297175438b8f27094e03240a55177846a0bda817c46508a918d61bf83a1074a1214104902f08a9052e0a5867f0c6914be8bb852f0a4229d28bbcc3f0a4629828bacf351b15456e2fb8176945328a48ad8a32a2e710247934dc18032009c19c4cb58baa174c65a47359fea1cd426442118ba60842629c4091b81298e62985210a46298a629cc530a5e2a3a8b8c4af095a455a8b7cc4f0632307a0d7c2b31fea14c426384c9065a06bc8ab4e278a3a389a89ac5d50ba631da895c4630a62006c047833520e942768108c92a03709642d482789feb163c25790ee9f4f0acc153858d04c2455a7a3c0fd1e8d3d2e65b840919053736054912a983301dc03e80a1015a373209fc13f065e0bb22c6c07922b10bb62c68c1920360bb20fbd155054906f60de81f7016916367a5909d0b193d2e6348c8308623022224c079003e43ba09fc13f0a6211222c6cc29084a3292224cf4b21ce118c29882b320ea112403b808f0b0a182c7fa82a4827f14c409f8f4b207616f4224c4630a6241d42c68077011e44d48ab42ed98de10ac607413f827e14c47a5413f889204fc873862708c614c4159907500ee023c70b8ff522ae455401182a501fa04541768c191f4d11262988f4b027e439c31384630a620acc83a8077011e385c7fa915722aa008c152811501fa11241768e2311893fd67fa81f722ad1636159858d0b22104426681550e6904fe298813f1e97009c00d84ad1e9504fe873862708c614c4159907500ee023c045916f0772100c05980b122ae45547fa8023095e0a947c18119098e133417681690c9e04fa8b7c53108c641d4047807721ce0acc417915722aa02cc05880231fea04641528f8305da05a434c813ea2db2c2c2348af6a2d70b3c41951699736459e1ed909695d72bac217889ea2cb17542e98af6a2c716a42d38aa2a2c3119c576515fa2be2bec2338aeea2bf11ac2348ae2a2bb2bf429d8b00a2b714bc5665159854e0aa403d9154a29745342cd8f6d0ae209648a5515785664554014815521dd11268ab8435089230528abc8ab086222e28aac26104c600a28a9c5a90b4e2c9a8a8c2a70b0a45027b6c59b1ed91b16362913aa29f0fa47904bc98baa1d5c7ce867b08b62f241bf8be0a29b17542e98cc2a2972db45b08b49170245262338f38a28f17542e98be8a0eb41d41e051458176100a8a1c5850c25450630f8fa0a27f169c2d48b5aa27b03bc7e98192a277187c1678614a2731d5c7ce8f26a26f0dfc2b151358b3e176c13084af0b25446e28e911aa26714742948a88a23b147488e5131a26214842918a68a2632a6c2978c608b9713e42e54a678a3a299a897c46b17b544b60a282a6a143131c85084cea25702bc0c48f9aa07714c481d50e78b3e14c47034753837e3dc45b145638ba61d5c7ce86af0df611a468a8753028a15b42b185190c82079c87342118ba21754662417b8b3618e43578f9902ea09ac108807f02f544a621b8c36a24f14a421b8a5ca24b13b469b512385663d4a890c3e701020e8a88fc0e1028a05da88ec5291535446e2948a9ca2330c141c74a678a4e14a453350978c36425a88bc5290a4a2a5288ac5a30b522e0a889c243222307144845099a13239fe79787490ade39fa887c5651c5d422e0e2908aa21b102c22a506d88d241b2884c2c10cf1441e0338140a20b07144ac51039516423c5b6510196da2fac1608cc6a1fb11a467a50fb838a437287cc1c512c143ce2368469194943c62e98638a1df3e0c153823d03f543b62c282a6a1d30514873c2bb0551438e070878ea1c310b463650dd8b36422a86dc2c11e7d32162cd8c8520fe29ca7facff503f5436678d8c6ea1ab0714869c2c11211434678d8c70a193102c63750c79e362b4a861cf6f1b8942fe25085d30b323d5c5204ff5895e3fd2858c6c72161381e2ed8e06a16b148c35c50b388da3282858c56504cd42a6273907f838a41fa853c15705c20aa26aac5d31aa915ce12c85b30ae5345e26784c9066a345a852cf7116a91efe3df826ca14710b456950a18b1e1cd284ec427087a30527efcfdf19a5425e2db8610897f) (ReplayFast.packedGroup 6 0x27fc2e988ea83df20f427384bb13d2134c45588570b3632144a181ef12a5215e29c8ada8977175441e84e709a6166442b89510c721c344ec83e71a6e12ec54a824317e512ee18f8e730976127c54c495189a62b345818a33063e0f9c67348578812166441e84e710ae250c2438f389287254483f89d491d7166418f90c2915b102c8a448ab97a62ab452687358b2e41fa269ca6518ad10462ed90ef1f06008c0138411037111660bb8b9102f111162228c05085e229a1f1c4d3182a10a445541af8ba642d2077c3e3035e439c30d80ee835f0f8c0d78a6701de459422c8afd15e22b2456b84090b3245ac517861b1562090c39a4459a2d645945338459159a28cc56e8ab507ce090c2cc8d37113f139c41e4459a2d2459444f8ad5155a28ac562824306fe0f9c22c8e2d1bf2364c06080b304a1227e30d85b710ae14e43ec8af490af25ac204859910ad21ce27f883c90af3ce43a9c465212d1cd63598f390dc6119417482bb1f551cbe1218f3f0dd30aec41944ed848626aa1f1c1af09da2bf41f1872f09da03bc1f184ff035e299c8b68add0dd2198421d889e8dd306bc56e85991616084455a86b30ed233d455244ed8dd206bc27646e98dd206bc8ae46e987c61ba4397c32f225614c407782b309fe4284263807922e11ba629d81af15c206bc2cc840915a2457c79c45b387a62e6a276c53b15f5134e212843f11711116215844511590f8e0d783e3157e3ef456b43e387c610dc81943e3958614ec56041af81de06bc8b580ef035e188c87385b30dd20f8c53384ed0cc2134a276c2110c461cbc2e385a10b7240a4276825920a51cbe2118c9a87c708441f186e90b3614843ab8f9d0e5e27841bf853b21a11cbe397837f1e36402c4fd472f8a76281a1f1c0ef035e16cc374916b0c46439c10883e318c630fc5a38c4f0b5e096453384ed88d210242cd82b31e6619043ab849d05763e74629814521da13b2330c27d0cc10f8e31190e707c6188c2dc85c68b6703bc0d786e909fe13e48b585b30a7614e450f45b3a13a10dc7b343e38a7614e462f41af81de06bc41e86e901de13fc1f18bc5178610ac5e743e38dd203bc0d7861b21ce13fc27c84e714ce166c2d985d30d661ce41f1872f07ce10dc2118f1f14b51cbe53386b30e720f9c2ad86358486254a2d9cfeb1f891516121895689a731b421788b287c7254479083e90a7230020f7c37f0b36174c35c87070bbe1b1c80e90971066119415d84551e7e15c41028266835f215c37481ef035e134c29d8a07095614ec2cd821114ce1ae438385df0d8e0acc1f1837f0e3e3c6c18a875309950f8e5a58635028a0f8a0d7c1ef0422215c0d7853b1ff2250c2cd8a670d721c1c2ef86c7056614e462f8b7f145245ca27bc333098d06be0f788570dd214c489581af00f22b8c28e82110b3616cc27b8c2319822a345f683e90486449227bc211035e147403c84f70b660cb40aa82110a62345c0df90dd0a8a2da22d9c59b0d661ce429d85b3081210dc59d9001186916ce6478bd914f226ec60844f7a25614c443943e38cf631348b98c7083df084442b86e90b3603bc2df82b3096a07bc26884ab0b72134c53386b30bbe1ae439c86c70e0e0f8c1a785b319262ff454e8c63198a2e0c12183e70ab618d427b81450e5e33ac67645b38b361ae438386b30ed216e425585b311d50f8e108896314ce0f8c2d9c14509db166c2ef86c7056613b42f585c689db1cd426482572101134e07785b9095614c4231912b207613242638c19065a455c0d584e483df08442cd84ed14ce1acc2ef86b90e721b1c383909d03de2ff454e8c6319c233145c1824307ce16cc204855b09a63d5a0f7c2b303de414c514c1451fea18d2276c531225606bc0a28a2900f22b8c2764a299c4e446c899846918a6425451441ef98a607ba571c32f10e745c426344ed84221acc35c87390e0e42745718c53186e3384276887295c732fc5f48c1f151226ee2768c3091d723ac6298be916d6442464d4963a252324a1f1c59b0d721c1c359876911d6314c6278be9183e2a245b5916f07c60b0486e884904163cfa475cc7717aa43f45aa485781de23ac53388570ba613e427f84e70dd2166c35987390a7626ec618896291d72b8c89580ef21ce171423184ff0a6230641598ff511d613341968fa722aa118c1598f8321de08f40118f5f1f2a441c7a34ae38dd203bc27f885709f2139c0a2851d0ba6166c57186b90e0e30944b18c5312ad30962e9859b0d661ce461289bb18633c841f48f66984b174c35c87070a8a314c5004ae38a763fe2514d05319ea408a42bc6e901de13e484e84ff09ce166c1088857224e1aca42bc76910ae2a245288a9d21fa290a42bc73910ae408c8a78c3090e72a7442bcff11e422ff2374c0ef0dd245ac07786e9107a186c8738a630b36139c27f84f9141a274c2b685d31a6e0f9429c8c248dd3284429d8a0c8c6b09647b88269037e03848ad84c88c5314e466843358a7e333a0d7c4630a620acc850832f066a30640d7456d92b2090c4d845638872428a254c53b1709129e1679150874b0b847cd414b8ba2174c672413f87b60e42077c0ef027e2be456a842715c504fe077814b15be04fc5678aff1fca102458491611e71052e09f80ef1fca052c8b283a5087211665148ac506fe1ae438390c6874b10e456e414ba10a))) (q (q (ReplayFast.packedGroup 6 0x108c64541c382f603bc20284550c46167429d81c303df146c7038c56838714ec2e885970c460acc35986390ed23e64269846903de0aec2278c6d0876070c45e444f8ba21acc3b4846903de0aec3ab8f9d0c4619ec227814500f645dc7cd44d396d6423c5444455880a05ec0d780ef056608442a290290b2e1abc0ba87571f3a18e431184a108aa134c28b827d05f2090437284091b163ce40a28423150631340e2846312a11b966388b590816198228bc517081210ec46088a50cc309642da87168a2f31c421788b688ab12842cb863908aa134c2338a8320fe139c33044d3993e2dbc63d82590b6a417222ac45508ce230421d8c7088ab327c2118c7a880b05ec0d780ef080a457c4b185970c460acc2a28641057614ec0e18aea880b06bc39d433195ce10bc44e41ef8cf21c9c5af41c384fa0bd20bdc0ef02f6070c26981af04220cc4202845520da145c0f782b30d6644dc3b48cf516f1145e2698c47159616b42cd864105822d0a22acc5b19b632ac583840b08ce166c79c4405997a326483685ad15e6166c32082c116cd0cc65f9853b17ed070e077817b09a606bc10881c30662165c202846908aa14ec53f85ad0c820b045214455880a11a42cb82b3048614ec35987570ed23e7467a8b47154a071479681e716be113e33d90e90cf110162cb840514d62a744568a82880b165c2ef86c7080a113c58581c51ee22e0a227c5970eae3e741bf8f1b1aaa31c2202cad1038a3dc45a5433181de06bc0bd84d304220cc4475853b15ee071486e851686630cc454641c389a60acc2cb844f0dca070c2cb853b17c216b42058bc90c82051415d853f054e0aa42158bf90b0a163c2028fed178d113e5e68be317da22b45fe417b81de15140bd43318b2e084457d81c50bbe349c5b7417b866203bc0d7821102f60514227845501de06bc10889430a7632a24a1c67b0e0e1ae40f7c59b03dd1156077853b1975113e6558cbd0cf61c1c35c859b160d0cc60bd8145035e08441988455089d23ae29d8a8888ab165c0d7821108aa1d5c7ce867b18a614ec6364455835e165c10886b30ed2115467a85178a762daa22ac46b0a76326a227c59703861d5c7ce867b18a62f3a198c59702f605140d7821106622a0c2088a8c8663165c10886390eae3e647ce833115f619ec5774331838a3dc45b7867b16c5070e29d8be882f703bc2a280ef035e05ec0e1906d03de166c19883810a7619041608b78870316b42d78b5c866314ec5f941ef8a762c0a0e1c39704222fdc5838cdb152e32ac65e859b08ce102c3ab8f9d08ae11541c08b7b0b3618e47cc85b51eae3dc428b81c31d4a07ba0bdc0ef066206bc4a189bb0566118c108844f05760a9c154825703ce23ac160817b0a76290a475c17b0a762942227c1af1286165c475844f0c8216b42d78a3e889f11a422748eb937607141598463042205dc07088ea937726ec513853b2069289e29d8ab49377258c8af85970c81258e2d685af1545250e0d789430e7505ee0e2817a92870acc231821102ee03844a14951842601fc0bc494391d6071420e8a4491d7165c791473b95de108c57046e588d244ba358c2430dc9151628e91168663147c88b43298ba6430a0f7c2430d6106be8b580ef0b3a07bc30d8e07035e0ca428d833113660fb44ad861b0b3a381c28d859b0e5d0cc61988545129e10ac4aa4545848607142cd854507d213c42ad88eb1a6d151645581c50b36177c3638f7113050cc619891470e750ca68b2851b06522acc518872f0b322b62194c3291286151451549438b2e459439748eb8e72159c6a848ab8baa174c60f476d84b20714717876c86630cc4526473b8b36071431c8f990e1a099c2b78259097a13c459046358e76156a2a2c437144d0fb62ea85d319750cc621b8a4a86532aac21b8aac835f07bc30d859d1c0e146c07781af0652051441e84e70b3620cc15d833107da280c2ea86b90e0e19ec4fb43ed8b36174c1f68f3f0d721c1c2a284871b150fb61f6894d0ba6166c83f86b917be1c1c33d43ed8b36293c83f8be68663166c89a833117aa1d3c53a43319156166c31a8f3e865316dc2ce8328835f25e40f7861b0b3a381c28d80ef066205142e98833057606bc2cc897112ce0fb4208cf350cf506be56c8ad515a628ac2cb867b0e0e06ba1f6c74f14590cc62ce81ef0b6e0ca62088329015202b447543298c360acc1948331015e0b5423c8faa86633e6c16b88ea8653098c130916707da0ca41988f7487db0fb423183bb011e0cfc8aa48eb88f2425a208c2b308211cd61ed847887eb0fb41fa44bf838a20320f7c4bf0e6a07bc0778c0a8ff3099c27387f8897f1cd40f780ef09a623ac606895115ee250c2b3856b187e0c6c54481c5097d250e2cb894292a3165c2ea8add128718e47cc8a75038a4292475c73501de134c4a889430636174c2cb86390e1a23aa4a8c1ef0e6a165c55d883d215229624a1c5d30b2e18e47cc8ac5167a423c530485786fe0e8239ac1ef01de1cd421b89c48e6b134c42b8a03086e174c2cc86391f321c3439a831f11d7227c6e248578b32175442b8437167229748458ac090af10dc20485d50b321ae431c86fd1f321cd418f837f1e7212141d0473594ae2ccc8478ab8897703a420e41efa2d603bc41e84e709fa07bc50184bb15aa29bc39a8c748977166426989711286) (ReplayFast.packedGroup 6 0x1db2208c5a7086a22640e2900687130e2421e842714b50e26536843114b10cc68218c0d086231b2135c26b087a109c609426b98ce10c4603417b8a8a09ac22486e50942052c2cb82b307121044397833104ae09645c2817b16c10e260a5859715da2be41c48b0d04ae05ea22bc31d06511126077862104d6352c47588c084d703bc135880d0c3a29dc2308a81084a18a2135c5450b2e20341358b091702423c363914d0bbd09ae0778a3107e628a430e84610566176c22482570afa0e242fe8767038a0edc25f849502f205f4232814501c2115c389826a889303bc2e98a3107e60fbc1fb8a290c3a0acc22488a5145e08343b381450c8212fc23284d294631fe40774a2f854e35d47c14a2988222b7a406c0ef0c3a0acc6a58dbd11d6203416a8832944f14ec53c49bb838a4262372cb8117f6339416086e492c7029405182e08dcb2a6c5848b8122262fea269c4d308ad103e077862505660b3c17b84a702a61dfc23085db054a08d40fd8019004e103c29b85fd0aea1b92207c77f0c4a11841068da91ed2103c364833a92a3101c4f746b1961628cc3588aa491cf17442e98c92913b0c7c44e472f97d62a2c5b6910122250cc62cb8331097e18e47998f9911ce1cbc54f4331993a101c1984411a29a10421c4d14d0b2e2be45848aed154e12fc2508388928707144a9490997aa324c53a8add16aa090c86a43818942174c6028b3508160e023b3ca8b15f22db461081c504b20c743b348eb8566054c6e648e78b5a16bc5b048b98b7222e2460c62108c2352c24083ef093522e631088b789fa171a456c6210d91229615982d702a60a9a1c0c5970701227618e8c028663165c5b683312205203610687f98c3a1c5e230849a8dcb0b3c152861d05ee08d489d866b0935190616a86168c531b2452f44bf88124322227c2d50c25103e30e8461041a0eec0458da908e602d2106c3f707de02d20bdc46d0e2d03be10680ef081e05ec3728cca881f03bc106844f211a3e8a106c20d141a103c227820d0a3e12fc5388a41150a16a420490be897f147c2e9864121f62d42207c973041b103c106844f08722b743148b55192629d42e890fa881f2034227840f04ae1fe428f85d30b2e12fa391c5d3227112ce88784bc896312c4259471788161ae483c8707057644b422b46418a3e174c2cb81c50c723e643868722881f103c22789e3084e27c2207c2b3089e103c406842d113a1c5c2348a7f0b4617542cb852d0c812276227880d081e0acc38b84690ff2168c28f85d50b2e19060e286410c721ae415d8f990e0e0a9c13381450ae2115a406c44f02f62032207c40f089d20362168ecb15a51fe6216843914d91d9e7178cfa8703071412c83808e772e0c87d8b0a8e2f113c21c820d13d9113e106817b01de113c66e853b19b1113e0bd820d02961c5c2278a9115fe071486e8b74889f05ec106844f153e14ec54d444f841a113c12b817b0e2e165c0a5873b097e05ec29d8b088e77095c2cb814b097e2c32227c44f02f61c5c2cb820d02960acc39d8767198611a435987570ed23e746298145054e2e0415d87268ecf05ec38b853b0e77165c0a58b0d038a177c3638f7117091cbe586908f17091c5e296851f1535113e0bd820d02962b7c208ca77038a18a486e8b56841b0834077844f08221b9663e84271941113e20880ef041a10e44f24411841a03bc0bd8a16880b42f41f5420d8822083465a8597080a44fc2278ca315ca2d6c64b851f09421b0e12c907a889f08342088427080b32d42cb817b01de334c6528aff1e962dd42a284a1080910461068cb50b2e05ec6408c8314e231a46398b51094244fc205844f15ad083636184390d86083415984a7028a165c0bd80ef229a3b2c2a284111502422c5b04411880e45342cb86e50942104466146e58c721ae433087070cf62db2361c20d0b2e18a437282b3094e44d40bd86c318dd0836106817b0e2e1cbc39d903f0ba6147c2cb8639084e3e6453e908f16b51cee106817b0e2e4214397c17b141d1c5e6408c8314e22b5c63486290e2d08360778545041a10e4106859702f6453475086391f321c342118cad15020714391ccfb083209b2314c52d0a3e29d2106c17b0c521b941064717838a128427785a71e5d1b962cb842d15a631b453684ef20fd08362cb82b318de29dc6488adf0a5a174c0e286c304860832361c145082231e2106cb5712123dc415d86c3055205d40f3820c8c532f445e745178882109c45c44d38b2e3cd222ac7f91079070e3b3872282f7070c0bd80ef1411070e0bd81c315fa2dcc54781c50a5a32d412c85971019113e0e282591c69070e0bd81c30ba612848b5853b0b2e32e42278a92838705ec0e184d308aa14ec54944558486115429d84a10ba6165c227cb77194e113c580445595e22d9422a911089a714ec5f8445596ca0b0465c444f838a096420583818b6a239c7b841c382f6165c2e9851f0942070c1c08a2f150a290453e8409080b198431c438182f6147c2e98597107a139c83f872f1561070e2cb8c7315ae31a45a881c308160cc62da825911cd07be0478f52838729c48478b50835f14ec314417b82f6188c0d7859d01de0acc0e184050662166c1c08cbb195207bc227438181de070c0d7853b08090cc61c0906d0c4628c458183310a4609f417a8ad90576166432044059956)) (q (ReplayFast.packedGroup 6 0x17ac2f782530f5d2c962738b25015a00842f7873e964b16e405680ab004201ec00f80791f06163c0f08ff2946f02b401087cb068a22e41a64871855e28da435c5351e791f3e010834c8e9f14a43a747af845e028405582530f5e1f3c3d5886b0f3d16362988c19065e1632435c2bf048614ec783887108d221aa590ce5d097239a258dc16303252c5603d807915f52bfe03d807905620aa257dc2af05512bde2988d1684cb009c012826495cb14c426345118bb214423f3c2b10fce08ba571c0eb119529fe26b84e48983067c0ef437592de2bec0708375027613046b48ae290bf441450444c193be03ac46a43a78a560e9c42f84c084cf15bc133419b80b6419c0cd437595f6046c57f85f30bd2277c20c83751c2638a409a8fb31b0e126c71c8a7f0916409c3468af7120d0dd657d89df0832046c2f985e9161a0dd41bb8e091c4a126c09a848b1afe29fc572902701d61a344834b0d8b3e16742844aeb8b3e01140e981ad03a217d42f886990cae08ba237c52508dd14b62968aea9617413c6cb4b09876a3142583c36506d638a2582c49f1bbd0ca628f8328960724f40758c829603167c32848f7925603a447b4aff8b3e16744fc8afd89de27ca45dc44111752bee2ce888b13be11044fc4af98be617a41fc849a95ef2b940758c6895eb03446ce4af38ba612843ee4af1857a2bbe2eb8f3e86230c444174aeb838a11ba573c5d50c7128be29984c88c6b18d426048a5830628ba1c5c5e70bc608ac1c544a38bee17e40bc41f7804e007c00c82b303ed0c8e0d58bba862f031c89e430585fa0e1c70883228133010404c4293914a0c1404f41c38812128418f8f5906fe070a12fc2c304be0a4a008c40b0209001e1058011000e1a6c8278693010e072429284a3062e377a267c531099d2b8e2fa85f302ed2b7601982fd073a391402e4ad787aa0d2a56ac4ef06512b4e0b081651cf52b464858acd8036019a565c1631d59284e5098a1709d2287231eca1721f225ea2adc63d0ab5284e27784eb14251a5601b820b0d2a021a564c0cd021106c60d88bba95870adc0bc4ac186ca42ea55fc02d00b52af62d485a7166d2aee05180b107fd0a5612f8294957301cc0388e76956b2efc08346598dd61962559c62109352ac625584f9099108ee0d9823b03c11d6606787588e37010c07e44b387b20c2c1a6413f860a04fa237c46f0ac212ca237ce7f0b810536237814d1ff61c6a555c5951fc12a9e1d68d3e954b18842e349c7938e14e44e44aa38a3a149c4ec4a9d85660a9c2be82a900f6381c29a8f9a953707cc0774a998a6a093245ec41f11792a5e1b28918952b03240a64a9386b20e745964a8f890e143a546c0d71b39199e01786669517006c1c8471f8a4e1c7a544c0eb0f1d2a1612d829483230644833805a95073dbc7ac463d8c7a170253fc11d1179134e04984d2915b117c4564a7d8c4a36a2538c5351fcd29be28f8dc494db0dac5d744af8a6612ba535c59b160922a62ed88a88fbb166c7ab47d98ba61f721dec5b90fb10eee1de85f7077529961aa803300b5298634f864900b200140ed4a5f8492091c05a4a5b80a20ce2169c2d305a202d252cc61d05a2184a52bc51d0a4e3182528c4690e4d293e10a82eb0551293604490028b1b01dc03e83c0816f0acc05480ab05c2163204cc0b70131292e15b8bb4895f12bc0e584c8948b05f40bc80d1216d1d9e3b38bfe948700a40aa9158937718044dd853c9483079c4894a3780f201ec7c14a338bde05f20fcd05f03f128c6367817891d701f44754a2f83120a9a1c5c601013e0e2c2a34a298bfa432c0bc4a2780a6131a4ddcfcf1c76081c2e7490f8072243a4c0c17f01ae044a4a0c1810d9d24460118ce8921305e40be80791152034483b8051013e23ae18280288887110c5ca843d1745110e21c8442871f0e3c25683050999230608480090dcd22f60638108916708f4100438b83aa0e2a0f6c51503d922a601380230d9e3f7405888a5905e027a451d0f3193a11ac65b489b8b363f9213dc5af04f51d9e5e082bd1709190632087668ff71fec48889809133096c6cf444388862e4a406c0a501460b7a3aec04d0eb91fee16082c313311db609789408ecf2e3c1618b2e8e770afc7d286d3052d1cbe04981488e27166c67c46e5857e0b0458a444591521112361c05101f91ac65c382c31649190616082bf163918a6230905089e7034c06a859289a7118c24c44499bfa34da208c08902f1103e05a808911e90e964b7842712d90e364d5842713590e064c48427130d0b2e1658b1a82f705ec07784610c4a1254475849b07de12040778625059e450c207426b9ec62f941c68f6882f705ec2a2826b0b2e0e041d28fe315390e962cb85d30942289c29d8a37148a2a342d486c2870305ec2a2826b01de0e94484843d08220e042248ac108ca0fcc2494381a22a15141c044498d622ad2208c2110e750e9613583a5082213bc21e853b15861db459d44118a7627b21d2c41104d616fc07784610d9217ac1f9849311d60acc6de848101660f6c1d28f631ad205a41c4c28102790e0627789ba84d703bc30e84610d920cc41c485d304d60e0421e8427166e43ec55e4381870213cc2188ad30eda2d321c0c381157510462248411094231b421a88b2882310445698b4d038a1fea224c427088222f444d88a309de) (ReplayFast.packedGroup 6 0x41bc13981df001a049480f400b822a397c0388e5b02fe06040c18e591cce39bc20f800a831740f47ea810b825e2992054c4d100d639b40858e4103160da4734848b015212cc0358e6d0efa077615583ea831702c41a5410b89a202c4097810b1cd22d1473886a300020792085c03303c902a603a885880d7062c720836d0316390405180670036005c0d2806b1ce23ecc5908e6901522aec57b8357138901ae0c58e4106ee028c085811b00d5042e08a8e5f058e39bc1e8810b00e2002472d817f030239647338da704e60772163c2c7030e3962163c1831cb6062473381151cbe09cc16381dd9fb6045472f818b1c82193c79d8e5c8217062c7208377022a397c7ec8f7b03ba39640858e6f0312060c73382c71cb5077605187ae8217045472f8da71ae60604733841f0215062e0ee8e710316399c0c0818906b6396c737807106d60f4485d8e69006640520c5c0af0e8639640bf81871cb639bc038812f0316398c3f989a70d121eea4d3c3d10dcd1fce1728b7c831704bc3a18e59030e39bc173818b0f77121c0cc418b825e1d0c72c817f1cb601c40c38e6f022a397c344868f0dce2984268818a8e87048c3a147b9883e39ba3a1c11504df09bc72f41dd825e07721adc185024d07761ad8e6b00ea0774351c3631f82017a1adc1151cbe077432d834f0f71079609781151cbe40540388e5b02fe06040f241b9837208020eec0b101461a8c73783cd1cd607741a7835b0f7507760ee864310851a8e08a8e5f030e06240f2c7b11ccd07767fe9019022a397c0f284d103b6077400686a31cb209cc73381891cde107c86246a38162061c73783cd1cd60c2c41741e5822a397c0f28e67031639bc0c387b083cb0624737818b879a216208ac1150316390208ac1e5015e04543f981e502fe396c0c28e67014602bc02c86430c961a8c31b81e1047606740d58e611cba3e2c3a190f71cc51fce05780310fe507960f28e58831702bc0f080b103150c4605180af023604bc720806300320c440f08e5e862304bc72081251cb205fc72d80710236028c03180451cba067c331812f1c82046c05180630036269a0f2c0af03c20794058818b0622137c7384311949e39041888e5b030639bc1e8909b1cba405c59bc23b00e6398259ac215049d0c4603880b11c8234bc6958daf004e06ac72e834d09c6405c7d683cf062239aa599c0f7165f02d411c8a4e964b061408c4115823607840118114962b0db45668f48960315447364a4f8aa6398a3ddc7bb07fd043611b81b6801709cc005903d20b641bc00681de80170024005810c91831544738487b8342076a438cfff00b921662598e6a908704bc02f481b879639b234bc0bf1cda02f4731836f0d2d1bfe38186ff204e230240bc0bd01691d9e1858f428d2f156473842ab8dce1bfa0dbc5551cc506d61758e648317007c0d58e5d102e06cc00c806706de39c40db836909962c8440d84d71cd200fc031811b06da06740c5820303921a5c3478e6d036a06cc2458a090332124c23a81830312286415587671ccd062e0d581b30032397440b806706de39c40db836909962c840c5881b9cc239747318229040a256a40bc1b7036639840df80a7017a398c1148205100e0dbc1b48e7109962c844ad4807804e0d12401c345014e019a400c5551cd91fde2ac8e628fe71cf472e47e986d20b7a125c0a7047a092a17fc07305fd1f467308d631cb51f1e2a98e708f770ea473447b989aa268c000800b10011ed632d8e6a8f633964093826e8f5f01ac3d5c1351cc91e8e07b85510aa639b4731823910fd1e7e15c808902f91e1e2e987868f2f0afc4cd476785820afc58c46418c821d9a3c3c5d50bae2eca3c1cea31c9d1df63be8ec3073a39b23bec39f073239aa380c04901fd1bc638086f1070d1dde02880fe8ee316741438d5c8e470dd42ce872313c6109c50747238b3a108c21689ea899f279450b84a7884e27ca20dc04d16010ebe5ac8ba7057a2f621d0cbad16c60af45f142e1817a0b7e0238066855b02f40354257875e04fa128c0eb08363db20ebc5210e4503de16f877d0f760e8407b87e90baa0b7c2ca80ab0142139c27587c70d661b2c3b881d704a21eec1cb82ad05c20b7c2ea85950c723e6427584e7094e12ac3bb8256894f216440b8a890f2d095e2ea85950c723e6412b85bb09c90b863e887f304861e1a156c2b3099d095e05580a90042007400a807b00f202dc17090a7055a17e412b90811d4d075e03c8871055e2c542c2858f094e0aec29d881b100e21ec80d81d709c91dc607b83a10f8e02ac05087ab049e1dc40f4879e8ee31eec1bf807d00f6154c77d44cf9b7a03ba1d0c0f705be005400f84e709ea13ac3da81cf0a62133c753832f108503de16f80f70f6214cc3dd85d50b2a02ac050807700f6094c3d7822f20761f8415c83150f6a1f1c1bf85210d5e1bdc1d08015003a03fc03e85590f721e0c3d180eb1d7503de3d887710f5e14cc03b807b056a08bc11880f70fc202a400e83690232050207bc2b500f2293c07b478780fa01dc40187f70f0e0dfc0408e928f631ec427a82de946f13bc84647cb8a3a1f0e0758f6c8f5f1f0c16f477185be1dc422087b888ff118428842df8f9602b4010834d015a008427382df0c461cfa16fcb250b7228dc05680ab0152028403b807b09ce20f42e382df08fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29b41cb80550346093c11c81151cce0eac1d98e6b1cd20f3c28a82fd070e1bcc37a906f0d521b747c481f1058615320c5c3ff01b6100c29a8de482a308ec84d8230822b34bc69582ef1cc9015626880a91ce2015408a873102a239b4536847b07aa093406d849882a301547e580a91ce2134408a87311cd601ac7208e6102a23edc73441518a2a0f7c1e7803306aa1df418284b50a0504561a780a91ce20dac1b38e6d1cd204540058b9d1cc213442598e6d0916077208ac3dd07b239bc73580750315015626880a91ce201ac7208055049e02cc11c8235168a39a401981150a0e140c398883302a239b453680db0a620f020a8c06b1c820d547b34115815239c40358e41069e0dac73683cb03ca017202ac4d1015239c4005824702a239b408a80551cc201cc0c58e6f07ba1f3c05a418b86ce39a4035818b1c8101560548e7106ce01ac00e800b042a2e7402a833f04ee3dd208ac247015239c42688507001604541ee8e6f212e06d47338607031b14e45114115822a02d20a8c4d11ce2002c1ea887f06d604560108346815302a4268811509aa02a20a3c4c1026b00c443840a980d6390400580a91cbe04d45ce8e6120723ff4321884300d60d8c72040a9846e03dc00580a8826b03dc00580b3015321fc5804047808e018a035c06b1ce202a42688b01017e2c5208bc235166902a605483d51cda01ac46040a980d639c407b800b0152397c08b8e63017a135a08bc06b0f8d02a60358e71149e01ac73880f7001602f45ce88171cc208e473380a904e6399472c8135022d02a681c869f21fe00740058147015206340a882c881530b9481c869b208e068c15f80a8828f00740058147058a054672d82890d9d01ae0358e6304962002035c36f173e39a40a88e59070a107c0358e6e870b092c736835109163054035849284970ddc05f8ad082a3007400587ab0225043608d8113024d037e0608b7d05de037629a824e81b70ffc22f840281534334101824c803b02a472f802501b6396406e82731cce037c2688151003a3904732810d1cc60bac17f8e611ac6396c03886631346067c1a78e5d04960d12086c5531ce200942aa82c71cd902a606f802309be42b4054401d81ba036c72c8023003a399c1398e5f070a07841b6810d1cd900761c280df003a002c1a1836f0d2e2cbc7384385804a005c401415182a239040128f431035054606d8e59024605441e2802508e1054640d8025078a031406d8e590c864064084834501ba0dac738841f1cde054452743539cce35d4730415181b6396400e800b02a1037e01280df0699054658b80c11cce135c1398e5e81bf036c72c80c5078a0f64735807501be20ac0928e5881bf036c72c83dd0f71037606d8e59018a03741e283dd07b239bc7358075083e416a06ec025068a036c1a780df1ef6192406e8e41024e017a083c36b06ca049c73890f51cd103761b68e6d0aaa398c1e580dc81bf036c72c80c5024a041a06ec02501ba08dc11a8e5f1cc201cc0a8903c81bb036c72c80c5004a00740058d2f1a5621fc40b8e6d1c82048c083901f1ef601c400086491cb6016c06e80df069e0d847bc8e7082a341bc3508f88822f002c08b40db82a2036c7318235046e398472f83530d360e142689038870b0544059802506990d4e06b8e5b02a2036c73182391cce08d4730828f046e397c0d180b3004a411c0f8851507c1036e0a880b301b603640128d2f1a560e1472f8353069911c66a7805e870b00941c283cb1cda0b1c3e3438582a202cc06d80d9004a34bc69583851c82154c2aa8e711cda0ddc7bc438581ae396c0388151016600941a6834509a20d3c4d1415182a239ac23882e3804a20ba0a8c151001611c41c28e6701b603640128d2f1a560d342dd859309b61e8c7384151879e002c23883851cce035c72d80c502a21204737415180e23f6433f82e305120542238c4711cc2035c72d83dd07b239bc73584511a7111c61ec80d71cb601c41e28fd90cfe03140118e6b04020a240a883dd1cdd0f864178e6a870b11c406b8e5b00e2136472f84e10cca065c01284e31cde0f8426a8e7109660d241638e6b06ce39b422883851cd1138e0128a4689c30f3c42c447189a20f8606b8e5b0576136472f80d9004607ec73081a3051e0f840f885151cd60bfc012801d00160f141e583911cda0fd448543e180e2411c7f7835b879e3e1473541fb8402386c0fd435389c2138c2c9418b8792062a188c4711cb107761e583df1cd61df40ee851505fa1bc213bc027069a12cc1a48e6b07ba39bc1e288c1069e0dbc1b38e411cd23604242803304ed0b1e1b5890a85570f2c81e41e59cc2077e0398fc083bb0f7c735877d078e0faa08acf971cbd02a63e38e6280d7245400d806b1ce224341858e6b00ea0c0c7348e6d0efa0f1c245835103b901ae48a830b1cd60c0c73482fb00d639b43be83c71cda0d4c24583eb0e061bb45eb8e5d0cae1fda035c915017e2b32005c0a91c82002c1a7806b1cda028c16f83511cd102a6005806b06be39b2005c1151cbe01ac736800b079239bc0c48e67030e396413981831ae6122c09281e51569002e054800b03be399c0c28181031239646b98e6f024a0f820efc06b1cda02a40058fd90d1e077c72c81871cde12240f283110331079605180af05ca0b9c1298e6283bf045472f800b207a) (ReplayFast.packedGroup 6 0x26fc21189c0913b303c44e8c2e9533175479b41598542056254ac285151f189415b82f89507119439a4a6d8a7225e23e3c2590f8d298615c80930a6a08ca527cfd71591293607f813a948714ac24f8a82946716e42e445a58b2e40aa11ec5a50b5226420dcc23d037126ee02180669373217c4b949a382c605840004803924a384a33ac803003219d2492c92509de3d82492cc331395242603780751cf9241e15882a4920714ec63247658b4e1d92480c52715dd07760f281dc91f314fc0c648c5918a11e247bc61d0ffd2316240861d0c252306213843913e10e361c689b8917f154c78048bd92c2090c4dc48b5808a074a3fbcb7d01661fda457c61d092922867be87770999220e02581d290ff17442eb8bc08de70174379802f000121ee2cd80eb1e4521c620f8ac890b3028c0588402840f3b7c74482071dc9210e8598ccc903711a42338c1a902f0b3c15782a49003174486e47f78182100a3f9c98d132a10e44c3425d8bee17ac24d41c784ba071a3e8c61f059e01aa171c18307b60b8c7d747cf8a4e1d5a194c59706511f1e2d48f188f7f165475444fb89f63a9a3ddc4ab02cd1ee60928e428f6b01dc11444f7895e13da3d8caa111f203ac589422780a6089a3d7c7af11ee039c0728ade8f5f22d444180eb11411eae2cc859b12d91e9628e8c3e8f3f149428e879e8f4716a45a5479f9992336421c8c86837316142be858b0b2206e23bec0d9164919e616186788e4f0b0c39347658b52168c5b147599146331a17fc03305fd0e2e2ed838a8e870adc526469f8bb61a7a0bdc4b502f50d861b0830e8e6b18946a5472f9fee26ea37ac1310eb11bce016805c8de30f4c5534121824222f2377c161152902de01080b68cff117c33f43558c3a0d5236ec06f15711b260bf8fc68d5302ec58446a586d614220dec2610379157e2ea855e8d470acc52146a18b723fca34fc5e7121119862cd8660816f005405b469788be1b2233fc6251249198e6098c2308d630721dfc65b21760efa0fcc2a1014602944a081f901a21e7a32cc1811ae918b609289008a9b117c29883f3065e0ee228bc0ef0a2314d470344e38b2a1aca0dbc62508c20adc6ab81b689c3117c28844d98a6a340a26bc59f1c6d130627e866e888b0714718425d8a7614fc66f41c799c614e46724007833e082c01b806f0d36001c82786930c5a069c04381c704ba149c0718f6c84270204795821287c711141f18c09115e10cc63444bd80e6403223dc7bf0ec911c676381231c95115e2d483e18b2a42aa1e2c953084625521d9c0390642196404243ab8b361abc2ef86ef0d8e099c25e4387825623ba1c2c51f08ad0d562dd84730c2101561e78054868f0d1c1aa89d486b70c341a2433b8046009c6e08af706750d566d08347063227121a9c20b040e3b721a3cc2d1b410cfe41783ba862318946f943058b76185217fc35905df2a3c833805c859304ac4838fd311dd0b1e0648666858b02c46ca42ab82f201240bb415781a2055a13bc049210509be024809684971b9459342379146335200eccd7003901a60228068843b166c79f4215863e3d620f8c2b902ed07967ae81e50882111c63441e59eba32947ae843b18dd07760ee88c5116a108c45f41e183061cd20eec1dd0a2e22ba0eec4391f3d06de31282b705e906d629a83fe82cf14cc26641278d8e14a42ef41178a6a03ba086c5d50b3245d2083c5350e5d036e1d8911880d70adc17b40598bda28ca02ac2fd1af900765f78ba8801702e410b8d8c800b04ec13f400186b606d472c806b1c82048c08380011cbe00140358e41021a4052002c01d001601cc0388e611cb60a843674001836a39640358e41024606d472c806b1c8234a469680db1cc6015417280010c861924325868f0c6e091483085290dce01c40b3400180d6390402c8001000901560838117000b0154053806b1c821b9c81e90150c8641bc002805f03b60d3c268834a81b7041c73282eb022e01540608e6d00d63904373864301b5045e03980710fa1041e0da8e5900d63904733812304de01ac7208107021b00c472e81ab00aa02940f0410780d63904083801d0016043480a4107836a39647338b371cbe09cc3d240db86be210a054c34f0cb5015602a80a91cd901560938e6b00ea0f5408380db1cbe002c02a82ff022e0d4a02ac05509a22b5a08bc10701b6397c0358e41003a002c3318bb7000a09cc188901480ab045c02a412781b6002c0938e671cbe01ac720801d02321ec2093c30b07aa002c59982c71ce1041e06d8e5f00d6390400583c5036a1ec40938e671aea39841e58e6d020e11ec1e78e691cd600cc398805906d6190c4818e70820f002c1e78e6b078a036c72f806b1c8206d43d88e671aea398426890390cb63ff43218106836b0074005811881b7015406d8800822f154c1b58e70822b00cc14840db80aa1a943e340a980aa09040db40559cc602a473880551cbe137c7cb40559cc6015400580db173a04541e283d91cba39ac0cf80750cc5036e06d8e6d1cc60154730903920de398403982aa822b045c73140db9cc6002c0548e7107aa06d472f8115173a39840d1836b0806036c5368055049a2a6410181dd0d36411c0f687b483bb0934697887b1cba08747329051050106d611b84df1bf504560548e7107aa0dac6958d2f0316002c5ce8e6101b6)) (q (ReplayFast.packedGroup 6 0x24844bc8259066216a40098f1912a7237c07589e892531a64119433192a616a400985c10e9210d449086bf125216fc1c4833092a7254c490904092a724844f44939987230ea49bca6708ad153681d84b30a9924b6009892c92671a645cf823292633ddc30a492d8ba614741f0438988c20e246b4817702e617bc34b84950936061c677801702310cce19981669253438c4bc49278ba6147c22b49238a4a2852490c51d0ba6004c22b4909846241a411948f39c2e37740be48eb9b0a23ac08348f18a46148451d47758b2e1dd219dc01f0675239e3e58af690f7189438b4159830205623f9c46115651a7e2f2869e8f9712b4572479f80e224220dcc29d03711dd628f8ad48e8f00e454941bd803e06f219dc01906750b1e09682c68ae7166c2b94667825a199a360c5d70ee9158e51f83e51e4115164918439124114be2c18ade8123006c048805120e913d624d81dc89d70b5c16a8d8289971d941f0449d828a45cc500441588c2292c0688ac28027004c1c043a58ba6264a009c01309de27942138afd002713d427583a5002610b21d2c51d143640ec551401389ee105400984e70b2a0e943608259095609a47b880e1037e10347538a2f16dd105600984eb1436174c5908b3904b216a427385950bbe107436380e1082a3dc479981bf093a28bc2648b6f0995095610f825489db05045bd8b24842713b44a941c18b522622009c3a500262c8427588dd1436264412c85d30f95004e10984f5207610b400985951546070427b85df0d8e3dc40df825d09f513de2ea84a78ba6280a0e0c4f5042640ec551859509ce232c4c389930ba6348c0e042518c4a126a109c4ef13ca285446d898f0e8e03ac07bc5d3083902063128696802713d43cf8081002623c421388f28027020400984eb01ee2b6c2138ae881ef25e42e980f709ea151427b8a670b2a2dcc2538251037e14bc2138ac51456084c556452f958e2abc51682138486084a040c4eb010214bc4938427126114be27a808111fa13dc5338595094e09440df8f710d8e177c2ea85d31271020659d84f509ee299c1ef84a704a206fc040837d8baa174c89a8427193502062ca86390d7221ec7cc86fd1ee20202128c4e711cd02064c98a3d167a2d3c040837f1a11070643d8b6b04a1004e00980e38ac625ca009c4f70fe6038c00988d281c7174c8708c80802713d41ef84eb130e13bc533834f0b2a1ae420e852f0dfa00ec07181bf125231fc3e08a73191a30f40e09121109e0df4009492989ce13d451b88e786ca10323f9c4f714ce10e421387f3124603ac20e83248fe7174c65143258b7e1fca009c0130dd60c922a2c54509ea239c1f98a6291cf0e9427584f714ce15141ef84e716aa239c496853b126624a2496c937084e24b2473ca750ba2174c4738427195d29d612c85950bbe1f0c3638f71037e2d7c29d8c8d187e2d6453a4b5f94f2310c6478b5996d2213a47ec8fd084e23fa5aacb590a762d542138b5e96b32d8c2138b588a8b16fc6ad84f709de15142ca82110bbe1b1c5b38b5289ef13d407b84f7056a10b41fc862507e22dc42cf853316ee1764169848f0c2d2dde27a8b71085a14cc1f98aa316ee25e429d897c96ef08441c084f50b2a177c59d86c7211213ea5b8c4f5085a0fcc27b85bf01ee2dc45098b7387e20fe416988f696e33dac2df82111ab613bc4f288db16e6263a3cfc3f30f3e298e81d8a628f3f16fc277879f16ee16fc2ca8b710c723e645b38d5a96a742445a94b7196e210e45a94b778ba62dda27bcb3b086a13d42df828101ee139c25384ab0a6613dc2638fb316f7050c0678140894f13bc25389e4908741b44214b798346145425e4b77990e10e4664410588120412297cf710d8e165429785de96e709643e149bf8c4a16ec7d044f589ea26fa5b7c5f904ba1d745da4b6d88ca0f7c2494b6b837e2da618a840c94bb14742948a5c896312c42724b6793ca2a2446d44d78572135a5b2ca470c212b961968ae48f4b149c3d24b5d8096013c0be4b5b88c218947c94b518a6637925a5c51d0a4e317259dc4eb13ce109c4fa44359676277c21a88889677109c220888a967313ac4bb4b2189d6279a531c4eb1642282a497c0a501661002460c5ed02f1047e21c811e885b2304216452f94c610e42974923925e248a590c43913cd22ee59088bb18d5210e4218cb2966f04f40a080f500cd2cd6755872e946f28dc216c9df085a278a599cecd02463942441c22b110608ba4dfc9c1084e26fa597c3d506b52c4e30e8b13164f3c9424d4b21886a109c45847478a3a28522adc4610c4a168c3a3849b05760f7c03582410ab50c5e08e831688db117c24d44698cc611a42368c14962b0ae4541c09308c605e2035c62500d506de3bf81b70e691d1e5418746962711d424a4b098b7612c42c94b0196022c241cd83991d292c26785839f1d2d2c0674c8f0f073a3c32579c6cf1585103e239847505a2103a44fc2b9113d1136226822a95df09941ad4adf8b220d6a56bc18102ed272e4e589be902f161440b49cb9396109c4e0466b8e6a1fe423a866a9393169c1f049c5937e271429289c1130627244b484070b6a2bca55dcabb1b512b4629a8f7e959b0ba40f38241108d2ae62328a98913f14d404982308387227c0e1475387ce3c3a0e1c75303852ad603f8172954f0c7c2d24aa19386) (ReplayFast.packedGroup 6 0x7663828c40800f067c00381d8930305f40bc80d10e35257e1188233046a3d924aac3690fc1210e2f785eb049a43045ce82308ac713e451741fd81de07f211bc2370116158c4218caa92a706fc360493995de0d12473c59f11cd24de0758b56924f166c791491d853e35c22b1c8430ac51ee6095812f0f710c361868b64885f10a421789e2892f0d6c597849691eb255412189ac8e3b02cc38e48f18472241a3bac5970ee923b605f849a91cf14c479448cb847220ca16cc61b0b6e0b6423a90969133268430848878b36226240bc24312b5125e1ee84968fcf2df442347d19302128a3dfc9a31b723aba257c4af0052073447347b58b3a176430d886a8893380422447a5915211623d1c4630a6228a23c3c5290a3a257a3bac5990b362b623b2c0eb13d51d4653b80eb11d910de211843713811d2e2d585ad13e91cbe443831f11110be62f585f905f119fe2cb8a328b470adc07143c18cb60efc1e0456198ca0c7c64a411f823e24e22adc53b12f114b603d8077045d07de0fa81f68777197c1dd44ef80f61ed2218c08b0479103e4e28431087a277a047c463011e3fa21f7c1551f050b4615c8a44811713bc045426b868a242c1ee8a7c83df418c361907481c703d40f7408b885a1684071826b038216843bf817b07de11cc23a8371011602d4168808106950fbe3bf862514fa19fc1f7872e84d716843bf862501c6118c20780930a6a2b0c39a818311ea09ac3f382470419103e07185a1096a21ec1f989c5087a103c2968a790a4a156a207c5250ab62b82071c011037e103c23780e2881f15842d084b50b66070620782470381158600881bf0e9615843a885251e5e168c3d147518a561d9479745618ac215bc82b474b802206fc2928aa91e5e12844bc4721804e4022207c77f0e6a01ac3e8840e8e23424c88f8a848cd70894522461783062aea2d9c1d1002115ce24f85728b4313bc2d085b30c2e249c28f85d30f7e261a30bc5a1124e232a2d9c5a10a3e174c51f45a192f2264c2d489530ea1127618f89e88637004411e4215896a0c6a0fcc5e10bca176423b849b07e616cc04f83f1200907063bf866a82b307e40ac401183820cc43a5801300220b3c7b5821480230cc47b5874b0026187c30985a100221e1c1f040118e96004c30f861708ca184c2dd85a10b0a1c842e087490e2227dc0088539093a275a1d5c52507550abe16782af0c3e0bda3a5c0130f4a1d2c4ee89ed14460c7c3ba47a58e960cc450c474b86623dac555431b863627123a1c26506250e3e1c784270f49132e265849a871f14742938c4887030e3c04f437188c210545794331870210b4198859f08c21d2c299823d1bca1d0c39a887b0b0e0f5c0b38a2f06e20ffa3a5c331002608f43a588170f0e24da3a5c0130b5217043a5859514ce2aac51d481791e21dfc23087d11626296411a881691e3118431288f10fa10cc6009891d06620e9452183e10b4e2d32521c3a50662232c00987bf147f458c1f047bf81d61efa198c51d0661247600985950b5217043a5891d0f4a44d431c491d802616a42e087490d7e28fc544891d147e004c2d485c10e921afc544874b0b2a43c446f491d8a3a149c48e4a3f92f2147400985a922ca0f8251ec5fb046528ee5738a06924714744914a37873e0e6474347ff8bb22c223dec7bd1b3d095602582548023277c4f489cd00222782168c61f05a21ffa0e0c5a7038127de4f4842713ed254620489508e0b1c1462a4a33863e290a49fcccb127e063c5fa48a3885a283c4fc842313d51c9608c813a842b17041f087490baa159c2eb88a30e4a2e8410a8b98927b24f44958423126928c6641831f18a928b628e8f4094570c4c1e0489d9f3a443218cc31911391dbe2cb876e84ef09dc24d41d583aa184a16cc2d90c25240e29585de8e2b165c5824641863e1c5410a43af854a06047c1424b875e092c213864083c702cc0f1479792063182372c42512551ac60599070874314ec810424b8742092c16186e517110c66515831919110ebe1d787970d611d663ac8c9086330c6418e8c5894570c6c18e8c408e733c5c39c48a38baa175c5d84759863e31822b1d0cf197908de45182370eb2119c65842938bca178c04f82930ac509ce7668f0904e63bd2496c06b0c5718ac300485988c60ed442c8a3091e3126c24a80c107ae0ffa1aec8f106c60d5c1ae8e5291fb2b4c565800091e323c41ac83511cad23c672a835f1e290fa61f483e513a5206e72a81231d9d1ce660183e718511cbe16986168cc7188c519456580360d22104cedb1d160824775456387862e6a29bc20d0a6d11a62348663103630aa179c72f05e5132e1eb8494886b268484b43858b2e0e121c4c389182e30342118c2687130e247f5842519450e267df8c808663149c5a3423d866208f44c9432587e6415211ec32511fa0cc449685a7047a2d3481d843d15790c9647e83250ba60cc421a8013071215941988521167e109c59e43898ba6132c478859507121acc1f087390ac6454a265c59f0ba614cc15c847f0a3a132a2b1c5a7157a158c59f48fd80260cc42e988fd0aca147c5a948fd802610d4198832516a6174c28f83e1071228b22b2c3e10b4e159447e91630f862d321c4c3e10b7e0e245159162945b169c2ca8abd070a2d32515c0e10f7d0c961988324924301ec03b8dd88663))) (q (q (ReplayFast.packedGroup 6 0x3b1c0a78e4b14ca0bfc326815f0dbe0bb41bd4157879212140d0841f02ae3b4406688710c5a19dc0af86df05da0faa0abc1a102ae0bb437f83ea82af057c0b481571d150c961928ec7030e29ea192cef5064a392c079832f86de0cb62a88ef8864b040c77a848b0342015c189c14111190bb60888397073e09bc74540f385da1d6c23b80f31ded072e4dd8e4a81e71d6c0798ef10396392c1ac846883970f8c0798ef10262197c7638ef5083e0d444e041bd9f523b42079c0511b8e372432880f30eee3edc25584f30b720bb2079c05106060ce432884630b1a01443288303067201f40de891101e6008c028865106060ce403e81a1039612ac07781ff0e62204444941cb80a2194418183390a62371c6e484f3099213741a441bd80a21944181833906263b440148d0700fa0c940ce84b503960cec088824f015e02cc11a8239037a2d147758eef0b960a3c22189a483973b6c1cb8eed0d2a3a2c1da81ca864b04441138ef905be392c1b18aa0862701443288303067214c403c80d11a0e2284028865106060ce4298846302d20efa07cc05101a203e459b80fc81f3014407c82df02810bce20f89151ded0b86088835106be3bc4725805100cd0a4e08883d308010a36098828c845f2b2476841a1823604440d08e4b045e3b1c08e902d1d6d09961cf83b2845f08bc0958eb6845f06847258111029d068602b81291d6e142c2384167a1ae2e5a0abc39f080a243a07fc04301fd04460888264827f0f1c7794111845e392c01681110342059c77a805d0c8a413c1498ef102ae0e5c1cd813e82af028c6cb815701090a4e1178e4b005a068402e8645209e059c77a80a3073e243c6cb8156845f059c77a80bd031504fe09f8ef283d7156477641119dee08bc74581eb1dda02f403781671dea06840518b410c860442132ce8b045f02e40f58eec841b24ec55f41eb82ce072e2aa8ef4835f3e1c77941a182ce3bd4053834f06a242e4778415782ae3ada0c5c5551dd9055e0af816302ae3b42088ce4b157e046c088416795823bc405f8e4b01763a2c016806f06b201743218167134e3bda0b3c0bf01763a2c5608ef11c9600b41ac805d0c8602ec745806f0dce028c05280a1079e3bcc7c3820d1f01044623881290e9a3ada083c5971a8504066b68d6b0bf903962ce861b0a2d037e15e89a281b7234c4b680e5111102b66ba88c4813b161c538807d0a66027451784c7065e02b482583b50d32180431885590a2502b62f380ad00ce0b8405281eb045d02b67c2809f1f722cd204ec5e50a66027406d84c5043602b206dc5db013a3ec42f3858b0b0e15fc2c483970a66080c2f1832f1266151c06d82330a7a3aac01b83a9072a18c206dc3b5042e18c42aa8600813b161c53885e700fa14cc10180df046202741c980db173e173c31785470342404206fc5e5098a037c7c2849881bf01f4299820301be17942628f850771037e8258fcd0c9e027c2e7862f0c760f3c5bc8576815b12641e183790c9e044203ec59f0572024c03e8d6115060344056851110d61e8c4a088a9015e02c414982010fcd02b66b082b91506034403c80ad113e1c141968f8509a502b605685e11ac20ae454180d100f2167c06f8705065a134c18982a3208a35c206fcd6105722a0c068807900fa29848958d0702ce0cb401481f5020102b605682b9150601e46b080d10b0229c406f8167065a00a40fa8a6100fa040686086ce81bf02b46b082b91506034403c8705065a134c06f90450d9d037e6b082b91506034403c87050f96170c0e580ad0b0229c42c2858300fa167c0f98153104e0fd431387ff0a0d02b62c08a710b0a358415c8a8301a201f444f8847039643044758b7d11e21b3a03ec1070572358454180d1216e041c03e8d6105722a0c0688705015a13146c2864f09a60f4c04984630a66167c06f827d09fe0404311818b05e5037e083807d1ac20ae454180d10e0a07340e580ad098a134c83e81451b0a193c1e984c308c6167c5688533095e40ec192847d04ca091c52f817f0282037c3238609090e06ba132cd6105722a0c068846315a2211c20185bd0b260a8c13244af89a60ae45418d6101a236141e9818b108e100c5ad82ec8807176c8228fae83170924099818a820f01f42cf8093057214cc44f8d611506034408385a31a0e1334197832d0d3e00a45ad81f50d9e21648228148820f358415c8a8301a2024c231853303dd02b6201807d80fa0284056877f020d100e3e582b9095e35840688a82820f041c269832f08051c462cd85d70a4e1f3c2ef86d10e21268e6b080e121261af435f86d10dc62b3448947118d8e1c421fac53507ea023c475493787ea041a401c40b0cc11e962e890da8cd728244f9842313c9178e2cf84cd0bc6164a319cf9116ba18cc3d281d28c6719ac0e844bd926e24121c5c50910050a0e1eb8632811716fc04582828347074431e8dbe826727dc00d89a3034604cc08841a38036268c4fb85770bb6009c514809f0c5e22cc1e785cf0716068c28a8fb5040612f2514c379022127de01390131f0a027a4d1c5d90bb61a6403380a7017e3eec14949a18c4217222e5c5b90b95209e0f981f52256083447543e18bbe42c41f0473d904e424a2a4c4ab09f216e427285490e79258e2cd8db0927b258c58f4817902e26ca382c1cd039600a22a2c5451279) (ReplayFast.packedGroup 6 0x1a240018eb7070e00245a0408580a23a2c1bc80c51dea021424283c900063adc0d0815f11d20e5c1d88ef1007a10641a883eb0e061bb438583270b42112a062c0511f9a3a2a028c0031d6e044403f803502ca03140078ef7019a3b440c18f45201e3bc420c80511d8e0c5c24181e080a32a3402886c905662ed449740cd80063adc0b28049001d03161bc808500063adc0b28767001d0216779805b80063adc725802f0342021477a835f090a0f2402d864d0dbe03141f540a987b23bca042ce4b02220f4c042840100063adc01781a1072e0eb41d48e8b1de20d640b28b2c810b000c75b8e4b03423e1c1f983a91de20d6420c8143114d003e0018eb7006a068404280a9001e392c59680c5872e3e1a007c0c5001d021600781a100063adc01a8ef51de60e6c0428e4b018b04443f4408586be2cb2007cef51de20d4477a8ef10342000c75b890f0ca619a420c88ef001e0992028d03722461b22024c0031d6e1d9c72582c71e8a3bc201ccef5065a00e41138ef50606012432d8ef300a23edc1a2835507ba02cc08885551dda02140628337066213e43cb40c588be03741e040858606013419c845f0922094a028c39707360ce40268e8a80933bd41b3832c8073000c75b8ef11dea044401c8ec7018e124c1ee82c902ca05847458ed103061d04024403989260f740c3803908c2012624d861d090100e62498ef100063adc20c88d300063adc0b08a8d1da1000e01c80511de2012476380cf00063bd417688e51c96042406640038006012476380cf00a23bc401c88e51c960d6407c400387aa000c1a280390e89000e088803900060fcc1378e8b0c921a3c0248ec70906068458d8d691da101260288ef10072000c24181a10222031401280d11da202140698e4b0066012477a833b0c86192480c868f15920bcc1f9826f16363a2a024c0d31c96014477883cb0091034e06280d31dea0cbc001849307ba2952069c0c5004a3d0a042c0d501a600940288ef11b8e37241a7835106ae0212062c0511de20444062834f06b2072a062c10300720314768813101fe392a09fc1eb1df104c60288ef10072000c24181a100ae01940a086490d1e2c6c1388e8a81f300e40d08abf019b1c0474540c5818a040c01c80030222124c066814101f503360218602818b00e457a406580660172028c05102220c0c0628e4b06d201940988ec705e6033477a82e11381033607c80c5818a2b0477a40c5819a3a2c062830302120e6c77983d90aa2230c77c410983420d7c55f864d0dbe192434780390006120c1f583c91dee367458d8ed0819b00e40d086a91dea0334725835f064a0532066c05102220da403340c5860600e400184830342044406280cf1d8e0334745826f0d523bd409f82f3021219dc36f814d05be392a0a6c0390d523bd4088826f0006120c1af80f2827f06841a7836905de392a066c303019a0d9c1b28ef90aa23bd2066c0cf1d8e034476880c50006120c0d082f30212409c3468b1a810b3bd477c83d51ef1012601c8003090606841768a650a860dea01cc003009206840428ef100723bd4241815f03261a4436f8351019a3e1c1f583991de503361e381ae809306840428ef100723bd4001848302be064c34886df072e0d445914039810a3bc4001815f0906068401c8e4b0066064c3468fd506b2016a01cc0391d1605a476881710092057c001811107aa0db403281311d8e0ffc06684831b8e37241d683b71de6123c77b8451083e0f340a640859582021207ccfb31c95021608880850fd2392a042c003090606840af81930d1a3f54042805e81e70e5c1d8813f07d502161af8ef48073000c230815f090601fc01c8ef1010a392c07980f9069e1c5c2f58303077e296a07cc1a1041903ce01c8ac11de10216042800300723bc424983691231021600180391de204440af848303420dcc1468ec703261a34813830301f20bcc11740398072057c0798655010a0e5c1ce81ae81e7057c001848303421a3c0c94003834203cc1a7800302ae3bc40a781bd02be07741cb83ad1d1600e4596820986da392a0eec0030526053a0dec14f000604440de83ad04dd06f60de8e4b01e60db400141bd81e63a2c001814f07a606f4079834f0342000c0a783d3022210041cb850d04061ca20dec34f1d16068455f8645209e044476d8401072e1434043820304123bb48578b9c829f055c7788111037a053c725803301e60d3c19d864319d63bca0dec00301e60dac77981571de203cc1a78ef9037a0124021804f1d16392c76d84b915b906f6763800301e606f420f8ef706da05042e681dc837b000c079836d1d8e3bcc0ab8ef101e60d3c0d08e4b00660c4c19d864320322b240de433b9c96068402d431382ae3bc401980f3069e06840af87471d1605a47688a4f00b9055e001836501e5000e77a848b02ae3bc4079836900050bbe1cb83b11de60f1c19283ea8007068418980cf00063ddc77b40039dea044419d815f00063b1c0a7876d1c95000e19d815f01e60d3c0d0841f072a392c1c990190212000c177439582ae3bc41b480f287270d3c0d0864300bd0cee77a833b1d8e107c24289f086773bd41e4848502ae3bc4079834f034204440a78e4b06760fac1cb8c511d1601bc55f8b410c850cee0d083258ec21c0a0abcef501e60d3c0d08111064a3bdc24283c902ae)) (q (ReplayFast.packedGroup 6 0x291c27e873e81bb037413e814d03be10cc214804b085e22e40f6c9e70a7227a20f5c12f1c8d078e2d885b513210786353898083bf037413e814d13be07b40ef89df115a078a0efc0dd12de09f40a689df1312273c0f589f30a4e077c4fd887303c107b621d89f083d703744e789df12de09f40a6862303d627d42dc85c709fa07820f5c0e909d2127c4a8864083c7037413e814d03c310fc02541df8ba212ea0c8c12f03210776353822d0465072e7c890b6837b3acc1a88eb4836b0d241a5802703c503763ad866301ba198c3ad907281ff166c2b4404986fa012418d81bf071e004c2ca86b30e92170407f9162809306d421389e9036a14742e98048836b004c0da8c6d0ba6147422b8b4c836b10b421e89c1010208f20d7d0931339068648a9096832f13ac4834193865227a20c6c5df0ede1b1c133418b8d3a26720b4c5b9116d055e00985c081cf166c10e86c10bbe09040df86d9148208aa06dc0db01ce03a4464414d9112053444a8427111505360c58169111e1cbc0a6832911250536273883d112e055c0c6814c81e7174435987690c721b3407941578b72055a0c5c169111e062c2188894831b139c552418188c2135a0b4c88b02d22254213888882d305a444b88730301062e0a688ad0303012c4458425111105a60a6888b1112109402588b902af14fc448414f884a012a0a6c88d1112108c4454147936a063c46e41158af604520a1c02d1659050615c8410827f12ac2b1413d83022472098c92d151d048609b8dce822b162429741118a42215a084c5291a01040e13e81b68097272c4e2804b138d03fe2ca83e0809713e42dc804b156214c44de84ab145e253c2fc85f7081a0c5452e8983115625a42cd8aa513860f9c20e8849109e038403f817d119d012e27c85490f96012c7da40f984c2220a079c25919ea20047c783d11ea103c62cf8e3e81bb003c0c640d79aee1bca06ac7af0b422202069c41d16e903361ee8dca8193117c26c40c58f6209b2054ca270991025625684cc810b0b3471040658f7e0d4447e405b92ca25240e2898e80ab167c5a840519ade00c4184404b8a660bc455880530a81012600989c8808301042188817049a0124143888f025604bc0928eb91c9a1bd47644049809614241a78501102e0124020824d00a2015414084d103a23b84726814709be000a02ac281028603843e3897480a3012c1b785088097205c024824d05023c0a024c0130083093445e81d10c7a0a04770403d8ad6115201ccec502463922007c53f0a76286a006c0a514fd002615088b2800700340078ef50912002477983cd00ea000c75b81a1207a23ec813815f02c23b4400680031d6e40dc0908ec6801f00e477880091de6000c75b800d007a3b4400780091de601d401c8ef1001a0f340258208801f01d41e6804b1c9635a4007403d8192058422883870cfa1bba01cc03900123bcc00683cd00ea068424388fa8073000c75b815f02ca1aa4745400d80123bcc1e7800c801f000c75b841900123bcc0d08ec7027a031c70b803d1d15003601c8e8b001e00347788a971ded00e60068ef11dee04446e38dc900820d3c01c8ef507ae1d7435483b5009101060048ef300ea000c75b80411c9600bc1484041801a3bc477b81111b8e37240208ef507ae1d7435483b506e6012615c81b5091e0ff2020c0091de601d40d081110916199447d86df02be03cc628403d873a2512006c0091de601d40258e4b00063adc006803d1d160e745858fee807b0d3c34c400d80923bbc0048ef300ea012c72582fd00063adc20c803d034240f47f78ceb0cd21bb4823868906420e5c1ce8e8b008223a404c815f040619cc4778eed001a363c0f68eea80970d6408a40499dee04440c4804907ae35d4775804b1de20144725835903be0192028c0031d6e012c778803d1dee0624088804907ae35d40048ef300a22c5c03c80771da23a2c1ce8ea480a300247798eeb0a2a3bc40888eed00a20ddc3278edb1ade1aac0cb8d4100a9014677685531df1012e5608049801e3a2c77a8ef7022201dc0c483dd016a08e40c54039869e0d4448c8ef0801f000c75b8165001d00260288e8b00b601040048ef107620da4698400980920144745805b0082012c77b80091da2000c75b81a10222025c1d683b11dea3bc41a884850832021422585bf007205842a2408580063adc06481a10e123f440b088ee80b7012c02d8ef68097000c75b80091da203240288e8b010a0ec4778804b1c960584333404b810a0144745804b0126000c75b83b11de2106401e83ad1dea0d441cb80091da203240d080951db602a4477891b0cda0dbc3758ef909720c9a054c00302c23ada04ac08500a23a2c0258093075a3bd4088904b0eaa04fa025c00300a23a2c04283b11de2044475b80091da203241cb83ad1dea012c02480948097000c75b8419007a0d440d080410096392c76d8a650c8a1aec7e88327128603c2042c3db1516021477880511d16044404b804982be000c75b80091da2032416480491de9021600480511d16000c0888da504ae07c4628400980123bdc042815f1b3a00947b44085818a3bd40288e8b00123bdc1ed8e0b1de2000c75b8419007a0214763848b062d02160048ef701ae3dda004c0c51dea01447458379010a0c2c0048ef1076202a41c84009890a06840c9868d0cd2) (ReplayFast.packedGroup 6 0x1ce0c5897280e31d944bd406f856e02bc1668153010a05dc0bc8a9d1b222bea036c4610c4a2b0c30b8370804f024c52540098012009c0ab80090b52169c40740278e921f142e9851d09c60026004826f0f590026004879d00de01cc013828d0d09009e0b6807100de1edc67f87a08013009c004826f00da1fc43c2818f12e501b6036802704de01d44f1818f106901d6038806f19fe01d434188131f322a2203ac07100ea01bc138406d804e00243ca816b0f19009e0388075004e1a0c3408f991f3a01b400487930ffa2154075878f1025009e004807100de027c01387930ffa33fc42a409f801209bc038806f0f16027c3f8402780121e040388075004e01b6676845b0816214a013c7b70e321b647ce85d5004e083c3e4859d00e201bc039859919fe1fb478e87ef056213843e787f4804f0024038807500de009c436879b10ba33b438c8687022d009e013806d02de278c432807100ea01bc67687190d0e33fc4b9406d8f6601b429d807100ea21a422e886080db3e74036853b020e21da036c7190db23e743e486210012056c137807100e614ec41f8d1d10520ac4473884d00da216a0b7c0090a761e62013c00904de05bc3c5879b0f26009c3c4416f84de05bc0c7884082df063c137807100ea01bc3f888391a2a1c64343809e82db00243c0416b88461e4208bccff100904262cb8902813f33fc41a406d8b321f3a004c7c904de05ac0044027858201c403a8d15212a2942004c027001203ba013c02700da002403a806f00e60b6c084809f0faa20b440482c11dfa3a6c1218f05046a437a04fc00900da0424038806f00e6027c3f58819057a0a4414a410980e22074420883b10161ccc36c876b0cf220da013c071004e119408b8109103a202c39986d30e4d0426004802708ca045c0b681090f5105b6038807305921f5208bc00900da05b2013c06d001205b40398027022e01b404f881d05b620241608efe813f0024036811700e605bc03881710b5a1cec04f4171906e01b4004811702de042615f810882df01c403987d70faa0b243f5411780da002408b816f02e21f9423587de82e30024036811702de05c44ce846b104905c6004806d022e05bc0388073052e1b5437d81750db217440b881ba821301c403982970daa05d40378108837701bc0398109107d05c603a80730a4614642ae85de82df01c4037807310821fac0b7882c822f01b4004821b0f9a11ac08b416f85220a5a0b6c06f00e621043f5882d05262012013c171001205b432e81fd03fe02cc01381bb0d4212ca0b6c07100e61b7476b86f11daa01b40048489022f01c40378073107621d44ce87e505223472036c59d0bb216dc03691670e8620ba04fc7f10a521c4a036c0090c3616dc038807500e601b40ea8ed280db0024036861b0bb216740b6816f040101b630d85b700ea01bc03981d51d1d0026036909704fa027c136879f00de01d40398e8f0012045c74d880d0cb1045e03a826d00de027c004806d022e3a7a13ec009013e09b43cf807500de01cc74780b301623d52136c26d00da002484b82db00de027c039806d212e3a4400481171d1909b60368009212e09b4688817100da425c004809f00e201bc74081171cf109b60049044822f181c10d887508ce21b2036c06d03120a1a036c3dd08f1002604f826d01ca3e1403e811700da01d4037807309a60524747879f062a07d40f98153001224dc74d8f4f1d3e181c43e884510f2147469084a109e20cf2136c09f00de01d413680731d1e07d43cf800904fa0a1e419847684fb09b403a806f013e01cc74781f50f3e00248358e9b05be09f441d82c1102909b68b48286843720dc43182bf1049027e163809f012601c403a807322d23b4c6cc8d9b04360b8409f87c10a722134437826d19e10b8604f82c7012601c403a80731ed60b84433855f10ed0b86049859700e201d40398f6b22d2366c3ab8fc91f3a216c676886885bf21d4170885084fb0b7c13e42e180e201d4037886d10c6342c67b867a813f027c30d82c781260a1e038807500e60b1c14382df10da21f4293855e85bf01d40378d0b0a761be47ce86ac858f21bc29d8874850f214413ec53b1099027e0b782b90b3a027c100c20f0bf905ae0b5809f057209f20b8d04520ca1b3a04fc07500de01cc2ed884b013e34ec1438d46813f212c45485db012640c40048201013e02cc5cd416b8c4201d4037807302d6212c8438d3b1bc63f341718da882d709bc10782e105be1184310862905661fcc1f8849502e205ac0c18d67058e0ddc41e848082e311843108495056622e41768171013234cc00b8f77058f04ec3dc82c711090bb63e0807100de01cc73b865d1cea13541b58e8285c3188434b82df8f4209f415982df05c2208c40f842510490b8617088371062109441a42e180de01cc14942df80e201d43ed87d510421b5c3838ced0fc50b263e985af0e750b1e03780730ef61dcc3bc829390420a4636a828d82ea0422143d0650805056e0ad884a84fb083c314427199da1c3c67f426f81ba1f22136c6fd1ba506be0d7897281a7034c4b94267923e2f2c0c78c5484cb43ac11941eb824a07aa130cf6d04b626920fbc1f701dd095e5168a5700fa4472117cd5d1abe17f2116c0dd0509083618f8f4c84130dbc7ad41df83be24520f8c59d0bb216dc18641df87ba)))) (q (q (q (ReplayFast.packedGroup 6 0x1ec05d82331a9a19c40d381631b4501ee03d82831662196471e8d8703d621c46d14087801a0dac7028f871f9a0e5c0438d4c8137011c03b834f007e007c00685f30bea17a42f884d106d60d94583803300ba191432486bb0d1e12cc1a68e3300360bec04d810108320c841cb839d1a9a02ec04b8d3315ae35d4115409b8e8a057c17f8e3d0a1e0624594408b9b7e0034702859f0bea16742f882331a9a010431e85b3072e021a023c0471a4901de2cf859d0a1201dc692403f803e00fc023c59f0b3a1a9201fcd2500ee0d9458382391b7e00c41a7805d0c9618dc32486db0d1e17cc2fa85e90be2120c1f9803f02021064096831b089500fe0708031001a381470f85f50bd20bdc097859f0b3a0b9c2298199135607dc0af8483087200fc49f8267082612dc320403f9c2a3514229830102be080c04d4033808e346401f8d04803f007c091803301c204ec04540338066167c2ce8a130066139c2bc857509ca00342cf83230aa63562045c01f0116031c068812b19f903462cf81ca818f04bc045c59f0b3a225404588ba806703541a785f30bea17a42f8836b160e349401980c7020201743218ffd01a212cc6758e3281a3167c1918dd709a2076c0ce8bba818f050c06a801f06d62c1c0708d25018e199c09d8d6901a1031e06381231b0d050e06a836b1a4a04b45838419037e167c2ce88b1112a11bc44241238b3e3e4400685f50bd216741408b2505ed03562cf83d50e420d1200fc1bf0b3e167400f86a51c25007e0068def0aae16742cf8d5b19e6007a021ca1713d60c7c4ed401f8b3a004c00ed0dd13290036021800d0b3e167400f8505003a349405e80678aca019a00fc01f008600342cf85790aea167427280d5124a349206ac0bd00ce006c33a4043801a010c586807780962b0403b4043801a196c2f985f101aa010c1e040d5803e003402b804b0b3e0cdc1ae40cf8a1238e203bc36306b238a2023c033006236d2021c41b0771007e0068b0c802b167c2ce8924801b003400a807b003e01dc6f08db2801b003402380430be61674067837704a2228a067c5750bd216740b58613019b0124510853b1449011e8608043001a16741b782811f19010e2f985f5008e07842ce8285029a010c091404781f617cc2fa85e90b3a17c40238285045d011e2cf859d01a9010e68985f30bea17a42f881fd025205fc11780cf008d003602480cd001a43042ce889502a217d42f4814302b6010c17a818503f9056e2ce82848247048c689400d819a054400680b50b3a22542f985e909960792006c5790aea02cc006820082a316742f985e9018213d2068c1611b450336024823505ca046c2f9859f0af215d42be85f50bd216742f88a2d01a2050c12380cd016a068c0ad8251010212541b68187114a04ec27280e10646054413b815f0322356c39589a483230db41a78b071a4a36fc01f8190819b15d41a180cd03fd056e11a811b01a2050c12381a302b6167c2ce8d5b0346050c12380b5145a15e42ba857d0bea139411d83af134a1c8c395415b816a15e42ba815b09ca06a40c4821b1c7906a62ce857d0bea387c11d83af1bd206a41478da3030638f43038a2483532f0429d8bbc82b715d42f4815a834715d42f4815b03fd050e2cf85790aea167485781a9049e068c0068a1281a30d3c2cf859d0146029c05e80c101720924107863d034636ec6828d3514260d040688f87046e0e6c6db40d19a6a2afc322904f072e0cfc0a18d9702be058c6a98d8901a21dda11ac23515f208e62ce88a2846f16744ed42358e3a43042bc85750bd202d411c800d0c2607fa10dc59f0b3a08da107c59f1baa297c0e841fd83fa35e2091c5f30bea17a42f88129024608bc3a68d78840315d42f4859d0472184c0e341a38b3e16740d141ff8b3a071a0fec1231a2504e631e8d52823b153c86941178d66177c3b481388197165c2ef86c70d661da436585ab093e1f743c7827b19ea032c2a5811d0842045a06dc6e90e9d00262cd853f0011027604e8625030201ac12a80da83ef082c12241d983b227a20eec04914410766292859703b21b1c2ef85d5015d07664bc81d901d6237a0ecc9790f1e264a0ddc973122626720c5c04912f505d602481750b6e28820bac5b70b7614e450e41718a72264a0b7c04913d5047e08f81d882db0fa4025416b85d613b20aec3071455056e169861282af3dc434e8b10827333d41e882590d8e18fc7b881391f1d03ce27c85b91549027622f809d00a9002600480f2827300247a84117801220aa083ce2302722252074c4730159036e299809d070102be2ff80ae817f11d42494085810a27bc21289e0815f278404284f1070a280a01ec5dd0079027e12d87bc810b012450380851409023e0fb86a2810b25c4025861b107a21cc0b484e713c227fc4c58a010a4a09642228957094e19fc3e189d10f6a235a023c45901f5010e021804680c7099445a40478d4e0ad4156806905f208ca021c0dd029a02bc042824902ba027c02380630086356c047810701d202fc6b080da820f3ac475e84b9142e0044223844107e6278a047c08f0aa23afa047c14d01d2023c05fc01113d5023e29a808f01b5021605782b505f2077405f8084815f05340578249017e3c0c2aa8f12815f018c021812b1d81027e124815d008e3872042c551117d01d651783330a0d) (ReplayFast.packedGroup 6 0xfc404080150036004c0e082031426356c50b89a509a2276c4ca8033144900563bf862508c201bc165801480371cd4230801b004307e402a401b803602040e0810300920082011c1bf0022010a010ca170ac214ec3ac401b82be046c24182e508c209441a7862506ca006c1b6836b0406395439b819b1d3a00c402e8ee880371814715806112190056312846100d6132c52f4005800a0c0c04b40058eb60054011883d0b6e1884002816906d602fc3f98b65004a006c08c8a4c800b20cc01a83d5000a16dc2ec8621212e226448580cf019211d41de802105360b5429b8052806b008c05f84930fe601dc01280d50e49008e011883d0eb600142db85d90c42120c1b7804b0d32028c05c811b1132196c4198355077a0684048801b027a06e448687f908da019446381bd0516231c0568ee31d0a0d4c01a8a488173082441e40ad91c6081c4638a3711a1028e09b8ddc800b0014011c0230e42025e84b80778c42077a011c621077a21cc21a4005800a008c05c80c1017a092405185b70c421fe4559825d0bf608c403b816916ca1d6c0128745020101de05684348047001446580dd04a5001600280d70b6e08a401188af08ea03a2011c00501ae1884476883d09ce001406b8229001a17543108023012e0fe40258077077a3dac419815902820d1c061842503262792061c9f311aa273c4ef80ff12dd01de04b83f9107a0374052800501ae1884281853300ee0b6204bc0050185008e00283f70185001604b85f70bf608ac07d80bf000a03f42398492800b025c07d80bf0bee117c2fd822b08c223a405680a50216042400290370232008c06c81fa800b025c2fb85fb08be118411588e9015a03743ad80fb02160012084c75b01ba0424002410b89261d1452341098c421df40f840fd9aea20ca07dc48d212d02b645c8355107a16dc2ec84db106604540dc8050812f13bc2db88af08ea11cc07e80a5015a025c44f80fb11720ffc3f940fb8c4213bc457847308ea03f405280970b6e02b444f85d90302119408483df107a139c03f87751ed600342ea80fb0816042c4eb853913b1042e2ea8f391092127450a41098c421c5c04b40fb93ea27cc4e7867f13bd025e27785b7115e11d423980fd014a188422780fb00961884456827708ea1d6c06e88e9012e005c080c119000903f605a80bb156503ee2db834f115e11cc2ec80c881af17dc51e40d58e8a0682000c00102b903460008632819f000459740cb8002125a064c0011271031e000847e815f00045ad409b80021382048c00106b5022e0008310810f00040d84085800221aa03dc00109e501de0008d0280d300046f2405f800237ca02ec0010449014e000848e80a300042c9404f87820f548a240278002118431282b50a6a0064013886b01262c5404888a903a6242200ac0dd04fd003600680dd135e25c44c58015015e281c017c5250ba2166c0174015931602144ff82c10ba2166c006801500121d3c28d811d0a4e06fc558804f00fa2742027c53f150d00ce2d782590ba214ac4b182c302121b2c13c86d90a76412412f402b87ca012a00ac98b006602144b88009002a00ac02786211409013e006804f0a4a27fa027c3bd140214fc0424047863a012a00ac015047900ce00a89ae805f032c08b402b93fa005401589ab08462f6a015c18f11ad006600080c8802b0374006c04914090006000801504720db400c4001802a00342fa85f1005624a4000402b95d60052000c0150d320054015802f026e012c02485f30bea16740be8047000200cc69a81650dca0dd2000c00d1aa635641058000808f012c2ce8a77084a2a02017c0490056005400685f30b3e17d42ce85f100d2385c47982330f5e04e400a813701f500ae11c8019002a0db42cf859d0715007e1a8804a803317cc2f4849a802b007c006859f0b3a011c268804f002a34346ed8dc320723ff43218019069e30cc2848e04803300342cf830f00ba017c6d5802b005e046c7c880fd1ab100562ce804f008e134400f8015001a167c2fa85f100f607447c88203110600640ce80510aaa37440ed906f1ffa1adc321824505ca014c1a78c33019d014e02e805f005e046c07e877080a30054028404f80ee439400a81ad1772014c027802b0b3e0744101808700a217c42f983c30b3e16742aa8d491c4a35941a3834f01ae01c60248070810f00346ff8d0d1a7a37d40b3810a80ef011c268801f002a003403d8dff1a1a36ac6e1819f00ee38145c6836080f70054028801f002a01ec2aa8dd080f7011c2ce807b0062134400a859f1c321a6c7fe904f0c8601741a78c330a1238e4045810b083638a203dc0150aaa36ea03bc04709a2167c2ce8509069e01ec00f800d0aaa34346d580771b8500ce2cf859d006501ee00f80151a3e37446dd8077826a3862023c015001a167c2ce8046803f0054006859f0b3a007c023c501142601dc702401f808e007c00a84df00ef155471c40518aaa347a023c00d003e137c7024033809218f200fc00d0aa600542a88dfe802b00cc00a801f001a011c6d58df50972167c2ce84ce808f154c019403f88321caa00ac365002a00ce03b803307e208e2019c09b008e01dc1a7803f003e00341b583651c0a36fc019805d0c86191480c8ffd209e38646eb807b1bd2014404385151c6501ee11f8dbf001a38142fa85f10366)) (q (ReplayFast.packedGroup 6 0x1e600685d50bee002c2fd80fb01fa039c4d640738baa177c36387570da201e42338bdd037601cc05682051e7d01e607d89ad00ba090c10e407588c2020c00640598566000400580ef006217dc2f5805909460aac699871680b3002c44d81dd0062146c0a2800d00c20dfc2e9904d02dd002e2ed800b015e228a005c38d00b214a401c8001022605bc2cc87a5001602e2018c5eb000200c202cc0010085004e18f81008017000415980c701dd000606685db00260b3c16a800b0a6a024c23180850c160164150829f108e000438e8b7d105e052202ccb150017033400982cf00160334009805905ae0b5415985db08c211cc6de80b5011205e414f84610c1a183c59380ca80b3033402c8461115d01660668013059e002e15d81dd0316002c0068015899e01842e9859706fe00545ee89ab063e1c7a00ac51f0ba6165c31c870d002a048410e855314dd00561bf85d30b2e04dc38f40138026033430f80d8802701d40f981f5010e086410b8079019a05d430c85db010a2c5402c815505ba0054009408780ea01e453082b3019a176c23180930a6a07d457f8b1516ba0a8c3518175000101e60ee80cd0316002c00684cf0942147c2e9859702ea042430c84650c723ce4078880301a901d600580cd05660a942c280750c2617ac07c407585660a942c280cd00ea17ac3094075819a0acc06382a50b0a16441548153027a002c2ed807505020e0c2268f65010e0164498810680eb02cc23c8618804f0964013402d8a760772005c1dd0a76002c05c401d8a7601ba005c00b001a05d4045913a80170a0400e82b30a660774005871d04660234091807d0a661eec27d8540801700741598533005a002c119402d8a660034045801d014201f45cd82b300f2031c0468089080202d40a982d722b20254195811702ba3c3a005c2b30a660074006808b014211340fa807d173601e4063818b03ba00b41208d930016029415d82a70c3205542c085bb00e902962cd85d301a208741bf875317b9002e00581f5003a0acc006808b00f2163c131829d054601d4460830481430acc06380a515360b540a885850c3100760df81dd0ba6062c016801c80f314cc03c80a1015614b4362825281170acc299808b062a1194063818b0b36077403e811f0ba60dfc6bd871f13c5022e04c81dd02160dfc03e82b30a66031c2e9802d011601fc09a811707461bdc0a041358fc2048e29c812e8117042c03e8017056614cc063828116020b14045410b80fa018205dc1450175026e09a8123056a026c0854123825e133c008818b024611ea09ac4cf142604bc24f801100c200340b784090c8103660ba86128193045404b824b0e9d014606c8050817745cc006401180220374038409982ea4502038c0710191004639a80e10021005e1ed8b9a8023292c43d846101ba0adc0bb8183002202ec1f980991a66005c08c87b9027604d205dca4b10f602ec3128461099606dc06e82b702ee1a6414283ff02760edc7e180ae82bb3c442288ed88203165c0c6408b87ae11e2041c1010106119c045404b86b2012a0adc35f00950566215804a82a30ac40cb40e5800a039209ec2b302790536292863481a7034c0248972829710740784143930e108c4c6414191361aba036c25b04b201b204fc09f0085026e29a809a81a33cfc068413d84c60fba09cc9e3006726ac0c7803281f30ac407c4137863e05ba024c04916050076024801c820f0124083413580922252099c04904c1034e02480d28263012425e412f80922872096c0490ea1048e02490f882430124518411780921ce208ac04910fd044e02488bc821701240e34109809212fa081c0490295040602490f281ff01245b040fd80922eaa07dc04915d903d60248c4081e301245a440e9809229a206bc049159d03560248c4a81a301245e540cf80923152064c04911c10316024891e8187012455b40c180922d5a05fc049141d02e60248a24815b012454840a38092294a04ec049153d025e0248bfe81230124632408b809232c2041c04919a901de0248b8480df012464a406d80922c72035c049174901a6024891680cb01244d240638092251a030c04913b501760248a8080ab01244fc4053809228d2021c04912c100e60248994806f012449a403580922412019c049125500c6024817b21ce285a016c04904ad009e02484a91701008e34c865700c500867b8869d0189006e7b8869d1471005607a88ea8027118c0aa81ee8023118400880550a6601f400a8013011601b470b809d04ea0bac0984015802201f423080f10a66037400a84fb0662071a00ac01108c2015400982d10d4e087c00a40118026004435384150e36292a008c01101ba004c54a4015951e01ac009862a8023004400a81f90e69005623080690446088406e802700261f4400a8a4b082a1b0c0a6803900461e0a00ac0130459004606e846100260adc4798011050a11845478275044601a2008c0dd004e004c15b84610c4a0344008833702f2185c20a88f3029a249428483190226206a009c10300260054013801b081e0c6200dc0150026009c19b86250206046c230848304060adc0af82e5124a14240ca868d0d163f54827801b14963a740418037005a3ba40908e54803738ac34c805d1caa442c77440158026118402a813304d5004e23087350042040c230825107f2) (ReplayFast.packedGroup 6 0x2c606d8000807b00f400040af8062084a056c3bd000102ae018856c814b2a9400040a38062051a050c0e50001027e09f8000813b00c4421409b8a92000204cc0310e39025e3da8000812b00c43fb409180622482046c1c30001022e01887fa81132ac400040878eb60002041c031016d0206178800080ff00c48114079907a000203bc031204901d6337800080e7171400040718c420002037c5b9000101b60188bf280d700c45fc4069806226ca033c0311355019601889a880c700c44664061806226da02fc4f90001017627e800080b300c459540578062093202ac0311361014e01889b480a313fc000404f8b920002026c031129901260188b0e808700c44cc4041806209fa01fc031127900be08e8800804b00bc4694023806226b200ac53f12ed001e018896680070004001875b007213040074003800200c400385b90b9617242f585ef00061a64011895f000200c400385cb000616e42e485eb0bde008c77389a1049a26e400a8f008047008c0e840038002001c3378e5109be000c0258f0d0b96134401f82270ca23b9c0268e191d323ff43218762800f001c0208e50800f0004018875b036a000c0218ee7000e0d2c1a480b10d62009408c827280870d2c05381a4800f1a6474c8e0d1c1e019c05e8f010aa6001a020c04b1f6e3c3201fc041007e3942020c12502563b3437a8ebe807f015c08d81291666427c75f403993da27ec01c8423142100e610880010072277401f8a19008222e450f8aa713d901064f6814f13f500fe000803913ba18841de8a1f0a4e27b44fd899703c6101c1088a23094a1f744be4039800227b44fd88ad029d00de2938525168500be01780311356063c4f1403382b2278a017c001000a27b44b6802f0002279407983a0805f00c44d5802f130d00c606e8000805b252c0e2899e804f26ac4d68423136100760a189888033003c47c8a1e802f053c4f8401582b223d2008c8db1366063c504400b9c060142000c18b02de01540008423017d0006008800100160054019808100d6053c07e401181721744000801100d2107401c400b8016175c034825b002d002e2cd80010032176400a81750c3e02140ee809f0032005400580648033016400c80010022228a00cc11500d204ca000c18b000201a40ee85d3003215bc00b401982de07742e98069003215c42038f6d000203ac01b401980020064075889b00d207742e98639006e19840984019913601a40ee85d30bbe1b1c3c780ff019a226c03481dd0ba600042ef86c7002a108c0a780190092187434b401980d200040ee85d3019a053c21180d3002a00642a68040801700c40054001804e0a240058031000207742e9818b0b3600fc034801d005a02443e780631f3a038402e402780d2062c0328027008600e4036824b009e166c00480c90139013e2cd80a31b3e0772021c027008600b404b4043804e092c032818b007e010c02789a301e1013e15c803f0e21010e15c806901be00243888090804f0e340c5859b00d201942eb87570da2077401380391e62010a013c18b002a037c01c4019804e187400c4049809206ba019c01508be187402f89bf0a62026a00ac0150906228a00bc0711ed9005600a80bf03ba005c535800100c200341bf85d70f9e3e7402740178c3a000403985d90302005c06b80830e55005e006800103ba01cc29c812f1136062c25585330bae1abc4a986f7099a13ec18a802b0221005600b80bf000207740398053006603a414c872b0dee0384006837f0b36042409681d7028a05cc03f80148067014c30e81dd000200cc44340538186077400080530c3a175c44d874f00670aec0194017802e02fa019c53900f2184a00bc01703ba062c00081e900221cf415d853911ee04ba00bc00100a6005c074401595322db46844001800201940308099002a01cc019800b0bd6077400685d303160e3402a859b1e7e102c79c82bb08ca14e4182812e8067093400a8073050237c46f685df0d8e062c03a8038802b090415781128003019404c800d031600040ee85d300de00541bf8076802b00040c580730ba60ac400a84cf00ee174c00080d30316166c01981390ba6062c2cd86b90dfa10dc0438315090a0442043c533026900ce2e986b90e0e2e2c01980d2802b05d425a8fc903ce005415d82a5055218641318d9c80df00040c5859b03ba174c039807706fe01ba03bc0730106052a037c61d02ea18440848ab8809f18740ba8611021240ba01ac04f07f5009e0c581dd006a009c034c51d03b9009e0818026806b26ac03780c10a3a0022013c001031600d407580271ed9018e20e8076806b018c01a800900d1020e07a80eb0189017615981dd017605da00bc00d002e0044041812f1bce23dc23282bb03ba0dfc12d873d04d207a435e889d00b9005e00683970c3a166c14481dd06fe14e409785bb1bce23dc0ea80170576093408989011df607a405140838a72077203cc5bb025d01d6038878e807f00fc23180738a4e018201fc16f001a01d40c58079113601cc2fb800b021a05142ea80650e5600fc0708ab5109101e6230800d0baa226c3ab8f9d00e601d403c810503b901e61f389e280eb118c030407380ea1184006846300e6033c23380d480e7149c2f6846502ea185415d889b08c200342ea85f7001617ec039807908ce2f744ce80e712e5))) (q (q (ReplayFast.packedGroup 5 0x13dc86e400f80021eac0028057001e0f144ac400f8162090c6d6875f03a237dc028804b001e343a005c3a50015006e031808500c9002e005896480333dcc4bb805d008d002e00284e70016017c0b8899080170eac4c74005806a174400281bf007e006400580170a4a14a400f898f0036252200fc0350ba200140df803f0016005c2928019005e004c00d8068801700fc01a8005037e002c01780448027166c02681271ee1002e005802301de00fc4c3800b056601e40418019004600d400281bf0ba2006c019898f1ed6004c4c24017804a166c2ef89270d8e3dc400b401b80160ac4020400b807e166c01a8005037e174400585df0d821b1c7b8897e801700fc01a8005037e149428e800b006e00bc036400b8036007c01082b90a3602442938071007e00140df807d001601ac0ab40378a4a006c0388021007e00dc02c89a31631002e03e800a803701c4011803f006a00140df85d100f207444888deb009e0124294801b00d601bc25580a9039e06ac25840498b36177c36086c71ee2006c3a78048809f166c2e8851b0bd61acc3b480ad009d01c60458034804300d40458005037e00fc01080350ba2166c36385df0a3a1afc371854f05d20182035c0350ba200fc2cd86c70bbe147435f86e30a9e0ba403f404f8a7e1d2c4fa80b71f490106002801f0a66020404883030082002e0e6853301020c0c19c800b0e09010681d809a800b0014011c0a500de006603c8018800b00d40028023008200fc027809f00fa14fc5a580090a7601aa027c023007e00d44918009008b14ec0304041806a156c3c3859b0046001401a800901de013403087a70085008e0148034800b008c01a898d11b2278c4b980eb0ba2107428d85250a3a001404483348047009401f80230082011421188fe808b00d4004851d11bd01060318023831e108c011403f8ab600d603c80388067007c39080790a6a358404980e31776023c01f8264801712ac05685e100de01ec4aa813b021e002a014c53b1325000e0398002803f0104001401795c62592007c1a51bd63ed44888045014e00a2001c00f00de01d402e804f00e2005c04c80950066000c85c801e801f003c04340338132027200bc06f00ea01740278071017200cc34c80170cb60eea00bcfb30006122c00b4033806a00cc4fa8539071100d6037804f0bda17ac01a80030aaa02ca05cc16d07f6000a04ec0bd0cae1a6404e40b7807211ac5054087810e00e200fc01f02b6393a05ac067130e266c0578af08167000c0ad8e4c8067053c01940a7814e201a00bc01713c500c64c280f713b1009e29389d2802300c4013400580620042000c0050001) (ReplayFast.packedGroup 4 0xc44e989d904b210dc194805d082e1f644eb400f800a0004273800f063e0ca450684f70cfe10dc02e8a1a801f0004335400d81d600344c783ed08390036000801d01d6057c20e85d303b1002e0048001002100260048045007100260038009005200e2004c0390f560b0412c85d10e9e002429f800b1f1e153c370400b8a4a0b040cf854f1c320ba434d86e30d261afc0e4803b0f1d001e005800d0072001c017800d0072174400284e712da003c4ba853f0031003e0068039000a017c00a4007800e019c00680390ba2002c12c800f003e1f0a007c077001a00e42e8800b0026080c03380050006139c00d800f00d20c7c106853f0e5a014c363805d20b200ac07683a70d6a0532007c03300090036005800500061764007801700c6008400386c1008602840328067006601a400680608067017c029853900c1008600385dd0a4e006c0094017801e001400b801f8a3a018200bc067000e057c0008055002e159c21b803d00a201a2007c0010016003c0108973003e00cc013c51d1419007e0008973012e009c00f4033996a005a010c00f0042025c019818f119100ce0078021012e0094005800504b2063c21b805d00a2028c71888da804725d402884368043002c0028aa3003e25b44b58979001a25d402f853912ed0036046800c803f)) (q (ReplayFast.packedGroup 3 0x43d58007000a000c007801100260174028805b10be00542eb802d0142063c463401581621d5c20e895d12b6169420b857280271eac00880010f5610dc4ac8cb50161004601280a10169003e3d580090006015c0008007000a139c0088013128602bc4e689e507ce014400740138002001c002843700a20f140e2866a8023015c003800509ce26e44e980ab00a200ac007c3fb0891000e00080050006014402f800d086e282c29c8a0c801b017c0f640038bb20014001800d004a279404289cd13d2139c1948539042a01744f3400d801e003400080050022025c46c88df0a7210dc02e88dc80230014273898513aa) (ReplayFast.packedGroup 2 0xa000c4b68007007200044b9802312da0024023805d14da25da004c525000225cc4b684e7086e01744bb91650e29001e2ad8003800a002400080030a4a001c028866a800f000c491800500120004001800d086e009a001c00b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28342 : (runProg 6 (evenMask 217) (s28342,get4 s28342 0) p28342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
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
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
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
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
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
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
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
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s28342 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4288 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1075 u117 117),(R (R (R Z5167 u20 20) u84 84) u109 109),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2080 u120 120),Z5658,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u55 Z3228 55),Z6515,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z267,Z4745,Z267,Z267⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5283 u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2453 u107 107) u109 109),(R (R Z5770 u106 106) u117 117),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3451,Z6929,Z3451,Z3451⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R Z4958 u91 91) u109 109),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u1 Z1678 1),(R Z5402 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2714 u84 84) u120 120),Z5964,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3690,(R Z7692 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5089 u20 20) u84 84) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1885,(R (R Z5504 u91 91) u117 117),Z1885,Z1885⟩,⟨(R u121 Z2955 121),Z6212,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4051 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4379,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1115,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1115,Z1115⟩,⟨Z2202,(R Z5685 u109 109),Z2202,Z2202⟩,⟨(R u126 Z3302 126),Z6596,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4797 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1487,(R (R Z5313 u90 90) u91 91),Z1487,Z1487⟩,⟨(R u57 Z2512 57),(R Z5796 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3505,Z7037,Z3505,Z3505⟩⟩,⟨⟨(R u44 Z550 44),(R (R Z5012 u106 106) u107 107),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1734,(R Z5431 u91 91),Z1734,Z1734⟩,⟨(R u62 Z2780 62),Z6012,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3763⟩,⟨⟨(R u1 Z817 1),(R (R Z5110 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1945 u46 46),(R (R Z5543 u106 106) u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z3018,Z6284,Z3018,Z3018⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4467,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1182,(R Z5215 u91 91),Z1182,Z1182⟩,⟨(R u44 Z2258 44),(R Z5715 u106 106),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3341,Z6713,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z370 71),(R Z4875 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1560,(R (R Z5359 u90 90) u117 117),Z1560,Z1560⟩,⟨Z2586,(R Z5831 u109 109),Z2586,Z2586⟩,⟨Z3566,(R Z7135 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z5047 u117 117),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u99 Z1794 99),(R (R Z5456 u91 91) u109 109),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u56 (R u55 Z2831 55) 56),(R Z6064 u28 28),(R u56 (R u55 Z2831 55) 56),(R u56 (R u55 Z2831 55) 56)⟩,Z3833⟩,⟨⟨Z869,(R (R (R Z5129 u20 20) u84 84) u107 107),Z869,Z869⟩,⟨Z1975,Z5586,Z1975,Z1975⟩,⟨(R (R Z3093 u28 28) u64 64),Z6404,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨Z182,(R (R Z4607 u107 107) u117 117),Z182,Z182⟩,⟨(R u121 Z1279 121),(R Z5258 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2390 126),(R Z5748 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3386,Z6889,Z3386,Z3386⟩⟩,⟨⟨Z440,(R (R Z4919 u20 20) u84 84),Z440,Z440⟩,⟨(R Z1604 u91 91),(R (R Z5381 u90 90) u106 106),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u99 Z2655 99),(R Z5865 u117 117),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3614,(R Z7512 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u16 Z653 16),(R (R Z5071 u20 20) u84 84),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1837,(R (R Z5479 u91 91) u107 107),Z1837,Z1837⟩,⟨(R u57 Z2939 57),Z6136,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3878⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R (R Z5149 u20 20) u84 84) u106 106) u109 109),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z2035,(R (R Z5621 u107 107) u117 117),Z2035,Z2035⟩,⟨(R u126 Z3195 126),Z6460,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4315 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1082,(R (R Z5172 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u57 Z2089 57),(R Z5665 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3234 u64 64),(R Z6538 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z287,(R (R (R Z4758 u20 20) u84 84) u106 106),Z287,Z287⟩,⟨Z1447,(R (R Z5288 u109 109) u117 117),Z1447,Z1447⟩,⟨(R u16 Z2463 16),(R Z5777 u106 106),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3469,Z6954,Z3469,Z3469⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z4966,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u65 Z1695 65),(R (R Z5413 u90 90) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2718 u84 84) u120 120),Z5980,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3726,(R Z7736 u28 28),Z3726,Z3726⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1895,(R Z5512 u107 107),Z1895,Z1895⟩,⟨(R u121 Z2959 121),Z6238,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4063 u91 91)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4407 u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1123,(R Z5197 u90 90),Z1123,Z1123⟩,⟨(R u44 Z2246 44),Z5691,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3317,Z6622,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z324 71),(R Z4840 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1497,(R (R Z5326 u90 90) u91 91),Z1497,Z1497⟩,⟨(R u57 Z2525 57),(R (R Z5803 u107 107) u117 117),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3524,Z7056,Z3524,Z3524⟩⟩,⟨⟨(R u16 Z557 16),(R (R Z5017 u106 106) u117 117),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1739,(R (R Z5435 u91 91) u109 109),Z1739,Z1739⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6029,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3780⟩,⟨⟨(R u1 Z830 1),(R (R Z5116 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1951,(R Z5552 u107 107),Z1951,Z1951⟩,⟨(R u57 Z3022 57),Z6356,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4135 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4528,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1222,(R Z5231 u117 117),Z1222,Z1222⟩,⟨(R u44 Z2262 44),(R (R Z5721 u107 107) u117 117),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3355,(R Z6796 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1579 u15 15) u23 23),(R Z5366 u90 90),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨Z2608,(R Z5839 u117 117),Z2608,Z2608⟩,⟨Z3572,(R Z7238 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z609,(R (R (R Z5058 u20 20) u84 84) u91 91),Z609,Z609⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),(R Z5462 u91 91),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,⟨(R u55 Z2839 55),Z6082,(R u55 Z2839 55),(R u55 Z2839 55)⟩,Z3859⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5134 u20 20) u84 84) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1986 7),(R Z5599 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3120 u108 108),(R Z6412 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z4635 u109 109) u117 117),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5266,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2404,(R (R Z5754 u106 106) u107 107),Z2404,Z2404⟩,⟨Z3415,Z6893,Z3415,Z3415⟩⟩,⟨⟨Z456,Z4931,Z456,Z456⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5385 u90 90) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2667 56),Z5878,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3632,Z7544,Z3632,Z3632⟩⟩,⟨⟨Z683,(R (R (R Z5076 u20 20) u84 84) u90 90),Z683,Z683⟩,⟨(R u99 Z1848 99),(R (R Z5483 u91 91) u109 109),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u57 Z2943 57),Z6160,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3882⟩,⟨⟨Z1032,(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),Z1032,Z1032⟩,⟨(R u56 Z2047 56),(R (R Z5628 u109 109) u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3200 126),Z6486,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4336 u91 91) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1101 u30 30),(R (R Z5177 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),(R Z5671 u106 106),(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨(R Z3258 u119 119),(R Z6560 u28 28),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z292,(R (R Z4763 u20 20) u84 84),Z292,Z292⟩,⟨Z1464,Z5296,Z1464,Z1464⟩,⟨(R Z2501 u108 108),(R (R Z5784 u106 106) u117 117),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3475,Z6979,Z3475,Z3475⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z4978,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R u65 Z1703 65),(R Z5420 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u55 Z2731 55),Z5988,(R u55 Z2731 55),(R u55 Z2731 55)⟩,⟨Z3735,(R Z7760 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u16 (R (R Z779 u8 8) u15 15) 16),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u16 (R (R Z779 u8 8) u15 15) 16),(R u16 (R (R Z779 u8 8) u15 15) 16)⟩,⟨(R Z1920 u117 117),Z5520,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2963 121),Z6252,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4423,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,(R Z5202 u90 90),Z1127,Z1127⟩,⟨(R u44 Z2250 44),(R Z5698 u117 117),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3321,Z6664,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z331 71),(R Z4862 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 Z1535 126),(R Z5345 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2547 121),(R Z5816 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3534,(R Z7085 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z574,(R Z5024 u107 107),Z574,Z574⟩,⟨Z1751,(R Z5442 u91 91),Z1751,Z1751⟩,⟨(R u126 Z2815 126),Z6036,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3805⟩,⟨⟨(R u65 Z847 65),(R (R Z5120 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1957,(R Z5560 u109 109),Z1957,Z1957⟩,⟨(R u57 Z3032 57),(R Z6364 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4144 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4551,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1232 u120 120),(R Z5243 u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2310,(R Z5731 u109 109),Z2310,Z2310⟩,⟨Z3373,(R Z6843 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4910 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1588,(R Z5372 u90 90),Z1588,Z1588⟩,⟨Z2613,Z5846,Z2613,Z2613⟩,⟨Z3589,(R Z7322 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z5062 u20 20) u84 84),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u44 Z1829 44),(R (R Z5466 u91 91) u106 106),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 (R u55 Z2884 55) 56),Z6108,(R u56 (R u55 Z2884 55) 56),(R u56 (R u55 Z2884 55) 56)⟩,Z3864⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5140 u20 20) u84 84) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u55 (R u7 Z1997 7) 55),(R Z5610 u106 106),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6430,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4660 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1353,(R Z5270 u106 106),Z1353,Z1353⟩,⟨(R Z2425 u15 15),(R (R Z5760 u106 106) u107 107),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3425,Z6899,Z3425,Z3425⟩⟩,⟨⟨Z464,(R (R Z4942 u90 90) u106 106),Z464,Z464⟩,⟨Z1650,(R (R Z5390 u90 90) u109 109),Z1650,Z1650⟩,⟨(R u56 Z2678 56),Z5910,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3663,(R Z7589 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z695,(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),Z695,Z695⟩,⟨Z1856,(R Z5488 u91 91),Z1856,Z1856⟩,⟨(R u57 Z2947 57),Z6180,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z3980 u20 20) u84 84)⟩,⟨⟨(R Z1049 u23 23),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2061,Z5637,Z2061,Z2061⟩,⟨(R u126 Z3204 126),(R Z6495 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4367 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1106,(R (R Z5182 u20 20) u84 84),Z1106,Z1106⟩,⟨(R u44 Z2151 44),(R Z5678 u107 107),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3263 u119 119),Z6580,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨Z296,(R (R Z4789 u90 90) u106 106),Z296,Z296⟩,⟨(R Z1472 u30 30),(R Z5303 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2505 u80 80) u108 108),(R (R Z5790 u107 107) u109 109),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3498,(R Z6996 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z4990,(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨Z1723,(R Z5425 u91 91),Z1723,Z1723⟩,⟨Z2744,Z5998,Z2744,Z2744⟩,Z3741⟩,⟨⟨(R u16 (R (R Z783 u8 8) u15 15) 16),(R (R Z5102 u20 20) u84 84),(R u16 (R (R Z783 u8 8) u15 15) 16),(R u16 (R (R Z783 u8 8) u15 15) 16)⟩,⟨Z1925,(R Z5534 u109 109),Z1925,Z1925⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6269,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4439 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1163 71),(R Z5208 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2254 44),(R (R Z5708 u106 106) u107 107),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3327,Z6682,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z363 71),(R Z4869 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1546 126),(R Z5352 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2576,(R Z5822 u109 109),Z2576,Z2576⟩,⟨Z3548,(R Z7118 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z5032 u109 109) u117 117),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R Z1760 u106 106),(R (R Z5450 u91 91) u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 (R u55 Z2826 55) 56),Z6052,(R u56 (R u55 Z2826 55) 56),(R u56 (R u55 Z2826 55) 56)⟩,Z3827⟩,⟨⟨(R u65 Z854 65),(R (R Z5125 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1971,(R Z5577 u117 117),Z1971,Z1971⟩,⟨(R u121 Z3046 121),Z6380,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4152 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R Z4572 u106 106),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R u57 Z1239 57),(R Z5248 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2319 u46 46),Z5741,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3380,Z6884,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4914 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1600 u91 91),(R (R Z5376 u90 90) u106 106),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u55 Z2631 55),(R Z5858 u117 117),(R u55 Z2631 55),(R u55 Z2631 55)⟩,⟨Z3596,(R Z7357 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z5066 u20 20) u84 84),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u44 Z1833 44),(R (R Z5472 u91 91) u106 106),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u56 Z2897 56),Z6126,(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z3874⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z5144 u20 20) u84 84) u117 117),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5616 u106 106),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6444,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4211⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4691,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1363 u28 28),(R Z5276 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R Z5766 u106 106) u109 109),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3441,Z6923,Z3441,Z3441⟩⟩,⟨⟨(R Z488 u106 106),(R Z4952 u91 91),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R Z1658 u80 80),(R (R Z5395 u90 90) u109 109),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2694,Z5942,Z2694,Z2694⟩,⟨Z3671,(R Z7595 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R Z702 u80 80),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1871,(R (R Z5495 u91 91) u117 117),Z1871,Z1871⟩,⟨(R u121 Z2951 121),(R Z6194 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z3995⟩,⟨⟨Z1070,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1070,Z1070⟩,⟨Z2074,(R Z5643 u117 117),Z2074,Z2074⟩,⟨(R u126 Z3208 126),Z6509,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4276 u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4300 u90 90) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z1076,Z1076⟩,⟨(R Z2081 u120 120),Z5661,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u55 Z3229 55),Z6524,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R Z268 u8 8),Z4749,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5284 u107 107),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2454,(R Z5772 u106 106),Z2454,Z2454⟩,⟨Z3454,Z6930,Z3454,Z3454⟩⟩,⟨⟨Z493,(R (R Z4962 u91 91) u117 117),Z493,Z493⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5404 u90 90) u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R Z2715 u84 84) u120 120),Z5968,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3691,(R Z7695 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5090 u20 20) u84 84) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1888,(R (R Z5505 u91 91) u117 117),Z1888,Z1888⟩,⟨(R u121 Z2956 121),Z6216,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4052 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4383 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1118,(R (R (R Z5189 u20 20) u84 84) u117 117),Z1118,Z1118⟩,⟨(R u44 Z2243 44),(R Z5686 u109 109),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u126 Z3303 126),Z6608,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4804 u91 91) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1490,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1490,Z1490⟩,⟨(R u57 Z2515 57),(R (R Z5798 u107 107) u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3517,Z7041,Z3517,Z3517⟩⟩,⟨⟨(R u16 Z551 16),(R Z5014 u106 106),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1735,(R Z5432 u91 91),Z1735,Z1735⟩,⟨(R u62 Z2781 62),Z6020,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3775⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1948 u46 46),(R Z5544 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3019 57),Z6286,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4496,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u56 Z1197 56),(R (R Z5218 u91 91) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u44 Z2259 44),(R Z5716 u106 106),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3351,Z6731,Z3351,Z3351⟩⟩,⟨⟨(R Z386 u80 80),(R Z4882 u109 109),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1566,(R Z5362 u90 90),Z1566,Z1566⟩,⟨Z2590,(R (R Z5833 u109 109) u117 117),Z2590,Z2590⟩,⟨Z3568,Z7158,Z3568,Z3568⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z5050,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u99 Z1797 99),(R Z5458 u91 91),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u56 (R u55 Z2833 55) 56),Z6068,(R u56 (R u55 Z2833 55) 56),(R u56 (R u55 Z2833 55) 56)⟩,Z3837⟩,⟨⟨Z881,(R (R Z5131 u20 20) u84 84),Z881,Z881⟩,⟨Z1976,(R Z5588 u106 106),Z1976,Z1976⟩,⟨Z3102,Z6406,Z3102,Z3102⟩,(R (R Z4172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z4619 u107 107),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u121 Z1280 121),Z5261,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2394 126),(R Z5749 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3388,Z6890,Z3388,Z3388⟩⟩,⟨⟨Z446,Z4926,Z446,Z446⟩,⟨(R Z1605 u91 91),(R (R (R Z5382 u90 90) u107 107) u109 109),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u99 Z2659 99),Z5868,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3615,Z7514,Z3615,Z3615⟩⟩,⟨⟨(R u16 Z654 16),(R (R Z5072 u20 20) u84 84),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u44 Z1838 44),(R (R Z5480 u91 91) u107 107),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u57 Z2940 57),Z6148,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3879⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5150 u20 20) u84 84) u106 106),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2041,(R Z5624 u107 107),Z2041,Z2041⟩,⟨(R u126 Z3197 126),Z6472,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4223 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4319 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1088,(R (R Z5173 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u57 Z2095 57),(R Z5666 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3244,(R Z6548 u28 28),Z3244,Z3244⟩⟩,⟨⟨Z288,(R (R (R Z4759 u20 20) u84 84) u107 107),Z288,Z288⟩,⟨Z1458,(R Z5290 u109 109),Z1458,Z1458⟩,⟨(R u44 (R u16 Z2472 16) 44),(R Z5778 u106 106),(R u44 (R u16 Z2472 16) 44),(R u44 (R u16 Z2472 16) 44)⟩,⟨Z3470,(R Z6961 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z4968,(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5414 u90 90) u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u55 Z2722 55),Z5984,(R u55 Z2722 55),(R u55 Z2722 55)⟩,⟨Z3727,(R Z7742 u28 28),Z3727,Z3727⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R (R Z5094 u20 20) u84 84) u91 91) u109 109),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1897,(R Z5513 u109 109),Z1897,Z1897⟩,⟨(R u121 Z2960 121),Z6240,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4071⟩⟩,⟨⟨⟨Z35,(R Z4408 u117 117),Z35,Z35⟩,⟨Z1124,(R (R Z5198 u90 90) u106 106),Z1124,Z1124⟩,⟨(R u44 Z2247 44),Z5692,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3318,Z6624,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z325 71),Z4842,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1498,(R Z5340 u90 90),Z1498,Z1498⟩,⟨(R u121 Z2535 121),(R Z5806 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3525,Z7059,Z3525,Z3525⟩⟩,⟨⟨(R u44 (R u16 Z559 16) 44),(R Z5019 u106 106),(R u44 (R u16 Z559 16) 44),(R u44 (R u16 Z559 16) 44)⟩,⟨Z1741,(R Z5437 u91 91),Z1741,Z1741⟩,⟨(R u62 Z2789 62),Z6030,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3782⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1953,(R Z5557 u107 107),Z1953,Z1953⟩,⟨(R u57 Z3029 57),Z6358,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4136 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4531,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1229 u84 84),Z5235,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 Z2268 44),(R Z5723 u107 107),(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3357,(R Z6808 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4906 u20 20) u84 84) u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1581,(R Z5367 u90 90),Z1581,Z1581⟩,⟨Z2610,Z5841,Z2610,Z2610⟩,⟨Z3574,(R Z7249 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z5059 u20 20) u84 84),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),(R Z5463 u91 91),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,⟨(R u55 Z2842 55),Z6092,(R u55 Z2842 55),(R u55 Z2842 55)⟩,Z3860⟩,⟨⟨Z897,(R (R Z5136 u20 20) u84 84),Z897,Z897⟩,⟨(R u55 (R u7 Z1987 7) 55),Z5606,(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R Z3121 u108 108),Z6416,(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R Z4636 u109 109) u117 117),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R Z1312 u28 28),Z5267,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2407,(R (R Z5755 u106 106) u107 107),Z2407,Z2407⟩,⟨Z3417,Z6895,Z3417,Z3417⟩⟩,⟨⟨Z459,(R Z4933 u117 117),Z459,Z459⟩,⟨Z1637,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1637,Z1637⟩,⟨(R u56 Z2671 56),Z5886,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3633,(R Z7568 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z684,(R (R (R Z5077 u20 20) u84 84) u90 90),Z684,Z684⟩,⟨(R u99 Z1850 99),(R (R (R Z5484 u91 91) u109 109) u117 117),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u57 Z2944 57),Z6162,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3886⟩,⟨⟨(R Z1044 u23 23),(R (R (R Z5155 u20 20) u84 84) u106 106),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z2052 u8 8),(R Z5630 u109 109),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u126 Z3201 126),Z6488,(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4251⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4339 u91 91) u109 109),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z1102 u30 30),(R (R Z5178 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u44 Z2138 44),(R (R Z5672 u107 107) u109 109),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3259 u119 119),(R Z6562 u28 28),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z293,(R (R (R Z4764 u20 20) u84 84) u117 117),Z293,Z293⟩,⟨(R Z1469 u30 30),Z5297,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2502 u80 80) u108 108),(R (R Z5785 u106 106) u117 117),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3489,Z6986,Z3489,Z3489⟩⟩,⟨⟨(R (R Z541 u67 67) u107 107),(R Z4983 u109 109),(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,⟨(R u65 Z1704 65),(R (R Z5421 u91 91) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u55 Z2732 55),(R Z5990 u28 28),(R u55 Z2732 55),(R u55 Z2732 55)⟩,⟨Z3737,(R Z7761 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u16 (R (R Z780 u8 8) u15 15) 16),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R u16 (R (R Z780 u8 8) u15 15) 16),(R u16 (R (R Z780 u8 8) u15 15) 16)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5522 u106 106),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2964 121),(R Z6256 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4091 u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4427,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1128,(R (R Z5204 u90 90) u117 117),Z1128,Z1128⟩,⟨(R u44 Z2251 44),Z5700,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3322,Z6666,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4864 u106 106) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 Z1536 126),(R Z5346 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2548 121),(R Z5817 u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,Z7087,Z3545,Z3545⟩⟩,⟨⟨Z575,(R (R Z5025 u107 107) u117 117),Z575,Z575⟩,⟨Z1754,(R Z5443 u91 91),Z1754,Z1754⟩,⟨(R u126 Z2816 126),Z6040,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3806⟩,⟨⟨(R u65 Z849 65),(R (R Z5121 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1962,(R (R Z5562 u109 109) u117 117),Z1962,Z1962⟩,⟨(R u57 Z3033 57),Z6368,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4147 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4555 u106 106) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5245,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2313,(R Z5734 u117 117),Z2313,Z2313⟩,⟨Z3375,Z6858,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1589,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1589,Z1589⟩,⟨(R u55 Z2614 55),(R Z5848 u117 117),(R u55 Z2614 55),(R u55 Z2614 55)⟩,⟨Z3591,Z7337,Z3591,Z3591⟩⟩,⟨⟨Z628,(R (R (R Z5063 u20 20) u84 84) u106 106),Z628,Z628⟩,⟨Z1830,(R (R Z5467 u91 91) u106 106),Z1830,Z1830⟩,⟨(R u56 (R u55 Z2885 55) 56),Z6114,(R u56 (R u55 Z2885 55) 56),(R u56 (R u55 Z2885 55) 56)⟩,Z3866⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5141 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),(R Z5611 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6432,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4195 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4667,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1358,(R Z5272 u106 106),Z1358,Z1358⟩,⟨Z2435,(R (R Z5761 u106 106) u109 109),Z2435,Z2435⟩,⟨Z3427,Z6901,Z3427,Z3427⟩⟩,⟨⟨Z467,(R (R Z4943 u90 90) u107 107),Z467,Z467⟩,⟨Z1654,(R (R Z5391 u90 90) u109 109),Z1654,Z1654⟩,⟨Z2680,(R Z5915 u28 28),Z2680,Z2680⟩,⟨Z3665,(R Z7591 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R Z699 u80 80),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1857,(R (R Z5490 u91 91) u117 117),Z1857,Z1857⟩,⟨(R u57 Z2948 57),Z6184,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3983⟩,⟨⟨Z1051,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1051,Z1051⟩,⟨Z2067,(R Z5639 u117 117),Z2067,Z2067⟩,⟨(R u126 Z3205 126),Z6500,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4264 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4368 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1108,Z1108⟩,⟨(R Z2161 u46 46),(R Z5679 u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3291 126),Z6584,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z297,(R (R Z4790 u90 90) u107 107),Z297,Z297⟩,⟨Z1474,(R Z5308 u117 117),Z1474,Z1474⟩,⟨(R (R Z2506 u80 80) u108 108),(R (R (R Z5792 u107 107) u109 109) u117 117),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3500,Z7003,Z3500,Z3500⟩⟩,⟨⟨Z546,(R Z4992 u106 106),Z546,Z546⟩,⟨Z1724,(R (R Z5427 u91 91) u117 117),Z1724,Z1724⟩,⟨Z2772,Z6000,Z2772,Z2772⟩,Z3752⟩,⟨⟨(R u16 (R Z784 u8 8) 16),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u16 (R Z784 u8 8) 16),(R u16 (R Z784 u8 8) 16)⟩,⟨Z1928,Z5537,Z1928,Z1928⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6271,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4119⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4443,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1167 71),(R Z5211 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2255 44),(R Z5710 u106 106),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3331,Z6684,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z364 71),(R Z4870 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1553,(R (R Z5353 u90 90) u106 106),Z1553,Z1553⟩,⟨Z2581,(R (R Z5824 u109 109) u117 117),Z2581,Z2581⟩,⟨Z3550,Z7122,Z3550,Z3550⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5035 u109 109),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R Z1762 u106 106),(R Z5453 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u56 (R u55 Z2827 55) 56),Z6056,(R u56 (R u55 Z2827 55) 56),(R u56 (R u55 Z2827 55) 56)⟩,Z3828⟩,⟨⟨(R u65 Z856 65),(R (R Z5126 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1972,Z5580,Z1972,Z1972⟩,⟨(R u121 Z3055 121),Z6382,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R (R Z4160 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R (R Z4575 u106 106) u117 117),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u57 Z1242 57),(R Z5249 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2320 u46 46),Z5742,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3382,Z6885,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4915 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1601 u91 91),(R (R Z5377 u90 90) u106 106),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u99 Z2642 99),(R Z5859 u117 117),(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3609,(R Z7491 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5067 u20 20) u84 84),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1834,(R (R Z5474 u91 91) u107 107),Z1834,Z1834⟩,⟨(R (R u56 Z2904 56) u64 64),Z6128,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,Z3875⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R Z5146 u20 20) u84 84),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u71 Z2018 71),(R (R Z5617 u107 107) u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6450,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4215 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4708,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1364 u28 28),(R (R Z5277 u107 107) u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2450 u107 107) u109 109),(R (R Z5767 u106 106) u109 109),(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3443,Z6924,Z3443,Z3443⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4953 u91 91),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1659,(R (R Z5396 u90 90) u109 109),Z1659,Z1659⟩,⟨Z2695,Z5956,Z2695,Z2695⟩,⟨Z3675,Z7637,Z3675,Z3675⟩⟩,⟨⟨Z703,(R (R (R Z5086 u20 20) u84 84) u90 90),Z703,Z703⟩,⟨Z1876,(R Z5498 u91 91),Z1876,Z1876⟩,⟨(R u121 Z2952 121),(R Z6196 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z3999⟩,⟨⟨(R Z1072 u117 117),(R (R (R Z5164 u20 20) u84 84) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2077 u120 120),(R Z5648 u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3209 126),Z6512,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4280 u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4311 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1077,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1077,Z1077⟩,⟨(R Z2082 u120 120),(R (R Z5663 u106 106) u107 107),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3230,Z6526,Z3230,Z3230⟩⟩,⟨⟨(R Z269 u8 8),(R (R (R Z4752 u20 20) u84 84) u90 90),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5285 u109 109),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2459 44),(R Z5774 u106 106),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3455,Z6951,Z3455,Z3455⟩⟩,⟨⟨Z503,(R Z4964 u91 91),Z503,Z503⟩,⟨(R u65 Z1692 65),(R Z5406 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2716 u84 84),Z5974,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3696,Z7699,Z3696,Z3696⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1893,(R Z5508 u91 91),Z1893,Z1893⟩,⟨(R u121 Z2957 121),Z6224,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4387 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1119,(R (R Z5192 u20 20) u84 84),Z1119,Z1119⟩,⟨(R u44 Z2244 44),Z5688,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u126 Z3306 126),Z6610,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4812 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1495,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1495,Z1495⟩,⟨(R u57 Z2518 57),(R Z5800 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3519,(R Z7043 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u44 (R u16 Z553 16) 44),(R Z5015 u106 106),(R u44 (R u16 Z553 16) 44),(R u44 (R u16 Z553 16) 44)⟩,⟨Z1736,(R (R Z5433 u91 91) u106 106),Z1736,Z1736⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6022,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3776⟩,⟨⟨(R u1 Z827 1),(R (R Z5113 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1949 u46 46),(R Z5549 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3020 57),Z6288,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4131 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4511,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5221 u91 91),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u44 Z2260 44),(R Z5718 u107 107),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3352,(R Z6754 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z387,Z4887,Z387,Z387⟩,⟨(R (R Z1574 u15 15) u23 23),(R (R Z5363 u90 90) u106 106),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2602,(R (R Z5834 u109 109) u117 117),Z2602,Z2602⟩,⟨Z3569,(R Z7205 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z599,(R Z5053 u117 117),Z599,Z599⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),(R Z5459 u91 91),(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,⟨(R u55 Z2836 55),Z6070,(R u55 Z2836 55),(R u55 Z2836 55)⟩,Z3854⟩,⟨⟨Z882,(R (R Z5132 u20 20) u84 84),Z882,Z882⟩,⟨Z1977,(R Z5589 u107 107),Z1977,Z1977⟩,⟨Z3115,Z6408,Z3115,Z3115⟩,(R (R (R Z4175 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4623 u109 109),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5262,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2401,Z5752,Z2401,Z2401⟩,⟨Z3390,(R Z6891 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z452,(R Z4927 u106 106),Z452,Z452⟩,⟨Z1606,(R (R Z5383 u90 90) u107 107),Z1606,Z1606⟩,⟨(R Z2661 u119 119),(R Z5871 u117 117),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3619,Z7517,Z3619,Z3619⟩⟩,⟨⟨(R u16 Z663 16),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u99 Z1845 99),(R (R Z5481 u91 91) u109 109),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u57 Z2941 57),Z6150,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3880⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z5151 u20 20) u84 84) u106 106),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u56 Z2042 56),(R Z5625 u109 109),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3198 126),Z6476,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4332 u91 91) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z5174 u20 20) u84 84) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2100 57),(R (R Z5668 u106 106) u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3247,(R Z6549 u28 28),Z3247,Z3247⟩⟩,⟨⟨Z290,(R (R Z4761 u20 20) u84 84),Z290,Z290⟩,⟨Z1459,(R Z5291 u109 109),Z1459,Z1459⟩,⟨Z2482,(R (R Z5779 u106 106) u117 117),Z2482,Z2482⟩,⟨Z3471,Z6973,Z3471,Z3471⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z4971 u109 109),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5417 u90 90),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u55 Z2723 55),Z5986,(R u55 Z2723 55),(R u55 Z2723 55)⟩,⟨Z3729,(R Z7743 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u16 Z771 16),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1898,(R Z5517 u117 117),Z1898,Z1898⟩,⟨(R u121 Z2961 121),Z6244,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4083 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4419,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1125,(R (R Z5199 u90 90) u107 107),Z1125,Z1125⟩,⟨(R u44 Z2248 44),Z5693,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3319,Z6653,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4859 u106 106) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1499,(R (R Z5342 u90 90) u106 106),Z1499,Z1499⟩,⟨(R u121 Z2541 121),(R (R Z5812 u107 107) u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3530,Z7060,Z3530,Z3530⟩⟩,⟨⟨(R u44 Z561 44),(R Z5020 u106 106),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1744,(R (R Z5439 u91 91) u117 117),Z1744,Z1744⟩,⟨(R u62 Z2790 62),Z6031,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3783⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1954,(R Z5558 u107 107),Z1954,Z1954⟩,⟨(R u57 Z3030 57),Z6359,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4539 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5237 u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2306,(R Z5724 u107 107),Z2306,Z2306⟩,⟨Z3359,(R Z6829 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4908 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1582,(R (R Z5369 u90 90) u117 117),Z1582,Z1582⟩,⟨Z2611,Z5842,Z2611,Z2611⟩,⟨Z3575,(R Z7252 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z5060 u20 20) u84 84),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R (R Z5464 u91 91) u106 106) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨(R u55 (R Z2851 u23 23) 55),Z6094,(R u55 (R Z2851 u23 23) 55),(R u55 (R Z2851 u23 23) 55)⟩,Z3861⟩,⟨⟨Z909,(R (R (R Z5138 u20 20) u84 84) u106 106),Z909,Z909⟩,⟨(R u7 Z1992 7),Z5607,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3123 u108 108),Z6420,(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R (R Z4187 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4647 u109 109),Z194,Z194⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5268 u106 106) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2413,(R (R (R Z5757 u106 106) u107 107) u117 117),Z2413,Z2413⟩,⟨Z3420,Z6896,Z3420,Z3420⟩⟩,⟨⟨Z460,Z4935,Z460,Z460⟩,⟨Z1639,(R (R Z5388 u90 90) u107 107),Z1639,Z1639⟩,⟨(R u56 Z2672 56),Z5898,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3635,(R Z7578 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z686,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z686,Z686⟩,⟨(R u99 Z1851 99),(R (R Z5486 u91 91) u109 109),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u57 Z2945 57),Z6164,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3976⟩,⟨⟨(R Z1046 u23 23),(R (R (R Z5156 u20 20) u84 84) u106 106),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2057,(R Z5631 u109 109),Z2057,Z2057⟩,⟨(R u126 Z3202 126),(R Z6493 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R Z4255 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4343 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1103,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1103,Z1103⟩,⟨(R u44 Z2140 44),(R Z5673 u107 107),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3260,Z6570,Z3260,Z3260⟩⟩,⟨⟨Z294,(R (R Z4766 u20 20) u84 84),Z294,Z294⟩,⟨(R Z1470 u30 30),(R Z5299 u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z5788 u106 106),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3491,(R Z6993 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z543 u67 67) u91 91) u107 107),(R Z4987 u117 117),(R (R (R Z543 u67 67) u91 91) u107 107),(R (R (R Z543 u67 67) u91 91) u107 107)⟩,⟨Z1712,(R (R Z5422 u91 91) u107 107),Z1712,Z1712⟩,⟨(R u55 Z2735 55),(R Z5992 u28 28),(R u55 Z2735 55),(R u55 Z2735 55)⟩,⟨Z3738,Z7810,Z3738,Z3738⟩⟩,⟨⟨(R u16 (R Z781 u15 15) 16),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u16 (R Z781 u15 15) 16),(R u16 (R Z781 u15 15) 16)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5525,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6260,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4095⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4431 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1158 71),(R Z5206 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2252 44),Z5701,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3323,Z6668,Z3323,Z3323⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4866 u106 106),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u126 Z1541 126),(R (R Z5348 u90 90) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2560,(R (R Z5819 u109 109) u117 117),Z2560,Z2560⟩,⟨Z3546,Z7090,Z3546,Z3546⟩⟩,⟨⟨Z580,(R Z5027 u107 107),Z580,Z580⟩,⟨Z1757,(R (R Z5444 u91 91) u106 106),Z1757,Z1757⟩,⟨(R u126 Z2818 126),Z6046,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3823⟩,⟨⟨(R u65 Z851 65),(R (R Z5122 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1963,(R Z5565 u109 109),Z1963,Z1963⟩,⟨(R u57 Z3034 57),Z6370,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4148 u20 20) u84 84)⟩⟩,⟨⟨⟨Z87,(R (R Z4559 u106 106) u109 109),Z87,Z87⟩,⟨(R (R Z1234 u84 84) u120 120),Z5246,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2316 u46 46),Z5736,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3376,Z6861,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1594,(R (R (R Z5374 u90 90) u106 106) u109 109),Z1594,Z1594⟩,⟨(R u55 Z2620 55),Z5852,(R u55 Z2620 55),(R u55 Z2620 55)⟩,⟨Z3594,Z7338,Z3594,Z3594⟩⟩,⟨⟨Z631,(R (R (R Z5064 u20 20) u84 84) u107 107),Z631,Z631⟩,⟨Z1831,(R (R (R Z5469 u91 91) u106 106) u117 117),Z1831,Z1831⟩,⟨(R u56 (R u55 Z2888 55) 56),Z6120,(R u56 (R u55 Z2888 55) 56),(R u56 (R u55 Z2888 55) 56)⟩,Z3868⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5142 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5613 u106 106) u117 117),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6440,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4199⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4671,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1359,(R (R Z5273 u106 106) u117 117),Z1359,Z1359⟩,⟨Z2437,(R (R Z5762 u106 106) u109 109),Z2437,Z2437⟩,⟨Z3428,Z6919,Z3428,Z3428⟩⟩,⟨⟨Z477,(R Z4946 u90 90),Z477,Z477⟩,⟨(R Z1655 u80 80),(R (R Z5392 u90 90) u109 109),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u56 Z2683 56),Z5918,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3668,(R Z7592 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R Z700 u80 80),(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1860,(R Z5492 u91 91),Z1860,Z1860⟩,⟨(R u121 Z2949 121),Z6188,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z3988 u90 90)⟩,⟨⟨Z1054,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1054,Z1054⟩,⟨Z2069,Z5641,Z2069,Z2069⟩,⟨(R u126 Z3206 126),Z6502,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4271 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4371,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1113,(R (R Z5185 u20 20) u84 84),Z1113,Z1113⟩,⟨(R u44 Z2195 44),(R Z5680 u109 109),(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨(R u126 Z3293 126),Z6592,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z298,(R Z4793 u90 90),Z298,Z298⟩,⟨Z1484,(R Z5309 u117 117),Z1484,Z1484⟩,⟨Z2507,(R (R Z5794 u107 107) u109 109),Z2507,Z2507⟩,⟨Z3501,Z7014,Z3501,Z3501⟩⟩,⟨⟨(R u16 Z547 16),(R Z5008 u117 117),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1726,(R Z5429 u91 91),Z1726,Z1726⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6008,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3754⟩,⟨⟨Z811,(R (R Z5108 u20 20) u84 84),Z811,Z811⟩,⟨Z1931,(R Z5538 u117 117),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6272,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4447,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1169 71),(R (R Z5212 u91 91) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2256 44),(R Z5712 u106 106),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3335,Z6702,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4872 u107 107) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1554,(R (R Z5354 u90 90) u107 107),Z1554,Z1554⟩,⟨Z2582,(R Z5827 u109 109),Z2582,Z2582⟩,⟨Z3563,(R Z7129 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z5040,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R Z1764 u106 106),(R (R Z5454 u91 91) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u56 (R u55 Z2828 55) 56),Z6058,(R u56 (R u55 Z2828 55) 56),(R u56 (R u55 Z2828 55) 56)⟩,Z3829⟩,⟨⟨Z859,(R (R Z5127 u20 20) u84 84),Z859,Z859⟩,⟨Z1973,(R Z5582 u117 117),Z1973,Z1973⟩,⟨(R (R Z3069 u91 91) u107 107),Z6392,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,(R (R Z4164 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z4587 u106 106),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u57 Z1245 57),(R Z5254 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2321,(R Z5743 u117 117),Z2321,Z2321⟩,⟨Z3384,Z6887,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4916 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1602 u91 91),(R (R (R Z5378 u90 90) u106 106) u117 117),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u99 Z2647 99),Z5862,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3610,Z7504,Z3610,Z3610⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z5068 u20 20) u84 84),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u44 Z1835 44),(R (R Z5475 u91 91) u107 107),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u57 Z2935 57),(R Z6130 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3876⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R Z5147 u20 20) u84 84),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5618 u107 107),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u62 Z3181 62),Z6452,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4719 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1439,(R Z5278 u107 107),Z1439,Z1439⟩,⟨(R Z2451 u109 109),(R Z5768 u106 106),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3445,Z6926,Z3445,Z3445⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4956 u91 91) u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u1 Z1666 1),(R (R Z5399 u90 90) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2700,Z5958,Z2700,Z2700⟩,⟨Z3677,Z7654,Z3677,Z3677⟩⟩,⟨⟨(R Z704 u80 80),(R (R (R Z5087 u20 20) u84 84) u90 90),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1877,(R (R Z5499 u91 91) u117 117),Z1877,Z1877⟩,⟨(R u121 Z2953 121),Z6200,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4012 u106 106)⟩,⟨⟨(R Z1073 u117 117),(R (R (R Z5165 u20 20) u84 84) u109 109),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2078,(R Z5649 u117 117),Z2078,Z2078⟩,⟨(R u126 Z3210 126),Z6513,(R u126 Z3210 126),(R u126 Z3210 126)⟩,(R (R Z4283 u90 90) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4312 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1079,(R (R (R Z5171 u20 20) u84 84) u109 109),Z1079,Z1079⟩,⟨(R u57 Z2086 57),(R (R Z5664 u106 106) u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u55 Z3231 55),(R Z6536 u28 28),(R u55 Z3231 55),(R u55 Z3231 55)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4757 u20 20) u84 84),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5287 u109 109),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u44 (R u16 Z2461 16) 44),(R (R Z5775 u106 106) u117 117),(R u44 (R u16 Z2461 16) 44),(R u44 (R u16 Z2461 16) 44)⟩,⟨Z3458,Z6953,Z3458,Z3458⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z4965 u91 91),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R u65 Z1694 65),(R Z5407 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2717 u84 84) u120 120),Z5976,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3713,Z7702,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1894,(R Z5511 u106 106),Z1894,Z1894⟩,⟨(R u121 Z2958 121),Z6226,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4399,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1121,(R Z5196 u90 90),Z1121,Z1121⟩,⟨(R u44 Z2245 44),(R Z5689 u117 117),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3315 u120 120),Z6620,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4839 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1496,(R (R Z5325 u90 90) u91 91),Z1496,Z1496⟩,⟨(R u57 Z2524 57),(R Z5801 u107 107),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3521,Z7055,Z3521,Z3521⟩⟩,⟨⟨(R u44 Z555 44),(R Z5016 u106 106),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1738,(R (R Z5434 u91 91) u107 107),Z1738,Z1738⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6024,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3778⟩,⟨⟨(R u1 Z828 1),(R (R Z5114 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1950 u46 46),(R Z5550 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z3021 57),Z6352,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4132 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4516 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1210,Z5222,Z1210,Z1210⟩,⟨(R u44 Z2261 44),(R Z5719 u107 107),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3353,Z6762,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4904 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1577 u15 15) u23 23),(R (R Z5364 u90 90) u107 107),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨Z2607,(R Z5837 u109 109),Z2607,Z2607⟩,⟨Z3570,(R Z7217 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z606,Z5056,Z606,Z606⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5460 u91 91) u117 117),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u55 Z2837 55),Z6080,(R u55 Z2837 55),(R u55 Z2837 55)⟩,Z3858⟩,⟨⟨(R Z885 u20 20),(R (R Z5133 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1981 7),(R Z5594 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3118 u108 108),(R Z6410 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4627 u109 109),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5264 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2402,(R (R (R Z5753 u106 106) u107 107) u109 109),Z2402,Z2402⟩,⟨Z3413,Z6892,Z3413,Z3413⟩⟩,⟨⟨Z453,(R Z4929 u109 109),Z453,Z453⟩,⟨(R u16 Z1614 16),(R (R Z5384 u90 90) u107 107),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2666,Z5874,Z2666,Z2666⟩,⟨Z3620,(R Z7526 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5075 u20 20) u84 84) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u99 Z1847 99),(R (R Z5482 u91 91) u109 109),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u57 Z2942 57),Z6152,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3881⟩,⟨⟨Z1023,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1023,Z1023⟩,⟨(R u56 Z2044 56),(R Z5626 u109 109),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3199 126),Z6484,(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4335 u91 91) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1100 u30 30),(R (R Z5176 u20 20) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2102 57),(R Z5670 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3256,(R Z6551 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z291,(R (R Z4762 u20 20) u84 84),Z291,Z291⟩,⟨Z1461,(R Z5294 u117 117),Z1461,Z1461⟩,⟨Z2488,(R Z5782 u106 106),Z2488,Z2488⟩,⟨Z3472,Z6976,Z3472,Z3472⟩⟩,⟨⟨Z520,(R Z4975 u117 117),Z520,Z520⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5418 u91 91),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2729,Z5987,Z2729,Z2729⟩,⟨Z3733,(R Z7754 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u16 Z774 16),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R Z1919 u109 109),Z5519,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2962 121),Z6248,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4420,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1126,(R Z5201 u90 90),Z1126,Z1126⟩,⟨(R u44 Z2249 44),Z5696,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3320,Z6656,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z330 71),(R Z4861 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u126 Z1530 126),(R (R Z5343 u90 90) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2542 121),(R (R Z5813 u107 107) u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3531,Z7063,Z3531,Z3531⟩⟩,⟨⟨(R u44 (R u16 Z564 16) 44),(R Z5022 u107 107),(R u44 (R u16 Z564 16) 44),(R u44 (R u16 Z564 16) 44)⟩,⟨Z1750,(R Z5441 u91 91),Z1750,Z1750⟩,⟨(R u62 Z2792 62),Z6032,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3793⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1955,(R Z5559 u109 109),Z1955,Z1955⟩,⟨(R u57 Z3031 57),Z6360,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4140 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4540 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5239 u109 109),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2308,(R (R Z5728 u109 109) u117 117),Z2308,Z2308⟩,⟨Z3372,(R Z6840 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4909 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1583,(R Z5371 u90 90),Z1583,Z1583⟩,⟨Z2612,(R Z5843 u117 117),Z2612,Z2612⟩,⟨Z3579,Z7270,Z3579,Z3579⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z5061 u20 20) u84 84),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1818,(R (R (R Z5465 u91 91) u106 106) u109 109),Z1818,Z1818⟩,⟨(R u56 (R u55 Z2882 55) 56),Z6104,(R u56 (R u55 Z2882 55) 56),(R u56 (R u55 Z2882 55) 56)⟩,Z3862⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5139 u20 20) u84 84) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u55 (R u7 Z1993 7) 55),(R (R Z5608 u106 106) u107 107),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨Z3124,Z6428,Z3124,Z3124⟩,(R (R Z4188 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4659 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1352,(R (R Z5269 u106 106) u109 109),Z1352,Z1352⟩,⟨(R Z2423 u15 15),(R (R Z5759 u106 106) u107 107),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3422,Z6898,Z3422,Z3422⟩⟩,⟨⟨Z462,Z4936,Z462,Z462⟩,⟨Z1643,(R (R Z5389 u90 90) u107 107),Z1643,Z1643⟩,⟨(R u56 Z2677 56),Z5906,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3641,(R Z7588 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z687,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z687,Z687⟩,⟨(R u99 Z1854 99),(R (R Z5487 u91 91) u109 109),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u57 Z2946 57),Z6172,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z3979 u20 20) u84 84)⟩,⟨⟨(R Z1047 u23 23),(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2058,Z5636,Z2058,Z2058⟩,⟨(R u126 Z3203 126),(R Z6494 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4259 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4352 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,(R (R Z5181 u20 20) u84 84),Z1105,Z1105⟩,⟨Z2145,(R (R Z5676 u107 107) u117 117),Z2145,Z2145⟩,⟨(R Z3261 u119 119),Z6572,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z295,(R (R Z4767 u20 20) u84 84),Z295,Z295⟩,⟨(R Z1471 u30 30),Z5302,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2504 u80 80),(R (R Z5789 u107 107) u109 109),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3493,(R Z6995 u28 28),Z3493,Z3493⟩⟩,⟨⟨(R (R (R Z544 u67 67) u91 91) u107 107),Z4989,(R (R (R Z544 u67 67) u91 91) u107 107),(R (R (R Z544 u67 67) u91 91) u107 107)⟩,⟨Z1718,(R (R Z5423 u91 91) u109 109),Z1718,Z1718⟩,⟨Z2738,Z5996,Z2738,Z2738⟩,Z3739⟩,⟨⟨(R u16 (R (R Z782 u8 8) u15 15) 16),(R (R (R Z5101 u20 20) u84 84) u91 91),(R u16 (R (R Z782 u8 8) u15 15) 16),(R u16 (R (R Z782 u8 8) u15 15) 16)⟩,⟨Z1924,Z5531,Z1924,Z1924⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6264,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4104⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4435 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1161 71),(R Z5207 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2253 44),(R Z5704 u117 117),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3326,Z6680,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z361 71),(R Z4867 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1542 126),(R Z5350 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2570,(R Z5821 u109 109),Z2570,Z2570⟩,⟨Z3547,(R Z7097 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z586,(R Z5028 u107 107),Z586,Z586⟩,⟨(R Z1759 u106 106),(R (R Z5445 u91 91) u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6048,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3824⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1966,Z5571,Z1966,Z1966⟩,⟨(R u121 Z3045 121),Z6378,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R (R Z4151 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨Z141,(R Z4563 u106 106),Z141,Z141⟩,⟨Z1235,Z5247,Z1235,Z1235⟩,⟨(R Z2318 u46 46),(R Z5739 u117 117),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3378,Z6876,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4913 u20 20) u84 84) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1595,(R (R Z5375 u90 90) u106 106),Z1595,Z1595⟩,⟨(R u55 Z2626 55),Z5855,(R u55 Z2626 55),(R u55 Z2626 55)⟩,⟨Z3595,Z7340,Z3595,Z3595⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z5065 u20 20) u84 84) u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u44 Z1832 44),(R (R Z5471 u91 91) u106 106),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2891 56),Z6124,(R u56 Z2891 56),(R u56 Z2891 56)⟩,Z3873⟩,⟨⟨Z917,(R (R Z5143 u20 20) u84 84),Z917,Z917⟩,⟨(R u71 Z2012 71),(R Z5615 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6442,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4203⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4679 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1360,(R Z5275 u106 106),Z1360,Z1360⟩,⟨(R (R Z2448 u107 107) u109 109),(R (R (R Z5764 u106 106) u109 109) u117 117),(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3430,Z6920,Z3430,Z3430⟩⟩,⟨⟨(R Z487 u90 90),(R Z4950 u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R Z1656 u80 80),(R (R (R Z5393 u90 90) u109 109) u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2690 u20 20),Z5930,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3670,(R Z7594 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R Z701 u80 80),(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1863,(R Z5493 u91 91),Z1863,Z1863⟩,⟨(R u121 Z2950 121),Z6192,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z3992 u91 91)⟩,⟨⟨Z1060,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z1060,Z1060⟩,⟨Z2071,Z5642,Z2071,Z2071⟩,⟨(R u126 Z3207 126),Z6503,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4272 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4375,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,(R (R Z5186 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u44 Z2196 44),(R (R Z5683 u109 109) u117 117),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u126 Z3294 126),Z6594,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23),(R (R Z4795 u90 90) u117 117),(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23),(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23)⟩,⟨Z1485,Z5312,Z1485,Z1485⟩,⟨(R u57 Z2509 57),(R (R Z5795 u107 107) u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3503,Z7024,Z3503,Z3503⟩⟩,⟨⟨Z548,Z5010,Z548,Z548⟩,⟨Z1729,(R Z5430 u91 91),Z1729,Z1729⟩,⟨(R u62 Z2777 62),Z6010,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3756⟩,⟨⟨(R u1 Z814 1),(R (R Z5109 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,Z5541,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6276,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4455 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1172 71),(R (R Z5213 u91 91) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2257 44),(R (R Z5713 u106 106) u117 117),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3339,Z6704,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z367 71),(R Z4874 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1557,(R Z5356 u90 90),Z1557,Z1557⟩,⟨Z2585,(R (R Z5828 u109 109) u117 117),Z2585,Z2585⟩,⟨Z3564,(R Z7132 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z596 u108 108),Z5045,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u99 Z1792 99),(R (R Z5455 u91 91) u107 107),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u56 (R u55 Z2830 55) 56),Z6060,(R u56 (R u55 Z2830 55) 56),(R u56 (R u55 Z2830 55) 56)⟩,Z3830⟩,⟨⟨Z864,(R (R (R Z5128 u20 20) u84 84) u106 106),Z864,Z864⟩,⟨Z1974,(R Z5583 u117 117),Z1974,Z1974⟩,⟨Z3071,Z6394,Z3071,Z3071⟩,(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R (R Z4592 u107 107) u109 109),(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u57 Z1248 57),Z5256,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2388 126),Z5746,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3385,Z6888,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1603,(R (R Z5380 u90 90) u106 106),Z1603,Z1603⟩,⟨(R u99 Z2649 99),(R Z5864 u117 117),(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3613,Z7507,Z3613,Z3613⟩⟩,⟨⟨Z652,(R (R (R Z5069 u20 20) u84 84) u117 117),Z652,Z652⟩,⟨(R u44 Z1836 44),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u57 Z2936 57),(R Z6132 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3877⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z2030,(R Z5619 u107 107),Z2030,Z2030⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6456 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨Z247,(R (R Z4733 u20 20) u84 84),Z247,Z247⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5281 u107 107) u117 117),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R Z2452 u107 107),(R Z5769 u106 106),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3446,Z6927,Z3446,Z3446⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4957 u91 91) u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u1 Z1677 1),(R Z5401 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2706,Z5960,Z2706,Z2706⟩,⟨Z3689,Z7657,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1879,(R Z5502 u91 91),Z1879,Z1879⟩,⟨(R u121 Z2954 121),Z6202,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4020 u109 109)⟩,⟨⟨(R Z1074 u117 117),(R (R (R Z5166 u20 20) u84 84) u109 109),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2079 u120 120),Z5652,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3211,Z6514,Z3211,Z3211⟩,(R (R Z4284 u90 90) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28342 ok28342)
