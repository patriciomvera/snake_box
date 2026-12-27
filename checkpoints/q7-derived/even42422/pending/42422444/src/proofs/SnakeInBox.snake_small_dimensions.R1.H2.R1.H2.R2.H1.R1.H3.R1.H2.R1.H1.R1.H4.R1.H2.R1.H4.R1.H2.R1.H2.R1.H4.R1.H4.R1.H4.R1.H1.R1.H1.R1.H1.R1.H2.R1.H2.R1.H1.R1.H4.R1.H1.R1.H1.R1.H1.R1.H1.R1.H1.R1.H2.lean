import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s14742 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1071961174046130184) (lf 90117) (lf 90117)) (lf 1531963) (lf 199018786078794) (lf 864793387331960843)) (node (node (lf 80999653353768227677749252) (lf 1071984264595963924) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 8412634141899923931268) (lf 3178761) (lf 14227767348)) (node (node (lf 85232590831888008332066826) (lf 909823887658270768) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 6375989323) (lf 3375425) (lf 918836583665713204)) (node (lf 126455515504774) (lf 53332690018385) (lf 3408255) (lf 9150593969139103825978))) (node (node (node (lf 1204359) (lf 6272559594774731063308) (lf 1204359) (lf 1204359)) (lf 105565599924380) (lf 958515) (lf 119857237147676)) (node (node (lf 1302663) (lf 855768595756744730) (lf 1302663) (lf 1302663)) (lf 48933166964745) (lf 3227927) (lf 109963645616186)) (node (node (lf 10537312397) (lf 1044943972181147718) (lf 10537312397) (lf 10537312397)) (lf 14698586323) (lf 3244369) (lf 1117002666804314164)) (node (lf 11879686309) (lf 15504023779) (lf 11543085067) (lf 7852458016))) (node (node (node (lf 9463472261) (lf 7010456379322219577356) (lf 9463472261) (lf 9463472261)) (lf 175926222913568) (lf 958517) (lf 1116978477548339228)) (node (node (lf 14026940553) (lf 93464394285088) (lf 14026940553) (lf 14026940553)) (lf 128106595147913) (lf 3277089) (lf 119860995244116)) (node (lf 35736342749213) (lf 16577716423) (lf 3440993) (lf 981886979388424246)) (node (lf 12819226795) (lf 1892455) (lf 14227767307) (lf 6493947543058389352456))) (node (node (node (lf 1188959098322862084) (lf 81369766215700) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 15235375299) (lf 16712122552) (lf 864776897476165660)) (node (node (lf 10182981046450943836164) (lf 7305703377987562766374) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 44535388921925) (lf 3260721) (lf 16643981418)) (node (lf 12013887651) (lf 122610245066907) (lf 3252619) (lf 1117009263874179126)) (node (lf 3557187603) (lf 66527500755045) (lf 102263641554996) (lf 738665111585325064)))) (node (node (node (node (lf 155659) (lf 891787498916200456) (lf 155659) (lf 155659)) (lf 1414164371814563866) (lf 1958118) (lf 1116994970222804999)) (node (node (lf 6346382602072256233604) (lf 90165859352598) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 98531217785703672605851654) (lf 3293449) (lf 15435874356)) (node (node (lf 8043492070650799079562) (lf 1044943977549987910) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 53331750395977) (lf 3522881) (lf 1026922976333217844)) (node (lf 6862972516324592599178) (lf 1585320401457315920) (lf 3539327) (lf 9150539929242110165056))) (node (node (node (lf 1335435) (lf 7231790286609372577804) (lf 1335435) (lf 1335435)) (lf 4362592303) (lf 811091) (lf 10469851164)) (node (node (lf 1140957193) (lf 738675007189975066) (lf 1140957193) (lf 1140957193)) (lf 44535120437257) (lf 3195163) (lf 12483117114)) (node (lf 2214846487) (lf 1744981) (lf 3539285) (lf 1008922871206674484)) (node (lf 1433647) (lf 15504007331) (lf 1138740) (lf 6051162634893771505672))) (node (node (node (lf 13221601413) (lf 855760899175350284) (lf 13221601413) (lf 13221601413)) (lf 1597507) (lf 8121147447) (lf 954848888547098652)) (node (node (lf 1812111379) (lf 104459510726688) (lf 1812111379) (lf 1812111379)) (lf 128107132035209) (lf 3260711) (lf 14227947604)) (node (lf 10625756967207516225552) (lf 16510599366) (lf 3391845) (lf 102261695397942)) (node (lf 8781505959783715651750) (lf 131407277777063) (lf 15301927012) (lf 8559982879317617229832))) (node (node (node (lf 9731907717) (lf 765693303332274196) (lf 9731907717) (lf 9731907717)) (lf 55531042086981) (lf 210014640521278) (lf 9150593952646429409308)) (node (node (lf 954848892909928580) (lf 882796792335859750) (lf 954848892909928580) (lf 954848892909928580)) (lf 1495239061920104460) (lf 3473717) (lf 1035922479140749356)) (node (lf 10773348923200854310916) (lf 122060489179290) (lf 3449251) (lf 126450951569462)) (node (lf 102266595197074) (lf 8121032805) (lf 126452897726516) (lf 8560036922513145774088)))) (node (node (node (node (lf 548883) (lf 936823495189987336) (lf 548883) (lf 548883)) (lf 105015911211163) (lf 16040902830) (lf 1117009264881107028)) (node (node (lf 647185) (lf 12348751894) (lf 647185) (lf 647185)) (lf 1035937878814244998) (lf 3162383) (lf 12885426230)) (node (node (lf 18143888236557) (lf 891817185730150462) (lf 18143888236557) (lf 18143888236557)) (lf 123709085556937) (lf 3227975) (lf 918839882200645684)) (node (lf 26941055131685) (lf 15101313232) (lf 10469212171) (lf 9150611986836148224064))) (node (node (node (lf 1597603) (lf 666609716570521612) (lf 1597603) (lf 1597603)) (lf 105565935583390) (lf 2023651) (lf 837755296490618908)) (node (node (lf 3288473609) (lf 7305703371390492999706) (lf 3288473609) (lf 3288473609)) (lf 48933703852041) (lf 3391773) (lf 119859653066816)) (node (lf 4228112411) (lf 12544308436063486623764) (lf 3359067) (lf 1035947767908483124)) (node (lf 3154468903) (lf 13134604255219359170596) (lf 12483354682) (lf 7305541231908302716936))) (node (node (node (lf 73735) (lf 7010510422517748121612) (lf 73735) (lf 73735)) (lf 6644359235) (lf 2040055) (lf 85769020948508)) (node (node (lf 14161191059) (lf 1044943972181000224) (lf 14161191059) (lf 14161191059)) (lf 58829174317131) (lf 3244331) (lf 136354072559706)) (node (lf 2886000675) (lf 1549291054346960968) (lf 3391851) (lf 981890277923356726)) (node (lf 11215908654132681342992) (lf 135805726941383) (lf 1138794) (lf 891787497707929608))) (node (node (node (lf 352267) (lf 7010528441314304147476) (lf 352267) (lf 352267)) (lf 125908377182403) (lf 3252619) (lf 116559775957036)) (node (node (lf 10256632915856606773254) (lf 7305703380186586021930) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 114912724082829) (lf 3424567) (lf 112155286749236)) (node (lf 125355399856260) (lf 6510338139) (lf 3391869) (lf 8265006138411358617658)) (node (lf 34638307680279) (lf 128108608659657) (lf 102258474139659) (lf 7010555456314998652936)))) (node (node (node (node (lf 1138821) (lf 5682263784414951669772) (lf 1138821) (lf 1138821)) (lf 1532061) (lf 24696717360) (lf 102265050841116)) (node (node (lf 1302673) (lf 108857557303318) (lf 1302673) (lf 1302673)) (lf 40136939708425) (lf 3326223) (lf 15301640246)) (node (node (lf 1279039888305635340) (lf 891820484265033796) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 123159329702032) (lf 3408201) (lf 1026926274868150324)) (node (lf 1351106279510458380) (lf 1859683) (lf 85765531074567) (lf 9150593983432754987092))) (node (node (node (lf 4630585349) (lf 76971719704588) (lf 4630585349) (lf 4630585349)) (lf 1581121) (lf 135255098540210) (lf 981870486713958428)) (node (node (lf 5436219409) (lf 1044919782925336602) (lf 5436219409) (lf 5436219409)) (lf 128106595147973) (lf 3522845) (lf 125357748158536)) (node (lf 6375858207) (lf 14295908500) (lf 3539291) (lf 864793387331960886)) (node (lf 11879702695) (lf 127558718603428) (lf 12886040640) (lf 792708304429301768))) (node (node (node (lf 1122439) (lf 792710506137124876) (lf 1122439) (lf 1122439)) (lf 14161584323) (lf 1693419988264583272) (lf 837755299711893532)) (node (node (lf 29139004465171) (lf 7305703376888051138596) (lf 29139004465171) (lf 29139004465171)) (lf 981896882577490058) (lf 3457325) (lf 126459138850916)) (node (lf 15235063971) (lf 52232909840411) (lf 3457393) (lf 1116998268757737526)) (node (lf 1466419) (lf 9076843046387410583718) (lf 837764092583575563) (lf 6493992579054663139336))) (node (node (node (lf 1400971) (lf 8191210134026410508308) (lf 1400971) (lf 1400971)) (lf 125908377247941) (lf 3350935) (lf 12482723892)) (node (node (lf 1269787) (lf 7305766433879904206896) (lf 1269787) (lf 1269787)) (lf 5436465227) (lf 3473723) (lf 125351036895284)) (node (lf 10847144912193109417990) (lf 15101321375) (lf 3506557) (lf 9150485882748046737466)) (node (lf 11437512784544503578662) (lf 128108541542600) (lf 125353386082358) (lf 792708307113869320))))) (node (node (node (node (node (lf 155653) (lf 7305793433487435923464) (lf 155653) (lf 155653)) (lf 34638576050203) (lf 199018786078762) (lf 900822189384204346)) (node (node (lf 81000833945388945089052676) (lf 855768595756695574) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1630279) (lf 3211529) (lf 14630469684)) (node (node (lf 85232590957989897410068490) (lf 1044931877553242160) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 6375989319) (lf 3408193) (lf 954865381221548084)) (node (lf 1400875) (lf 53332690018337) (lf 3441023) (lf 9150620990736868098106))) (node (node (node (lf 1335431) (lf 6493920523659648335884) (lf 1335431) (lf 1335431)) (lf 35738356244535) (lf 974947) (lf 123155772080156)) (node (node (lf 1433735) (lf 84668301180954) (lf 1433735) (lf 1433735)) (lf 57729259986953) (lf 3277079) (lf 116560715481146)) (node (node (lf 86321998758028) (lf 130855171981382) (lf 86321998758028) (lf 86321998758028)) (lf 14295916739) (lf 3391829) (lf 1026932871938015284)) (node (lf 11879686285) (lf 15369789635) (lf 11543863340) (lf 5460866824533992112136))) (node (node (node (lf 11074084997) (lf 7453178237092054122508) (lf 11074084997) (lf 11074084997)) (lf 12953575609) (lf 2023543) (lf 837755296490635292)) (node (node (lf 14027202705) (lf 891809487940616224) (lf 14027202705) (lf 14027202705)) (lf 128107132035269) (lf 3195173) (lf 123159530176596)) (node (lf 35736342732817) (lf 14899888326) (lf 3490145) (lf 1008908577555300406)) (node (lf 16040452267) (lf 57731273252903) (lf 14630871130) (lf 7010456377123196321800))) (node (node (node (lf 9740205138888510980100) (lf 6272586620770541846548) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1613893) (lf 3113076) (lf 9150449837458353291292)) (node (node (lf 14295408787) (lf 792724799788285990) (lf 14295408787) (lf 14295408787)) (lf 44535388921869) (lf 3375413) (lf 1026915279751774252)) (node (lf 15235113123) (lf 122610245001371) (lf 3375481) (lf 1117012562409111606)) (node (lf 3959873587) (lf 57731273498697) (lf 102263909990452) (lf 6272640657369000624136)))) (node (node (node (node (lf 286731) (lf 8560181037701221892104) (lf 286731) (lf 286731)) (lf 1414162721943142426) (lf 16040902830) (lf 105562176831552)) (node (node (lf 7526974222789667537028) (lf 91265370996758) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 12027736542807803314182) (lf 3178765) (lf 868404)) (node (node (lf 8043618172539944263818) (lf 127555697705048) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 6510223437) (lf 3547567) (lf 1035930175722176564)) (node (lf 783720904639398026) (lf 1585320401457315872) (lf 1105931) (lf 9150566950839874437184))) (node (node (node (lf 1597579) (lf 7305577262904345001996) (lf 1597579) (lf 1597579)) (lf 4228341815) (lf 811059) (lf 136349911810076)) (node (node (lf 2214731789) (lf 7010510430214329516058) (lf 2214731789) (lf 2214731789)) (lf 57730333745221) (lf 3244315) (lf 136351925076026)) (node (lf 4228128799) (lf 48933972369429) (lf 3227993) (lf 1117009263874179124)) (node (lf 3288719403) (lf 1876069) (lf 1105974) (lf 6272523563778688778248))) (node (node (node (lf 11074183301) (lf 76971719786508) (lf 11074183301) (lf 11074183301)) (lf 4765294659) (lf 974951) (lf 981870486713974812)) (node (node (lf 1812127763) (lf 891820483057057824) (lf 1812127763) (lf 1812127763)) (lf 1044949476249747652) (lf 3309863) (lf 136353669906516)) (node (lf 1335331) (lf 53332287332425) (lf 3424613) (lf 1116994970222805046)) (node (lf 1450033) (lf 135805324288199) (lf 15301959780) (lf 738665108095631368))) (node (node (node (lf 900799099506311300) (lf 855765297221861396) (lf 900799099506311300) (lf 900799099506311300)) (lf 97926681079912863791333380) (lf 25636356158) (lf 11543150636)) (node (node (lf 10256632915856606773254) (lf 891803991590617126) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1495237412451287052) (lf 3522869) (lf 9150449846254446313516)) (node (lf 10773348927598900822020) (lf 120410617757850) (lf 3187075) (lf 7379562422871689527354)) (node (lf 1387172460461703204) (lf 7047258185) (lf 136348502523956) (lf 6494019600652427411464)))) (node (node (node (node (lf 548899) (lf 1071971069650927624) (lf 548899) (lf 548899)) (lf 855786745484361882) (lf 7047094321) (lf 136347495776267)) (node (node (lf 81605370723245044590002182) (lf 104459510726678) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1646665) (lf 3244303) (lf 13422362678)) (node (node (lf 15944730714125) (lf 8560181067388035842110) (lf 15944730714125) (lf 15944730714125)) (lf 123709085556881) (lf 3260743) (lf 954868679756480564)) (node (lf 26941055131661) (lf 15101313232) (lf 10470121500) (lf 9150620994035402981440))) (node (node (node (lf 7158066364012550996100) (lf 8191020978444014092300) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 864796144299262110) (lf 2023635) (lf 864776894657495068)) (node (node (lf 5435957257) (lf 792718202718519322) (lf 5435957257) (lf 5435957257)) (lf 57730333745161) (lf 3440925) (lf 123158187999296)) (node (lf 6375596059) (lf 12544308434414017740820) (lf 3391835) (lf 1117012562409111604)) (node (lf 4228243499) (lf 13134604255219358924836) (lf 12483387450) (lf 7453115184498247565320))) (node (node (node (lf 188423) (lf 747674509863337996) (lf 188423) (lf 188423)) (lf 6644392003) (lf 2023655) (lf 1116978477548355612)) (node (node (lf 12013756563) (lf 111056580591648) (lf 12013756563) (lf 12013756563)) (lf 58829979623499) (lf 3260715) (lf 125359358771296)) (node (lf 11208532131) (lf 1549304248956297300) (lf 3457387) (lf 1008911876090232886)) (node (lf 97318457409680) (lf 131407143297191) (lf 16644104312) (lf 74772696530952))) (node (node (node (lf 614411) (lf 765693306419363860) (lf 614411) (lf 614411)) (lf 117111747322053) (lf 3260675) (lf 123156845821996)) (node (node (lf 12416360585) (lf 792726998811541546) (lf 12416360585) (lf 12416360585)) (lf 114912724033677) (lf 3359035) (lf 116553870131252)) (node (lf 56628540203047) (lf 6376087631) (lf 3416479) (lf 8412580091001303466042)) (node (lf 30239992635415) (lf 136904835915977) (lf 105557411676171) (lf 7231916385199915925512)))) (node (node (node (node (lf 1204357) (lf 666609712812425228) (lf 1204357) (lf 1204357)) (lf 1581229) (lf 202317119488048) (lf 105563585773596)) (node (node (lf 1433745) (lf 1044943972181000214) (lf 1433745) (lf 1433745)) (lf 48933703852103) (lf 3195157) (lf 15435874358)) (node (node (lf 1279038238836817932) (lf 1071965576119238724) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1728595) (lf 3457357) (lf 1035933474257109044)) (node (lf 97318390292645) (lf 6913040483) (lf 85765531074571) (lf 9150593986731289870426))) (node (node (node (lf 1409392645) (lf 6051225687487578062860) (lf 1409392645) (lf 1409392645)) (lf 35738356162593) (lf 991349) (lf 1008892084880834588)) (node (node (lf 9731940489) (lf 90165859352608) (lf 9731940489) (lf 9731940489)) (lf 110514274869385) (lf 3178785) (lf 126457259802696)) (node (lf 12819095707) (lf 117112082825364) (lf 3277151) (lf 900822184887795766)) (node (lf 12819243183) (lf 1044961022799544484) (lf 13422878792) (lf 882780298318888968))) (node (node (node (lf 1368199) (lf 101164465717260) (lf 1368199) (lf 1368199)) (lf 15235326147) (lf 1693419988264583256) (lf 9150422815860589019164)) (node (node (lf 46732801122323) (lf 792723700276658212) (lf 46732801122323) (lf 46732801122323)) (lf 112163810721930) (lf 3178801) (lf 15301689444)) (node (lf 11476983971) (lf 1558297154224275530) (lf 3482023) (lf 954875276826345526)) (node (lf 3691421747) (lf 9076870068535266164902) (lf 864785695515344940) (lf 7231862342004387381256))) (node (node (node (lf 1663115) (lf 882786896731209748) (lf 1663115) (lf 1663115)) (lf 125907840311429) (lf 3449251) (lf 12885426228)) (node (node (lf 50029859676187) (lf 7305793455477668479024) (lf 50029859676187) (lf 50029859676187)) (lf 5436465223) (lf 3506491) (lf 136347495350324)) (node (lf 88859811120685952352403462) (lf 14967070879) (lf 3539325) (lf 8265096210403906191418)) (node (lf 11437512784544503578646) (lf 136355080093896) (lf 126452897726518) (lf 8560081958509419560968))))) (node (node (node (node (node (lf 286725) (lf 882780299661443080) (lf 286725) (lf 286725)) (lf 1414164371814629418) (lf 199018785882154) (lf 1026922978950807610)) (node (node (lf 81000834017446539126980612) (lf 84668301131798) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 56630151028807) (lf 3227913) (lf 15033172020)) (node (node (lf 120409073901723) (lf 107764488273988) (lf 120409073901723) (lf 120409073901723)) (lf 1712209) (lf 3440961) (lf 981886979388424244)) (node (lf 58827831877675) (lf 53332689952801) (lf 3473791) (lf 8412616123096857378880))) (node (node (node (lf 1597575) (lf 828743704692031500) (lf 1597575) (lf 1597575)) (lf 4362592315) (lf 974931) (lf 125354795368476)) (node (node (lf 1433759) (lf 6272631660065350516762) (lf 1433759) (lf 1433759)) (lf 48933703852101) (lf 3293463) (lf 119859250413626)) (node (node (lf 1302559) (lf 1044949469739286608) (lf 1302559) (lf 1302559)) (lf 1794259) (lf 3424597) (lf 1117004865827602484)) (node (lf 11611185293) (lf 15369789603) (lf 1105972) (lf 630578716099051528))) (node (node (node (lf 13221568645) (lf 693631314334793740) (lf 13221568645) (lf 13221568645)) (lf 106115691389105) (lf 991351) (lf 864776894657511452)) (node (node (lf 1204243) (lf 96762929217568) (lf 1204243) (lf 1204243)) (lf 114912455598217) (lf 3162407) (lf 125358553464916)) (node (lf 53330676293661) (lf 16510599378) (lf 3514795) (lf 1026922976333217846)) (node (lf 16040452263) (lf 128108608643271) (lf 15033491552) (lf 7305604282303086018568))) (node (node (node (lf 9740205138888510980100) (lf 7010456383720266088468) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 46734412161093) (lf 25636552798) (lf 8486421093999130017820)) (node (node (lf 14295474325) (lf 855775194571587622) (lf 14295474325) (lf 14295474325)) (lf 42336231399437) (lf 3391797) (lf 954857684640120876)) (node (lf 1351717) (lf 122060489244874) (lf 3408249) (lf 1117015860944044086)) (node (lf 12550824099) (lf 8121032807) (lf 109960223064116) (lf 6494001586253917896712)))) (node (node (node (node (lf 548875) (lf 909801897425715208) (lf 548875) (lf 548875)) (lf 12819325083) (lf 1958062) (lf 105560230330379)) (node (node (lf 253969) (lf 891809487940616214) (lf 253969) (lf 253969)) (lf 12027736546106405347334) (lf 3195149) (lf 16643981364)) (node (node (lf 1286173) (lf 7305793463174249873470) (lf 1286173) (lf 1286173)) (lf 6510223433) (lf 3227973) (lf 1116994970222805044)) (node (lf 837765199679471754) (lf 1585320401457250336) (lf 94567060045835) (lf 8412724209487914467392))) (node (node (node (lf 1335443) (lf 7453151215494289850380) (lf 1335443) (lf 1335443)) (lf 864796144299262110) (lf 679987) (lf 8486276978811053899804)) (node (node (lf 3288473613) (lf 747682206444732442) (lf 3288473613) (lf 3288473613)) (lf 48933166948361) (lf 3277083) (lf 109964048269376)) (node (lf 6375612447) (lf 48933972254741) (lf 3293529) (lf 1008926169741606964)) (node (lf 3288719399) (lf 57731139018789) (lf 442379) (lf 6493884492663606050824))) (node (node (node (lf 13221666949) (lf 738667310608580620) (lf 13221666949) (lf 13221666949)) (lf 5033730115) (lf 974903) (lf 1026906483658768412)) (node (node (lf 10403094675) (lf 107758045659168) (lf 10403094675) (lf 10403094675)) (lf 936859236700815496) (lf 3326247) (lf 123159932829786)) (node (lf 2617548835) (lf 66526963769429) (lf 3457381) (lf 918839882200645686)) (node (lf 4362477613) (lf 128108608413863) (lf 15436144742) (lf 792708304429383688))) (node (node (node (lf 106507) (lf 81369766297620) (lf 106507) (lf 106507)) (lf 117111478853827) (lf 3187075) (lf 11543167020)) (node (node (lf 1252017190627065862) (lf 8560181054193896308774) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 1495239061920055308) (lf 3359031) (lf 102258474139700)) (node (lf 125905692565667) (lf 999919527894007962) (lf 3219847) (lf 7527136375461634375738)) (node (lf 1387172460461703188) (lf 8121032777) (lf 136347495333899) (lf 765686709349597192)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1044909887320686600) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1581243) (lf 24696914000) (lf 10469408796)) (node (node (lf 1187979) (lf 891820483057057814) (lf 1187979) (lf 1187979)) (lf 48933166964805) (lf 3260687) (lf 14227767350)) (node (node (lf 18143888187405) (lf 909831584239665214) (lf 18143888187405) (lf 18143888187405)) (lf 114912656949392) (lf 3293511) (lf 981890277923356724)) (node (lf 24741897609229) (lf 1843422) (lf 774704900767711243) (lf 8043699260418551283784))) (node (node (node (lf 872488965) (lf 8559955859918876213260) (lf 872488965) (lf 872488965)) (lf 105565935485086) (lf 2023603) (lf 900805692213329948)) (node (node (lf 3288604689) (lf 101165405241370) (lf 3288604689) (lf 3288604689)) (lf 99135754527527676485877828) (lf 3473693) (lf 12885770304)) (node (lf 4228112407) (lf 12544308436063486509076) (lf 3440987) (lf 1035951066443415604)) (node (lf 4228243495) (lf 128108474179749) (lf 12886007872) (lf 630578720528236552))) (node (node (node (lf 319495) (lf 765688908372852748) (lf 319495) (lf 319495)) (lf 13356277955) (lf 2039929) (lf 7084387479601361141788)) (node (node (lf 14161240211) (lf 127550328864800) (lf 14161240211) (lf 14161240211)) (lf 58829979639883) (lf 3309867) (lf 126458870415456)) (node (lf 11476967587) (lf 1549304248956297288) (lf 3285391) (lf 1026926274868150326)) (node (lf 864788446912544912) (lf 9076870068535266394310) (lf 16644137080) (lf 1044909887320227848))) (node (node (node (lf 1155211) (lf 792714904183635988) (lf 1155211) (lf 1155211)) (lf 125907840344261) (lf 3293443) (lf 125355869110316)) (node (node (lf 1212552) (lf 855777393594843178) (lf 1212552) (lf 1212552)) (lf 114362968260804) (lf 3391803) (lf 119852807667764)) (node (lf 10846928735012479320070) (lf 12913153249393756454942) (lf 3441021) (lf 8486367067296275890234)) (node (lf 34638307581975) (lf 136904835899593) (lf 109960223064118) (lf 7305703361494888349704)))) (node (node (node (node (lf 1335429) (lf 6051198665889813790732) (lf 1335429) (lf 1335429)) (lf 1581213) (lf 974965) (lf 109961632350236)) (node (node (lf 1302667) (lf 127550328864790) (lf 1302667) (lf 1302667)) (lf 44535120453641) (lf 3162391) (lf 16643981366)) (node (node (lf 1279039888305586188) (lf 936857580050448454) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 6107603027) (lf 3490125) (lf 1116998268757737524)) (node (lf 11879686315) (lf 7181475939) (lf 864776894657298443) (lf 666609718516678668))) (node (node (node (lf 2483134469) (lf 6272586616372495335436) (lf 2483134469) (lf 2483134469)) (lf 175926223028272) (lf 958565) (lf 1026906483658752028)) (node (node (lf 14026940557) (lf 855775192826560544) (lf 14026940557) (lf 14026940557)) (lf 128107132035271) (lf 3211553) (lf 136352864600136)) (node (lf 14966579355) (lf 14295793812) (lf 3318163) (lf 918836583665713206)) (node (lf 16040468655) (lf 125909249589412) (lf 13422911560) (lf 74772696449032))) (node (node (node (lf 1630343) (lf 855760900920426508) (lf 1630343) (lf 1630343)) (lf 13624729795) (lf 1693419988130267224) (lf 7822284264148849655836)) (node (node (lf 46732801187861) (lf 855774095059959844) (lf 46732801187861) (lf 46732801187861)) (lf 119860392116362) (lf 3211569) (lf 136354743648356)) (node (lf 12013854883) (lf 1558297154224275482) (lf 3359091) (lf 1026932871938015286)) (node (lf 3959857203) (lf 1908841) (lf 864785690750451723) (lf 7305649318299359805448))) (node (node (node (lf 1155085) (lf 7674755343157132083220) (lf 1155085) (lf 1155085)) (lf 125908377182341) (lf 3482023) (lf 13422362676)) (node (node (lf 50031738724379) (lf 882802289893998640) (lf 50031738724379) (lf 50031738724379)) (lf 6376005711) (lf 3522875) (lf 864793387331960884)) (node (lf 95668720124038) (lf 123160269373598) (lf 3359103) (lf 9150539925943575281722)) (node (lf 16711688377) (lf 136355080077512) (lf 136348502523958) (lf 7305766411889671651336))))) (node (node (node (node (node (lf 548869) (lf 8560172030501967134728) (lf 548869) (lf 548869)) (lf 1414164371814629402) (lf 1630361895557480490) (lf 102261695397899)) (node (node (lf 81000834017453136196747268) (lf 5905842198) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 12027628456416746422278) (lf 3260681) (lf 15301640244)) (node (node (lf 6862900449933387776138) (lf 108863999901766) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 53331750412361) (lf 3473729) (lf 1008908577555300404)) (node (lf 90067113590792198824411146) (lf 53332287299617) (lf 3506559) (lf 9150485886046581620800))) (node (node (node (lf 1204363) (lf 7010429357724455305228) (lf 1204363) (lf 1204363)) (lf 4362592311) (lf 974899) (lf 126454307012636)) (node (node (lf 783713206245867654) (lf 6493992588950267789338) (lf 783713206245867654) (lf 783713206245867654)) (lf 57729796874309) (lf 3326231) (lf 123157785346106)) (node (node (lf 2214846491) (lf 130857453813848) (lf 2214846491) (lf 2214846491)) (lf 14698569923) (lf 3490133) (lf 981901273039798324)) (node (lf 792728653582860428) (lf 15504007363) (lf 425995) (lf 630578716770140168))) (node (node (node (lf 10000375941) (lf 765688905285763084) (lf 10000375941) (lf 10000375941)) (lf 12953526449) (lf 8121147495) (lf 918820090991263772)) (node (node (lf 1543675923) (lf 12348751904) (lf 1543675923) (lf 1543675923)) (lf 128106595131529) (lf 3227943) (lf 126458065109076)) (node (lf 10625756950164884652048) (lf 16510501062) (lf 3375461) (lf 1035930175722176566)) (node (lf 16040583343) (lf 131407277777095) (lf 15033171979) (lf 693629115311538184))) (node (node (node (lf 1188989885118226438) (lf 693635712381304852) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 55531042054213) (lf 25636552766) (lf 8486457122796149047324)) (node (node (lf 14295408773) (lf 7305793449980110340134) (lf 14295408773) (lf 14295408773)) (lf 44535388872717) (lf 3424565) (lf 1026915279751790636)) (node (lf 55528894341157) (lf 122060489244826) (lf 3424633) (lf 1035953265466703926)) (node (lf 12550824083) (lf 7047274569) (lf 125353386082356) (lf 747672310840082440)))) (node (node (node (node (lf 286739) (lf 8560199052099731406856) (lf 286739) (lf 286739)) (lf 12550758555) (lf 16040902830) (lf 918844280247222279)) (node (node (lf 385041) (lf 96762929217558) (lf 385041) (lf 385041)) (lf 15503794375) (lf 3244301) (lf 12482723894)) (node (node (lf 18143888236565) (lf 882809986475393086) (lf 18143888236565) (lf 18143888236565)) (lf 101553310987325458780586000) (lf 3162439) (lf 900825483422728244)) (node (lf 1417261) (lf 1585320401054597152) (lf 10470088732) (lf 9150593972437638709312))) (node (node (node (lf 1597587) (lf 7674512144379207122956) (lf 1597587) (lf 1597587)) (lf 105565935583406) (lf 13651122103079349665842) (lf 85765531271196)) (node (node (lf 2214731785) (lf 6494019610548032061466) (lf 2214731785) (lf 2214731785)) (lf 57729259970569) (lf 3375389) (lf 116561118134336)) (node (lf 2080595991) (lf 12544308436063486623812) (lf 3342681) (lf 1026940568519524404)) (node (lf 4228259887) (lf 13134604255219359170628) (lf 1138742) (lf 7231754255613330292744))) (node (node (node (lf 1105927) (lf 6272640659568023879692) (lf 1105927) (lf 1105927)) (lf 5033746499) (lf 7986798647) (lf 1035913683047727132)) (node (node (lf 12013707411) (lf 108857557303328) (lf 12013707411) (lf 12013707411)) (lf 1663051) (lf 3162411) (lf 125358956118106)) (node (lf 2885984291) (lf 66526963769417) (lf 3359083) (lf 954868679756480566)) (node (lf 3288702993) (lf 131407143526599) (lf 15436177510) (lf 882780298318970888))) (node (node (node (lf 221195) (lf 738671708655091732) (lf 221195) (lf 221195)) (lf 117111747289283) (lf 3195139) (lf 109962706092076)) (node (node (lf 1252030385236402182) (lf 1044926379995103270) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 114912724082885) (lf 3408183) (lf 105557411676212)) (node (lf 94569074278532) (lf 1826911) (lf 3375485) (lf 7822284280641524072506)) (node (lf 1387172460461588500) (lf 136904835916005) (lf 102258474139655) (lf 1071950178929688584)))) (node (node (node (node (lf 1106053) (lf 666609712141336588) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 24696913968) (lf 10469425180)) (node (node (lf 1187975) (lf 107758045659158) (lf 1187975) (lf 1187975)) (lf 57729259987013) (lf 3293455) (lf 14630469686)) (node (node (lf 1279039888305635348) (lf 1044939574134636606) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 123159329734800) (lf 3342663) (lf 1008911876090232884)) (node (lf 26941055082509) (lf 1843408) (lf 85765396856843) (lf 9150566961834990714964))) (node (node (node (lf 2483101701) (lf 1071938084570038284) (lf 2483101701) (lf 2483101701)) (lf 105015844126878) (lf 1859795) (lf 954848888547082268)) (node (node (lf 5436088337) (lf 855768597501820954) (lf 5436088337) (lf 5436088337)) (lf 114912455614661) (lf 3490077) (lf 136352327729216)) (node (lf 6375596055) (lf 14295908548) (lf 3490139) (lf 1117015860944044084)) (node (lf 11879702699) (lf 127558718603460) (lf 12885426187) (lf 738665108095549448))) (node (node (node (lf 581639) (lf 7305703363693911605260) (lf 581639) (lf 581639)) (lf 13624713411) (lf 13872496543863466164312) (lf 8264979100320919928860)) (node (node (lf 1220629) (lf 747687704002871332) (lf 1220629) (lf 1220629)) (lf 120410282221763) (lf 3375405) (lf 15033253984)) (node (lf 12013838499) (lf 1794139) (lf 3408241) (lf 1035933474257109046)) (node (lf 105564995960976) (lf 8781695141208057757862) (lf 837764097751072812) (lf 6272631650169745866760))) (node (node (node (lf 1269899) (lf 7453340371076686266388) (lf 1269899) (lf 1269899)) (lf 125908377215173) (lf 3318163) (lf 442420)) (node (node (lf 1507464) (lf 891806190613872682) (lf 1507464) (lf 1507464)) (lf 936861435992506508) (lf 3440955) (lf 123151745204276)) (node (lf 10847144907794593103878) (lf 15101321435) (lf 3473789) (lf 9150449853951027707962)) (node (lf 65425170161687) (lf 1117020816129425608) (lf 116553870131207) (lf 7453277314084833198088)))) (node (node (node (node (lf 1597573) (lf 6124985642184786214924) (lf 1597573) (lf 1597573)) (lf 1417373) (lf 958563) (lf 116558702215196)) (node (node (lf 1433739) (lf 765696601867157530) (lf 1433739) (lf 1433739)) (lf 57730333745223) (lf 3211543) (lf 105565599039546)) (node (node (lf 10537361557) (lf 8560226107782356140102) (lf 10537361557) (lf 10537361557)) (lf 1745107) (lf 3178833) (lf 981894675969933364)) (node (lf 11611234445) (lf 7181492323) (lf 11543830572) (lf 104461456883744))) (node (node (node (lf 4630814725) (lf 6493947545257412608012) (lf 4630814725) (lf 4630814725)) (lf 175926223028256) (lf 958549) (lf 1035913683047710748)) (node (node (lf 11879456905) (lf 91265370996768) (lf 11879456905) (lf 11879456905)) (lf 114912455614601) (lf 3244321) (lf 125358016593996)) (node (lf 14966841503) (lf 14967005383) (lf 3408225) (lf 954865381221548086)) (node (lf 11745452199) (lf 127558718357668) (lf 14228185172) (lf 1044909887320145928))) (node (node (node (lf 1122313) (lf 909804096448970764) (lf 1122313) (lf 1122313)) (lf 14161600707) (lf 16712122600) (lf 8043645193033766928412)) (node (node (lf 46732801122309) (lf 891802892078989348) (lf 46732801122309) (lf 46732801122309)) (lf 1679437) (lf 3244337) (lf 15435907174)) (node (lf 15235080355) (lf 1558295504352788506) (lf 3424627) (lf 981901273039798326)) (node (lf 3557187619) (lf 7047274597) (lf 94565113888779) (lf 7453223270889304653832))) (node (node (node (lf 42334217805837) (lf 909808494495481876) (lf 42334217805837) (lf 42334217805837)) (lf 7822338331541218279556) (lf 3383707) (lf 13690830900)) (node (node (lf 50031738740763) (lf 891809489148756016) (lf 50031738740763) (lf 50031738740763)) (lf 5302214727) (lf 3350935) (lf 900822184887795764)) (node (lf 1035923583015338118) (lf 1843297) (lf 3383707) (lf 9150566947541339553850)) (node (lf 16644571321) (lf 58830516477995) (lf 864793392096739386) (lf 855758701897170952))))))
set_option maxRecDepth 524288 in
private def p14742 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15ae09489a286870d0c1a2418780e2061a2b4c1b513a5158602e89dc8abf01744ec40ed825203b2265c1290995156e03689d08aab012c0b7406380a2018a0bac05502e902160368084810f01b4043410180de0402081c06f02050a2e02b828a8513015c144408180da0202143c057050d0a3602b828c82f701540bd417780aa05da0bcc05502f103be02980ee81d7014c075408380da020a0f6c44103d907be22081ee866b10fc19a4333887e0cca198c43f066107ae22081ea88b310ec22c445d88761172197c43f065d0ece21e83b2875f10f41d743b1887a0ec22a9c5690abd13c62b484f08a9715a42a545458ae615c2258c573096114ae2b0852a8a1715ac4e645098a16142227ec50b09f913ae28584ea8973142c25c45438a8a150a29bc5450a6d149e2a285268a3b151428e44b78a8a12da2a7c55b0aa5146e2ad851a8a9b156c2a6452f8afe153a27fc4ff0a5d14ee2aa853a89831554260446f8ada11ba261c56d0985118e2bd84628aef15e423145718ae2118a2bac57708c511d62ba8462802b11d400a447388e60052237c46f0029124e02a84929343032c02989a0929311044d942db80f60b6a0bfc05b02fd060602d8180831b01e40c6418980f206220c5c0790315022e03a808a811301d4044406b80b201aa06ac07701a9042603b8108820f01dc0834043808625224d5c0c1135513662ad84d889a306bc05a823b03a112862688561094224b60988055137912ee192836a8923016c49640b9816a01cc05c83870976124224ac28f068d024e04984950aaa14ec1ba4411838610424f0c059008601aa4dec0cb1379277e24a809281730be405c49dd858201aa4edc0bf014d276606180a6939f06f40eb49bd83ea03aa287c50f090111b6028807308da273a4c4c00300c301440304511937a0522249c1b1131106de03c81b7014d001e0498491092615ac2b084810a22001c14349d780b606e405349d3826201bc4e949d5838a1032244c1f50911274e06581f501e1274601a8084939f0be4028824f053a0a220fbc1c30819001e003806281db014407641f183ee07c421749cd8922024a4c5c98b02ed26b6112868e8a7b014429e4997890a137a033c05100cd14f601b8060899702bc0d6848980a2122429e84cb02ea003c00289968913014424484a51359272e11586008957269c25544d58a7a1352286c5610a19145e27f8516939309140eb41878406061a4e3c1bb04652716038818692e710ec4b949c3844a08f21b9c42708d10c1e1b983070711270606b80f4937f160427ac57309e926f64d384be9377159c28249b988c615942b9857092e7111422c45338ae614ca279c97309e5159e2b48566892f125c04945238ae6148a4dbc44103ba07b24dac1dd040d26ce0ee81ea935f078c1158206926f071c20644cf8ad6133a263c561098d12162b084848abb014c07640f180a603c205cc0b90125151e2bf84f2891b15b4246442f885e118c49b855c898b11fc2344499887611fc4bd448b925e151a23cc055135d11de09381110126020c248856b091511b628b809308f21262032c4c5099611b423b84810a2a01924d2c493012501964d280649363158428849af82a205da4d6c061000603aa4d5c043129513760e8848d0ada13724d4c07b014d11c62388092934f158425044718942158424940f18126124c23884a101e126960038288893b15ac24e499b80a6266a4d1c053006e02bc4c3c0610126261c240417d80b605f2256c5550959264e4c984c4934304bc075499f8ad61312254c56d0951143e2b5850e897711b425d8146933b024c4c384ba821701dc085499b81962666049849308e2128407644a389461554264499781d601844cac49d132715ac240449b8ada126a16ec07b05b9264623b84ca931f11ac200898d8b0215462b985509317132c0498477092d26260a8817489b7074404984db130f15ac2484559882e11f623e8558928701144a1498586de0d12499c44b0afb119c23fc57d08fe15be2b7846284631114499422f84620294117498384e60cda4b5c96b09e526060ae815f087125fe07e811692fb158c23f857d12f7111423444e58ae613924b8c463071a25c42b84979884a11a24bbc157006525d6226846892e711fc280823e89db15fc27649718ae614fa4b7c31f09cf039419c447b89ce08fc23d850492db15f44b5c57f09c525a60f6815988c60564273445b8876116a4b3c45103fa11822afc55f085d14962b4852492cb14dc2a284fa8a6315fc298496388f613c40fd49618966257e2b484e692bb0e242b385690a8109fe00d802f04fd256e12e82d892b301ec12e82dc85230174229829092af155425143cb85220f141e5843892ab10f41d9895388c6152c0acc5690ae9055e0ab815908710d0e229834312a30174148494f88a2117a4a6c6eb042e1dda4a5c059059201aa4a4c059017e01aa163c059058e01aa16cc07b05b10d261a484330685251e1a2834308a6251249fc07b04ae24fa4a2c05d056e0954148494380b20304162806a9283016415f8290927f0bbc16c493d88c608f42b885730a0524ee1ad893988c614c449bc57f0add15262b98548926b118c26c855b0aed0d7e169835e92671164498c4670ac624be2bf857c81ab0354084492d838a05f2495c43b0892116a494c1e30446081222bc43b08ad) (q (ReplayFast.packedGroup 6 0x1fec3fa829f0ff108ce17982ef05be296c0f980a100ba016c02c8023076a08cc10a80850486091c08f87f10fea1f943e687b90fee1eb43e082ff015615a2042c23904360fdc02c80ad0146017402780230312163426d85d7010a1f743db87cb0fbe04a42ed82ff1339021601e84dd0109176e09481488baf016c02c81ad03561f8a26dc059015a017402d804f0f621e9c3d987a5109e04a417f84da87ef028c02c8023031e06240c987a903221eaa119ca5b0526008400b83f7043208cc07443f794b60a4c05189e700460ed417983f68327064c0cb87d687ef0614119c279123a29c41fb4185814601640108017004603a410f8189081a08cc0c287ad0fb206543f542338146028411980590bae176c1128800830b01640e685ff0c1606143f7447783e617121fdc4e50ba10c6628989b112ae2694004855c83e70dfc0f98293012e0c641fd445d87420ee2207c03d08ed0ff621b8431068d0fee1868a6d01460164408891f081e204a1edc3fd07f60e841de4285850a05da0f9c3db07ba0c3430882a108b905ae0a681ad006e02bc265806103e6120424181ed133e130c0b5817707360eba485c1b509110ed61da81708c2329b4485834f0696184453785eb088617f42e88925945e138a485c30d0526242a48fc34f0696184448ec45314dd242e04b805d12390f6e1868293012e01741ed890b0566247618c891c92170a4c04b805d0632247a1edc2a105460c341498097063224921ebc3db08620f5a22eca6d0ba6257422e490992160acc15089089217241c151890a94fb016407b40898242022253dc44508c911c60fa81b508e129e613c83fc94ef08944bd4a75825e266a287c0a30142090c11a4005802600142874a73842e08b2538c45114df017418f834694db28f4050805d06fa1144192834694d7089c4ba823d14d314242c44a678146025c0eb4a658a5226da032c06502ed040e1ac810294c706c40bd4a61826a03aa255c12f0196043c2554a5f817601aa08fc11f019929762ba854f0801296e02c80f494b3016c0bf8029014d29562b28549075d115e2238456949b0e741d748a7884a109c453432f86960fac133832e913f0e8444f454b80fe146e2ba851b05d910a64af854b085207b21cfc39f0801258e113823e8b8711042e1494987ca173a457c3a1051e0f62452c43b069e26e244fc3f1076d21a61cd843d085d218e186889e908f00a40be438b8a860e2a41fc311072d20f62a2856508b9009e013821b0b4520ee2a684e88ba3076c0f64027804e16ca24ac453092908c621d822b0461170e0ac8948804f08742e185d10b26211c07e80268ba306142e845c3831e0064014883d149a170c0b7883a907b027c0c7809500ea01e403b883d12c622940cb81d3115d170e03a8077032a064441f4027804e29542e1484780f2218c4238111022621a2423c86300ea01e4410810f108d295e18e833094ab01ec03b8a54914f0cc40f6852989d614a241dc07500f201dc41d88a50326229a52ac32106d5258e00c802902dd227e2ba847d082915662ac857490d715d42a683ae90c701d403c8077107a227c08a8862909327e4201484180ea01dc4208a4b10d6044c42448a192c6160a420c8411141009e013801901d1294e0ee896894a30dc41ae446188a21182527c5530b0529360c7809f012a074a420c865022a2102525c10f0222209a524c1131095058e0c2856f0a8e08120b0c16102c610e224bc0710356125a523c25513c9291650082dc948706d409c89a4815b02b405a87a69483112c2334a3f863a0d72171c2e305c220a251ec05d0691213e0d581ad109d150e2a18576947701e40e080a69473031c065881888df09342378482946f140c11f499980a6266251ac14f032a2712238c12908e203ba519c95f0a0928c634683e90d0d28be4978464945b0e6c1d840cd819a041a515c3f5129d28a619b8437076d289e1908336944b09744a84a23943e0cd2510c1db09d607aa50fc5270aed28761b8838a94370c8419c442988560eba197c5230a920ebc214832e943308941044a1783b6089c0fd4a15863e0ce2509c4f712be26da508c4b70aed283e29f8388941b098c19b4a0b84ee0cda504c3a50065281e222845a8a8314fc2a085230ace0cc4212845a940b0e941d1803294070c841b24a01864a0d9a4ffc07300e210124fec9bb047d06660e6819893f7037408d49f98a9e15d2105c56f03ba151c10549b99372116a4fbc145023127d629a856708b527ce02a8515136226444d2800b02ed0126024808a82e3012c0b849f1807202c415780628a1f0a24287806291f727bc47f82ad11f527be14c82a111f9102e020808a86c306f420540d586c2035225ec09b0819020604084bd028d0b1e05f8045058d27b6192837706c90f4606181d2879f0f3c1e8843893d70c7c19b49e986fe0c624f3c0c303ad279615c895093c7091411649d1827e27424eec147098211ca4c1c31f1305274e1c3830e897b123425e49d1838e029a4a5c0c1129527362ae84a302f526f64ab847293670ac403349a3838e103a255c55d095604022bfc12f01961572247c57f091d262e24280668aff1214030457b88c6096e284823e84b3096c12c84388af301844ca89a08ae7071c11a457188fe11922b6c055131511de0558476879701741e5446d85fe11b2032c05700c9) (ReplayFast.packedGroup 6 0xcc61a680dd066115460a2857a8663229c198447b844e11ea2a4c57702b207b42938543885a0cca28cc0f91401143e1f0845889ef11044dc44dd84ba0b6a12dc25b0b11136e1ce8a5c89a3114c21c42dd81360b72267c9b703da076c3a244cb8a66283a261c0d7136d125e226822708cd123e2208a5285bb063401882dc84d70f94236826b0b05115e1f28456890709d444f433188b615942728523066111ee23d85d088f3154423bc557082911b62258464885311144fa440f92fa116a205c3e910790fde4fe892a87c7257c0f643db887610fc39543d98a8a15944b943d5804617921dac145022d00b604d8099031a00b40834331866210b40f643b3888a26e2090c14502410206055808082d30f840b4413380aa290a064c0b308d902160648084820704cc08141878366061a1d5c3df14590ea61138974856b02fc2b042a18152156a020c04114bd035609e80d4850b27e42024279928e0e42135c56712e5092e4ca8062848f092c145406583221342002c00500c9090e0a88a628213042452488a283fb0fac0fe420f87ca1aea106c6b903fb0fb436e4175894603ba0a6c14d036a05d205dc0bb0815033609e80cc83e710e412c81d5875200ca0c9c3c712a1061601f82a7075a09aa0b5c45307a905a6223839b14aa116209bc0d7142904862a1838e81c304a4070411f938a135424b4109822a043c42240e1816a2662063c129018e157204bc1370ab902260e682408047008c02c89c0810b00ec08980e08107017402d845307b1018627581ee8047008c1b78a3c809f02c40d6850b133212044c4402388ee008c1cb805901ee028c090402388ee0e5c042808305420a6402d8023119a241444b88e913de02bc09481ad0912143c487402582a215b2011c08501060a84151805d00b6008c48488d511de227448180af025206b4244850f122d008e52d808501060a8402d8023004a221c447888b076a06b4444804f011220e40cb859e809f0a8402d888b029a02bc050804f042e047c442806f024e14f4240899f050a142a012ca5b010a020c15081f30526028402d8025002e008c03088e3118a0ed4057812911b600dc0a6853d0902120c24384cf098613040a381490472025c0c7821702d2047c1d588b3050204441798858812f043402d88e30112088442c8201022222cc10788f3036228d2030ca5b010a020c15081f300b6008c0588097117e0ed409488d7006e018424384c1028e052411c823b11ca042410b820d011222b408888528213028c050822c812f021404182a114b6061416f82ef02120bcc0c7816b012e01cc42f4109830a04242cf418982ce07bc41d83b28213296c149805901ee04240c94185852606120b5c1ad0542008c16f82ef012e212c42f83b505fe15ac4264097816200d40c4408388ee0e5c52d80850142017402d8083120e226447588cf015e04a40b58921012e23fc0d684891222090c2b98922812f0174011824703fa237c01b805d00b623ac051809700c21204241899f098607540a6818f033a05a447b83e3046706c423c41fd834215520b5c08500ba020c46780af03e605ac48c803900c2017444c88cf025202bc05180a1090e13040a4823913ce23fc11d8235122105ae1ee805d0106226452d8085119e04a4057805b11d60c140f980a30046098c1da82b511be146429e854909ca121c26081490472279c0b588fe8107016404180f6830b025c18a4083810a0acc02e808311a206142878912830b017444d8129015e016c48588ec8107021415680a300ba020c4658185024223ea0c2c05d112a016c47384cb03ea2434121805d014215cc48d4083812e0a4c18a82df14b6021401183b505e6020c0848185032b087c2cf8193839a16d20c2c29314b6042401183b5010a0acc1568021002e03a413c81848313123c2ad4185839616942da85c90b5607342cf8429042e069c27b85b1030624a2084c021002e08740fe8a7901d1020e050805d00b6020c10a8243048e047c47c88e1111a230c42b88b103ea02bc01a85788107017453388c310ae236405780350a7a120c246855b0106063c0ca810d022223c4110820f1161021623b8085072d03962228973145e158a056c97d12e5021602c80f70526025c18a8a5b03e602140564089812e005c04440ad815a0a4c02e805901ca20243e98805052e205402c80a301420f6c09087f903fa16d40e6823b0b3e29cc3ff40e5815a0a4c051805d00b203943e888030556202c1ed81090fea048612389e68213017402c80a3014207f42da81cd0476167c53987fc81cb0a4c02c8295053e1f3c40380590f7604a43ed80a3012e008c1ed80e5021a087c090821d043207540c487af0fe602ac0c9803d01010396010801714e203a2056c021002e008c2aa821f13d603a2042ca5b010a008400b80230aaa05c410f827901d102160f98a5b05be0bbc1798233010a028c04b80ad03ae017402c83f6815b296c23b8a3d05be0bbc17982330142008400b80e5043203a405683770211039611981cb03e6296c16f82ef05e60214050811f030a02b602d8059015a013c07284dd09b61f9c3e9880d0f6a1f843e381ad00e60bfc20744dd80ba01643e887b10f8a04442c744db80b6016414f87bf0fd21f5440787c9035a04a403982ff1335021610a84db010a008c10d855489b7017402c824707ef))) (q (q (ReplayFast.packedGroup 6 0x26442ae800f02ed015e00c807b012a009c416883500d60b2441782c100ae20aa0d5c05913b504b603881b3134901de4c9806680af1d5405b805705f201cc02c81ab104605fc12789a5025604b409388271066206403b85f8835702dc17c82c705c620c416d824f0a4105fe0d481ab035a208440f817f106d056e122882482a700a40a9881d0726056c00e806b058220d40af82bb07760c9c2de89d7057e20bc418881b070e1f3c36945bd9042207441181a7032219d21c9c15b02ca030405f8823034e056c4108191106220bc40d83870b7a0e4c33947b78826208a3aac29b10611d4e09a8816804b01c4012425785de095a3a2c129102d122624488168e7726c414645f9906e12f44e845e78572064a2eac5d50eaa08ac3b945d5844e08943a2447f88fe089c11287468b7b0cfc1a08980820f1d642de8225020e089c3ee45bd8fb60d343a9822b0ee10b9e3c4866301ba1c72170c2e110fa0b9441742e185ce0b8441645b992ae0bc22d9c12901dd011e02380e88b5f01340744593869a1b4a2a1c999063200441434107844a089c3a140d381a6041a268c2270e7510d60888080808b0114035436581ba150c2f2409f863e1342013c02707ba10d404f802902fa0a3c04f8364804f16f41f6802689b703742f244359292009a084c1090bcd09de13b8a28875b10ec2d242358bf20ea2116c27713d5080621e84da824707743db40278baa009c04f809d07ba048c2d9823500f201dc109843508bd048e01381230b2616bc2dc809f013a0804111822d075a2102091c123075b035c2d785b90b52076c0f684e3125e125a091c07500ee048a013c215004d0dae0a285a4849f26c41274365881a0f5a193c81d075a20a212cc111028d00be017832706d609641b241e1844a1f243ec40d983c203640f6480188760f942ac4335844a0cd43ec47ff81ba185a179c42b03d50126179804885530e6c43540b381660aa23abc379072907f60fe86bc8bfb1134115857c83bf077c0f645db8bb614f22fdca15009a0cda2c2c22b03c608120bcc1b502f111fe3ba822b0ead02a6054806288cb11942a784010bae107c23f44658b0a15d420e8466884b0dc44978531084a11922fcca6912c517d621f85448bd70f0c44045e9803e01aa2f3c83110ce044443644e1908e029a0b8c4c109c1055e0ab817082ff056c1e4817e8bb7265c0e845c593021f1a2ddc43b0bb515b604c83148a23078c1034259827a041a018c031005e0962075c1290a2203aa0dfc15b037e05f22b2c9f305120034009856c85b70a6c4e94261886e0dac13082da8a47293c234423187ca08c21d5ca4109160eaa1ecc43b07b111e623c840088e725941ae445b889a22844ba42f1849a00fc23942d985c20612127c2ff049e0a1a045c0bd05e2022c00f82d8866b0cd4281432f861a0cba1fdc0b100c50f56509820687130fec2c0437d92da26da19ac4f513690b3606e85d08047114416680230bd611442fe81db0f7d008e166845308660cd401185790bf5008e22982cd066a008c1be83d50be90df60508a3d06fa289c131827707120f562198578871305a42fc4335814217a451e837d144e098c1ea827702d2179a166c5c50ffe008c51e836f0886017402c80f501ae16fc1a6854108b60e242b283050a460cd413182cd0b751ffe22885d28ffb078c11181f88ff710f41c5447180aa11c218cc05306310aa6154803900c51fde0378a748feb10fc51147f381ba26da3f8c961136d1ede3db87d88f8f1f1c45b88ad121622123f7c951068d0e8e1d18271076d05b61d2816d07711fae0ee87e9844a081a1edc44107b51f9e459823b11451f962268a168fb3089411f47598fb21d6239dc2250e751f7e3ef89ad0d211f8e3c482250ef91f7e113822b0d3d1ec622287b08f071194235844b0f0608943c9404f80aa013a3acc77704561d62105c44104151f761a6873e8faf125c3eb846684b307a412c47db8ede08ac3a747d9844e1f5e112874a88731e2c1b8878e81a3033c06884388fab07740ed874288ef11dc24b47d1844a19e23e7c37907251f361b783948f970dbc1d447c994d2119a3e2c58108cd1eee23f849686270c4c05343a78f760ce20eac45308720e9c0ea442d885a0d72207c445081d0b2e14782ca8f8314c451f411f8356047a3d6c7ad09c51efe09b85e48f77035c2f247b987e6253a212c42506b911de4b68560865f0cbc23b47b7946607b23d9c22712651ec6498845a8a0f11f428347af839a1aba1d9c43b07651eb6298835c882f073420b47ab87ba15623d4c44d08c91b8e2a2858108d512461d086e282d712440b547a783b617923d2c3a107751b8e147816a8dbb0a3c1a4836f14f5184649c8a3e8c170c7452845ff861610520f3c3ed0cf907960f281e700651796220896884af095c16d45db88fe29ea2ebc4010846119a2e4c0dd076916c606e806089ef112427b45a58a8a167e281824083e700cc0f281f28b1f110450843e388760f8a2bcc43b08ea257c2bc85d08237035c08d43e389ee11d421383e28b1b1c8c03f86e28af3035c19c4573828a258a2adc4410ab515ae113893c8ad311042a2439f873e2634236447b92a62932175c14508f5044e08982ea84f70efc1dc827b1411143e22284f6888f111c287456183b607aa030c06108c5156e51084628aab01fc2bb851d05d5) (ReplayFast.packedGroup 6 0xaf44a8406382fa010c41140558252206a027c827134620da022c753104d006600081bd0356006401382b51069004e0de80a6801320c406080091056206c02c8001002620d4013829f014e011441180b5106e24dc0e281c3104e207c410812b04760f0c11984c9098227a40a4404580b203040008835004e029c41589d7037a207c2f583d70d75004e060881b00b20004009882300ae029c021c1bd106d004e4a189ab018200244158059000220a414a8013105a01ec05381cb103a20dc0e1810d104100b618c8286802700244158829052a05fc40d80b500e60bfc40b81290a850026004801f002620d44a5801d803e0ad4411817f103602d412e882d00e60954414882f05ee0b8417c8831070e0a94187860f0a3e1d14285401380120974416825510520924009882f05c20be441782a70072206c4188387061e14842868185103a010c3db4013801203042f4400992a20024016881e80132544004883500170f1c41b4009803a0024417881b0002009c00581a9035a06ac411400b92a20f0440b81290016209c01c80250fee20840098818803b0024417881b102e04a419f89510782016400082f9106e20b41e7807b0016209c4e881c7046e01a40f2400b83ea05d40bc40099036205c09489510782016400080c1106e064c49b8835104e009c0fa80a701de070c25288211322090a000c00b0f4600041498009105e02644188045054a20a2005c001001220bc1588830800320c400e881f001220bc00082fd106604fc413881703ea206c09e8a3900720e1c02780ea80030024417812510360004413813b027e205c51c8833070a20c42ae84a709fe0d541a885f5088a1f12000c009105e00e4000800b102d013e04c80a5047208ec0eb88228017007440f8009105e00e40da800a807302dc40d40018782013c4158009105e00043d1881b00720b0415d8835105220c41c3883700c6013c4158009105e007440f8055024a019c03589df0a1614ec28f830f05be256c1ab837b06ea20ca035c04f1056097400e881f036a209c09d813f1489019e004882f003a207c02a8125014a20b4170824d061e148428f850d0a160b640d881ad103a208441181550336062a01cc81b009e20ac004882f003a207c4a88a2504aa097c41682f700e60b8c40b8471104e04ec09f881906da20cc1ac87948003000400e881f036a05cc413806702b900061e0804f105620c401c8829148e20d40998001020900e601c810480c701c42088820809f205c418881b001220bc14d82fb003a207c02a8125016e0e1c02784a7134e145c27f8287051a0d5400689a5035a2002004c81b0012129c40b804f803a207c2d9815303e1002628b8063001220d402787a3003a207c14982bf058a20ac41483c3048d018e02787a3013201ac00f801b13c2002441a8943064e20a4050809d0ada09ec35c82ab1061002640d801d103e018c41181ad016a0022031c099014a074c10d89e68013013c3d182c9003a207c0a6883301da025c0378009103204ec40b882700c607d4058414d902e04f440c813f104e007440f81f5125a02c625180b081db0c0c0c0882a8163209c00e881f009e1e8c4d5814d1039025e00e881f00aa04944ef8957102e206c00e881f00c628e409d8471104d018e092855c809f02c4413813b1036205c51c804f12ae03b2027c063106a02c4413813f1066205c09d8a39103602bc101804f1056060440c806f003a207c02a8125090e14f440e809713bd06061808837037e20b204bc01d103e02940d881ad0319013e058882702762064037881b015e04fc41988171472007440f8125014a0c0c04b804f14ea255c41181b1090e208429e81811039080e14982c3105200e41258096816302c440b41bf84ba064a058c01d103e07d409280ef094a264400e881f03ea0494052890b029a124c058881d031b2084411818183360f42031c063015e206a031c181003a207c092806310560f0c1518565036a209c0a98067932a019a031c063105a01cc0c088310267007440f81bf10660acc0338481090a12740998153104d018e00e881f0302018c15b8829007220dc08281ad10460a3c1b04105803a207c02a8125130e01bc40c813b0405018e12e801d103e06fc0528a2505220f04108882900720abc0318481133e08cc4108959148a0c9408281610319084604c82108303026404881bf10660c04416818105260abc414821185de0c520c0c0910302120403341bf803a207c092813f037d080e244882683e307d44134181893a024400e881f024a06040dfc8271216205a0c0c13b1036205c51c80ec82fb02d440d4153824a04ec0a9881682bf02c429e415d8276084440b401d803a03d20a9ca390ab900760928099014a1e740c0817d037e0f0400e815f02ba054c410806b10560a4c40b824f027e04f441388191472084c101855d0d1e129c04f837b0a2e1a8c352828b063a09440f8424f814a05f40a983488423268440c41c1857e17a44a041b3899a145c12340f1857e20ba007c413105d002e09a805303ea002c4d280f1098e003c0bd400b8012002c4e6410d834e064433740b98f6e20ba016c3d3106d004e108805d027e0704009882313c62092009c211027e28ec009882d06c60b72009c13f147620c402982110172043401640118022004c2ae84a302ed0256289851512ae)) (q (ReplayFast.packedGroup 6 0xfbc1928451005e02cc1bd80a109760b3c05f836f020a1a2c10086868143034c050410587ba110408286b5021a0e7435681250d6504363c688630f0904161ee844106ae041431286d30d7205141868970820b041408b839d021a0e7430e8125861a11e208bc659005a1942082c441020a1b5c0a2857b044a1aa2082c39d020a04363538225131d041622081450af60e2c4b8847b044a0a9435040f180aa00bc22883250fdd03b621f84410d01015622883250f72253c05f80ed059e26144a783dd0f7228ac4c180f1020a1b7c36d86c90dae01543144105873e080436c40ed864a03b41a3405580aa05143fd40f18cf61a4422085fd0d3d03b652382bd05e903ae13083bc81930514034c069140d03063f88066800b00144db402d8446078c01683a881471d343ad86f10c8e028c39e40bf805e0ddc1c883110165028e06e80a281730dbc28c40b788a20d1a011c02314dd02ce1928342816308b4192845113d6253c13883ef0fdd02a61be8a76814b089420740a3828a048a050c3cb068d00ae10d834905720aec01580f6813b1444102857f094608ca019c0e301ce00ca047c127011d00be16b802e813300d40544097863e17ea024c0bd0091025653d8782812310ec22087328097012c4bb408f81560962046c3dd083501ee0a2823480ef289c12b8a0280d70c7c13c833680d326ec3ec406781ba045a032c397128603d202bc453068d002e1cd800a809b0c7c50a8337009a0a0412a834680ab10fc2a285570b0210541c0846c809f11042a284990a1e140c1c1823e808b11042ba84630a9a13ac17983b0808707741d3402d88b616042c484e509ea142401689b68073113411381db0882151423184c50bca13bc28184fd06e2285c016c7d909561fa2015c94f03fd009613a83be803f25ec2c0801d89ea14cc216820680331ea4009c48b149900460a884a1030d003e1f5832e801b28444bf400b84d20eba004c2730679001e2198a0a800b25b44ba4003887e1842000c001097a20da000c007105e000c415805d001a1e8c005800f103e05f40008005104e28ec4108009078208cc4cf8481136620c2004c04f000b1d4c002882100f2000c415805d0002029c0e18836800b001c4178005000620ac005800f103e06b400687a302fa01440388025134a0f0424280b3105209544a8800d0f46002c149806a800f0014001882b00ba002c007881f035a00343d1817d00a2000441b8009004e029c0e1882100e2001c4d28025090a0f044f889451051001e41b8003105601740008009004e029c0e38044800b0014003882e800b0014419800b001e207c0d6817d001a1e8c00f8827000620ac02e82f9106e20b403d89d0800f20dc00288330016003c40f81ad02fa00343d1801f104e000c415805d00562742002c00b001e207c0d6817d001a1e8c00f8827000620ac02e8001060220dc41681c71351000e002882f0506002c007881f035a00343d1817d102e001c1e0883700120f7401382a300260c0c4198003104e27441fe8082800707d40bc84c9133e255c2408a6100060fea003c837000a20bc005800f103e00343d1817d00120f0c1518411104201dc11940058016003c40f81ad001a1e8c0be8001053a0bec41b80050782004441080790386029c40b80190b16001a00cc13500cd0046007881f001a1e8c00581ad05f605f414e8005078220dc0088066800f01440034011801e207c03882fb001a1e8c14e800b035a05f40288753000d003e00781c5106d003e007882f00b6023c0008027014d003e00581cb001e1edc41a400f803a000452c400b9046006402e8011001e20d40008043014e002c2e74019801e023c4158011000220bc01c882d0032208403c89d7103e023440b800d0f46015406481b5005900664158011105e0064032881f00ae205a032c00f106a00040348836807320ac41782fb001a1e8c14e803900220144032808d1042075c0dd8827008a1cec096408d8002299c0db4065800201ec4eb881f1056004441b881700ae07dc410405785f600343d1803900a220941228827008a07d409684c7048500b60ad8826803b0f2441b4019939e20da008c3c1081220da007c825001e004405189c8802300343d1805b103e004441381b5003d003e007883680270a8c002400f804e004a006c00d106a0064007882b001a20d400e881f078620dc0138059000200b44118413105e250c053882903860a5c41081b3046500b641b800d106a009c02c80138002004a00ec837001a20d4013805900020714053800d106a006605f80c10171003e0068835106e0064411801d0182003a00ec8370032208c0068835004e206c02c8001014e06a40e281c3038e207c410882702a200741e08177098e137c032881d082603c44f0401d906e0064411800d106a003c06081c0801b024441b800d10560b0400e8192801b015c411817f102e0244417881b007220c417d8129053600b40068542805b0a6c01640579036015c41b8001011902461ee808f801220da046c1bd035500b6094802c80d705f44c5401f902e04d42444009906a03d44a582c9003e064c004834880d307141e48a5880cf268c413406384aa179a008c817004e05f44118039105e0004031855f10560a8c048808d011e276402d881f0786004404a8288805700ac03d8027105a20d417f882b078e) (ReplayFast.packedGroup 6 0x44005821f042e086c0c780750116067c0d281a3008e012405e8021018a029c0d48053009e08bc028806f1126245447a88dd121e15fc126814f006e26f2029c06f11e6236c48088fd111e053c2dc857e809f02bc093823b0292176c25f8889134e15fa020c05f138100e61128038800300d41bf800100a601044ab857f009d014e01a84bf134e15fc10f87bd007620e2020c37f006a0004020804f910e049c0878147016a20e40d1888e8083134c06b803506f20dfc10f812f01ea010401d80f9042e086c0c7884b0212051c05a8859033a21540c389c710b9010609780d701f20dfc020884b0212051c05a8859033a068442a814f1099010606b80f5043e00ee05d883f0081000600580570afe269c4ab84bf0076000407987b5033e06943f6814f0fc10006000819f034a21cc0a7886e807700ec02b812f0196014c037805501e621b402780b5028d015610f87b501160694024880d0fc20bc4402404f80de03e410f810901160694024887f10de0bc443d403b807603cc00081a310e900ee3da81a30ff100d6008837f0016087c0c7804f00aa0444093808f010212fc01d8035134e15fc02bc86101e61ef202ac36f110e15fc24f89570952123424d848700aa03cc3e982a101320b7c1498057119a0b9414c88d312b6233a02bc27f0b5d0156443812f01961e8403e80f9021221b40328101010a00ec466831d010e0b9449d4011843e085c10d818f13d601ac50a80cd012e0dfc00880f3116a27ac1bf8097142a01ac00880f30092216c50a80f306fe013e448857f134e12fc04788c6807308ac322401180920c7c07b8055009e038c18f805d0682251412a8011079e07540218027124d0046071822f013e00cc4c08161007220e442e88550022214a01cc03900ae1ef444380350869015e2bf89a7097e023c46488c1002222fa02ac0f700920334071831f110a228c4228129015601541a0894504aa017402b822f012a027e01481e8812b17140194057863e010c45c802703a9015618f804f816e07fa021c31f013e0f1402b4039826204bc449402b816a00aa016ca6514ad00ae103820501fe053c4ee400b842e002c10f837713da02fc26e83488017086c10b821f00160c940c780550886114c027802d007200ac04a80a3008602c62bc8642814710ec452855107b211fc26883e1045a175204ac43b07660d3c19b8263012a1f442a840958c7e18d40b4822d0c7900ae01c818f0436085c10f800b00aa013c016843b08860c9404a86fd0dde229411584c50e1e0cdc1b7802a812b0c9404a807b8af21ce201cc18f0436085c10f800b009e00b401c818f0436085c10f800b00aa013c0168453016500e619280950af21d0a016c3570eb200e439b87810f1e1d943ea802d06de280450a80f901ae0f5201cc759045e01ec0518039129a07743df40398aa200e2051c6410aa21c7203dc4410c821c740a2879e809f0154221800b0436085c10f818f00f60f6c05880a3017203ac02740b98cc600e632d80390ca5013e027834d0765013e027865c814715142b785030a8e041c07584c506de280407c80a3136a0ecc1a6876e81630f6c05c80b1020f1544075c759020e0eca058c64101620d3431b40b98e3a0ecc1a6871280f7085c005805508a601ec39b80b38e6a1c1c11886f680f7085c3ea821f0d86136c3114055864a02cc1b3836f0016086c10b821f06ae063c07580550172045408b807b0df6010c3a5407b86de01ea08bc65b0c8200b4329411586de0d5c39b8781005a1d9205cc94d0e3a0256220847512be130c50d4055864a0d9c005821b043e063c1ed847512be015405c894c80ab086c10b800b06de0f6c02a87e30dc5015610d8217043e0c94005836f031e015408a83db0a8a16041a581170ef2125404a411787b6045a08ac3db08ea257c3cc87370f021fcc334405587b6015408a8117844a1b8a08ac3db08ea04364af80b881d7111421d832501660d9c1b78570816702cc075836f0b75041653b89bf0fd503c603e81cb034d03ae10b821f016603341b780f90016086c0c78a1b01d501563c0894d0cb61c340a2805481d70f6c2a284750ade15dc2c0895f0a8e12dc0758781129a196c38685c90ef903ae05c822501a70dcc3f440b985ce26dc38e40b3864a0d12058c3b30c81028e051874b0eb226d2051c9af129a15cc32d402f84461442005c00b08a20c941bb83448017085c10f802f0436002c33c821b042e087c017800b0c32028c22082170162118c284821b0ede1dec0a289630e7d028e005844101461db43b8857508fa253c1ee85fe814702c4005861901ba163c22084630aee136c275852703b61f540f7836501460ed40b2826304d203e407584ce801702c4059800b0c6e18cc2fa8581092e18ba005c00b017210fc2fa85030fb205142fe86f681731ca411281450fb215ec2818501083a108427a892f08d202e43f4400b8e221c5c389843f0aea1534069870f14561ee44a787190e360f7400540d38bea14fc21f826506120d2c3fa838f022a146a059c0b30163114419289eb129e02c405b804d051e291a059c1dd08820d5c06984db0ade118c2f285470a1202cc35740d383ba11042b784630bca13b42a385090c361f643f584ab0fca185a059c7d9021e1faa017c02f129d02860a287d880ab11041c5402f8436085c10f805501e2)))) (q (q (ReplayFast.packedGroup 6 0x114c0038731088e1cba00fc0110016086c0068715028a000402f8068801b086c0028011001a0dc40a2801f04561bba00fc01f0021003621d800c8023000410f863b00220d3c1a686350c6e27ac116863d04c60c7c0b484950c7d004610f800b0c72000431d82170c62086c02d8632800b04dc000800b043e004410d8037008e001402fc72d069a1c9a002c685069a1c4c31b8225000a007a023c21b0002004401b804700be1c5a023c011006e002c10f821b008e1c540648638808f086c0058037002204dc023821f00d618cc07e84290c1501ae02d8036808f1c9c02d87128023004410f821b008e018e06e861a808f035c50a821b0d5e004603180dd01ae285403580370016035c50a806308760374008804680d70004361406587e21172031c06301ae285410f8065069a187a032c001043e188a031c03700bf08943d8405b86e2029202bc1450051011e1b585c308c6082c0e581650972060c0d3807d13ed00de06b8a15042e011c01b843b00ae102c3844057842e011c10f863100021c1c01b821b005610ec23a81210ace0c2c18684570e021bfc241870a808f085c10f804701ba1862023c2170d4500de10b821f0002035c50a86a3069a195c06e87068057035c32a86fd01ba28543b7401181fa1b02002c72906e21c9a000c00b000a000401580370022035c50a83db008e151402b404781ae285422681e10446078c1bf839506de0ea4535845b0b0202d409480c709ea269c28884bf00a6051a008c02b000a00dc0f182170002002c10f8011008e07b4271892f089a1f5a023c7330c8203f44d784fd0b121f341d440118056001401b80470892088c1ca836f14ee0f9400840578b021f3453b4047889211642b18395125e0dbc53b401183c616042c184f509e200440fc40378056085c0008005006e011c02b831f13d609e41b7822712f602b42c084e507da0fa402d822d099e1c2202dc5d10dfd015e3e68005000200ac1ed82270dc5011e38685d109c60e5449787ca80870e241d44037800a000401580d7142a0f6c3dd40358e1a00dc32d402b800a087c00580010056085c347402b844a0e541b78035005602a4329876301fa016c3f5402b844a00d41bf80d7142a00aa01ac6f50c5e007c37d402b8056037401a8761021e0412015c1dd07b60894325859b0b32194c324844514ee0c7406d80df0b02160c2c4855309ca13d4299850903d60d6c3ec89c304a600aa01ac0dd0ebe00a607e833480031f340004011813a07ea000c217043608bc4a7845108aa015c002800106fe087c0088329063e28544f5806b068e033415c803106f2291c1e683cb07820fbc06781e9009a055c014814b02c20d4c1cb852d0a5601241898991097e069c0d481cb14d605ec4d688bd1156023c4284011842e001422a800106fe087c00882270752160427a803503c626bc22d857f094e13fc2fa8352806b0ea42c084e50d46186416686788023001410b89ad042e086c117800508c200041bf800b043e00d4008875701e6042c3478455008e1bd431786f301fa0c7402188830f860d740a080ef0a6a129c29284ff06660ab41aa4035806a017c37a862f0de603f418e835d0a7214dc27e858701a5017e0ee87ff0c921d7c07e87e900b713ec27e85370b1225e41ae4011842e086c11780050016087c0c7887906f2042c432805b0e8217bc376864301f60044271850103be08fc11e814314960e5c045819f10ee21c43a482d5023d016e10f805b008e18ba02dc217043608bc005821f10f20de4085886501fa1a5a02bc21f00ae008400b8a7101d2296a02bca7d043607fa02ac68d01ba1b2a029c0fd0f2e03743994051844a048c11f85030a0212c4497897b009f1ccc4bf8640808f26dc00884e28087089407e897f095e24bc2a380d280830fa4106401987ba0392002c019042e086c020800503b61ce2002c005142a035c2f280188083001450a80d7091e006610d8217000a006438e83d907da0fa4387822d0e3100664f58263142a035c18f8451129e29c405b83dd00c60ae412a834512a20dbc1bc83ef079a0f14021804d01a2076411781e9072e00a40b08305062607240e5804103da1bbc38c80190d150106274847d011900160028394807303f406e80c0800b002c10b836f043e086c00286550e721dbc01e844d1249001601c80050dde1d443a780dd01fa0c743d689b6800b1abc11580410e2a0374002404181fa0c7402040398072197c32286330cba110418e844d03c611a4291858109ea14cc2c2835b07fe1982020c4730a2100f639c82cd0df900ee22a81fe803f03f400f403781ba1df2000c001072d00d6376864301ba1cfa008c92f08d5000610b800b043e1d5c0858001116a085c005821f0eae042c0008011034621140d088a9007a030c1bf821b031e08bc45b88a302560204055810901e61f1c02d81b909c1004610b800b043e1d5c085800111660dfc10d822f116e1f9c0c781af114604ac0084001872a00d4000885b0002087c01d80f6802302d40e881710291000601a806f0022002c10f800100a20104027884b10da022c0cf81a50346011c02488d3118222ec46280c5119a053c01b846f02bd013e1bf80350002049c057804f107215fc4d38957097e121c0a4805310b2068429e884c80a7085c10d823b045e2172027c00100be0dfc1bc80f500a2) (q (ReplayFast.packedGroup 6 0xb4c03b872e806b012c00283e9060a10ec18f89eb0af2098c01a401b87d210ec2b7892f07ca004400d86dd0ecd00e631380390d35012e1f484551462189436280390d31002606b8008808f0fa42c986c4808b120c0134041851e05b41d0816b0075005e00b816e807b0c9424a403b88a622ba00dc1db0bca189406e86c48023004400d403983b6136a008c43b08c613ac01c801102ca15840f3401187ba115422e801080730fb434940358dce19342a5875c8067059413187a480630b4c2aa402f87ca1b1a016c3e50d11009e1f2802d0da9008e04d831680370fb41074017803609f401183dd0746009c1db84370862005a016c6890c4e0cc43634023804e0f741df83b904fa008a015c58d0c79005e00b833a802300441ec4029887a21aa00bc0170095008e00b8a048043005c0f9401f8112141c20b401984de0cda00bc01712ce174c00f805d147a0ff41b78018803f173402e834906de09aa00bca7d0076005c2e98a710b7d005e00f8195002d007e02e834906de16ac53585b4802f0ca402c8021002e03a407a40198032020a00ec3f508bd004602081fc801f01b40398842801b11042d8400b84b62902000c00d043e00143158001000a002c006801d001e085c0088781003e008c06b803280471e6c07e802f0ec9007e00f879a80230014005800d0da2004407e8005001a085c3554011801e004400e8145000a002c006821700ce12cc257895f0a62182c3f9877e802300440118a1501ae085c0068005003a01140074023801a001400586d1001e015c00e4011803a0514002800b001a003c10b879700521df2006c01d001e003410b803100460044015802d0d46003c00e80230022015c015402d828a00e4220815901ba1744347402b8022087c10b800d0062003c015861f0c2e076c18e861d0c4e28ac22788690c4900ae008801d0046087c10b800d0062003c30c85910c3e189c30b81dd04460d2c015844f005a13bc281853f0ffa07ec06d823d047e05cc18380e0805715a400740118016087c3108217001a00c400586c1004600740a2800b042e003c35287f309ca140c008823e8047002c000821f042e003400e800f0d9a00c435386230d86007e07e801f0fe50076000821b0d660074005821b0d61007610d8005003a008c3c4831f001a1e4c007844100561e441ef8a0d055100ae10d8005001a007401187890f26003c220822d0f0e0f9c43140238436085c006801d00621aba00ec31d0436087c007800d042e00741a58023006a00ac30d40358eea1dac51587390ee6076c2278868805703f401c87f307061f04271402386520014000800b043e086c0c7894d0cc603f421c8a3f021a14d200ec21b042e087c007801d00c600b200ec655005600f42948a56801f0034001c0010016087c10b821b000600c400e87130e2a1c6c38b86fd001e0c7437781e3089e21a438c8a2b0e1e0c341a58023099628fa011c3710e29007610b80010016008c00e40318062253a011c6770d0a1a0c33c814501fa008a018c451063e27ac05b803113c9007610f8614801f1c5431980fd0df9000e000800b043e001410b821b001e1c34320873301fa1c7439b8145003a14fc1c6830d06161c84392898300061caa00ec70d0c821ccc07e871d0e6e05142588533009e28fc06b8a150e55003e000800500161ccc1b88736801b0014000800b001e00d439b873306e200140078217006a1c34006800b0e6603f410d871d00021cdc0a28047003a28da023c70d044a1c7201ac21b000a003c0c78035129a0034005878b01fa00043c78441084a15ba022c2eb0e9500be2e8896b005d00d601a8001000a002c007800d042e1aac4db84e309ca151c28187eb01fa02843cd40358002001410f800b001e003410b80d701ba00cc0a28137006a014c19a4033942a1e62007c00d000200cc022848f01ae037450a86c3043600340078033008a015c0ee85e501ae037450a86ae808b085c10d869f0002085c3538033001a003c3dc8217028a1104350830d06e225c2019c217006619e201bc3ef129d00ce10d8001001a003c33d80fd0d0a051433b8023844613cc017400f8016086c358800d0002002c10b800f0d9a110435285510023088c34b400f8e0a1cb44a786f507de088c397843d0aa1003610f80010c46087c30a800d043e0014315400d842e087c3dc894f07de18640ee861d0c4a003c2f281370c3d0016006801103ba00142f2401f89c6151c3f540118002004410b86a68023085c0088005001a0f8c1a686a28023085c006821b00220c7c03d4011863e085c10f800d0162003400283e3028a00341a78011003e072c1d64011828a10ec00881cb0b4900461a780010046051421d80110aa1007e10b807900ea009c30181a7045a0594022860480230c7c19b8263142a085c00680050436163c08e807d0022114c268822d0baa15e40b487468023038c10b8031009600cc0b081a6801b001421d80010016085c10d8011001a1c1c37e85e10e0a178c0a2801f0e060c7c50a80e3066e098c01b834f0dfe08b41368709006605a42a284630e16140c25c845304820474025816101e100de0a2803707ee1bb201bc2270dd9007e0a2834d0a822872006c0010d0a0044005821f04361154002800d0e2a051400f803706de014201bc31f0dea088c1fb823f069e14141a2871f0ace) (ReplayFast.packedGroup 5 0xbc341401584ce00b2002c6b112ce1b4422289670122001423a400f802a005c00780310b6d003e00085a1006a01b4038803b028a171c00780330969003e2d6803500de01b400785c113f6169a007c035007201bc036839506de169c01e811b001d00f650d80d7008500ee0e680350b3e01bc03684b1023100d601c8597007200c42ce8441000200d42ca400f872e0cf419c8049127e0e5406a800e807300c410c821f00de01c401c85dd0bb2286427c854f00e601c420285de807300e4039806d00e200ec300819909ae24bc29785d70c0d00ee01c806f00e2082427c854f09b213f401d806d00e20664306403b80e601c4203841f08c500e601c8227139500e62f982250be100d60368071126a0662019c4d9033100c64b385ed088201cc03882850c2500162b3800508b100b6018802d0d5900c6349867d005f11043dd402d92ce1af400283d90d79009606e8024805719dc33681670d31009e0e6867a803b089400e4025887e1522011c441109210ac2f2401d888211942a2856f0b02151c23583590fd5006e22080608027004c233401986460062003c0070039005e00283d8801f01bc007401188a20132006c07305e100161f280050d3600441ee8035000a0fa434c4005801a25bc002400d801a005c023843b0a8a16043e68a7a802f003422a84f714610036008800d07ba00d2006c011001a08b4017400d805a076c22483dd087613dc23187a709d60cac2b0842f02ca0e641dc40098f5e19c2002c009005a002430a80110012115451884830d16001421d83dd0cfe0104165803d0cd6098c01886828013004400683e908760f7413b86990db618943d38579001215bc2bb80d706360c8435f85310a3a0cf4367826305a6044c1af400d801a00bc1f28038801b006c008843b001a118c275856102ca0192006c01b08760f7430b8695143e00340198364800b00ac008802304ea0f741db83a5004a001400b802b0022008c1888044804700ac011822d0021008e015801107ba008c01a802c80470f94002802b060a004421d83dd006a008c2bb857508c613dc3d3851d08fa13ac2b080270cca199c316832d0832065c1764027859a1b1a011c3dd002200ac01a802307ca0014182864f004e1da201ac49113aa00ea013c445087615d423e85770a4e14742b7852f125e0dfc1f283dd14f6119c20c89ff027206bc01386e50bee1d6c0e7807f05d20b441698092804f003426d836502ca10ac13184030f4a0644374402380461034015801107ba1244013402b8022012c4c1802a801300243d3402b809600141f48305087615bc2bb892f0a3a00d434586f90e4600ac3d482e906de))) (q (q (ReplayFast.packedGroup 4 0xc42ac403381da1562018c1cd0cd900263ff8676800f001c0044027800e009a016c0070fbd008e00386908043001c357401d800e186a002c3ef000900661f98004802f253c00240118cee089c007c0070cf5003634080070d5e00bc34a400792ce00160008039000a005c0034005806a00640188011007210fc016846309fa15142c08005087e118c27580dd03de15d42a784b9003a0894114803d09b6009406c81df004610ac01f8401049a003400784ad09aa28d421389fb020615c200ec43f0afa109c26d4005805a00ec11287eb003a119423580f9059e001200cc0110072006410f8033009a012c01784410086058c01640198072011c01780408023086401c82150066110423a895f000200bc02485d0800b0dbc0024001942a035c0008039000f11040ac85d10065000650a800101c6039c18f84e7006e035c003845112ce117c4f5801107ba098c00c83f9044200842d485cb0312168a01bc451063e253c1a382b913d5001e01b831f000e11444f582710fdd005e09b821d12ce005c022404d83ba076c0204017802e0152025c0170eb1012600b82e6808f005c3bb4045802e18aa021c0170dd5010600b874a807b005c304403b802e196a01cc0170d1900d600b86b68067005c34e4031802e1b2a016c0170dc100161b48697000a) (ReplayFast.packedGroup 3 0x8c0ed844d09b600742be82190059001e00080ed002e00bc003800900161a6400280348017000434a80ed07ba15f4211844b001a00a2004c00101da08ec3d54007802e00bc1ee80070d36002c00f802d042e19b2003c001002e001c01786950032001434c802b002a009410f8616800f001c00484770002001c0048227002e0f7434080310d0e0eac00d4031800203b40038009044e005c00289330d110026007855b000f0004004801707ba00c400380328063002400b843f07ba00c4011400d801a1a6a004c0090ced006e4aa8689001b006400a4009843e0004006844108c6006c2758561001100d6499869a8063)) (q (ReplayFast.packedGroup 1 0xc00c801507ba19dc008844d00261a2a002c001002e001c00780ed000a1a243d9867680130004003800f01da009c2b58676800f000407680070042) (ReplayFast.packedGroup 0 0x40038681000a1a1c00b80090cd6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14742 : (runProg 6 (evenMask 217) (s14742,get4 s14742 0) p14742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h54 h55 h56 h63 h64 h75 h76 h80 h84 h90 h91 h94 h103 h107 h108 h110 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s14742 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6855 u55 55),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1447,(R (R (R Z2740 u54 54) u55 55) u61 61),Z4371⟩,⟨⟨Z268,(R Z7172 u55 55),Z268,Z268⟩,Z1761,Z3351,(R (R (R Z5078 u20 20) u84 84) u90 90)⟩,⟨⟨Z621,(R Z7719 u108 108),Z621,Z621⟩,(R u7 Z1992 7),Z3614,(R Z5329 u90 90)⟩,⟨(R (R Z968 u84 84) u91 91),Z2459,Z3882,Z5570⟩⟩,⟨⟨⟨(R u65 Z25 65),Z6889,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u94 (R Z1547 u90 90) 94),(R u57 Z2937 57),(R (R Z4913 u20 20) u84 84)⟩,⟨⟨(R u71 Z327 71),(R Z7298 u80 80),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1827,Z3425,(R (R Z5103 u20 20) u84 84)⟩,⟨⟨(R u94 Z695 94),(R Z7828 u108 108),(R u94 Z695 94),(R u94 Z695 94)⟩,(R u121 Z2115 121),Z3691,(R Z5361 u90 90)⟩,⟨(R u94 Z1113 94),(R u121 Z2535 121),(R (R Z4123 u20 20) u84 84),(R (R Z6333 u80 80) u108 108)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6923,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u62 (R u57 Z2972 57) 62),(R Z4950 u90 90)⟩,⟨⟨(R u71 Z367 71),(R (R Z7430 u80 80) u108 108),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1854,Z3472,(R (R Z5149 u20 20) u84 84)⟩,⟨Z761,(R u107 Z2232 107),Z3760,(R Z5423 u91 91)⟩,⟨(R u71 Z1169 71),Z2613,(R (R Z4151 u20 20) u84 84),Z6768⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z7049 u75 75) u108 108),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u65 Z1704 65),(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z4987 u117 117)⟩,⟨⟨(R Z462 u12 12),Z7581,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1925,Z3548,(R (R (R Z5188 u20 20) u84 84) u117 117)⟩,⟨(R u65 Z854 65),Z2334,Z3854,(R Z5471 u91 91)⟩,⟨(R u57 Z1245 57),Z2668,(R Z4258 u90 90),(R Z6802 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z6865 u108 108),(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1471 u30 30) u61 61),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z4413⟩,⟨⟨Z294,(R (R Z7211 u75 75) u108 108),Z294,Z294⟩,Z1788,Z3357,(R (R (R Z5083 u20 20) u84 84) u90 90)⟩,⟨⟨Z647,(R Z7752 u28 28),Z647,Z647⟩,Z2041,Z3619,(R Z5334 u90 90)⟩,⟨Z1070,(R (R Z2475 u46 46) u64 64),Z3886,Z5615⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6893,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u63 Z1562 63),(R u57 Z2945 57),(R (R (R Z4917 u20 20) u84 84) u117 117)⟩,⟨⟨(R u7 Z335 7),(R Z7316 u108 108),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1831,Z3443,(R (R (R Z5111 u20 20) u84 84) u117 117)⟩,⟨(R u7 Z710 7),Z2136,Z3715,(R Z5375 u90 90)⟩,⟨Z1129,(R u121 Z2548 121),(R (R (R Z4128 u20 20) u84 84) u90 90),Z6717⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6937 u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1659,(R u57 Z3022 57),(R Z4956 u91 91)⟩,⟨⟨(R u1 Z392 1),(R (R Z7457 u80 80) u108 108),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1863,Z3503,(R (R (R Z5153 u20 20) u84 84) u117 117)⟩,⟨(R Z783 u12 12),(R (R u107 (R Z2240 u75 75) 107) u108 108),Z3776,(R (R Z5427 u91 91) u117 117)⟩,⟨Z1177,Z2646,(R (R Z4166 u20 20) u84 84),Z6777⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z7070 u80 80),(R u76 Z178 76),(R u76 Z178 76)⟩,Z1729,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5040⟩,⟨⟨(R Z491 u90 90),(R Z7608 u108 108),(R Z491 u90 90),(R Z491 u90 90)⟩,(R (R Z1948 u46 46) u54 54),Z3568,(R Z5217 u91 91)⟩,⟨(R Z887 u20 20),(R (R Z2345 u110 110) u125 125),Z3861,(R (R Z5499 u91 91) u117 117)⟩,⟨(R (R Z1282 u90 90) u91 91),(R u56 Z2677 56),(R Z4294 u90 90),Z6816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6874 u108 108),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1487,(R (R (R Z2877 u103 103) u117 117) u127 127),Z4582⟩,⟨⟨(R u7 Z306 7),(R (R (R Z7253 u28 28) u75 75) u108 108),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1814 u103 103),Z3382,(R (R (R Z5089 u20 20) u84 84) u91 91)⟩,⟨⟨Z654,(R Z7778 u108 108),Z654,Z654⟩,Z2067,Z3645,(R Z5341 u90 90)⟩,⟨Z1077,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R Z4051 u20 20) u84 84),Z5641⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6897 u108 108),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1602 u91 91) u127 127),(R u121 Z2955 121),(R Z4938 u90 90)⟩,⟨⟨(R u7 Z340 7),Z7346,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1836,Z3452,(R (R Z5119 u20 20) u84 84)⟩,⟨(R u7 Z719 7),(R Z2159 u46 46),Z3733,(R Z5392 u90 90)⟩,⟨(R u7 Z1141 7),(R Z2582 u54 54),(R (R Z4134 u20 20) u84 84),Z6724⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6962,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u1 Z1675 1),(R u121 (R u107 Z3047 107) 121),(R (R Z4962 u91 91) u117 117)⟩,⟨⟨(R u65 Z422 65),(R Z7472 u80 80),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1874,Z3521,(R (R Z5170 u20 20) u84 84)⟩,⟨(R u1 Z823 1),(R (R Z2264 u12 12) u43 43),Z3803,(R Z5435 u91 91)⟩,⟨(R Z1203 u20 20),Z2656,(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z6786 u80 80)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z7109,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1746,Z3322,(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R Z519 u43 43),Z7636,(R Z519 u43 43),(R Z519 u43 43)⟩,Z1954,Z3575,(R (R Z5316 u90 90) u91 91)⟩,⟨(R (R Z914 u84 84) u90 90),(R u63 Z2404 63),Z3874,Z5514⟩,⟨Z1353,Z2695,(R Z4315 u91 91),Z6830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6885,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u126 (R u94 Z1536 94) 126),(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),(R (R Z4907 u20 20) u84 84)⟩,⟨⟨(R u71 Z320 71),(R (R Z7274 u75 75) u108 108),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1822,Z3390,(R (R (R Z5096 u20 20) u84 84) u91 91)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z7799 u108 108),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R (R Z2081 u103 103) u120 120),Z3653,(R Z5346 u90 90)⟩,⟨(R (R Z1100 u30 30) u54 54),Z2507,(R Z4061 u91 91),Z5772⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6913 u75 75) u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1606,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4944 u90 90)⟩,⟨⟨(R u7 Z344 7),(R Z7393 u108 108),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1847,Z3458,(R (R Z5132 u20 20) u84 84)⟩,⟨(R u7 Z725 7),(R (R (R Z2185 u108 108) u110 110) u122 122),Z3741,(R Z5418 u91 91)⟩,⟨(R u71 Z1161 71),(R (R Z2608 u118 118) u122 122),(R (R Z4140 u20 20) u84 84),(R Z6753 u75 75)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6988 u108 108),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u65 Z1694 65),(R (R Z3093 u28 28) u64 64),(R Z4975 u117 117)⟩,⟨⟨Z446,Z7515,Z446,Z446⟩,(R Z1919 u103 103),Z3531,(R (R Z5178 u20 20) u84 84)⟩,⟨(R u65 Z847 65),Z2310,Z3829,(R Z5441 u91 91)⟩,⟨Z1235,Z2663,Z4199,Z6795⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z7142,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1755,Z3328,(R (R (R Z5074 u20 20) u84 84) u90 90)⟩,⟨⟨Z599,Z7698,Z599,Z599⟩,(R u7 Z1981 7),Z3594,(R (R Z5321 u90 90) u91 91)⟩,⟨(R Z942 u20 20),(R u107 Z2434 107),Z3878,Z5530⟩,⟨(R Z1363 u28 28),(R (R Z2715 u84 84) u120 120),(R Z4346 u91 91),(R Z6835 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6856,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1461,(R (R (R Z2741 u54 54) u55 55) u61 61),Z4376⟩,⟨⟨Z269,(R Z7179 u75 75),Z269,Z269⟩,Z1765,Z3352,(R (R (R Z5080 u20 20) u84 84) u90 90)⟩,⟨⟨Z625,(R Z7728 u108 108),Z625,Z625⟩,(R u7 Z1995 7),Z3615,(R Z5330 u90 90)⟩,⟨Z1023,Z2461,Z3883,Z5579⟩⟩,⟨⟨⟨(R u65 Z26 65),Z6890,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1554,(R u57 Z2939 57),(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R u71 Z328 71),(R (R Z7303 u80 80) u108 108),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1828,Z3427,(R (R Z5105 u20 20) u84 84)⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z7829 u55 55) u108 108),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,(R u121 Z2117 121),Z3708,(R Z5367 u90 90)⟩,⟨(R u94 Z1116 94),(R u121 Z2541 121),(R (R Z4124 u20 20) u84 84),Z6713⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6926,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u94 Z1633 94),Z3018,(R Z4952 u91 91)⟩,⟨⟨(R u71 Z370 71),(R Z7437 u80 80),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1856,Z3489,(R (R Z5150 u20 20) u84 84)⟩,⟨Z772,(R (R u107 (R Z2237 u75 75) 107) u108 108),Z3762,(R Z5424 u91 91)⟩,⟨(R u71 Z1171 71),Z2623,(R (R Z4160 u20 20) u84 84),Z6770⟩⟩,⟨⟨⟨(R Z163 u12 12),Z7056,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1712,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z4989⟩,⟨⟨(R u76 Z470 76),(R Z7584 u108 108),(R u76 Z470 76),(R u76 Z470 76)⟩,Z1928,Z3563,(R Z5202 u90 90)⟩,⟨(R u65 Z856 65),Z2336,Z3858,(R Z5486 u91 91)⟩,⟨(R u57 Z1248 57),Z2669,(R Z4260 u90 90),Z6806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z6867,(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R Z1472 u30 30) u61 61),(R (R (R Z2874 u103 103) u117 117) u120 120),(R Z4454 u117 117)⟩,⟨⟨Z295,(R (R Z7223 u75 75) u108 108),Z295,Z295⟩,(R Z1789 u43 43),Z3372,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117)⟩,⟨⟨Z649,(R (R Z7764 u28 28) u108 108),Z649,Z649⟩,(R u56 Z2044 56),Z3620,(R Z5335 u90 90)⟩,⟨(R Z1072 u117 117),(R (R Z2477 u46 46) u64 64),(R (R Z3903 u20 20) u84 84),Z5630⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6894,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u63 Z1566 63),(R u57 Z2946 57),(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R u7 Z336 7),Z7323,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1832,Z3445,(R (R Z5113 u20 20) u84 84)⟩,⟨(R u7 Z713 7),Z2140,Z3727,(R Z5380 u90 90)⟩,⟨(R u7 Z1132 7),Z2560,(R (R (R Z4130 u20 20) u84 84) u91 91),Z6719⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6942 u80 80) u108 108),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u1 Z1663 1),(R u63 (R u57 Z3029 57) 63),(R Z4958 u91 91)⟩,⟨⟨(R u1 Z398 1),(R Z7461 u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1865 u108 108),Z3505,(R (R Z5155 u20 20) u84 84)⟩,⟨Z811,Z2253,Z3778,(R Z5429 u91 91)⟩,⟨Z1182,Z2647,(R (R Z4168 u20 20) u84 84),(R Z6779 u80 80)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z7073 u80 80),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1735,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R (R Z5057 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z514 u12 12),(R Z7614 u108 108),(R Z514 u12 12),(R Z514 u12 12)⟩,(R (R Z1949 u46 46) u54 54),Z3570,Z5245⟩,⟨(R Z888 u20 20),(R (R Z2346 u110 110) u125 125),Z3866,Z5509⟩,⟨(R (R Z1310 u28 28) u30 30),(R u56 Z2678 56),(R Z4306 u90 90),Z6818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6877 u55 55),(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1499 u125 125),(R u56 Z2897 56),(R Z4715 u117 117)⟩,⟨⟨(R u7 Z317 7),(R (R Z7261 u75 75) u108 108),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1818,Z3385,(R (R (R Z5090 u20 20) u84 84) u91 91)⟩,⟨⟨Z657,Z7780,Z657,Z657⟩,Z2071,Z3647,(R Z5342 u90 90)⟩,⟨Z1079,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R Z4052 u20 20) u84 84),Z5645⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6898,(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1603 u127 127),(R u121 Z2956 121),(R Z4939 u90 90)⟩,⟨⟨(R u7 Z341 7),(R Z7349 u108 108),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1838,Z3454,(R (R Z5120 u20 20) u84 84)⟩,⟨(R u7 Z720 7),(R Z2161 u46 46),Z3735,(R Z5395 u90 90)⟩,⟨(R u7 Z1143 7),(R Z2586 u54 54),(R (R Z4136 u20 20) u84 84),Z6725⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6967 u108 108),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u1 Z1678 1),(R u121 (R u107 Z3058 107) 121),(R Z4964 u91 91)⟩,⟨⟨(R u65 Z430 65),(R (R Z7475 u80 80) u108 108),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1879,Z3522,(R (R Z5172 u20 20) u84 84)⟩,⟨(R u65 Z840 65),(R (R Z2265 u12 12) u43 43),Z3806,(R Z5436 u91 91)⟩,⟨(R (R Z1231 u84 84) u120 120),Z2658,(R (R Z4182 u20 20) u84 84),(R (R Z6789 u80 80) u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7114 u108 108),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1749,Z3323,(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R u76 Z586 76),(R Z7639 u108 108),(R u76 Z586 76),(R u76 Z586 76)⟩,Z1963,Z3589,(R (R Z5317 u90 90) u91 91)⟩,⟨Z935,(R u63 Z2415 63),Z3875,Z5515⟩,⟨Z1355,Z2700,(R Z4319 u91 91),Z6831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6886 u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u126 (R u94 Z1541 94) 126),(R (R u56 (R Z2903 u55 55) 56) u64 64),(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R u71 Z321 71),(R Z7276 u75 75),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1823,Z3413,(R (R (R Z5097 u20 20) u84 84) u91 91)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z7802 u55 55),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z2083,Z3675,(R Z5347 u90 90)⟩,⟨Z1103,(R u57 Z2509 57),(R Z4063 u91 91),Z5821⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6918,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1614,(R u62 (R u57 Z2966 57) 62),(R Z4945 u90 90)⟩,⟨⟨(R u71 Z361 71),(R (R Z7407 u80 80) u108 108),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1848,Z3469,(R (R Z5133 u20 20) u84 84)⟩,⟨(R u71 Z745 71),(R (R Z2187 u110 110) u122 122),Z3754,(R Z5419 u91 91)⟩,⟨(R u71 Z1163 71),(R Z2610 u122 122),(R (R Z4142 u20 20) u84 84),(R Z6756 u75 75)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z6997 u28 28) u108 108),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u65 Z1695 65),(R (R Z3094 u28 28) u64 64),Z4977⟩,⟨⟨Z450,(R Z7518 u108 108),Z450,Z450⟩,(R (R Z1920 u103 103) u117 117),Z3545,(R (R (R Z5179 u20 20) u84 84) u117 117)⟩,⟨(R u65 Z849 65),(R (R Z2316 u46 46) u61 61),Z3830,(R Z5454 u91 91)⟩,⟨(R u57 Z1239 57),Z2664,Z4202,Z6798⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7148 u108 108),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1757,Z3333,(R (R (R Z5075 u20 20) u84 84) u90 90)⟩,⟨⟨Z603,Z7705,Z603,Z603⟩,(R u7 Z1984 7),Z3595,(R (R Z5325 u90 90) u91 91)⟩,⟨Z943,(R u107 Z2440 107),Z3879,Z5544⟩,⟨(R Z1364 u28 28),(R (R Z2717 u84 84) u120 120),(R Z4350 u91 91),Z6837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6859 u108 108),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1469 u30 30) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61),Z4400⟩,⟨⟨Z270,(R (R Z7184 u75 75) u108 108),Z270,Z270⟩,Z1771,Z3353,(R (R (R Z5081 u20 20) u84 84) u90 90)⟩,⟨⟨Z641,(R (R Z7744 u28 28) u108 108),Z641,Z641⟩,Z2030,Z3616,(R Z5332 u90 90)⟩,⟨Z1032,Z2463,Z3884,Z5592⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z6891 u28 28),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u63 Z1557 63),(R u57 Z2940 57),(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R u71 Z330 71),Z7308,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1829,Z3428,(R (R Z5107 u20 20) u84 84)⟩,⟨⟨Z705,(R Z7844 u108 108),Z705,Z705⟩,(R u121 (R u107 Z2121 107) 121),Z3710,(R Z5371 u90 90)⟩,⟨(R u94 Z1119 94),(R u121 Z2542 121),(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z6714 u75 75)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6928 u108 108),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1637,(R u63 (R u57 Z3019 57) 63),(R Z4953 u91 91)⟩,⟨⟨Z387,(R (R Z7440 u80 80) u108 108),Z387,Z387⟩,Z1857,Z3498,(R (R Z5151 u20 20) u84 84)⟩,⟨Z774,(R (R u107 (R Z2238 u75 75) 107) u108 108),Z3763,(R Z5425 u91 91)⟩,⟨(R u71 Z1174 71),Z2642,(R (R Z4162 u20 20) u84 84),Z6772⟩⟩,⟨⟨⟨(R Z164 u20 20),Z7059,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1723,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z5007⟩,⟨⟨(R u76 Z479 76),(R Z7601 u108 108),(R u76 Z479 76),(R u76 Z479 76)⟩,Z1931,Z3564,(R Z5212 u91 91)⟩,⟨Z864,(R (R Z2342 u110 110) u125 125),Z3859,(R Z5492 u91 91)⟩,⟨(R u121 Z1279 121),(R u56 Z2671 56),(R Z4266 u90 90),Z6807⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z6870 u108 108),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u94 Z1476 94),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R Z4455 u117 117)⟩,⟨⟨(R u7 Z304 7),(R Z7241 u75 75),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1790 u43 43),Z3373,(R (R (R Z5086 u20 20) u84 84) u90 90)⟩,⟨⟨Z652,Z7769,Z652,Z652⟩,(R u56 Z2047 56),Z3635,(R Z5338 u90 90)⟩,⟨(R Z1075 u117 117),(R (R Z2478 u46 46) u64 64),Z3907,Z5632⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6895,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1600 u91 91),(R u57 Z2947 57),Z4932⟩,⟨⟨(R u7 Z337 7),(R Z7328 u108 108),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1833,Z3446,(R (R Z5115 u20 20) u84 84)⟩,⟨(R u7 Z714 7),Z2151,Z3730,(R Z5390 u90 90)⟩,⟨(R u7 Z1135 7),Z2576,(R (R (R Z4131 u20 20) u84 84) u91 91),Z6720⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6955 u108 108),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u1 Z1666 1),(R u63 (R u57 Z3031 57) 63),(R Z4960 u91 91)⟩,⟨⟨(R u65 Z418 65),(R (R Z7464 u80 80) u108 108),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1866 u108 108),Z3506,(R (R Z5165 u20 20) u84 84)⟩,⟨(R u1 Z814 1),Z2254,Z3780,(R Z5432 u91 91)⟩,⟨(R u56 Z1197 56),Z2649,(R (R Z4170 u20 20) u84 84),(R Z6782 u80 80)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z7078 u80 80) u108 108),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1740,Z3318,(R (R (R Z5058 u20 20) u84 84) u91 91)⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z7616,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,(R (R Z1950 u46 46) u54 54),Z3572,(R (R Z5313 u90 90) u91 91)⟩,⟨Z897,(R Z2347 u125 125),Z3868,Z5510⟩,⟨(R (R Z1311 u28 28) u30 30),(R u56 Z2683 56),(R Z4307 u90 90),(R Z6825 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6879 u108 108),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u126 (R u94 Z1530 94) 126),(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),(R (R (R Z4905 u20 20) u84 84) u90 90)⟩,⟨⟨(R u71 Z318 71),(R Z7265 u75 75),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1820,Z3386,(R (R (R Z5092 u20 20) u84 84) u91 91)⟩,⟨⟨Z663,(R Z7783 u108 108),Z663,Z663⟩,(R (R Z2079 u103 103) u120 120),Z3649,(R Z5344 u90 90)⟩,⟨Z1082,(R (R (R (R Z2503 u80 80) u108 108) u110 110) u128 128),Z4055,Z5655⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6899,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1604 u91 91) u127 127),(R u121 Z2957 121),(R Z4940 u90 90)⟩,⟨⟨(R u7 Z342 7),(R (R Z7358 u28 28) u108 108),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1839,Z3455,(R (R (R Z5123 u20 20) u84 84) u117 117)⟩,⟨(R u7 Z722 7),(R Z2162 u46 46),Z3737,(R Z5398 u90 90)⟩,⟨(R u7 Z1146 7),Z2602,(R (R Z4138 u20 20) u84 84),(R Z6727 u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6978 u108 108),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u65 Z1689 65),Z3071,Z4966⟩,⟨⟨(R u65 Z431 65),(R (R Z7484 u80 80) u108 108),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1885,Z3524,(R (R Z5173 u20 20) u84 84)⟩,⟨(R u65 Z843 65),(R (R Z2267 u12 12) u43 43),Z3823,(R Z5437 u91 91)⟩,⟨(R Z1232 u120 120),Z2660,(R (R Z4184 u20 20) u84 84),(R Z6791 u80 80)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7124 u108 108),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1750,Z3325,(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R (R (R u76 (R Z594 u75 75) 76) u80 80) u108 108),(R Z7656 u108 108),(R (R (R u76 (R Z594 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z594 u75 75) 76) u80 80) u108 108)⟩,(R (R Z1971 u110 110) u118 118),Z3591,(R (R Z5319 u90 90) u91 91)⟩,⟨(R Z938 u20 20),(R Z2423 u43 43),Z3876,Z5516⟩,⟨Z1358,Z2706,(R Z4322 u91 91),Z6832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6887,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u126 (R u94 Z1542 94) 126),(R u57 Z2933 57),(R (R Z4909 u20 20) u84 84)⟩,⟨⟨(R u71 Z324 71),(R (R Z7288 u75 75) u108 108),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1825,Z3422,(R (R (R Z5100 u20 20) u84 84) u91 91)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z7823 u108 108),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u57 Z2089 57),Z3677,(R Z5350 u90 90)⟩,⟨(R u94 Z1104 94),(R u57 Z2512 57),Z4071,Z6029⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6920,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u62 (R u57 Z2970 57) 62),(R Z4946 u90 90)⟩,⟨⟨(R u71 Z364 71),(R Z7414 u80 80),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1850,Z3470,(R (R Z5136 u20 20) u84 84)⟩,⟨(R u71 Z746 71),(R (R (R Z2188 u108 108) u110 110) u122 122),Z3756,(R Z5420 u91 91)⟩,⟨(R u71 Z1165 71),(R (R Z2611 u118 118) u122 122),(R (R Z4144 u20 20) u84 84),(R (R Z6760 u75 75) u108 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z7005 u108 108),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u65 Z1698 65),(R (R Z3097 u28 28) u64 64),Z4981⟩,⟨⟨Z459,(R Z7535 u108 108),Z459,Z459⟩,(R (R Z1923 u103 103) u117 117),Z3546,(R (R Z5181 u20 20) u84 84)⟩,⟨(R u65 Z851 65),(R (R Z2318 u46 46) u61 61),Z3833,(R Z5458 u91 91)⟩,⟨(R u57 Z1242 57),Z2666,Z4203,Z6799⟩⟩,⟨⟨⟨Z247,Z7158,Z247,Z247⟩,Z1758,Z3335,(R (R (R Z5076 u20 20) u84 84) u90 90)⟩,⟨⟨Z609,(R Z7708 u108 108),Z609,Z609⟩,(R u7 Z1986 7),Z3596,(R Z5327 u90 90)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z2451 u103 103) u127 127),Z3880,Z5549⟩,⟨(R u76 Z1439 76),(R (R Z2718 u84 84) u120 120),(R Z4362 u91 91),Z6849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6861,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1470 u30 30) u61 61),(R (R Z2744 u54 54) u61 61),(R Z4407 u117 117)⟩,⟨⟨Z272,(R (R (R Z7198 u75 75) u80 80) u108 108),Z272,Z272⟩,(R Z1787 u43 43),Z3355,(R (R (R Z5082 u20 20) u84 84) u90 90)⟩,⟨⟨Z646,(R (R Z7750 u28 28) u108 108),Z646,Z646⟩,Z2035,Z3617,(R Z5333 u90 90)⟩,⟨Z1044,Z2472,Z3885,Z5596⟩⟩,⟨⟨⟨(R u65 Z28 65),Z6892,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u63 Z1560 63),(R u57 Z2941 57),(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z7309,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,Z1830,Z3430,(R (R Z5108 u20 20) u84 84)⟩,⟨⟨(R u7 Z707 7),(R (R Z7851 u55 55) u108 108),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u121 Z2126 121),Z3713,(R Z5374 u90 90)⟩,⟨(R Z1125 u118 118),(R u121 Z2547 121),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z6716 u80 80)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6934 u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u94 Z1643 94),(R u57 Z3020 57),(R Z4955 u91 91)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1860,Z3501,(R (R Z5152 u20 20) u84 84)⟩,⟨(R Z780 u12 12),(R (R u107 (R Z2239 u75 75) 107) u108 108),Z3775,(R Z5426 u91 91)⟩,⟨(R u71 Z1175 71),Z2645,(R (R Z4163 u20 20) u84 84),(R Z6775 u108 108)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z7064 u108 108),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,Z1726,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z5016⟩,⟨⟨(R u76 Z481 76),Z7605,(R u76 Z481 76),(R u76 Z481 76)⟩,Z1937,Z3566,(R Z5216 u91 91)⟩,⟨Z882,(R (R Z2344 u110 110) u125 125),Z3860,(R Z5494 u91 91)⟩,⟨(R u121 Z1280 121),(R u56 Z2672 56),(R Z4290 u90 90),(R Z6814 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6872,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u94 Z1481 94),(R (R (R Z2876 u103 103) u120 120) u127 127),Z4469⟩,⟨⟨(R u7 Z305 7),(R (R Z7244 u75 75) u108 108),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u107 Z1799 107),Z3375,(R (R (R Z5088 u20 20) u84 84) u91 91)⟩,⟨⟨Z653,(R Z7772 u108 108),Z653,Z653⟩,Z2052,Z3642,(R Z5340 u90 90)⟩,⟨Z1076,(R (R Z2480 u46 46) u64 64),(R (R Z4050 u20 20) u84 84),Z5636⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6896,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1601 u91 91) u127 127),(R (R u57 Z2948 57) u61 61),(R (R Z4937 u90 90) u91 91)⟩,⟨⟨(R u7 Z339 7),Z7332,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1834,Z3451,(R (R Z5117 u20 20) u84 84)⟩,⟨(R u7 Z716 7),(R Z2157 u46 46),Z3732,(R Z5391 u90 90)⟩,⟨(R u7 Z1137 7),(R Z2581 u54 54),(R (R (R Z4132 u20 20) u84 84) u91 91),Z6723⟩⟩,⟨⟨⟨Z88,Z6959,Z88,Z88⟩,(R u1 Z1672 1),(R u57 Z3033 57),(R Z4961 u91 91)⟩,⟨⟨(R u65 Z421 65),(R (R Z7470 u80 80) u108 108),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1871,Z3517,(R (R Z5166 u20 20) u84 84)⟩,⟨(R u1 Z817 1),Z2259,Z3801,(R Z5433 u91 91)⟩,⟨(R u56 Z1198 56),Z2651,(R (R Z4172 u20 20) u84 84),(R Z6785 u80 80)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7091 u108 108),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1743,Z3319,(R (R Z5061 u20 20) u84 84)⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z7628 u108 108),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,Z1951,Z3574,(R (R Z5314 u90 90) u91 91)⟩,⟨(R (R Z911 u84 84) u90 90),Z2401,Z3873,Z5511⟩,⟨(R (R Z1314 u28 28) u30 30),Z2694,(R Z4313 u91 91),(R Z6828 u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6884 u75 75),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u126 (R u94 Z1535 94) 126),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R (R (R Z4906 u20 20) u84 84) u91 91)⟩,⟨⟨(R u71 Z319 71),(R (R Z7268 u75 75) u108 108),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1821,Z3388,(R (R (R Z5094 u20 20) u84 84) u91 91)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z7792 u108 108),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R (R Z2080 u103 103) u120 120),Z3651,(R Z5345 u90 90)⟩,⟨Z1088,(R (R (R (R Z2506 u80 80) u108 108) u110 110) u128 128),(R Z4059 u90 90),Z5766⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6900 u55 55),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1605 u91 91) u127 127),(R u121 Z2961 121),(R Z4942 u90 90)⟩,⟨⟨(R u7 Z343 7),(R Z7366 u108 108),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1845,Z3456,(R (R Z5125 u20 20) u84 84)⟩,⟨(R u7 Z723 7),(R (R (R Z2183 u108 108) u110 110) u122 122),Z3739,(R Z5401 u90 90)⟩,⟨(R u71 Z1158 71),(R (R Z2607 u118 118) u122 122),(R (R Z4139 u20 20) u84 84),(R Z6750 u75 75)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6985,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u65 Z1692 65),(R Z3092 u64 64),Z4972⟩,⟨⟨Z440,(R Z7497 u108 108),Z440,Z440⟩,Z1902,Z3527,(R (R (R Z5174 u20 20) u84 84) u117 117)⟩,⟨(R u65 Z845 65),Z2295,Z3827,(R Z5438 u91 91)⟩,⟨(R (R Z1233 u84 84) u120 120),Z2662,Z4198,Z6794⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z7139,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1752,Z3326,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91)⟩,⟨⟨(R (R (R u76 (R Z597 u75 75) 76) u80 80) u108 108),(R Z7669 u108 108),(R (R (R u76 (R Z597 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z597 u75 75) 76) u80 80) u108 108)⟩,(R Z1972 u110 110),Z3593,(R (R Z5320 u90 90) u91 91)⟩,⟨(R Z940 u20 20),(R u107 Z2428 107),Z3877,Z5519⟩,⟨Z1360,(R Z2713 u120 120),(R Z4329 u91 91),Z6833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6888,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u126 (R u94 Z1546 94) 126),(R u57 Z2935 57),(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R u71 Z325 71),(R Z7295 u80 80),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1826,Z3424,(R (R Z5102 u20 20) u84 84)⟩,⟨⟨(R u94 Z684 94),Z7825,(R u94 Z684 94),(R u94 Z684 94)⟩,(R u121 (R u107 Z2112 107) 121),Z3689,(R Z5355 u90 90)⟩,⟨(R u94 Z1110 94),(R u57 Z2518 57),(R (R Z4122 u20 20) u84 84),(R Z6313 u80 80)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6921,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u62 (R u57 Z2971 57) 62),(R Z4947 u90 90)⟩,⟨⟨(R u71 Z366 71),(R (R Z7419 u80 80) u108 108),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1851,Z3471,(R (R Z5142 u20 20) u84 84)⟩,⟨(R u71 Z751 71),(R u107 Z2226 107),Z3759,(R Z5421 u91 91)⟩,⟨(R u71 Z1167 71),(R (R Z2612 u118 118) u122 122),(R (R Z4150 u20 20) u84 84),(R Z6762 u75 75)⟩⟩,⟨⟨⟨Z141,(R Z7023 u108 108),Z141,Z141⟩,(R u65 Z1700 65),(R (R (R Z3118 u108 108) u122 122) u128 128),Z4983⟩,⟨⟨Z460,(R Z7548 u108 108),Z460,Z460⟩,Z1924,Z3547,(R (R (R Z5183 u20 20) u84 84) u117 117)⟩,⟨(R u65 Z853 65),(R (R Z2320 u46 46) u61 61),Z3837,(R Z5465 u91 91)⟩,⟨(R u57 Z1244 57),(R u56 Z2667 56),(R Z4239 u117 117),Z6800⟩⟩,⟨⟨⟨Z267,(R Z7159 u108 108),Z267,Z267⟩,Z1760,Z3341,(R (R (R Z5077 u20 20) u84 84) u90 90)⟩,⟨⟨Z615,(R Z7714 u108 108),Z615,Z615⟩,(R u7 Z1990 7),Z3613,(R Z5328 u90 90)⟩,⟨(R Z966 u84 84),Z2454,Z3881,Z5564⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z2738,Z4370,(R Z6852 u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14742 ok14742)
