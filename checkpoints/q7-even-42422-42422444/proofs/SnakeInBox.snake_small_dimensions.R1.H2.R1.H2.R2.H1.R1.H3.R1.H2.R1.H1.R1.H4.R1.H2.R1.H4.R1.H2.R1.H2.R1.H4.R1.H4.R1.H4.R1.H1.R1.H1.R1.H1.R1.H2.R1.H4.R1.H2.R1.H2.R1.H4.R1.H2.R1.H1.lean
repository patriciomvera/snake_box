import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s38369 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162463) (lf 7674728331454972461094) (lf 57349)) (node (lf 6778298373) (lf 954863182198259752) (lf 6778298373) (lf 6778298373)) (node (lf 100344827939109294114897932) (lf 9371900864724097204300) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 61030211084331) (lf 138004682702958) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1138699) (lf 94568200732683) (lf 1138699) (lf 1138699)) (node (lf 7449468967) (lf 1116992774689718326) (lf 7449468967) (lf 7449468967)) (node (lf 1728659) (lf 9372063005305799114848) (lf 1728659) (lf 1728659)) (node (lf 8523800631) (lf 828752500516749320) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127763) (lf 1008926172627337306) (lf 1812127763) (lf 1812127763)) (node (lf 1548461) (lf 100062672191542) (lf 1548461) (lf 1548461)) (node (lf 123709622395033) (lf 1130485979774369812) (lf 123709622395033) (lf 123709622395033)) (node (lf 3293443) (lf 7453277316283856453644) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 954846689523925016) (lf 1269787) (lf 1269787)) (node (lf 8412670172896167501956) (lf 116555346772032) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 12986944728738600517712) (lf 1130507971080994852) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178801) (lf 828753601236353050) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597573) (lf 3506533) (lf 8781559999676346351658) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 136347495432232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449747535) (lf 9371981929517390020684) (lf 7449747535) (lf 7449747535)) (node (lf 13503516619794991923246) (lf 1103496271471706186) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112711552868493) (lf 9329000488) (lf 112711552868493) (lf 112711552868493)) (node (lf 1369121227842846736) (lf 1026930677746794568) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12544200349672429617172) (lf 1130485978969063432) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16712130777) (lf 972878683709308936) (lf 16712130777) (lf 16712130777))) (node (node (lf 10182981044251920580612) (lf 125351439925259) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1144019320927797406) (lf 9371864823832450269238) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9224371956933029609626) (lf 1103496267847827476) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195149) (lf 7231817312605183361044) (lf 3195149) (lf 3195149))) (node (node (lf 1548437) (lf 8043699234030272217112) (lf 1548437) (lf 1548437)) (node (lf 14027399365) (lf 1144039658134208576) (lf 14027399365) (lf 14027399365)) (node (lf 6778806339) (lf 1103492970520854566) (lf 6778806339) (lf 6778806339)) (node (lf 3440955) (lf 909828290133966874) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 936853188446388286) (lf 2483200005)) (node (lf 1333088032240467976) (lf 1144026463994478632) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 53331750395977) (lf 1026937270387376212) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105521) (lf 5460866824533992112136) (lf 2105521) (lf 2105521))) (node (node (lf 1187979) (lf 1008906381418037302) (lf 1187979) (lf 1187979)) (node (lf 1396180759832092710) (lf 1035944474071318612) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 1777815) (lf 1130514566271811592) (lf 1777815) (lf 1777815)) (node (lf 2007261) (lf 6272559594774731063308) (lf 2007261) (lf 2007261))) (node (node (lf 100615582834835) (lf 918817891967893528) (lf 100615582834835) (lf 100615582834835)) (node (lf 1663171) (lf 9150593966940080570422) (lf 1663171) (lf 1663171)) (node (lf 1843421) (lf 1103492969447112726) (lf 1843421) (lf 1843421)) (node (lf 3162391) (lf 7453340371076686266388) (lf 3162391) (lf 3162391))) (node (node (lf 1564831) (lf 981868288764755992) (lf 1564831) (lf 1564831)) (node (lf 119311039013001) (lf 8265096218100487585864) (lf 119311039013001) (lf 119311039013001)) (node (lf 1603336999258325028) (lf 1103496269324222506) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195205) (lf 828753601907441700) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 3187075) (lf 7674755366246876266558) (lf 1122313)) (node (lf 97318390243469) (lf 1144037459110920232) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432081) (lf 9150612001129799385178) (lf 14027432081) (lf 14027432081)) (node (lf 2023603) (lf 8781316786604770230280) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 981896878281670732) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 125355869159524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769369) (lf 1130496974353940492) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445881521099733975230) (lf 6493947545257412608012) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 119307280507029) (lf 1026915283241828376) (lf 119307280507029) (lf 119307280507029)) (node (lf 125907840311491) (lf 1035937872303685696) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101321423) (lf 138001058578458) (lf 15101321423) (lf 15101321423)) (node (lf 3162407) (lf 828759098526138390) (lf 3162407) (lf 3162407))) (node (node (lf 2885984291) (lf 9372062965723380514840) (lf 2885984291) (lf 2885984291)) (node (lf 981897982156300426) (lf 8486529204579442917448) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040911015) (lf 1130522265537675312) (lf 16040911015) (lf 16040911015)) (node (lf 3260753) (lf 8781623046772594769956) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548869) (lf 3293535) (lf 828759099868315690) (lf 548869)) (node (lf 94569074278532) (lf 1035927976698888232) (lf 94569074278532) (lf 94569074278532)) (node (lf 121509793849485) (lf 981896876067078220) (lf 121509793849485) (lf 121509793849485)) (node (lf 13355938164705535475786) (lf 1103500668712976446) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 614411) (lf 981868287690473479) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 116559775957056) (lf 12819243183) (lf 12819243183)) (node (lf 48933972369429) (lf 1117018059967381604) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130743) (lf 6494001586253917896712) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 1035947770391609434) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956087) (lf 7822320307239519846454) (lf 69823350956087) (lf 69823350956087)) (node (lf 52233044189259) (lf 1103473178103300116) (lf 52233044189259) (lf 52233044189259)) (node (lf 3416479) (lf 855785093665898508) (lf 3416479) (lf 3416479))) (node (node (lf 10671579283) (lf 83569997774872) (lf 10671579283) (lf 10671579283)) (node (lf 1695939) (lf 1026940568519524416) (lf 1695939) (lf 1695939)) (node (lf 15101321433) (lf 1103496268921569316) (lf 15101321433) (lf 15101321433)) (node (lf 3375413) (lf 7969741122048971030554) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335443) (lf 3424615) (lf 999900284157935664) (lf 1335443)) (node (lf 127005875298467) (lf 1008916274136809512) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448523) (lf 8265123246295321624660) (lf 14027448523) (lf 14027448523)) (node (lf 17114718439) (lf 1103503968053215306) (lf 17114718439) (lf 17114718439))) (node (node (lf 7527046280383705464964) (lf 112161729896524) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 1144024268058640456) (lf 11879686289) (lf 11879686289)) (node (lf 119311307415701) (lf 1103473177297993736) (lf 119311307415701) (lf 119311307415701)) (node (lf 16711884985) (lf 7969849198544423469064) (lf 16711884985) (lf 16711884985))) (node (node (lf 14295441557) (lf 126450951569419) (lf 14295441557) (lf 14295441557)) (node (lf 175926223028272) (lf 8486457137089800208438) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510321755) (lf 1130488178931875862) (lf 6510321755) (lf 6510321755)) (node (lf 3326221) (lf 8781343814799604269076) (lf 3326221) (lf 3326221))) (node (node (lf 12684796045) (lf 9150503878454858579992) (lf 12684796045) (lf 12684796045)) (node (lf 14564335817) (lf 136347495776320) (lf 14564335817) (lf 14564335817)) (node (lf 6913024035) (lf 1103500667102363686) (lf 6913024035) (lf 6913024035)) (node (lf 3244351) (lf 1071957876719599642) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000343173) (lf 3424627) (lf 936856486981271620) (lf 10000343173)) (node (lf 10994736874783047434250) (lf 1035944469373550632) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12396576851988690042896) (lf 9150621005030519259220) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974947) (lf 6493884492663606050824) (lf 974947) (lf 974947))) (node (node (lf 1302667) (lf 116557561364544) (lf 1302667) (lf 1302667)) (node (lf 101717107957927) (lf 1008926174841929818) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826967) (lf 1130522262853320712) (lf 1826967) (lf 1826967)) (node (lf 2089087) (lf 7231790286609372577804) (lf 2089087) (lf 2089087))) (node (node (lf 12282159251) (lf 1026904284635398168) (lf 12282159251) (lf 12282159251)) (node (lf 15235375299) (lf 9150611981338590085174) (lf 15235375299) (lf 15235375299)) (node (lf 1826911) (lf 1103500666028621846) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 8191048005539336503318) (lf 3293463) (lf 3293463))) (node (node (lf 14966579355) (lf 8486511163792654336024) (lf 14966579355) (lf 14966579355)) (node (lf 50033081294923) (lf 9150539933640156676168) (lf 50033081294923) (lf 50033081294923)) (node (lf 15369789605) (lf 1130525563669954602) (lf 15369789605) (lf 15369789605)) (node (lf 3424585) (lf 828759099465662500) (lf 3424585) (lf 3424585)))) (node (node (node (lf 40133852274697) (lf 3416479) (lf 7969930293024530235454) (lf 40133852274697)) (node (lf 846773498580123788) (lf 1144040757645852712) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1728595) (lf 9371981937213971415130) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 7231799291609604079624) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 1117004867103031372) (lf 11879456909) (lf 11879456909)) (node (lf 136901614297241) (lf 1117019162968784998) (lf 136901614297241) (lf 136901614297241)) (node (lf 14564368585) (lf 1103489670241091596) (lf 14564368585) (lf 14564368585)) (node (lf 17249067233) (lf 8781343810401557757964) (lf 17249067233) (lf 17249067233))) (node (node (lf 101715094462601) (lf 1144008873553674264) (lf 101715094462601) (lf 101715094462601)) (node (lf 112713432342661) (lf 954875276826345536) (lf 112713432342661) (lf 112713432342661)) (node (lf 140202833862815) (lf 1130514567479771162) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309863) (lf 882806692101259286) (lf 3309863) (lf 3309863))) (node (node (lf 12013838499) (lf 112161729380392) (lf 12013838499) (lf 12013838499)) (node (lf 51132727140427) (lf 1035937872572366920) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040911015) (lf 134702926594110) (lf 16040911015) (lf 16040911015)) (node (lf 3391829) (lf 7453277330577507614758) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286731) (lf 3408225) (lf 972878685991010346) (lf 286731)) (node (lf 1026915284114751620) (lf 109955995140136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 990906280989769924) (lf 8486511192379956658252) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7315742821) (lf 1103492972534120516) (lf 7315742821) (lf 7315742821))) (node (node (lf 1663115) (lf 11543052295) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 126455380754496) (lf 16040452267) (lf 16040452267)) (node (lf 51133264076869) (lf 1144040757645885542) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023655) (lf 828755799051681800) (lf 2023655) (lf 2023655))) (node (node (lf 12013756563) (lf 1144034160575987723) (lf 12013756563) (lf 12013756563)) (node (lf 69823216672799) (lf 9371846809433940754486) (lf 69823216672799) (lf 69823216672799)) (node (lf 12765570287955625001034) (lf 1103478675661520916) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3383707) (lf 972878683977744396) (lf 3383707) (lf 3383707))) (node (node (lf 1269909) (lf 7822320290746845429784) (lf 1269909) (lf 1269909)) (node (lf 1646665) (lf 1144034160575987776) (lf 1646665) (lf 1646665)) (node (lf 15101305041) (lf 1130534359360454692) (lf 15101305041) (lf 15101305041)) (node (lf 3506485) (lf 7453250302382673575962) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1089541) (lf 3441003) (lf 7453367408067613327408) (lf 1089541)) (node (lf 126456052375714) (lf 1117002666804314152) (lf 126456052375714) (lf 126456052375714)) (node (lf 1695947) (lf 9150566961834990714964) (lf 1695947) (lf 1695947)) (node (lf 140203773452495) (lf 1130525566220091472) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 647185) (lf 11543592971) (lf 647185) (lf 647185)) (node (lf 100067571941522) (lf 1026932876770050124) (lf 100067571941522) (lf 100067571941522)) (node (lf 9002984002601856041108) (lf 1130500272620437512) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 893021) (lf 8781559980984648679432) (lf 893021) (lf 893021))) (node (node (lf 1237015) (lf 136347495776267) (lf 1237015) (lf 1237015)) (node (lf 5570601027) (lf 8265123229802647207990) (lf 5570601027) (lf 5570601027)) (node (lf 6510321741) (lf 1130494776001740822) (lf 6510321741) (lf 6510321741)) (node (lf 3260687) (lf 7453250299084138692628) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 8412670144302153367576) (lf 2080595991) (lf 2080595991)) (node (lf 14564270217) (lf 8043699260418551283784) (lf 14564270217) (lf 14564270217)) (node (lf 15504007363) (lf 1130500274902138922) (lf 15504007363) (lf 15504007363)) (node (lf 3375425) (lf 7453367395972985421850) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 936859785516154954) (lf 11074117765)) (node (lf 94569476931722) (lf 1008926169741606952) (lf 94569476931722) (lf 94569476931722)) (node (lf 123709085573325) (lf 9372062998708729348180) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023669) (lf 8781280757807751200776) (lf 2023669) (lf 2023669))) (node (node (lf 1695903) (lf 136347495432203) (lf 1695903) (lf 1695903)) (node (lf 135802505339063) (lf 1117012565899018330) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287332425) (lf 1103463281961631756) (lf 53332287332425) (lf 53332287332425)) (node (lf 1720444884563640382) (lf 8191020978444014092300) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 13745439023113) (lf 1143997876691861528) (lf 13745439023113) (lf 13745439023113)) (node (lf 55530505183301) (lf 9371981917422762115126) (lf 55530505183301) (lf 55530505183301)) (node (lf 69825364451407) (lf 1130534358420930582) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195163) (lf 6272640665065582018582) (lf 3195163) (lf 3195163))) (node (node (lf 1302681) (lf 8486529178191163850776) (lf 1302681) (lf 1302681)) (node (lf 99740291179273090748661770) (lf 981894677043822664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892455) (lf 1103486374122078256) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 936849888569327652) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79791760533807327459983364) (lf 3539325) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719403) (lf 900819992575541302) (lf 3288719403) (lf 3288719403)) (node (lf 6107586627) (lf 8486529217773582450784) (lf 6107586627) (lf 6107586627)) (node (lf 2040053) (lf 8781325793804024987656) (lf 2040053) (lf 2040053))) (node (node (lf 14026940553) (lf 1026937269984591883) (lf 14026940553) (lf 14026940553)) (node (lf 136351858475160) (lf 1144050656337707128) (lf 136351858475160) (lf 136351858475160)) (node (lf 16711950553) (lf 1130517865075179532) (lf 16711950553) (lf 16711950553)) (node (lf 3162371) (lf 828753600296828940) (lf 3162371) (lf 3162371))) (node (node (lf 14563877013) (lf 7822239225953552613400) (lf 14563877013) (lf 14563877013)) (node (lf 117111747289221) (lf 1035940071326974016) (lf 117111747289221) (lf 117111747289221)) (node (lf 140202699612367) (lf 1130534358689366042) (lf 140202699612367) (lf 140202699612367)) (node (lf 3457321) (lf 7453340372176197894166) (lf 3457321) (lf 3457321))) (node (node (lf 15235080355) (lf 125355869110312) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 1144024264971468872) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040039) (lf 138002266783818) (lf 2040039) (lf 2040039)) (node (lf 3539285) (lf 936849888703545382) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 7453367404769078444074) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 123151745286184) (lf 30239724216359) (lf 30239724216359)) (node (lf 990906280989720716) (lf 9150611993433217990732) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69826438324327) (lf 1130522266879852612) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9887797105876965343236) (lf 109960491499560) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959783715651750) (lf 918844286689706056) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544200349672429731908) (lf 1130480481410842632) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 206716307161176) (lf 855785093397463048) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1677893651) (lf 123152416636939) (lf 1677893651) (lf 1677893651)) (node (lf 105015575691422) (lf 8412634131997808754742) (lf 105015575691422) (lf 105015575691422)) (node (lf 122610245066955) (lf 1103486372243030036) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260681) (lf 7453160227091591118868) (lf 3260681) (lf 3260681))) (node (node (lf 10403094669) (lf 900803495471939608) (lf 10403094669) (lf 10403094669)) (node (lf 48933703852041) (lf 1144037459110920256) (lf 48933703852041) (lf 48933703852041)) (node (lf 9445746397716005191888) (lf 134702523793446) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3424567) (lf 7674638252865355120666) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3211631) (lf 8781560002974881234992) (lf 4630585349)) (node (lf 22542605918217) (lf 1008918473160097832) (lf 22542605918217) (lf 22542605918217)) (node (lf 1958095) (lf 1008922871877861460) (lf 1958095) (lf 1958095)) (node (lf 1958097) (lf 1130525566756962392) (lf 1958097) (lf 1958097))) (node (node (lf 385055) (lf 139649520484363) (lf 385055) (lf 385055)) (node (lf 20669825044) (lf 1144026467081896012) (lf 20669825044) (lf 20669825044)) (node (lf 1777875) (lf 1130507969201946632) (lf 1777875) (lf 1777875)) (node (lf 2056381) (lf 5534689831825006821388) (lf 2056381) (lf 2056381))) (node (node (lf 10256524826167014998022) (lf 94568200863768) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1614019) (lf 9371927874227233570870) (lf 1614019) (lf 1614019)) (node (lf 14832853197) (lf 134702523662358) (lf 14832853197) (lf 14832853197)) (node (lf 3195157) (lf 882806691967041556) (lf 3195157) (lf 3195157))) (node (node (lf 6375596055) (lf 9371900836136794882072) (lf 6375596055) (lf 6375596055)) (node (lf 14564270277) (lf 918844282260521032) (lf 14564270277) (lf 14564270277)) (node (lf 59930162520101) (lf 1103489672254357546) (lf 59930162520101) (lf 59930162520101)) (node (lf 3522881) (lf 8191264180520473935898) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 999913478834339920) (lf 13221798021)) (node (lf 97318390292621) (lf 1144034160575987752) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432137) (lf 9150593986731289870426) (lf 14027432137) (lf 14027432137)) (node (lf 2007219) (lf 6493920521460625080328) (lf 2007219) (lf 2007219))) (node (node (lf 1140957193) (lf 1117002668079775816) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841239) (lf 123156845903968) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972287513) (lf 1130488178260787212) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304358756543) (lf 6493929530858903093260) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1261056275853246472) (lf 918828892184739864) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 97926681079912863791333380) (lf 954873077803057216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12913288357932668928030) (lf 1103475377529241626) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178789) (lf 8781397859094644441110) (lf 3178789) (lf 3178789))) (node (node (lf 1843345) (lf 9150620972045170425880) (lf 1843345) (lf 1843345)) (node (lf 120410416455883) (lf 8486511190180933402696) (lf 120410416455883) (lf 120410416455883)) (node (lf 1612353544697692198) (lf 1130514568956166192) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3457357) (lf 7453340379872779288612) (lf 3457357) (lf 3457357)))) (node (node (node (lf 900803498022609028) (lf 3441023) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3154468903) (lf 1008906383632629814) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 1035951066711900256) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 7231817306008113594376) (lf 8523817079) (lf 8523817079))) (node (node (lf 1204243) (lf 116557561544788) (lf 1204243) (lf 1204243)) (node (lf 21072691242) (lf 981884780365217846) (lf 21072691242) (lf 21072691242)) (node (lf 16711884953) (lf 1130525561656688652) (lf 16711884953) (lf 16711884953)) (node (lf 3227907) (lf 8781397853597086302220) (lf 3227907) (lf 3227907))) (node (node (lf 12416393353) (lf 819738702179123224) (lf 12416393353) (lf 12416393353)) (node (lf 7822338331541218279556) (lf 981901273039798336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9371954918371161129118) (lf 1103478676735262756) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244331) (lf 8781623039076013375510) (lf 3244331) (lf 3244331))) (node (node (lf 1351717) (lf 139649520484392) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 8412670172889455689804) (lf 44535388872717) (lf 44535388872717)) (node (lf 1876169) (lf 138003206307928) (lf 1876169) (lf 1876169)) (node (lf 3440987) (lf 7231979452087373643814) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 90117) (lf 3211615) (lf 7674755353052736733222) (lf 90117)) (node (lf 10773348921001831055364) (lf 981884780365135912) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912724082885) (lf 8265123241897275113548) (lf 114912724082885) (lf 114912724082885)) (node (lf 59930564976683) (lf 1103492972131467326) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 106507) (lf 94568201674776) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 1144014372453990454) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 1035953265735155812) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 7010501413119470108680) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 1026940568519524363) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 1116992771199598646) (lf 1564735) (lf 1564735)) (node (lf 136904298930329) (lf 1103466581033435156) (lf 136904298930329) (lf 136904298930329)) (node (lf 3318163) (lf 7674638245168773726220) (lf 3318163) (lf 3318163))) (node (node (lf 6107160603) (lf 981868287690801176) (lf 6107160603) (lf 6107160603)) (node (lf 1646787) (lf 1117009263874179136) (lf 1646787) (lf 1646787)) (node (lf 1585320401457348696) (lf 1103489671851704356) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211569) (lf 7231871359099246788634) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 3539301) (lf 855785096081817648) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 139646432968744) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6375989323) (lf 1117004865827848268) (lf 6375989323) (lf 6375989323)) (node (lf 13503584176538449985582) (lf 1130517869235929162) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 11610988677) (lf 136348770959400) (lf 11610988677) (lf 11610988677)) (node (lf 1369129474381430800) (lf 1035937877001551944) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 117112149942421) (lf 1130488177992351752) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018073) (lf 999900281473581064) (lf 17249018073) (lf 17249018073))) (node (node (lf 10268876947) (lf 1117018059967332363) (lf 10268876947) (lf 10268876947)) (node (lf 1144019320927797406) (lf 8043735279319965663286) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9224362949183415074970) (lf 1130517865612050452) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244301) (lf 7453178241490100633620) (lf 3244301) (lf 3244301))) (node (node (lf 1810581) (lf 8412634115505134338072) (lf 1810581) (lf 1810581)) (node (lf 14564270277) (lf 126450951569472) (lf 14564270277) (lf 14564270277)) (node (lf 6778806307) (lf 1130514568285077542) (lf 6778806307) (lf 6778806307)) (node (lf 3473723) (lf 936849887898239002) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 972881985465417790) (lf 4630683653)) (node (lf 1400875) (lf 981901273039798312) (lf 1400875) (lf 1400875)) (node (lf 44535388905489) (lf 9150611997831264501844) (lf 44535388905489) (lf 44535388905489)) (node (lf 1712305) (lf 5534653800828964536328) (lf 1712305) (lf 1712305))) (node (node (lf 1302673) (lf 1116992772475125814) (lf 1302673) (lf 1302673)) (node (lf 1396180759832092694) (lf 116559776137300) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 1827027) (lf 1103496267042521096) (lf 1827027) (lf 1827027)) (node (lf 2007229) (lf 6493920523659648335884) (lf 2007229) (lf 2007229))) (node (node (lf 10268893331) (lf 954846689523728408) (lf 10268893331) (lf 10268893331)) (node (lf 1728707) (lf 9371954895824997842998) (lf 1728707) (lf 1728707)) (node (lf 14832804045) (lf 1130514567211335702) (lf 14832804045) (lf 14832804045)) (node (lf 3211543) (lf 7674755343157132083220) (lf 3211543) (lf 3211543))) (node (node (lf 1826975) (lf 9150566928849641881624) (lf 1826975) (lf 1826975)) (node (lf 14027399305) (lf 8412670170690432434248) (lf 14027399305) (lf 14027399305)) (node (lf 13134568224772871192612) (lf 1130517867088445482) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3227973) (lf 7453232293481722200100) (lf 3227973) (lf 3227973)))) (node (node (node (lf 22541666164741) (lf 3219847) (lf 7969903271426765963326) (lf 22541666164741)) (node (lf 103915460010125) (lf 1035953265466703912) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206729) (lf 9371972930014716657754) (lf 15101206729) (lf 15101206729)) (node (lf 2056419) (lf 5682272789415183171592) (lf 2056419) (lf 2056419))) (node (node (lf 5436219409) (lf 1035940071326973963) (lf 5436219409) (lf 5436219409)) (node (lf 9076626847213796245654) (lf 1117018063457157220) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426767385) (lf 1130500272888872972) (lf 66526426767385) (lf 66526426767385)) (node (lf 9408965512754617893054) (lf 7010456379322219577356) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10268893321) (lf 1035922482496585752) (lf 10268893321) (lf 10268893321)) (node (lf 125908377182403) (lf 109958276907072) (lf 125908377182403) (lf 125908377182403)) (node (lf 17114603743) (lf 1130507970409906202) (lf 17114603743) (lf 17114603743)) (node (lf 3211559) (lf 7453277321781414592534) (lf 3211559) (lf 3211559))) (node (node (lf 2886000675) (lf 100067101294632) (lf 2886000675) (lf 2886000675)) (node (lf 981897982089117834) (lf 1026930673317609544) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023655) (lf 1130525564072607792) (lf 2023655) (lf 2023655)) (node (lf 3342673) (lf 828755801064947750) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286727) (lf 3318163) (lf 7453277332776530870314) (lf 286727)) (node (lf 125355869642914) (lf 100062672109608) (lf 125355869642914) (lf 125355869642914)) (node (lf 121510062301381) (lf 9150566957436944203852) (lf 121510062301381) (lf 121510062301381)) (node (lf 13355938164705535475754) (lf 1130522266477199422) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1155211) (lf 981868290979348504) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 119858310889536) (lf 16040468655) (lf 16040468655)) (node (lf 51132995625029) (lf 1144039658134257764) (lf 51132995625029) (lf 51132995625029)) (node (lf 17114783975) (lf 828753600028393480) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403111059) (lf 119856096428122) (lf 10403111059) (lf 10403111059)) (node (lf 4228309039) (lf 8265042165009354391606) (lf 4228309039) (lf 4228309039)) (node (lf 52233044189211) (lf 1130494775867523092) (lf 52233044189211) (lf 52233044189211)) (node (lf 3449251) (lf 882806691430170636) (lf 3449251) (lf 3449251))) (node (node (lf 14698143899) (lf 1116976278525181976) (lf 14698143899) (lf 14698143899)) (node (lf 1892547) (lf 1035947767908483136) (lf 1892547) (lf 1892547)) (node (lf 15101321425) (lf 1103500666968145956) (lf 15101321425) (lf 15101321425)) (node (lf 3391797) (lf 8781397861293667696666) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3539303) (lf 1071957878195994672) (lf 1597587)) (node (lf 127005875364007) (lf 1026930672914726952) (lf 127005875364007) (lf 127005875364007)) (node (lf 1712335) (lf 8412697198885266473044) (lf 1712335) (lf 1712335)) (node (lf 16040911023) (lf 1130525565817438282) (lf 16040911023) (lf 16040911023))) (node (node (lf 139271) (lf 116559775957003) (lf 139271) (lf 139271)) (node (lf 97318457409680) (lf 954875282731991116) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510330671253) (lf 1130494775062216712) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445854497302812229816) (lf 7674755336560062316552) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 117108257235077) (lf 1117019159478976523) (lf 117108257235077) (lf 117108257235077)) (node (lf 21475369008) (lf 954863183674900534) (lf 21475369008) (lf 21475369008)) (node (lf 6241869909) (lf 1103472078725873686) (lf 6241869909) (lf 6241869909)) (node (lf 3162383) (lf 828752501322055700) (lf 3162383) (lf 3162383))) (node (node (lf 14832279693) (lf 9371864807339775852568) (lf 14832279693) (lf 14832279693)) (node (lf 1712329) (lf 139646433312832) (lf 1712329) (lf 1712329)) (node (lf 15504023779) (lf 1130522264866586662) (lf 15504023779) (lf 15504023779)) (node (lf 3277119) (lf 7453340374375221149722) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074084997) (lf 3473779) (lf 972885284000301124) (lf 11074084997)) (node (lf 783720904639398026) (lf 116555346772008) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12396644407632502292496) (lf 9371981933915436531796) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974931) (lf 828739306377019400) (lf 974931) (lf 974931))) (node (node (lf 1433739) (lf 123151745286155) (lf 1433739) (lf 1433739)) (node (lf 101717107957911) (lf 1026940573351444570) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023575) (lf 1130525561388253192) (lf 2023575) (lf 2023575)) (node (lf 69826975227999) (lf 7453151215494289850380) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12282224791) (lf 1035911484024356888) (lf 12282224791) (lf 12282224791)) (node (lf 1613893) (lf 9371972910223507357750) (lf 1613893) (lf 1613893)) (node (lf 53332690034767) (lf 1130522263792844822) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326231) (lf 8781343815899115896854) (lf 3326231) (lf 3326231))) (node (node (lf 12819095703) (lf 1008889886529028120) (lf 12819095703) (lf 12819095703)) (node (lf 58829979623499) (lf 9371900862525073948744) (lf 58829979623499) (lf 58829979623499)) (node (lf 125909316706469) (lf 1130534359763107882) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457353) (lf 7453277329477995986980) (lf 3457353) (lf 3457353)))) (node (node (node (lf 40134926016521) (lf 3441021) (lf 8781587032269226901566) (lf 40134926016521)) (node (lf 846771849111306380) (lf 136347495776296) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6107603027) (lf 1117012562409242714) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 7453160220494521352200) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 1144026463994478603) (lf 14026940557) (lf 14026940557)) (node (lf 12416630936) (lf 1144040760733057126) (lf 12416630936) (lf 12416630936)) (node (lf 16711885013) (lf 1103492968776024076) (lf 16711885013) (lf 16711885013)) (node (lf 2105593) (lf 6493992581253686394892) (lf 2105593) (lf 2105593))) (node (node (lf 119309428007063) (lf 819738699360550936) (lf 119309428007063) (lf 119309428007063)) (node (lf 125908377215173) (lf 981896874993221696) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967070927) (lf 1130517866014703642) (lf 14967070927) (lf 14967070927)) (node (lf 3326247) (lf 909828289865531414) (lf 3326247) (lf 3326247))) (node (node (lf 15235063971) (lf 116559775957032) (lf 15235063971) (lf 15235063971)) (node (lf 59928820162635) (lf 9150620998433449492552) (lf 59928820162635) (lf 59928820162635)) (node (lf 1892581) (lf 138001461477438) (lf 1892581) (lf 1892581)) (node (lf 3424597) (lf 855785095410728998) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286739) (lf 3440993) (lf 999900283755282474) (lf 286739)) (node (lf 125355869642884) (lf 112155286831144) (lf 125355869642884) (lf 125355869642884)) (node (lf 936861435992506508) (lf 1008918473831350348) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315742797) (lf 1130514570298343492) (lf 7315742797) (lf 7315742797))) (node (node (lf 1155085) (lf 11543052299) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 11543593024) (lf 12819226791) (lf 12819226791)) (node (lf 51133264076821) (lf 9372063008604333998182) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781943) (lf 7453250292487068925960) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 1144034161448697946) (lf 14161240211) (lf 14161240211)) (node (lf 96114251527134608588390430) (lf 7822338321638029361206) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12765570287955624935450) (lf 1130500273425743892) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3178761) (lf 7453340366678639755276) (lf 3178761) (lf 3178761))) (node (node (lf 1269901) (lf 8265042148516679974936) (lf 1269901) (lf 1269901)) (node (lf 48933703852101) (lf 1026943867054456896) (lf 48933703852101) (lf 48933703852101)) (node (lf 15101272273) (lf 1130496976098770982) (lf 15101272273) (lf 15101272273)) (node (lf 3522869) (lf 7674611231267590848538) (lf 3522869) (lf 3522869)))) (node (node (node (lf 872488965) (lf 3457387) (lf 7674755358550294872112) (lf 872488965)) (node (lf 126456052433063) (lf 1144024264971190312) (lf 126456052433063) (lf 126456052433063)) (node (lf 14966972619) (lf 9371927890719907987540) (lf 14966972619) (lf 14966972619)) (node (lf 140203773452463) (lf 1103512764549021776) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 253963) (lf 11543863402) (lf 253963) (lf 253963)) (node (lf 2523172) (lf 1035940076024807500) (lf 2523172) (lf 2523172)) (node (lf 9003002017000365523092) (lf 134702523547656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 25502253148) (lf 7969930263337716285448) (lf 25502253148) (lf 25502253148))) (node (node (lf 30238650343447) (lf 136348770959466) (lf 30238650343447) (lf 30238650343447)) (node (lf 5570650179) (lf 8412697182392592056374) (lf 5570650179) (lf 5570650179)) (node (lf 6241820749) (lf 1130496975025029142) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 828759098391920660) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 8486457120597125791768) (lf 4228112411) (lf 4228112411)) (node (lf 1646729) (lf 8265060189303468556360) (lf 1646729) (lf 1646729)) (node (lf 15504007331) (lf 134702523826218) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 8781532969282489057306) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 972888582535184458) (lf 13221601413)) (node (lf 95668988559498) (lf 1026940568519524392) (lf 95668988559498) (lf 95668988559498)) (node (lf 14027448525) (lf 8412724223781565628506) (lf 14027448525) (lf 14027448525)) (node (lf 2056437) (lf 5534689829625983565832) (lf 2056437) (lf 2056437))) (node (node (lf 1695919) (lf 136348770959424) (lf 1695919) (lf 1695919)) (node (lf 101717107859607) (lf 1144034163663290458) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769429) (lf 1130484879725854732) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884563509310) (lf 8781316788803793485836) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 48929945346069) (lf 819749700382408728) (lf 48929945346069) (lf 48929945346069)) (node (lf 55531042054213) (lf 1116992771199942710) (lf 55531042054213) (lf 55531042054213)) (node (lf 69825364451359) (lf 1103472078994309146) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244315) (lf 6494001593950499291158) (lf 3244315) (lf 3244315))) (node (node (lf 1843359) (lf 1026904285038542872) (lf 1843359) (lf 1843359)) (node (lf 99740291233317385855918090) (lf 9150566955237920948296) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61029808365607) (lf 1130507971886301232) (lf 61029808365607) (lf 61029808365607)) (node (lf 3244363) (lf 972878685588357156) (lf 3244363) (lf 3244363)))) (node (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719399) (lf 918834391085056054) (lf 3288719399) (lf 3288719399)) (node (lf 12470404363979179180050) (lf 1026943867457142880) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2007269) (lf 6125012661583527231496) (lf 2007269) (lf 2007269))) (node (node (lf 1450129) (lf 1026937272601968724) (lf 1450129) (lf 1450129)) (node (lf 136351858475160) (lf 900819985864589366) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101272217) (lf 1103500665357533196) (lf 15101272217) (lf 15101272217)) (node (lf 3187075) (lf 7453232280287582666764) (lf 3187075) (lf 3187075))) (node (node (lf 101715094446217) (lf 8043600154838469885976) (lf 101715094446217) (lf 101715094446217)) (node (lf 125907840311429) (lf 112157300195392) (lf 125907840311429) (lf 125907840311429)) (node (lf 140202699612319) (lf 1103473179177041956) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522857) (lf 7969849206241004863510) (lf 3522857) (lf 3522857))) (node (node (lf 12013887651) (lf 126455380754472) (lf 12013887651) (lf 12013887651)) (node (lf 59928551710733) (lf 9372062992111659581512) (lf 59928551710733) (lf 59928551710733)) (node (lf 1892553) (lf 134704134553680) (lf 1892553) (lf 1892553)) (node (lf 3277145) (lf 972878685722574886) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 7674755355251759988778) (lf 1138821)) (node (lf 56628540153895) (lf 125351036977192) (lf 56628540153895) (lf 56628540153895)) (node (lf 1695823) (lf 9371972922318135263308) (lf 1695823) (lf 1695823)) (node (lf 69826438324303) (lf 1103503967650562116) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1207006482449645572) (lf 125351036780551) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1450033) (lf 954873083708735560) (lf 1450033) (lf 1450033)) (node (lf 12544200349672429731860) (lf 1103463281693196296) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 25233924214) (lf 882806691161735176) (lf 25233924214) (lf 25233924214))) (node (node (lf 5704425491) (lf 1117015860944044043) (lf 5704425491) (lf 5704425491)) (node (lf 139650796011694) (lf 8486421108292781178934) (lf 139650796011694) (lf 139650796011694)) (node (lf 122610245001371) (lf 1130507970007253012) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 8781325800401094754324) (lf 3293449) (lf 3293449))) (node (node (lf 12684845197) (lf 9150485864056349065240) (lf 12684845197) (lf 12684845197)) (node (lf 1477229061658452036) (lf 1035953265466703936) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 1859683) (lf 138001058676774) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 7969786158045244817434) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409392645) (lf 3260783) (lf 8781623053369664536624) (lf 1409392645)) (node (lf 26940786663433) (lf 1026932871938015272) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040845519) (lf 9150593983432754987092) (lf 16040845519) (lf 16040845519)) (node (lf 1958065) (lf 1103512765085892696) (lf 1958065) (lf 1958065))) (node (node (lf 647199) (lf 100059853537291) (lf 647199) (lf 647199)) (node (lf 1499191) (lf 981901278542774356) (lf 1499191) (lf 1499191)) (node (lf 1827033) (lf 1103489669972656136) (lf 1827033) (lf 1827033)) (node (lf 2105589) (lf 5682263784414951669772) (lf 2105589) (lf 2105589))) (node (node (lf 10256632912558071889926) (lf 819738698689347608) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 13624713411) (lf 8412724203990356328502) (lf 13624713411) (lf 13624713411)) (node (lf 1810651) (lf 138001058545686) (lf 1810651) (lf 1810651)) (node (lf 3227925) (lf 909828289731313684) (lf 3227925) (lf 3227925))) (node (node (lf 6375858207) (lf 8265123213309972791320) (lf 6375858207) (lf 6375858207)) (node (lf 119310502109321) (lf 9150503904843137646664) (lf 119310502109321) (lf 119310502109321)) (node (lf 59930162274341) (lf 1130511270018580522) (lf 59930162274341) (lf 59930162274341)) (node (lf 3547567) (lf 8781559990880253329434) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3473785) (lf 1071971072872398928) (lf 73735)) (node (lf 103915460059301) (lf 1035951066443415592) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724066449) (lf 9371954915616207143002) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056439) (lf 828743704423596040) (lf 2056439) (lf 2056439))) (node (node (lf 3288473613) (lf 954875276826345483) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322647) (lf 1117015864433901664) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865689) (lf 1103472078054785036) (lf 66526426865689) (lf 66526426865689)) (node (lf 140203773386943) (lf 7453160222693544607756) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10268893333) (lf 954857689203769368) (lf 10268893333) (lf 10268893333)) (node (lf 97926681115943860034904068) (lf 981894675969933376) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 12913288357382577569822) (lf 1130496975293464602) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195173) (lf 6494019608349008805910) (lf 3195173) (lf 3195173))) (node (node (lf 123155906756752) (lf 9371981900930087698456) (lf 123155906756752) (lf 123155906756752)) (node (lf 120410282221763) (lf 1008916274808094792) (lf 120410282221763) (lf 120410282221763)) (node (lf 1892579) (lf 1103496269726875696) (lf 1892579) (lf 1892579)) (node (lf 3178833) (lf 7969849213937586257956) (lf 3178833) (lf 3178833)))) (node (node (node (lf 109960827576452) (lf 3506559) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228243499) (lf 1026920782142144566) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 9150621011627589025888) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 7453178234893030866952) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 1117009263874179083) (lf 1543675923) (lf 1543675923)) (node (lf 21072691226) (lf 1008906378532094006) (lf 21072691226) (lf 21072691226)) (node (lf 123709622493385) (lf 1103512759985618956) (lf 123709622493385) (lf 123709622493385)) (node (lf 3252619) (lf 6494019602851450667020) (lf 3252619) (lf 3252619))) (node (node (lf 14563877001) (lf 9150404799263056248856) (lf 14563877001) (lf 14563877001)) (node (lf 8412634141899923931268) (lf 1008922871206674496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 1130500274499485732) (lf 1843297) (lf 1843297)) (node (lf 3260715) (lf 7453223280784909303834) (lf 3260715) (lf 3260715))) (node (node (lf 2751766563) (lf 100059853537320) (lf 2751766563) (lf 2751766563)) (node (lf 100344827939109294114947140) (lf 8486457149184428113996) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16711983305) (lf 134705074077790) (lf 16711983305) (lf 16711983305)) (node (lf 3473755) (lf 7453340380972290916390) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155653) (lf 3244383) (lf 7969903258232626429990) (lf 155653)) (node (lf 125905692565667) (lf 1008906378532012072) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082829) (lf 8412697194487219961932) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076801067) (lf 1130514569895690302) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 221195) (lf 819738704393715736) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 109962706092096) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 9150621013826612281444) (lf 14698569875) (lf 14698569875)) (node (lf 17114800375) (lf 7231862342004387381256) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403094675) (lf 1026940571136852058) (lf 10403094675) (lf 10403094675)) (node (lf 4362592311) (lf 1144014369366474806) (lf 4362592311) (lf 4362592311)) (node (lf 9150593986187708924056) (lf 1130488178797658132) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3326211) (lf 7969786150348663422988) (lf 3326211) (lf 3326211))) (node (node (lf 6107127827) (lf 1008889885857677336) (lf 6107127827) (lf 6107127827)) (node (lf 1695945) (lf 1144030862041055296) (lf 1695945) (lf 1695945)) (node (lf 1585320401323098192) (lf 1103492970386636836) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244337) (lf 7453232287984164061210) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 3359079) (lf 909828291610361904) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 918844280247222312) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731147) (lf 1144026463994724428) (lf 7449731147) (lf 7449731147)) (node (lf 13503584176538181550126) (lf 1103500669518282826) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 13758472325) (lf 139646432772107) (lf 13758472325) (lf 13758472325)) (node (lf 11215908654132681310224) (lf 109962706370632) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 121510599237829) (lf 1103472077786349576) (lf 121510599237829) (lf 121510599237829)) (node (lf 17249018041) (lf 1071957875511640072) (lf 17249018041) (lf 17249018041))) (node (node (lf 117108257235091) (lf 1117018061242564708) (lf 117108257235091) (lf 117108257235091)) (node (lf 175926223028272) (lf 8265096208204882935862) (lf 175926223028272) (lf 175926223028272)) (node (lf 9224371956382669815962) (lf 1103500665894404116) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260685) (lf 7674539170375017906196) (lf 3260685) (lf 3260685))) (node (node (lf 1548429) (lf 8486421091800106762264) (lf 1548429) (lf 1548429)) (node (lf 1646789) (lf 1117019159478976576) (lf 1646789) (lf 1646789)) (node (lf 7181492323) (lf 1103496269055787046) (lf 7181492323) (lf 7181492323)) (node (lf 3506491) (lf 972878684917268506) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3359091) (lf 999903583229689918) (lf 4630814725)) (node (lf 7181033515) (lf 1008922871206674472) (lf 7181033515) (lf 7181033515)) (node (lf 53331750363153) (lf 9371972926716181774420) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248690353) (lf 5682227753418909384712) (lf 17248690353) (lf 17248690353))) (node (node (lf 1433745) (lf 1144014369366392843) (lf 1433745) (lf 1433745)) (node (lf 1396180759362191382) (lf 1117009267364134996) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1728663) (lf 1130517864806744072) (lf 1728663) (lf 1728663)) (node (lf 1810621) (lf 828743704692031500) (lf 1810621) (lf 1810621))) (node (node (lf 10671562903) (lf 981868287690604568) (lf 10671562903) (lf 10671562903)) (node (lf 1859779) (lf 8486529194683838267446) (lf 1859779) (lf 1859779)) (node (lf 1810645) (lf 1103496267982045206) (lf 1810645) (lf 1810645)) (node (lf 3227927) (lf 7010456384819777716246) (lf 3227927) (lf 3227927))) (node (node (lf 10671579287) (lf 9371927857734559154200) (lf 10671579287) (lf 10671579287)) (node (lf 14564270217) (lf 8486457146985404858440) (lf 14564270217) (lf 14564270217)) (node (lf 1603340847750348836) (lf 1103500667370799146) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3342661) (lf 828755800930730020) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40134925950981) (lf 3375485) (lf 8191264200311683235902) (lf 40134925950981)) (node (lf 846773498580123812) (lf 125351439925288) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15101206673) (lf 1035947768177016922) (lf 15101206673) (lf 15101206673)) (node (lf 2056403) (lf 6272568599774962565128) (lf 2056403) (lf 2056403))) (node (node (lf 9731940489) (lf 112157300195339) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 1144039661221429348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691792317210304249880) (lf 134702523580428) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17249067257) (lf 7453178237092054122508) (lf 17249067257) (lf 17249067257))) (node (node (lf 12416393367) (lf 94568201404440) (lf 12416393367) (lf 12416393367)) (node (lf 117111747322053) (lf 1117002666804314176) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321375) (lf 1130511268944838682) (lf 15101321375) (lf 15101321375)) (node (lf 3227943) (lf 8781442895090918227990) (lf 3227943) (lf 3227943))) (node (node (lf 11208532131) (lf 11543248936) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 9150611991234194735176) (lf 1679437) (lf 1679437)) (node (lf 1892519) (lf 1103512762401538096) (lf 1892519) (lf 1892519)) (node (lf 3277139) (lf 7453250308979743342630) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 548871) (lf 3342687) (lf 855785095679164458) (lf 548871)) (node (lf 1026915284114751620) (lf 1116992771199516712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724033677) (lf 9371927886321861476428) (lf 114912724033677) (lf 114912724033677)) (node (lf 13355929156955920744490) (lf 1130525565012131902) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1269899) (lf 1035911484024225803) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 123156845822016) (lf 11745452199) (lf 11745452199)) (node (lf 51132995624981) (lf 9372063007504822370404) (lf 51132995624981) (lf 51132995624981)) (node (lf 2089207) (lf 7453232278088559411208) (lf 2089207) (lf 2089207))) (node (node (lf 12013723795) (lf 1117012562409111563) (lf 12013723795) (lf 12013723795)) (node (lf 4228309023) (lf 900819988146356278) (lf 4228309023) (lf 4228309023)) (node (lf 51133398278171) (lf 1103475377126588436) (lf 51133398278171) (lf 51133398278171)) (node (lf 3514795) (lf 909828289194442764) (lf 3514795) (lf 3514795))) (node (node (lf 14698111123) (lf 1143997876692058136) (lf 14698111123) (lf 14698111123)) (node (lf 1892559) (lf 119853881704512) (lf 1892559) (lf 1892559)) (node (lf 17248821471) (lf 1130525563267301412) (lf 17248821471) (lf 17248821471)) (node (lf 3424565) (lf 6494019610548032061466) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597603) (lf 3359083) (lf 7453340386469849055280) (lf 1597603)) (node (lf 100067236438178) (lf 1035937872303685672) (lf 100067236438178) (lf 100067236438178)) (node (lf 14966989007) (lf 8486484175180238897236) (lf 14966989007) (lf 14966989007)) (node (lf 17114718415) (lf 1130534361910591562) (lf 17114718415) (lf 17114718415))) (node (node (lf 253969) (lf 125355869429860) (lf 253969) (lf 253969)) (node (lf 12282388643) (lf 981896880496263244) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834406084) (lf 1130496974085505032) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2089211) (lf 7969903241739952013320) (lf 2089211) (lf 2089211))) (node (node (lf 14295408773) (lf 1117019160754192486) (lf 14295408773) (lf 14295408773)) (node (lf 1597507) (lf 9150539923744552026166) (lf 1597507) (lf 1597507)) (node (lf 6241869901) (lf 1130493676490096662) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 828753600833699860) (lf 3211535) (lf 3211535))) (node (node (lf 990895282450497676) (lf 8043735262827291246616) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 14027399305) (lf 1144050653250650176) (lf 14027399305) (lf 14027399305)) (node (lf 15369789635) (lf 1130525563401519142) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 7969849208440028119066) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221568645) (lf 3506547) (lf 999906881764573252) (lf 13221568645)) (node (lf 783720904639398026) (lf 1117009263874179112) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12396644407632502259728) (lf 1117009263874359380) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811091) (lf 7453115184498247565320) (lf 811091) (lf 811091))) (node (node (lf 1695883) (lf 123154631229504) (lf 1695883) (lf 1695883)) (node (lf 105015777091751) (lf 1035947772606201946) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568621060246) (lf 1103512759717183496) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 69826438225983) (lf 7674512144379207122956) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 819742003801809042) (lf 83569997578264) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 46734412128323) (lf 1035927976967716918) (lf 46734412128323) (lf 46734412128323)) (node (lf 69825498701915) (lf 1103503964563554326) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408153) (lf 828752501456273430) (lf 3408153) (lf 3408153))) (node (node (lf 14966579351) (lf 9150593950447406153752) (lf 14966579351) (lf 14966579351)) (node (lf 58829979639883) (lf 8265123239698251857992) (lf 58829979639883) (lf 58829979639883)) (node (lf 15369543845) (lf 134702523875376) (lf 15369543845) (lf 15369543845)) (node (lf 3490121) (lf 855785095276511268) (lf 3490121) (lf 3490121)))) (node (node (node (lf 40134926082057) (lf 3473789) (lf 7674755369545411149892) (lf 40134926082057)) (node (lf 846773498580074636) (lf 139646433312808) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5704933443) (lf 1144034160576118874) (lf 5704933443) (lf 5704933443)) (node (lf 1728691) (lf 7674521149379438624776) (lf 1728691) (lf 1728691))) (node (node (lf 1187977) (lf 981901276328181844) (lf 1187977) (lf 1187977)) (node (lf 16644513974) (lf 136350985551978) (lf 16644513974) (lf 16644513974)) (node (lf 14564368537) (lf 1130514566540247052) (lf 14564368537) (lf 14564368537)) (node (lf 17249018081) (lf 7453223273088327909388) (lf 17249018081) (lf 17249018081))) (node (node (lf 10268876937) (lf 7379517368183718068248) (lf 10268876937) (lf 10268876937)) (node (lf 117111478853765) (lf 1008918473160097856) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587355) (lf 1130522264061280282) (lf 17114587355) (lf 17114587355)) (node (lf 3408169) (lf 936849887629803542) (lf 3408169) (lf 3408169))) (node (node (lf 11476983971) (lf 119858310889512) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 9371981927318366765128) (lf 44535388921869) (lf 44535388921869)) (node (lf 16711999717) (lf 134703329247300) (lf 16711999717) (lf 16711999717)) (node (lf 3473749) (lf 882806693175001126) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548883) (lf 3490145) (lf 1071957877793341482) (lf 548883)) (node (lf 1368103) (lf 116553870213160) (lf 1368103) (lf 1368103)) (node (lf 990906280989769868) (lf 9150593979034708475980) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7315693645) (lf 1103496271069052996) (lf 7315693645) (lf 7315693645))) (node (node (lf 1206973497100812292) (lf 11543863336) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16040452263) (lf 136350985551936) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 1144050653250650218) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023607) (lf 828759097586614280) (lf 2023607) (lf 2023607))) (node (node (lf 7748434236364146507923) (lf 1026943869671735392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200551833775) (lf 8043699250522946633782) (lf 140200551833775) (lf 140200551833775)) (node (lf 12765561280206010400794) (lf 134702523645972) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3211529) (lf 7674755338759085572108) (lf 3211529) (lf 3211529))) (node (node (lf 1548443) (lf 8412616101106624823320) (lf 1548443) (lf 1548443)) (node (lf 44535120437257) (lf 123152416636992) (lf 44535120437257) (lf 44535120437257)) (node (lf 17248821465) (lf 1103478676869480486) (lf 17248821465) (lf 17248821465)) (node (lf 3359031) (lf 7969759136447480545306) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3506539) (lf 7969903263730184568880) (lf 1409359877)) (node (lf 1035927981531652258) (lf 954875276826345512) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16040714443) (lf 8412724220483030745172) (lf 16040714443) (lf 16040714443)) (node (lf 1144045712428351662) (lf 1130534362313244752) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 385035) (lf 136350985551883) (lf 385035) (lf 385035)) (node (lf 2523156) (lf 112161729626188) (lf 2523156) (lf 2523156)) (node (lf 9003002018649834291348) (lf 138001058430984) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2105595) (lf 8191327221019652587528) (lf 2105595) (lf 2105595))) (node (node (lf 30238650327059) (lf 139646433312779) (lf 30238650327059) (lf 30238650327059)) (node (lf 6644392003) (lf 981884781439172662) (lf 6644392003) (lf 6644392003)) (node (lf 15101305051) (lf 1103478675795738646) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 7453277320681902964756) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 954846691000483864) (lf 6375596059) (lf 6375596059)) (node (lf 14027399365) (lf 8412634141893413404744) (lf 14027399365) (lf 14027399365)) (node (lf 1035953273856082082) (lf 138001058709546) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440961) (lf 7674755346455666966554) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 3408249) (lf 999910180299456586) (lf 11074183301)) (node (lf 97318390292645) (lf 119853881704488) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206735) (lf 8486511200076538052698) (lf 15101206735) (lf 15101206735)) (node (lf 2007267) (lf 5682263782215928414216) (lf 2007267) (lf 2007267))) (node (node (lf 927837191354318986) (lf 918844284475113544) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 135802102669463) (lf 1026943871886327904) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332377) (lf 1103464381473275916) (lf 53332287332377) (lf 53332287332377)) (node (lf 1720444884026638398) (lf 6124994649384040972300) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 48929945346057) (lf 94568201060376) (lf 48929945346057) (lf 48929945346057)) (node (lf 55531042086981) (lf 1144014369366818870) (lf 55531042086981) (lf 55531042086981)) (node (lf 12913153249393756454942) (lf 1130493676758532122) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277083) (lf 828753600967917590) (lf 3277083) (lf 3277083))) (node (node (lf 1253521) (lf 9150611964845915668504) (lf 1253521) (lf 1253521)) (node (lf 99740291233317385788735498) (lf 9371927884122838220872) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1612353545167495266) (lf 1103489672657010736) (lf 1612353545167495266) (lf 1612353545167495266)) (node (lf 3293515) (lf 999900283352629284) (lf 3293515) (lf 3293515)))) (node (node (node (lf 79791760605869320014209030) (lf 3383707) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 4228259887) (lf 954863188104085558) (lf 4228259887) (lf 4228259887)) (node (lf 1745107) (lf 9150612004428334268512) (lf 1745107) (lf 1745107)) (node (lf 2007253) (lf 6272586614173472079880) (lf 2007253) (lf 2007253))) (node (node (lf 1712273) (lf 1035944469373550603) (lf 1712273) (lf 1712273)) (node (lf 16644513944) (lf 918834384642506806) (lf 16644513944) (lf 16644513944)) (node (lf 16711885001) (lf 1130522263121756172) (lf 16711885001) (lf 16711885001)) (node (lf 3195139) (lf 7674593209172499939340) (lf 3195139) (lf 3195139))) (node (node (lf 119307280490633) (lf 8264961083723387158552) (lf 119307280490633) (lf 119307280490633)) (node (lf 125908377182341) (lf 1117004865827602496) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114587343) (lf 1130494776941264932) (lf 17114587343) (lf 17114587343)) (node (lf 3162411) (lf 8191210135125922136086) (lf 3162411) (lf 3162411))) (node (node (lf 15235113123) (lf 11543593000) (lf 15235113123) (lf 15235113123)) (node (lf 51132727140421) (lf 8043735291414593568844) (lf 51132727140421) (lf 51132727140421)) (node (lf 16711999689) (lf 138002669437008) (lf 16711999689) (lf 16711999689)) (node (lf 3359067) (lf 999900283486847014) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 7969903260431649685546) (lf 1204357)) (node (lf 56628540137507) (lf 126450682822696) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436465227) (lf 1035940071595622476) (lf 5436465227) (lf 5436465227)) (node (lf 69826438291535) (lf 1103512763743715396) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11611021453) (lf 126450682626055) (lf 11611021453) (lf 11611021453)) (node (lf 35737416572945) (lf 981894681473007688) (lf 35737416572945) (lf 35737416572945)) (node (lf 12544182333624451366932) (lf 1130484879457419272) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 206716307161176) (lf 909828288926007304) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5704458261) (lf 1117015862219309152) (lf 5704458261) (lf 5704458261)) (node (lf 139650796011678) (lf 918834386655871030) (lf 139650796011678) (lf 139650796011678)) (node (lf 9224371956933029675210) (lf 1103489670777962516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326217) (lf 6125012668180596998164) (lf 3326217) (lf 3326217))) (node (node (lf 14832328845) (lf 9371846792941266337816) (lf 14832328845) (lf 14832328845)) (node (lf 1477229061188648968) (lf 125351439925312) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 6913040483) (lf 1130507971215212582) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 8781442897289941483546) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 882809992917844030) (lf 2483134469)) (node (lf 26940786647049) (lf 112157300195368) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712209) (lf 9371954912317672259668) (lf 1712209) (lf 1712209)) (node (lf 16040730801) (lf 1130534362850115672) (lf 16040730801) (lf 16040730801))) (node (node (lf 647215) (lf 100064886784054) (lf 647215) (lf 647215)) (node (lf 34638307581975) (lf 1008922876307046484) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577716441) (lf 1130511267736879112) (lf 16577716441) (lf 16577716441)) (node (lf 2105565) (lf 6051198665889813790732) (lf 2105565) (lf 2105565))) (node (node (lf 10256632915856673923078) (lf 83567179005976) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 14161584323) (lf 8486511180285328752694) (lf 14161584323) (lf 14161584323)) (node (lf 15101305045) (lf 1130507970141470742) (lf 15101305045) (lf 15101305045)) (node (lf 3277077) (lf 936849887495585812) (lf 3277077) (lf 3277077))) (node (node (lf 1302683) (lf 8412697165899917639704) (lf 1302683) (lf 1302683)) (node (lf 13490495625) (lf 9371864833728054919240) (lf 13490495625) (lf 13490495625)) (node (lf 1603340847750594628) (lf 1103492970789290026) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3457347) (lf 8781587012478017601562) (lf 3457347) (lf 3457347)))) (node (node (node (lf 188423) (lf 3506553) (lf 1071975470918910040) (lf 188423)) (node (lf 95119232770189) (lf 123152416636968) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206733) (lf 8486529214475047567450) (lf 15101206733) (lf 15101206733)) (node (lf 2023651) (lf 7453151213295266594824) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 954875280517398604) (lf 5435957261) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 1144037462198173792) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769417) (lf 1103473177566429196) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445881521099734106334) (lf 6125012663782550487052) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 84122774184073) (lf 981879286968041496) (lf 84122774184073) (lf 84122774184073)) (node (lf 117111478853827) (lf 1008916274136809536) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101321435) (lf 1130500273828397082) (lf 15101321435) (lf 15101321435)) (node (lf 3227941) (lf 7453250300183650320406) (lf 3227941) (lf 3227941))) (node (node (lf 1335331) (lf 1116976278525526040) (lf 1335331) (lf 1335331)) (node (lf 8043708269824413548682) (lf 9150593976835685220424) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15504007335) (lf 1130517867491098672) (lf 15504007335) (lf 15504007335)) (node (lf 3211601) (lf 7674755351953225105444) (lf 3211601) (lf 3211601)))) (node (node (node (lf 109961364447364) (lf 3539327) (lf 109961364447364) (lf 109961364447364)) (node (lf 7449468971) (lf 1035927981396901942) (lf 7449468971) (lf 7449468971)) (node (lf 1794259) (lf 9371981940512506298464) (lf 1794259) (lf 1794259)) (node (lf 8121147447) (lf 7674539163777948139528) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 1144030862041055243) (lf 1812111379) (lf 1812111379)) (node (lf 172627486654490) (lf 1026920777310011446) (lf 172627486654490) (lf 172627486654490)) (node (lf 136904298930389) (lf 1130534357749841932) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260675) (lf 7453250294686092181516) (lf 3260675) (lf 3260675))) (node (node (lf 14564139161) (lf 9371765728147973521432) (lf 14564139161) (lf 14564139161)) (node (lf 8412670170696942895236) (lf 1026937269984591936) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 53332690051161) (lf 134702523777060) (lf 53332690051161) (lf 53332690051161)) (node (lf 3309867) (lf 6272640667264605274138) (lf 3309867) (lf 3309867))) (node (node (lf 6778298403) (lf 900819985864507432) (lf 6778298403) (lf 6778298403)) (node (lf 100344237589254090412032012) (lf 954875278302806092) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2040009) (lf 138003608961118) (lf 2040009) (lf 2040009)) (node (lf 3490139) (lf 7969849215037097885734) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 8781559997477323096102) (lf 286725)) (node (lf 125905692565637) (lf 1026920777309929512) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713566560397) (lf 8486484170782192386124) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076604459) (lf 1130517868430622782) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 352267) (lf 83572212367384) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 112161729380416) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 9371981942711529554020) (lf 1744981) (lf 1744981)) (node (lf 2040055) (lf 7969732104954111623176) (lf 2040055) (lf 2040055))) (node (node (lf 12013707411) (lf 1035947767908483083) (lf 12013707411) (lf 12013707411)) (node (lf 8523358271) (lf 7527172402059630149686) (lf 8523358271) (lf 8523358271)) (node (lf 1794139) (lf 1103472078591655956) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 8781442889593360089100) (lf 3350935) (lf 3350935))) (node (node (lf 10404368998033136959498) (lf 1026904284635594776) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1892553) (lf 1008926169741606976) (lf 1892553) (lf 1892553)) (node (lf 123710025212113) (lf 1130514568150859812) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309873) (lf 7674593216869081333786) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597579) (lf 3408231) (lf 972878686393663536) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 954873077803057192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 9372062994310682837068) (lf 7449862223) (lf 7449862223)) (node (lf 110621361574202983892762670) (lf 1130522267282505802) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 13758734477) (lf 11543248907) (lf 13758734477) (lf 13758734477)) (node (lf 11879702701) (lf 1117002670294368328) (lf 11879702701) (lf 11879702701)) (node (lf 121510599237781) (lf 1130493675550572552) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303956054201) (lf 7453340364479616499720) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14295408787) (lf 1144039658134208523) (lf 14295408787) (lf 14295408787)) (node (lf 21475369022) (lf 8412670160794827784246) (lf 21475369022) (lf 21475369022)) (node (lf 1810525) (lf 1130534358286712852) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 7969687075554907602964) (lf 3293453) (lf 3293453))) (node (node (lf 1810573) (lf 918817893981454360) (lf 1810573) (lf 1810573)) (node (lf 13490495625) (lf 1144040757645852736) (lf 13490495625) (lf 13490495625)) (node (lf 6913024067) (lf 1130517866820010022) (lf 6913024067) (lf 6913024067)) (node (lf 3522875) (lf 999900282681540634) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 3391859) (lf 1071961177267748926) (lf 9463472261)) (node (lf 7181000739) (lf 1026937269984591912) (lf 7181000739) (lf 7181000739)) (node (lf 101553310987325458780586000) (lf 1035944469642133588) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140753461969072) (lf 6272523563778688778248) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1695889) (lf 116553870213127) (lf 1695889) (lf 1695889)) (node (lf 105015777091763) (lf 1144030865128407124) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023647) (lf 1103500665089097736) (lf 2023647) (lf 2023647)) (node (lf 1153058959936684220) (lf 7010429357724455305228) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 12282175639) (lf 1008889885857480728) (lf 12282175639) (lf 12282175639)) (node (lf 14161633475) (lf 1026920777712959542) (lf 14161633475) (lf 14161633475)) (node (lf 1810637) (lf 1130517865746268182) (lf 1810637) (lf 1810637)) (node (lf 3277079) (lf 7453178242589612261398) (lf 3277079) (lf 3277079))) (node (node (lf 12819095707) (lf 8412724187497681911832) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 954873079279550536) (lf 1663051) (lf 1663051)) (node (lf 15369789637) (lf 1130522265135022122) (lf 15369789637) (lf 15369789637)) (node (lf 3408201) (lf 7453250307880231714852) (lf 3408201) (lf 3408201)))) (node (node (node (lf 22541666230281) (lf 3391869) (lf 8781560010671462629438) (lf 22541666230281)) (node (lf 792728653582860428) (lf 1144039658134208552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8265082710607389065360) (lf 9150621008329054142554) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056371) (lf 828744803935240200) (lf 2056371) (lf 2056371))) (node (node (lf 1187981) (lf 1117004865827602443) (lf 1187981) (lf 1187981)) (node (lf 9076653868811560468630) (lf 126455380787302) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 1130507969470382092) (lf 15101272277) (lf 15101272277)) (node (lf 2105599) (lf 8191048000041778364428) (lf 2105599) (lf 2105599))) (node (node (lf 14563877015) (lf 1116987275789402136) (lf 14563877015) (lf 14563877015)) (node (lf 125907840344261) (lf 1144024264971190336) (lf 125907840344261) (lf 125907840344261)) (node (lf 140202833862863) (lf 1103492969715548186) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260711) (lf 855785094336987158) (lf 3260711) (lf 3260711))) (node (node (lf 11476967587) (lf 109962706092072) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 9371972920119112007752) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911075) (lf 1130534360165761072) (lf 16040911075) (lf 16040911075)) (node (lf 3342675) (lf 828759099599880230) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 155659) (lf 3375457) (lf 909828291207708714) (lf 155659)) (node (lf 125355399856260) (lf 1144014369366392872) (lf 125355399856260) (lf 125355399856260)) (node (lf 121510062301325) (lf 8412724216084984234060) (lf 121510062301325) (lf 121510062301325)) (node (lf 13355938164155175485482) (lf 1130534361105285182) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1400971) (lf 1143997876691730443) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 125355869110336) (lf 12819226795) (lf 12819226795)) (node (lf 46734814781461) (lf 1117019159479009382) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783927) (lf 6494019600652427411464) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161207443) (lf 1144034160575987719) (lf 14161207443) (lf 14161207443)) (node (lf 8523341879) (lf 9150485880549023481910) (lf 8523341879) (lf 8523341879)) (node (lf 52232909840411) (lf 1130496974890811412) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 936849886958714892) (lf 3547567) (lf 3547567))) (node (node (lf 981871590588432522) (lf 7527172385566955733016) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 126457663258818) (lf 1117012562409111616) (lf 126457663258818) (lf 126457663258818)) (node (lf 15101305049) (lf 1103512761596231716) (lf 15101305049) (lf 15101305049)) (node (lf 3473717) (lf 7231889373497756303386) (lf 3473717) (lf 3473717)))) (node (node (node (lf 873787397950750852) (lf 3391851) (lf 7969849220534656024624) (lf 873787397950750852)) (node (lf 126455515504802) (lf 109958276907048) (lf 126455515504802) (lf 126455515504802)) (node (lf 16040730831) (lf 981901274113589332) (lf 16040730831) (lf 16040730831)) (node (lf 17114718383) (lf 1103500669920936016) (lf 17114718383) (lf 17114718383))) (node (node (lf 385041) (lf 126455380754443) (lf 385041) (lf 385041)) (node (lf 12282388627) (lf 1008918478260535372) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 1103478674856214536) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056411) (lf 8191264170624869285896) (lf 2056411) (lf 2056411))) (node (node (lf 954846693886673028) (lf 1144040757645852683) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 5033730115) (lf 9371900852629469298742) (lf 5033730115) (lf 5033730115)) (node (lf 6510321749) (lf 1103473178237517846) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 7453232284685629177876) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 8265096191712208519192) (lf 1302559) (lf 1302559)) (node (lf 1777865) (lf 7822338331533634011208) (lf 1777865) (lf 1777865)) (node (lf 15369789603) (lf 1130534359494672422) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 8191210137324945391642) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3539315) (lf 1071964475802632260) (lf 10000375941)) (node (lf 95669055742090) (lf 1144030862041055272) (lf 95669055742090) (lf 95669055742090)) (node (lf 12396644407632368042000) (lf 1144030862041235540) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 203417570787410) (lf 7674476113383164837896) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 1433759) (lf 9329000512) (lf 1433759) (lf 1433759)) (node (lf 105015777091735) (lf 119858311020634) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 1130534357481406472) (lf 1777753) (lf 1777753)) (node (lf 1720444884563640414) (lf 7969660049559096819724) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1253401) (lf 1116976278524985368) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 9150620988537844842550) (lf 46734412161093) (lf 46734412161093)) (node (lf 69825498701855) (lf 1130525562327777302) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162395) (lf 7453223278585886048278) (lf 3162395) (lf 3162395))) (node (node (lf 14966841503) (lf 9371954879332323426328) (lf 14966841503) (lf 14966841503)) (node (lf 99739700883462732043010058) (lf 8412697192288196706376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1099004218327990436) (lf 138001058758704) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162443) (lf 882806693040783396) (lf 3162443) (lf 3162443)))) (node (node (node (lf 79790579942186610048679940) (lf 3506557) (lf 7969930296323065118788) (lf 79790579942186610048679940)) (node (lf 1433647) (lf 1144050653250650152) (lf 1433647) (lf 1433647)) (node (lf 5704933395) (lf 9372063002007264231514) (lf 5704933395) (lf 5704933395)) (node (lf 9224480056518695862450) (lf 7969669054559328321544) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456905) (lf 1008922874092453972) (lf 11879456905) (lf 11879456905)) (node (lf 136351858475160) (lf 139649520484458) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101272265) (lf 1103496267310956556) (lf 15101272265) (lf 15101272265)) (node (lf 2105569) (lf 6494001588452941152268) (lf 2105569) (lf 2105569))) (node (node (lf 12416393365) (lf 7527091320773662916632) (lf 12416393365) (lf 12416393365)) (node (lf 125908377247941) (lf 1026932871938015296) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070879) (lf 1130525562596212762) (lf 14967070879) (lf 14967070879)) (node (lf 3424553) (lf 999900282413105174) (lf 3424553) (lf 3424553))) (node (node (lf 12013854883) (lf 123156845821992) (lf 12013854883) (lf 12013854883)) (node (lf 59928551710789) (lf 1117002666804592712) (lf 59928551710789) (lf 59928551710789)) (node (lf 15504023753) (lf 134703731900490) (lf 15504023753) (lf 15504023753)) (node (lf 3490133) (lf 909828290939273254) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548899) (lf 3514795) (lf 7453340383171314171946) (lf 548899)) (node (lf 30239321546787) (lf 119852807749672) (lf 30239321546787) (lf 30239321546787)) (node (lf 990904631520952460) (lf 9371954907919625748556) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1957999) (lf 1103500669115629636) (lf 1957999) (lf 1957999))) (node (node (lf 9887797105876965343236) (lf 100059182333963) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040583343) (lf 139649520484416) (lf 16040583343) (lf 16040583343)) (node (lf 51132995510293) (lf 1103458883646619656) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 7453277314084833198088) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 1035951066443415563) (lf 1220629) (lf 1220629)) (node (lf 140200551833759) (lf 8265060179407863906358) (lf 140200551833759) (lf 140200551833759)) (node (lf 121510733373595) (lf 138001058529300) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227913) (lf 8781559983183671934988) (lf 3227913) (lf 3227913))) (node (node (lf 1810587) (lf 8486403077401597247512) (lf 1810587) (lf 1810587)) (node (lf 48933166948361) (lf 1117015860944044096) (lf 48933166948361) (lf 48933166948361)) (node (lf 17248821457) (lf 1130500274633703462) (lf 17248821457) (lf 17248821457)) (node (lf 3408183) (lf 7453277323980437848090) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483101701) (lf 3162479) (lf 8191264192615101841456) (lf 2483101701)) (node (lf 26940786663461) (lf 981896874993221672) (lf 26940786663461) (lf 26940786663461)) (node (lf 1827023) (lf 8486511196778003169364) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 1103503968992739416) (lf 2105583) (lf 2105583))) (node (node (lf 253959) (lf 136350985707640) (lf 253959) (lf 253959)) (node (lf 20669825044) (lf 1117004869317623884) (lf 20669825044) (lf 20669825044)) (node (lf 14967054547) (lf 1103486371437723656) (lf 14967054547) (lf 14967054547)) (node (lf 2056413) (lf 8781623031379431981064) (lf 2056413) (lf 2056413))) (node (node (lf 84022336846697872777953286) (lf 1144050653250650123) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11880144581317376901187) (lf 9150566945342316298294) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 14832853205) (lf 1130500273559961622) (lf 14832853205) (lf 14832853205)) (node (lf 3178773) (lf 855785094202769428) (lf 3178773) (lf 3178773))) (node (node (lf 4228112407) (lf 9150539907251877609496) (lf 4228112407) (lf 4228112407)) (node (lf 114912455598217) (lf 8486421118188385828936) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876069) (lf 1130507971483648042) (lf 1876069) (lf 1876069)) (node (lf 3506497) (lf 7969903251635556663322) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 972891881070067792) (lf 13221666949)) (node (lf 103915728511147) (lf 1117012562409111592) (lf 103915728511147) (lf 103915728511147)) (node (lf 123709085556937) (lf 1008926170412744794) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007251) (lf 6272559592575707807752) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 1035937872303685643) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 1035951071141085280) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865737) (lf 1130485979237498892) (lf 66526426865737) (lf 66526426865737)) (node (lf 141304358887615) (lf 6272568601973985820684) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 48929945329673) (lf 900814493675225112) (lf 48929945329673) (lf 48929945329673)) (node (lf 97926090784102505085681668) (lf 9372062982216054931510) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 105785658228184424664121374) (lf 1130494776270176282) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326235) (lf 7453232285785140805654) (lf 3326235) (lf 3326235))) (node (node (lf 1843353) (lf 9371972893730832941080) (lf 1843353) (lf 1843353)) (node (lf 113813212455107) (lf 8412724213885960978504) (lf 113813212455107) (lf 113813212455107)) (node (lf 13208400242012121219110) (lf 1103492971191943216) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342667) (lf 1071957877390688292) (lf 3342667) (lf 3342667)))) (node (node (node (lf 83572548509828) (lf 3408255) (lf 83572548509828) (lf 83572548509828)) (node (lf 7449485359) (lf 981884785868357686) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 9371972933313251541088) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 6493947543058389352456) (lf 2023543) (lf 2023543))) (node (node (lf 14027202705) (lf 116555346771979) (lf 14027202705) (lf 14027202705)) (node (lf 4228210715) (lf 954863182198341686) (lf 4228210715) (lf 4228210715)) (node (lf 14564270233) (lf 1103503963892465676) (lf 14564270233) (lf 14564270233)) (node (lf 3219847) (lf 7969741114352389636108) (lf 3219847) (lf 3219847))) (node (node (lf 119309428007061) (lf 8412535036313332006936) (lf 119309428007061) (lf 119309428007061)) (node (lf 8412670172896167502018) (lf 1144026463994478656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587295) (lf 1103475378200330276) (lf 17114587295) (lf 17114587295)) (node (lf 3195179) (lf 7969903249436533407766) (lf 3195179) (lf 3195179))) (node (node (lf 8338730055520019054755) (lf 136350985551912) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 59928820162629) (lf 8265096220299510841420) (lf 59928820162629) (lf 59928820162629)) (node (lf 2040037) (lf 134704671424600) (lf 2040037) (lf 2040037)) (node (lf 3391835) (lf 1071957877524906022) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 8191264189316566958122) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 7114063912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6376005711) (lf 9150621000632472748108) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291503) (lf 1130534361507938372) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 13758505101) (lf 126453166161960) (lf 13758505101) (lf 13758505101)) (node (lf 11215908654132681310224) (lf 1008916279237279816) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12544200348022960848916) (lf 1103464381204840456) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 25233924184) (lf 936849886690279432) (lf 25233924184) (lf 25233924184))) (node (node (lf 5704425477) (lf 1035953265466703883) (lf 5704425477) (lf 5704425477)) (node (lf 139650795946142) (lf 9150503894947532996662) (lf 139650795946142) (lf 139650795946142)) (node (lf 9224371956933029675162) (lf 1130514567077117972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178765) (lf 6272586620770541846548) (lf 3178765) (lf 3178765))) (node (node (lf 1220749) (lf 7822338305145354944536) (lf 1220749) (lf 1220749)) (node (lf 12101460473106039078920) (lf 1117018059967332416) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7181475939) (lf 1103489671985922086) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 855785094605422618) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3309935) (lf 909831590682116158) (lf 4630618117)) (node (lf 1333091880732508196) (lf 1117004865827602472) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 44535523156041) (lf 8486529211176512684116) (lf 44535523156041) (lf 44535523156041)) (node (lf 2105553) (lf 1130534363252768862) (lf 2105553) (lf 2105553))) (node (node (lf 81605370723245044590002182) (lf 954863185889493046) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 65424633159703) (lf 1026937274816561236) (lf 65424633159703) (lf 65424633159703)) (node (lf 2023641) (lf 1103492968507588616) (lf 2023641) (lf 2023641)) (node (lf 2105533) (lf 6124985642184786214924) (lf 2105533) (lf 2105533))) (node (node (lf 10256632915856606773254) (lf 900803493189976088) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235326147) (lf 1008906379203444790) (lf 15235326147) (lf 15235326147)) (node (lf 15101305037) (lf 1103489670912180246) (lf 15101305037) (lf 15101305037)) (node (lf 3326229) (lf 999900282278887444) (lf 3326229) (lf 3326229))) (node (node (lf 1302679) (lf 8486484142194890063896) (lf 1302679) (lf 1302679)) (node (lf 14564335817) (lf 8043735289215570313288) (lf 14564335817) (lf 14564335817)) (node (lf 1603340847750594596) (lf 1130514568553513002) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3178821) (lf 8781623041275036631066) (lf 3178821) (lf 3178821)))) (node (node (node (lf 319495) (lf 3539321) (lf 1071978769453793374) (lf 319495)) (node (lf 103915728511141) (lf 1117015860944044072) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085556881) (lf 1026940568922259546) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 7969660047360073564168) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 981896874993221643) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 1035953270164340836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287234073) (lf 1130494775330652172) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445881521099734106302) (lf 6272586616372495335436) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 101715094462613) (lf 1008900884732313624) (lf 101715094462613) (lf 101715094462613)) (node (lf 117111747289283) (lf 1026930672914726976) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202833862875) (lf 134702523695130) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309861) (lf 8781415873493153955862) (lf 3309861) (lf 3309861))) (node (node (lf 2617548835) (lf 1143997876692402200) (lf 2617548835) (lf 2617548835)) (node (lf 927853687049044106) (lf 9371954905720602493000) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958119) (lf 1103500667773452336) (lf 1958119) (lf 1958119)) (node (lf 3244369) (lf 8781559996377811468324) (lf 3244369) (lf 3244369)))) (node (node (node (lf 109961364504713) (lf 83572212170776) (lf 109961364504713) (lf 109961364504713)) (node (lf 4228243495) (lf 100067101720630) (lf 4228243495) (lf 4228243495)) (node (lf 1728707) (lf 1117015860944126048) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 8781343808202534502408) (lf 8523800679) (lf 8523800679))) (node (node (lf 5570207763) (lf 1008926169741606923) (lf 5570207763) (lf 5570207763)) (node (lf 21072527386) (lf 1035927976698970166) (lf 21072527386) (lf 21072527386)) (node (lf 136903762026649) (lf 1103464382010146836) (lf 136903762026649) (lf 136903762026649)) (node (lf 3285391) (lf 7231916387398939181068) (lf 3285391) (lf 3285391))) (node (node (lf 7969822186296669536392) (lf 900803493190172696) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8412670172895966150788) (lf 1035944469373550656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332690018385) (lf 138001058660388) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326251) (lf 6494001596149522546714) (lf 3326251) (lf 3326251))) (node (node (lf 6778331173) (lf 918834384642424872) (lf 6778331173) (lf 6778331173)) (node (lf 100344827939109294114947084) (lf 9150539935839179931724) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136354878750920) (lf 134706147819630) (lf 136354878750920) (lf 136354878750920)) (node (lf 3539291) (lf 7453367402570055188518) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p38369 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38fc6b8850f22b102de10989f5112a45a46e58245048e1c2c30186110b3e224444986af13da1ab44fc80b70cce196c181831b063e0aec0628293051236bc1718de7043e1d9437d872f079a02fc06d80df19fa333c8b8c17922df011c03b43cda2b60f3436a860922db21dc417c869105d45ae3b480bf0e061cca8b1c6af22c545a6147824ea2cf426471f40b7816e35c40d88d5104274594700420b8416007c10951658d5a0b3c18d40b7835e1c2c30186af011a063c00e8029016e08340ff8d90816f06bc35680b7063d44c604691628dff078c10f40b7835e02e405b86af0d5a032c0698293051e45946d78dcb1c7e078c2bc831b0576087c3b386ff0e8e44c46b8818f01f2042c0828d511a4e04ec0a985891c7944c60d891311aa1459635781b9036a35446b891638216063a14fc29f22c302fc3c0915f90c21caa8aec6af01c60a7c3c086f30e5602fc20e9158a2b71abc2119159a1ca38b28abc4f3099945563569153818603141915151852644de0f2822c8e171c2c89b86a91c01453e149914983ca08ba385d1490d5a2bc457683030bd62ba42d2867f0baa20a438588790da1452689b84cf0d5a0c0c8a191490cf617ac575514d82f601f28a5c6630ca6012c02685cea2930c0c89b84cf22861ab4577869910a61c4441285eb15d616942ea51438cf21c243685137a26e17dc8a18aeca28f00840168208a28744dc3568af10bd62ba433f85a5228621e438588290ba9451602683b6a2871ab457883030da14506368913f90e61c44432c8650d6544f60768076a2771abc89cc08d031d44de18186ad20fe2bbc89b8aa90bde2bac2d2867b0d36214c38888250ba944de3568e3d09c6135c4b49105158d41fe33c907ea26b199432d9133871e44be21b84cc8c071ab41818ae50c062b8c33c86d110e61c44429912ea2630b3c700512f8d5a2b943d8c6790d35180e3568ae50606180c18e912f0daa21cc38887b1064e2a3a897c6b50cca196c329854909e21aac16784cc8c071abc56586ad15ca2b542a68e3f039e180c0698578863b1ab418dc31d019e0c6a896c6ad052e18d4893c0d1063d448e29590fca2371b9c31486de8f3719d41b285430959180e0e7860306311c3e387879aa2330bec3ce871110a61a6a880d1010f39441e33a84eb0d551c360f781f10cdd1c2643987112235180e3848ae315aa180c26984e122322afa301ca8f0e1a180c88e8ae48c071c3418185490ada2b2c29491230c051fd604f84188c0714a42a4879d0fea180c359912710cd180e34c864b0a220be43018ae0a1d719ec34c470d86061524429871110e6204c3868ae4902719e4369470d90a61c4443990eb10ae1c2c40987b50606152436c856d159614a42c091070e1943c6878879ca2572154894c8690f15449642b870b0f6a0c9288dc8530d31441e14d83248e1b10f432347098d1219c44568549224a441c55f84750e120ba435584370d6a1af425684af00ae0e9419c812521ae0ab401747098e1a2b544b084df154211d4547867106060c9c3d983a50e1212c43c587b7822e0ad2386cad5151e11d43388303064e1ecc3db87090e1a1e2c40a82b50b06045c29384aea20f4494344867106062b548949107023a446a894c6890ce2135488d51078a5e1524883852f2251446e88d8960a24b0c0c56a8549099e13e42758961157e14bc08e912522531fa4893c7091022160a892c4eb157e14bc2678549220f126c883887322471c444078582a20f1524325846b0da6441a890c74d02b1447e40a870d0f6e0c9a88ec6790d39446e17486eb0d5544668828960a22f07ac01751158e221ec2883d10715c9444e34086d2a2231c44887c7b1064d443619382c322171ec43cac8750f2944262c087e910d22042883c56d1595441633a847509da151409484ae8f1b1e34193870b0f69440e439910190ea1e2287fc5450d8d432e15a86b321961e3287ec46b093543ee10d82c09093212432750f988c2191a3f5c8590fd543de35686850dbd43d63fe88170f4943ce43a87f4a1e321d442950ef81e60aaa876c8590f1943ae30b854906061b6c36a8ae484b71a0418482c08497079c12d824aa1d303bc03b50e78682428a872c09108620d041f150e3854243863b088610f01437e348838ea1bb03b40b68078a1b720f43a350d98862435e1c790d58bb6434e2f1866ea1a3033401750cf8b8a4336359881d2197216443541eb83d207ac33750c98d2210c41c750c78122332c862c43307c5430e35490c182fa141285fc0f502f60f0403c50bd8876035285dc53f082942e632e8669099942de07690b582f201da859c0ed02f60eec03c50b18a0e1ab484c90a0a15f05c4282480190c22002856c53f083142ae1e1807aa15319c434286aaa14f03bc03d50a5877a01ea851c09108620f722c8c5970b221b1a850ccc10a1e332a84fc4cd0d22427284ac0910676425284ec42b0742426e19c838e876f03c41db807aa133070c2c5842d0af1425e07883b700f14256201842907b9424e359832510ce21a43d950918a8e0c04363508f8a5a0f2c309908d8a221acc3fa908b90ea2192844c291049d421e34d85bf210b215440dc8691035420e29f86c6a10314b41e58514a0ff1a6c368907d90a641ee43a8872a0f3137434f50778cfa1a7283ac47908f600ba839c30505f141c60f6828d0469) (ReplayFast.packedGroup 6 0xa5c8c452198d5a0ba418d51a78bbe18d28d2c1cb2349459614b827300be1ab40f191a7083618d42e890e323c51dee3bd81af22ca482489d801d216d48268f490b6a34b0b3c0a651658ef602cc0d7827300be180c35786ad22ca2b3c4fa8aef047648bc0c18553195a328c0f1913b049200a400e802b01f204143bc820d218e327442885cd19821be465e832f008600628b2c77b016602b405b860322ca462406580d3234a46e4656823b24114696139821500be1abc30391a5047646ac2e891f1a1ca47c28d2c1af0d5e328466081b107c6328c015913a8ef70a6c05b827300be180c8b2829d029e490c8d29249047605e40b78ca1195a327404381e301f604dc3a3883d0ef6492c12492192465493609b810101f63412925c05f0e621d9c05f861d044d492614d829d248602dc139805f0d5e27d4449861b21ca48040bc9232a34b1ab48d25193849202fc8c98776a48f21843ba5243816e0c0c35689f9046e490c18d52458cfa4842921c6ad15de0ba457882b30f261e243dd88751046217c3ce869b05f2192433d860115d616fc2f58ae4a483039403b523f81e248d61e1807ea45b1abc37dd0e51b7d1bde02f8277017e1cbc37d87650ded0a768b8829d016d4836047828f04a607748d346f78d5a469437f429da45a459413b86af0d5a462406580d3051e0c6c15d92350dee4664053819307c248fc90680df237a32b465190b10c0e2e3414e8a54a41b46fc906523fa37e35a46a18cc10202037c3c352358d5e1ab42108425084e484c905ce23213238aa37bc6af21ca1ab418d82bb23120a3c02f82770dee33046df80df0476021c05f91c50dfd475e42887648def1ab418d82bb23120a3c8b2805f04ee022437b819323ae181c905920da46a08ec6508ca302021e1a905c6af01be46f465190b1159d475e69991d72416483237bc08900be09dc91b80bf0e5a1cbc37b86fb0eee1d1491f8d3323ae48340c8923aa47f022413b81e3247b181c124523b9a66343c656923982a204da91bc0df01b6326291ad1bf00be02fc39786fb0eca1bfc69991d7241a36fa919c0df2416181c66052318be246aa917c2370476329a916c1c101da01dc8f4801d2275485e4288716a40b1abc8728cc0a3c3017c11d9204a2e345948d691e122e21ad435786ad1a62485c0dc91c11b5947860408085010e355c6c981c723c145c606b9170a42f46b46989217016e489c13b86ad063648ae15d8786a453017409c52278d5e1094912d0e51b451e1e02e8786a2e3037c06d8cab22e2337a90bc0f90202485a911c0e3017d4886159910105f5487e43a879ca43b03d42c981daa4370cec20c521981be036c8de83cd1931485e8bd8d56a42b034419152138d5e4392908c2b3241f44ac34d520d811246e43c3520b8c06035c07180df01b6370c6568ce1038205e40238079011602a422b81daa413180c0e3913b020a343c13b819319c200ec04a91cfa39e1c82903c777239f473c15050dd80924372902c03500dd480e4318720a4034584150508b8c9e1acc8458844a3ff44fc36947118e2221cc36951fd899238c2862c5bf0c9e431440c51eb839613246e4850f036a022402f916323f602fc06b80e301be370c65683ad23d547ee044805f0e5a1cbc37b86fb0ea21d941108013030d47e6043805f03c6478c8fbc2490ec647d64318776a38b47143b251f380be478a8f8cda31982478c06f90e2a3df1cac430871ea3db036c15051eba3d2058c03c51e98d721adc023804903590f3621483cc8e0f02fc3838734a3cf1cbc05f51e583ba094a8f1c1e304410f3604586af0799478689d828f23bf00a412951dd851e094a8edc6af084a47668728dd8a2c702348b151d781f204048bd8d5aa3ab43946b451d380de001409b50ab809642aa8e8c721239f218c3c151cd812210a406a51cba38e02fa8e1d1c3017d47264288744a38f1d148e2c8510e5d470e39890db026d1e1e05f872f0df61d1409f42a3817e1ccc15187038e061e1a8e0d0990c8d46fe04280871ab546f607180df198946ee0288208a373356c0d88d32a36f21843a051b5808e46ce2f9807aa30b01748c251b1829e01da8d7c06f22bf02fc8af8712a35b07048d64755907a1d528d6c2930d5a0c7a8d5c6ad13ea27e430c89f2a35307b4129431d8d5a0b3418d40b7816e46446f340b7863a02dc35c829b04ca0a3c8c451a784e6017c35680bf0e5e1bec18d87650576087a18ec1c10639469615d831aa2d345a43b0515d8d5e1ab48ae829f1c6a456c8b3519f836204da379c29305c50c7618e82bb233e02dc1308de7234a333c06f805b04ba372c13886ad063e0a4c0cf8daf1a4e08ec37f80350ec21bcc389806f1c0205441678d50a34b467c02890b71c01468e3798741027146864308760a33f02dc8ced1912331466e4318750a3331ae4134826d011e0a3c8ca519784da46560f38252a327218c39651918382463e356918d85120c7a122c2450e65462e06182aaa3131ab48c3c1c1063d46160809183817e4606397917f8df645f63a28138a2f7071c89d5179820605328bbc747107a1d9a8bac13700de45ce3a0916990c21c4a385c8630e7102de0e086ad063e02dc3858293051236bc6f3823704163642862c8751089180e0479168879b10141f0424781224312122c21f04271c0c3b440b78d5e27b405b81cf038e)) (q (ReplayFast.packedGroup 6 0x1abc21190e51a854a6e6e982bd1a6d4a668e487528efb202c3be5195811e46523d6c1e30f5a0c4c17b86cd0c7635c23d6c6ad0f521eb4428880b0eca1ccc11380bf0ba2109c8ad828b0c694a5e94b8d709af7079c6bd529785ee372a3e1c8510f854a56105820f2527079c134529182064692947c08b04b2093a946d1ef017d4a1639680bea50736c4931c2f71ba5483e0479272a35349e41954d7b811e09541284d7582de0bd23cec05b01b202540388773a42e1c8a3b8c101026d1dbe0318d7b0d3a4a0c937879d0ee235d4858808d0d72199c32d8193233a0b9c10a927304d20a6c143822f0be208fc3b9876f0f76216442f87b50f6246a45d44d7b9aea018c04681bd2276064c0148d049aeb1e74907926f0d3a35fc6ba92631b0135d68c882cd1af608ec6ba520f80c61a749078209250742c4333865b005207948bd82e6a4bf055c0aa8d00a41f0234357801d037a063a3b8c06303261ab43ce90b1011a49bc34e8aef0d72199c32d922105660c0c3c782e710860854939877104d20a6c11f51a9860e0c923ced26f03f2018c04686ad037a44ec0c980291a0a2bbc3ce8a929a0b1ae4136826b0f3f0a14129479d860e488417d823d22290c76434879e80cf17ac107406380ce0c74682879d00ce018c6ae869d24de08ec6b08d57241e0b4c6b18d29235235b40aa927aa353358403381768f1721540b0c8690f160ad2033c31d1a0a05bc6b04063863a3414031804901de05b403b406399461a74941919102c2053c03180670cce196c16f81778d520bd2033c69d05a63582031d26f250646440b0806300ce053c6b1817700b60c74682925f050e03cc8d481db0af6164c2c4819f1ad635bc66c841f089a020c04a92718fc61ebc39451a99a5206dc06481c3235235bc6ad91bf04f61a7415d86af21ca35a421180bf0e5a1cbc43188510eee1d141248013027d05de941831d1a0a49bc356806d02c20a2418f81cb039e35bc6b0817724e20bd20b0c31d1a0a1a74333865b1ac649ec0bb816105c149ee356927aa50735b4946928325094a3632d86ad0cca0a2418f81cb039e1332942cd6d063a341434e926f0d6e194c333865b0cca358c079928505be355c92f823904fe040c0af8d5500aa04bc25685cd0416083c130825503ba33646ad91bf01b200cc945c249012a4a263be928790161c9a942c05b0d3a0a1c9429281250e01c40aa8d6105a634a2943c71310c220dc143831d1a0a1ae415586430c7635ac6b88283084218842e8822f03ca07b40cf826aa50b00cc01b8cd924ff3554926c0e904c20aaa18ec69d057649bc08b831d029e35840b2817902fa34a46518d6d00ba00d49078d6324be06dc926874110c21c4c93f8d5d250601c4940c0e125014a0e1cc92818c8635aa93fc0df00e20e641cb8d6b1aca179484e520f859a46449075279a4da1ed2383c7070fc50c766b0831d24f2328a18ec31d05ea49fc0ab86a91ad949fe35689df131249f61839220863b1a7493786ad1ac249e465182391aae0c741698d631a52054493dc9df060e262293cc1170d721adc0d69277a3d24902939c1ed051a094a918c8550f61483e6ab823b1ab945fe02881aca2e31a6c8abc6b310aa21a443348399072189a8aac65b0cca05940be84cc8d3b497434e514b856a31ce3c987bb10be1ec2632d20f05691e76651804922791a7634e879d160122468bf877890af45c46cb47f790d21fda3ced2310d0249bc44882fb0f3a1e843d3887510b21eec3c4879910fa0acc16182c103fe08e4098821b10ae3224369915705e237ac65a9155229601da42bd11318e617b42a486af0cb61994632854d10ae31e2639c5490d5e196c3328c5f0a9a215c63948918d021a6c42a88690f3e2242918c69d0d5a2eaa34ed26f0d5a0c6c93481310d3a0bec3ce87a710ea1eec3c4885310fa49cc93a927724620acc0ff85f7191548c617d87a110b21e643ce88750f1249bc918825b046e0aca93bc6ad192a444c8abc6ad192a1abc635865b0cca15242a6915718fd49d633e869aa4e71ab418d82eb1bd549c62a486af0cb61ab433289df138215344e5885789e2133234ec6ad16aa0c6c93481310cb619949388b530cf20c9c3da87b910b21eec42b887d0d3a204c2678549099949c693782fb0f3a21d43c482b303fe17dc5a35111a2221e72937ca1f0d5a29b41839267864e499c3d9526d90b2215a935c733017d49a66b190b11a791fa643487e8a4cf21a43cf82faa4cb094c6db52638d5a2bbc930c307152547de0f191f70dfd479602f86ff043e47946ad525f9ac6199c32d82e724bb1ab492e8305061e2eaa92ec6ad24b32d541838b00a463224488ac325222a1e728d5c45d0c8d458e70284251c1d44660468251049e00a4067913aa16307148b14893806600d467381991a35224618782fa90e721d443988128e731ce443187148ef70a6c18186af0d5a1ad491980b704ee1dec4fc89ed13ea224c44891ab2462186c4fb90e50cf2191c2f992592232060c90080df2161496e6ad86071ad1496635c86b701da01ec00e8049008e45ec0d6477ba46646b43bd8d9b046e08ec6bf8cb501da0a6c35a90ab0c8d495e076816300ed42868508ca2a4ab1ab4929c297063d49460c185531add493e21780d4a49708f46ba5249820a45ea3bdc29b0ef648cc8b852438bc218d23bdc77b2467) (q (ReplayFast.packedGroup 6 0x60c8df92bb052e4a8470652bba5424aea8dfc639237e4b2414b92cca5934b2404886af086a0f8435b83e306764b6420c52c9a37e143c9198e04a543021418986b905ee372404792730522093c95082531b5a38ac0ee81e704fe363411c92dd259238c296ec05b0d5a038420e8b050ba210e431a52d98626027c06a4245848a02fa8dfc50f0306021418986b905ee4b2c04792730522093c12981dd03ce4a848df92c98856035431e92ad81d609b2950c08f0522094c01686af086a0f8a8dfc05b0d5a388c6d18d870872038420f827f047218d42e88b04a2fb02fc11c8037100b1cbc90b8072862706f48df80df01b203841898d5d19b235ac1e6863d25410c4e0e08313237e037c070880505ee381c90786432505201606780d1062646fc07092a3241e372c0e08db70386372436681bf1a6604046e192d9016206bc02d86af0cb61ab433284cd0ab60ea44028bd510a201a48be51bb84c246ea8dfc31301a2033c35791bf21ca4a8c95051bf837a0c4c90791bf035e0344067805b25b206fc0e081c325a24ab405f872d10c61d440c392c9030e040496dc2f71a791cd639a80bea5b30c4c90781c103864b3417b92caa5af353c2878d42a5ab35442128d42a5a7483c95192cea5a34b4413d827d2546383a968d20f1b6e4a8c94352cfa45a10946e552c3a50e4b0a956c0d1019e1abc951915b255a23128acc6af22b14b363578e0d21ca143c70252cba45a143c6e452c9820234ca961cdb704fa383a960c6cd0ab54aa60a88138a5430c4c90781bd253f1dbc94ed25b1ae10f5630383d4a50f09ec9545281857608b2912d2170fbd479639580bea3274abc13a8db6862706fc18951898d5e108c8ea516b8c763572696cd2d05020a0c6ce4d2d9b5e09fc70748c5a1ca38aa45dc71325951eb6366850f0ab51d8630387ac8627070c18981bd035e033c064805b1a5234c46a780850ec24a744628d3304a600b40f38d2d047222ec6a8828122d62c1406f80d9253e34da8b5c0d10cb619942e8915d871e43861d784cc91770c4c0de8d290386353c06480d1019e231469982531a62079c6968239253a1d8404281af00b61ab431a85d121c22c1413f88ba960b45ac11048c58626070c6a7929d1a621d840de8d29010a06bc06880cf00b61ab413c88c51aa218d42e88b0504421da44058733017e438606f80e11a6e18f46a34b05847618ec69b48c58626070c6a781bd1a52033c35786ad2426350c287860718da1b3445dd1891a791eb61ea87ab802a061a3b0c0cf019207740f182531a650c4e333865b02624894462919306060b9c3b083128f5306bc9604313857a1eb418981c3160a4a1c6f14761a44a23148c982bd0262199c32d830305ce1eb4189827f00b6037c3b087a9038638fc042827f24fe06bc06880cf01921abc129802d07c60a7c2128e2a8f53016c13f82bd0f5a037c3b08313010a06bc8ae86cd084e1eaa3b0c0d1019e1ab431a85d121c20892189c27f037a06bc06780c924ba47943b0876510c221443c087a906261b346b8863b1aba037c15247ad857a09fc0de81af01a2016c11d8239254249746ae8d551af64a0445d87ad1ab54a8615e81c325422c1635692bd160a15340e98afaa43736d46bd8d7ea32748940de80cf03864aec9618d63010a486c11d82392325486e96180cf03864aec46281bd2436358a932c6071b6d486e35790e51c0a143c50b50e1a1c20a92462c1c31189464e0d780cf00b649946e98d811af6493431d921b1b6e339c707827901b2109c8c948c582622314333865b25860b9c96452cb871e0e4403952c99bd604c432d8665099a4554963c6a905dd211e43488470c9d4b16960821ea587033c8c452c18ed2202c3a4813ea577462470648c5a44a04c40de86670cb60c0c15e82e7118a49740e192a125754a1e042827f019e032402d82f71b92094c94781dd19f2087c06c8033012a4a1c3b452bb8d5a0c1c50752a1847608e46f18d8d1af649fe17b8dc8a4bb070c6b748c5a4ba0af4950827f037a034406786ad2576231436691a71ae1231635688c5037a06bc02d86b70d5e43946b4842307962c8496080bf0f0e1cbc00988510eca087c113927f0ba2105c84e8414a5831abc87281bd019e037c06c80e11aba33646b5928f24b618f46b852bb8262152495081af0d5e196c3568665010a0404287830703a2074c4be8b430a961e1c26680e100d2439458883a91c45489609881bd019e1abc333865b1aae46240e182e71b3a36b495d9225257f0c1495052bb838636b4067813123123674333865b05ce06f46ab80d101921abc95d8d9304a600b41f18da30a1e4af635786ad15f20c3c5c852bb819e46246ce81bd05ee355a912c50f24494ae602d8239006e01ba95bd2170f094ad68af8074a347468c3895265819e03240ee81e324c94ace0198094a563372c6bd8d90a4ff06f4067823b047249fc6ae46fb8d5e021c04486faa55f09ec1388dd2a55b034406786ad084a490c71f52ab806600d466f81991a154aa61418dcaa54f439470252a5814e09aa951c6ad248545d602d91d310161da410f8013000e45d28e9c05b0e361d248e9515b884e456a8e2d1c504494a8635786ad060e2ce23d5c0bf06261cc441e87aaa43735ec6db80d1019e032435b86af249a18ec3218e0f0c0e38141f0921b07c54a7e9478cd6a53b) (ReplayFast.packedGroup 6 0x364c14292ec802f1abc87280850366016c05f87ab0732005c17b8731107a201c39688630fa206cc0c280851c564ac200bc391010a06cc02d80bf0e6220f4403872f10a21d940c286af0d5a0cb400b838f0ba20bdc1138b05237e4ac4187806d04724b044e2921b1c7205ac6a747ab8f560bdc35790e50e6220f4403872d10c61f440d98185010a0c4c35692b119f21b342ab8bd50afe48f49168dc7079e0e8c1f38dbaa47b0a1491e52b580b602fc39588610e2601cc0038b04a47b023c1278d8d85520352004c185010a016c357841b1b1a38340da90e5087238146968e0f017e1cac396886110c61c7c3bb87d124e6002400b92b5247a36da95ad25119cf339c1f68098a4e70f541e78db707da49446734e2b887a1adc35786ad19f21b342ab8441079e30349169251082933e67158dc9079e49441f68cf89b1b016c0c28439083602140d98d2d017e4834398883d100e49cc6c683990366106c8df92c11a9e130471c52738366106c6d692c11b5d36363d586af21ca1cc441e88070e5a218c3e88d8d241b0bdc9584d8d8366106c06980cd030a02149608d8d1c560f546e447ab8e5a218c3a881b30def061404287aa830b061493986f701be03849899191260d1bde37b91ad26151bde95a86af030a1ab42a49319262e4c6c84c80850d5e369c6ee91fd047643940d88e23084a1bdc9068dc2a6374ad40c2927326214c5e98c861724e61abc98b9163a1ca458a98cd2731c1e495498553158c72383a985c18524e64c4c95ad30b24e64ad497d8e0f08424c648d68dd304ee4c5298cd2b5050e4644939930b256a4bec707842125a24c5295ac43d24e61ad495a8e0f08424c5c8c88646a62f34b498ac18524e6021402d8e0b899212ec69e8e0b020206c40aa9182a56b4c2c35692b504de469a95ad2730c761abc92a92b521ca107470252558626495295ac18524e6021402d8d9d1ba608ec26484bb1a7a382c0d8815507324ad2989c6af0d5a426470353118d5e1ab484c91911c0d4c3e357930d81220f8a985c43703094c1613b82811b2d49ce0c2927301be0364070930705ee4c12984c28701a94c1e35786ad21323772982c6af0d5a4264981ccf124a2370a974c6ad08424ba48ac53018d5a4baa97fc395088d4bf604886af07c60cec1f08287259a035407490aca4e70bdc93952fb8d5a4ba297cc05b25f212ec080813902aa38f28fed1fd1a8d4be62648d50a37f06cc04291bea5e310b421d8e34a4e71abc87281850d5e1ab493992f10842109484c8e22a5e349cc14181b3030a021402d80bf0e5e21443a292f1241e4bde2648d33020212ec09c81551b8d4bc6939818525b24bc40c281b30506021402d80bf0e5e21443a292f71b57016c2648d31020212ec09c81551b554bde141805b017e1cbc42887450e5621843c08303099212ec9798de180b64a6c6f08d3702aa04f297ac0e701a94bce11d82a0a5e3023c0c28313050a4bbe21b92ed81e6035296cc283010a06cc6c984c925b149ce0c292e70d5e1ab47169273083a4bae84c8e34a4e7372c04792731b5e0c0c69681b3010a13248df8d50a5631cbc42887650e5621843898dcb011e49cc6d783031a5a0c4c02d92b1050a08e40ef92b904a6087c0a7802905760af40a68d50a5cf1ab421d92e725d30a5492152e7887606cc31d92e3099212ec9478d931b8e36c4699815504764b9615e9174a5c709d413f8d96a5c310ec0d9808509924a3c6c992d9a37e34ca947c6ad0522469a8dfc101057a1e1a0c2c6af21ca06148df80df1bc603843218e30a4a30a1494751bfa37e061471f8e2b084a4b6470692df1b92181c92891ad1b5949468df81851c7e4b7c6e4808503021ab48c78de3047629b492886f6a31f0c4c8c752df86261ab496ec28f063d4b660c292d9241e49fa96cc18524fe06146d691bf1c7e109404281b300b60a0c05f92d91bc608ec1419200a5b31cac430871f030a0214142928f256633e242bc8571b354b3604892cca5af0cec0748418a59b10a407b80d4830b1abc87281849c1f02dc70748bb806602620c2c50f237e456c0da80851c5a22ec0c28dbf259a38141498289255a4b7a966c50f1b0e06168df915b010a06d445d826f00b6143c1428dd901be02fc39688630dea1cac4308713019649cc6d1823b1c5a0a3c70286cd01a64b340c287330ba2427470983ab00720e3c039832d072e0064713821d09821e1c96b4733817e1ccc405883f0c494ab606f92ac9b0f0bdc6df48bb8a1e361c8df850f1c5a456c0da808525ba4b6445d52dd81be03646ec928f19d94b368df850f1c5a456c0da80851c46038496692dd1b7e0bdc702829305124b7e6d18dd904761bda96ec6b5050a191a966c50f1c4603848df8e2d22b606d404292cd1176361e6df83130d5a0bdc18f8e049177016c047927304a6368c01681dd03ce0a046c380bf047200dc3958b0510c2174445d52cd8a1e388c07083130d5a4b646df82f7063e4b3296cc0cd237e143c716915b036a0214189805b0d5a49cc1298da3005207740f382811b0e02fc11c80370e561cbc43088510e261d94037821f029e0aec0a6832325ae0af470252c9a42e1de28bec09d04d9363602d927304a636b40f3827f22fa3632671c0df01b2338a402c805017d4aee43087db08914ab68c88dd8a5431ae4047824f04a603540f392aca37f)))) (q (q (ReplayFast.packedGroup 6 0x33f23b0c27f1b251b2e04692ec866b002406c80e119e2064c6b5418580120c4c3578d631b6e02340c2429f80120c4c3578d691b7e06168ef818e817b06dc0dd8d4f216235ba05bc0bf25761caa004c3130d5e061400480df01c202f419a8ce31bba0f349569233016e10ac6f08db10c0e0a7c52a4335a32202f214fc06b07562f4205ec1850012037c06c80e1053e02f435786ad066a4c1c6e98de71bc61b3452c8009030a1abc356806b07562f5219ac00901be0364070864301790a7e00480e101be0c4c14f842f0c7a498c19a429f8012038406c80df017b377470382f7260500260c2831300120a7c20d80bd0ec21b2c05b91ad10ae242c9138de1259e08ec6e746cb8c720024365829f0ec21f4420d80bb010a377497d8da7047645923e8c61706064c543e847618ec20bdc14f8d3d0d5e458a69ec6391a7a1d82718d2bf25791d8614f86af0d5a1d848ad890b1b56109484c88c58d5e23126d5c6af0d5a459a485c29f0d961abc71a842521ca388a42bd1db1bcd1d8614f87611b6e48b421192e71b911d8620d928e866b37746d8829125410a7e004818512160a7c3b080b7235a0cd46d588571b9f016c03086af0d5a296452a86190c0e47c26d5c009053e1d848d68335016e242c3658185010a0604189805b0d5e1ab43e88dab1bc2364c11d8a5914aa186491691eb237247ec05f4dab86261ab414f80d3063d1f4696f8dc28ec3495414fc90b0d9600240c2808500b61abc6e7829f241e464c05f872d10c61d443e88dab1c620bdc70790e50ec23812718c29f241e1b2c6e18db71b56372c6e7808500b6242c0049193017e1cc441e8807030a1abc3569099258249fa6d5c6cb053e1ab414a8e3105ee36ac7034e31852a483c3568dc31b5710bc921429f8d96373c042805b053e34b44858dab1b3a36b611d92009b571b2c6e7808500b60a7c69680bf0e6220f4403872f10a21d140c28e311b5e36ac6d64e318d96373c042805b053e34b405f872b10c21e0448581850d5e1ab411d8a59060e0a926d6d2c11b59373e0d993131c710a7e14f86391a7b1b2c17b8e06853f18e448586cb1b4e370c703827f011e0a4412981b303ba0a7a485c6cb0012061418986af0d5a37744858d3d1bce46b46cb8913085637846d8860718da295411c8dcf07562f4403689c1243231ac639cc730565378614792a092170024042805b1ba606cc69e8de7050602fc397873110a220f43a288071216483c6ddc2f71b61242e6e98de7036606146cb890b2582378a69ec0090d9618e46ee46cb8d5e1b2c210841d002e456492a90e51c0a0bdc97349138d5e4762365c43d00121ad4365864690af08ec42b429f810a016c05f872f10a21d940c2823b053e087c15d92be9217132425d8de08d97495436586f788724bea365c6cb036606c469e46cb8dee021402d86cb1b3a08ec13992008d970bdc37b827508724a3c36585df07220e541c783391b751bde0048439251e4a0a365c08500b602fc39788510eca1cac43087810e26364c6db823b00e6001c10f830505490cd66969305016d00260c283130d5e1ab40048287066a106c36592d32546456c17b8e0f084a1bdc07b80d51226186c48546f78d5e1ab47188e2325fa15e2365c41b0842107497d9158866b0cd436581b323224c4471c46cba3220cd40048287241e0614042831300b6486c95192d1017e1cbc42887450dee1b2c17b92648def381c70780f7259a1bdc06a52658d5e1ab46e58db71b861b3407b891301a9486e8e282f70856381a906c439085638d28e2c42b1b850cd619a81b30362464469ece3907d3132469e4335a3220fa40048287030a0214189805b0d5e4b4405f872f10a21d1419a92fb0d96383c70690e525de1bde37b8e048d97483c93f82f700b64bda19ac08500b60fa4004828725a202fc39688630fa2483c0c286af0d5a18ec3658db71c1e439419a8e048d970fa40048287241e06140c083130d5e1ab407980d512261b3494b43e9a3220fa421b8e3887d30024907843925860614042805b0d5e1ab405f872d10c61f448e28db71c1e439421b8e051c1a0cd6303927318da0f4c19983350d960fa41f5908aa38b002490784392586021402d80bf0e6220f44038185241a4b0417b84371b9138e60d981b51c1900268c880089c17471405f4dc784f21bfa37bc6af011e4994485400980121bdc3218e068def00240c286af0cce196c35686f71b8e18ec87284c905ce4b547059227057a2ce430d8b349c171abc9804dc78d5e18ec8ad8e3f084a231237bc1b3010a016c37b863b1a5a02fc39788510e8a36ac37b80090c7634b435786ad0a9246fc84c91fc8def06cc042805b0012371c31d8d2d017e1cc441e88070dee0bdc1898e0b1c62372407b8cf89c1706cc0c292c09b8f06cc004808500b618ec69680bf0e56218438f842b05ee4acc98146f78366021402d920d017d00266e386f70012021402d863b1a5a382a715c8630fa11bde37b8dc78842107431d91588def06cc00480850626016c37b863b1a5a02fc39788510e8a4be46d584c9237e4b6c91e92d899f3023c14280d48f5702441f046f7886e00260c2808500b61abc00b80091c1a06d48728e050c7634b470780bf0e5a218c3a887d10dee49ca00bc6af083e107446240098012061418986af0d5a18ec69680171b5a36bc366891305ee) (q (ReplayFast.packedGroup 6 0x1ea39ec009199e1094655805f0e791d0606e87868e7b00246558cc5194e326413f803d07da037404cd28d01310cd6004863b00c60cd417b8cb91bd603bc0bc91e900ed0cd631d80630cce196c19a82e702721abc3568db71b7e364c6998dcb057a109439791bf21321abc35684370af200246568dc301ba33840eb92768e5f1abc3568dc925961cae3668b38866b0cd431d806306261caa031d29d00c51cae00482f719711b2e0a6801d24ad0cd60048cad062747a492b41858e6220f44038185099237220c2cdbf1b9610940c28d5a853f057403b41858f5a36da09cc13904f609e46ce41398ec236da004c6af21ca04e418986af066a02340c7802923ba0cd40c2813900121dbc14f88c5032646643bd43e1907a1cf219ac13906261ab496e813906261ab49298d4e853f48cc09c4185a31e04e6357829f254e002414f92691ac61abc0468313031e041468d815101f200a40c286cb0ede022409c8d9d241e36dc1f086071c1e0a5439583350372383421d92fa866b016c19a80be8e57106c97d433580b61cbc4288745250204da09cc08900120a7c9348d630d5e0234189818f020a346c0a881850d96224c6e991e10e2a218c390813903723834989819319cd04e60c2829f1ba600249348d630d5e0234189818f020a346c0a886cb23c21c4c430874101f2016c09c429f8d5e4394004876f066a0a7c9078d4f216233c419a829f241e353c357808d0626063c08280f9030a1b2c858928700b61ab43958d431a3e36fc0a880870e8e02fc20d92e922b6482a3a3c05b23011cae19a829f241e353c357808d0626063c08280f9030a1b2c858928700b61ab4044872b017e108c212841d25d638fa395c0090ede483c485805b0e5e21443a2872b0c0e335a395c72f10a21d1402d8ce2853f0cd40c280090d5e1ab435a8747030a0cd46968cfd0d5e0234189818f020a1b2c858829f0f02244a14fc3351a5a061467e808d21621b2c3578313031e00a407c8105053e1f443958423084a10746d58e348e57446404486af011a0c4c0c7810501f21b2c858805b017e1cac397886110a21c7c389874510ae34049558d311a1602540a88cdf00de09749254d018112016c6d6485780b634dc68988571b2d1f46357808d0626063c08280f9005642c48b18d3d0fa133f60048d711aba35a46ab8089084a33f40db80bd099234a267ec23b01be016c9004ce3a552349a66bd2a91a1d242e4858d50918b37646d886071bcd0a7e0698253053d1d1e8e080bc866b10e497d818500120c4c35786ad118a0234858818f020a0cd405981b7037602f468084bb006a064c84c8d4b19ae47f492f83990f390cd60c28439118a023485883130d961abc0c7810519c60a4407c92e300b633f46918d931a62342c6d1808702a204e43a0874710c220f43898731066a02fa691c4390d5e1ab41898cfd0af20614462808d21621b2c0c78ce3052203e401592e30d72177c691823b032609a46a3c9e5060e27e2691cdd9253634dc044838f0f0e118c20e8ddc866b061435786ad083a426419a4cfd830a10e4462808d21620c4c357818f0056177c32d866522b9338e35691a6918b4b8c0048d5d1ad2355c06f823b118a132425d8d291ada06dc15e815522e9231600480891aba08ec06f805b017a35bc8c492008f03368c6a18d1f04760af40a891748d97064c67143e38e5621843c082a087c34abc8c98db0866b0cd46d38d471a4637740a891e0830b00243b786af0c760f8470781850c0e4a9a0c2c3e1030a0a146db43e18c760c4c35b86af19fa231490782870d96381c6a7843d01220f841f192d72611231635790e50c7634b467e80090ede0c4c02d86af0cce196c71c808d2162063c36582e7005603e40828285118a34f470f86071b46350c68f81e309760af401a81511c4e04ec3a0874710c220f439b87670242089c24a85d122ca384a70fd0b11b7e34cc0db91629a7b016c6a88d271b9636bc0db82bd006a05440f184bb1a7a38f43a0874710c220f439b87670242089c24a85d11c3e45961d2838e918b0a1485880090d5a02f43e89163118a368c6a186cd057a0a9c54151638d5e0234189818f020a03e485880090ede016c04484250c0e364c6878d3302a20af409b8747107a1cc405f80d922b3064c67047d1801202f4357808d0626063c08280f92162016c6e58e3f1a7a021c8ad8747107a1cc43e880be9c730c4c91e8d4e8fa303643e84d4f80124a7a67ec0090ede1abc67e8d4f241e48348e2860721ca10ac7114e0780121dbc1898d6b1ae24b3492d4d4f801233f46a780bd01a6033431d83130d5e34b470390b1031e00a407c810504a6439414f842b0669381e2158d6a9a9f034c06680090ede0c4c357842d25e210cc6b58e23031e181c01482531b8533f606980cd0c76002418986af086e02f46a7920f250e33f46f0c18f0052373e2f2822e9a9f002421b80bd0c7634b407080d3019a0c4c3578cfd2162063c01480f9020a094c872829f883600243b7805b053e021c05f872f10a21d1469e86071b46350c42b8d1e9a7b016c6a88d2710ae36ba14fc41b01a6033402d8061053e364c6998089057a02fc8e3923a99fb038420d80090ede016c3578d7121ca496c6b48d7b24a202246aa8cd9017e00dc1f691ef013133c60db8d511a86242e3038d3290af0af491c47d18326) (ReplayFast.packedGroup 6 0x8ec06f8751a2ea05443a7c19f1e61152e3a887610a951cf67f2865f85ee3e122a8c2bd0e7a3d1a2a5c7510e9e1d4432f87410e560bdc13f81b31eba3a4c11d80df22ea055480e84bb036609fc06f823b22ea055480e814f201e407c2a8854b0b2a1b8434282ee8a97407c13f91bf0a962cfa2a8c0df036609fc11d917502aa40742a885932036107c8df455184fe46fc2a8854b16851d467fd902d1f56405c7538273010a078c11d80df240e092232fc7610cbe1d3e7c28e7b1f2e3b947c8805f04fe08ec04191f68cbf1d843a0865f0e570bdc805465f8cbe09fc02f81b3010a1e7c395810105ee3a4c77e80df22ea00cc0e1814f02aa40742c481db01ea061c80d87530ea21d3c428886310c21c5c396871f00e602fc21f80968f5b15e423e85228f3f08ec17b8e928cbf496432f8b348ec31d847c282bd1e8d1d8639e874185ee3f9239ec2bd0e570bdc7ae469da04a08ec74e465f8a4a148432f86bd0dc10c4e3d787d6853f012c874418f80920a7a09cd19100c50266430874e80c70c4c6f88063062637aa031c06321620c4c0de81810cce196c170869d0132483c357808d031e00a411682951125026603181810cce196c858831305c21a7404c81390d5e02340de818f003a064c35b86ad0cca1cac404841521321cf2189c09900c6023400486af037a063c00e90b7198232e409cc0890322064c85880090d5e1ab46588ca1246e326464e827500ba06dc01d80950e42218c3968761017e331421190991995026604c828700c6023435781bd1bc10266031808d0d5e06f40c780290f3e1abc031808d037a063c00e80f32162199c32d82e7001204e404c87ad19710266357808d037a063c07c801d01e6064c0c0869d21620c4c462807b00ee053c39587410786026435b841510ae36fc7168d431c4633b404381b7026e108406e91ca8e831abc046818f01f2060434e90b10d6e0a2c31e80d5082a106c21d80bd101236fc6a18e2319da021c3a04809901238c2395c72b1a7523160048cb4862703cc85a8e3100121adc6558cc1194232b415e83cb0c0e0c4c667863d0829224e6da86071c01215e718890b07960c4c15e8d930c0e36ba404c3cb06251cae15e8d9a86270c4c57a46f783fe421a04cc05d00be34c2031c099241e1cac37b80628e571cac6f5872b0012482465c47ad80ee05e46f54769837e0b4c0a6472b85ee1caa398c1e5052a17862f0822e8e57026490787ad1b69155e0df80d487d307941074185817e1cc441e88070aa902660c280991ac6355c6b08d5d0012328c35c86ad0e5e155c6aa8265046e351a1f1c08f2111061604c81851c0a36746e9800919721cac98983e31b021cbc6f543e3810a0f8c0d883e887c708dc071827300be0f8c3b0472b9b3a3834287872b1bd51d5e02690968e57374c0048cb90e5e360411b85570d721abc13289ec876f0a4431a4335809601ea0c2c33501321ad435786ad23820612189c6ad060e2c820c2c009030a33046c385571be1061619a809900121da41db81850626332c6fe855781da023c0bc872f10ae01da189c42525c606cc333865b0a1e1b343958e3105ce06fc0b28313010a002440480e703b6067c2bd8c9d0aae03f440681870f5e1d5a404c6af0d5a243c4499237018a02fc0ed87310af620f44038556830b49fc333865b0a1e0bdc7188d93030a06fc17343b79bc636ec28783b70e551da697181b30012199c32d8ccf1bce36bc71f80ed00be456c287872b1c6205e439782bb05ce36440df81df046e076c10f857b0ed2202c4048554876f023c0048cb101da05e439783b710af007c0238d0504a10ede00480771961061619a9297084a0614073808b066a026414c80d505ee0024656842b076d061602f80991b760cd497181b3010a215c17b8ce101b6061405f4893811e1ae48cb824e8f5310b43234335918a1ae404c8335011e0a44127825303ce09b407381dd25c61ab406886350ba2224c8da81bf001232ac9178ca100be088408082bd0f51231635c8099066a023c148824f04a6079c13680e708720352449c01f001246cc658485781320bdc35c82690cce196c17386af1b263724699850f057a29da19acd87066a0bdc35786ad2132372428787ad0e551f4602390b68f5b00249048cac8f03132417347458e6202fa19ac099066a0edc17b87448ec310749114745a5c636c46e180e3083a4b821dbc3b705ee011c6e4850f0e5605e492043b78d6e105417b83b68e5f012c85b472b8cce196c16f8e30876f1ae413486af19c237246e1850f07da2ab219ac00905ee32b204cc0090cb6199419a80c9019e06bc3958d631ad2328c6ab808900be09fc39780631ae235ec9288253084a355466c801f007a0edc04c80dd1ad649742a481bf0e7b42fc26643b78012328c1f883ed1aca0edc6b5472f853645aa395c3350e5606fc333865b05ce002465c8deb02f20baa395c3350386199c32d873d05ce18ec19a80cf01921cbc129878100121abc3568cab1942333c8508ccb057a1caa397c2f71b96364c69982bd0e5d1cf60df833580120cd4047828504a61cf43c08ca28e7b0cd4047828504a6002439e878119711cf6042863b066a023c14292511af606cc3b087450e791e06077801f0edf0ecc03d473d80121cf4660476181ee1d1e21580d48e8b0cd4047828504a6007c07780d5070a))) (q (ReplayFast.packedGroup 6 0x2fc15d87511f563d1c37f82491cf61de411d91d71a351d460f1827304921de48eb821f04760bdc3c18ea685cb0b9438b472d8d4a1b1a38bd00b205a0bdc7cb42e585ca1d0403180bf0e5a3e4474980df047609cc3a8871704e608ec06f8751037e405c0d9808500be0aec0cf8f3110de077c4388157203a039c06f9201037e076c45dc5890b26407c20f901a90e300d407e80e701be405c0d9808504e6022c02f87650e261c5404c88170e16061c20d812101aa11ac295829910e221d63c482b290e343cc288841f0c72406a437c19f1e6208ec139821f04261c6c66c87650e9d1d4680b81b305761d447ae486b8d2a0b9a396c74105ca018c39680be8eeb1a5416f472d85761cb4753823b1a36084c38d819f1e821d940a881570eea3dc2396c2bb00c621bc43581bf010e09cc02f8d1b0426475c38d82f71cf6067c06f8f230eca053c0ab81a51f6e21c439691e690e3359c07381db0b2216247da841f1f7121ae435886f84760bdc73d486da39204fa435cd1b04260bdc73d8f47033e037c0db91d302a23c8a172c04700c602fc85b925705bb0b7433082e48e833e143a08ffa90d300cc04a4867820204fa431c05f1609218602f8e0a90b34324266485186824362426c0e125fd0f5604483d4909309fc8df479d81061e7214ec29b0539210e04188ba908309e48fc483f8d5e431a039c05b00e501be02d806e80e3016c038407580b601d210fc05f043d026e041809a8493021c1244187810a061a04ac08301290f4604483d08447017c111422780be089a110c05f0441089602f8224827f017409f413b80ba04ea09ec05d027904de02e8136879f02241e743d381120f4a04bc083012d1da60b28768906f2164424482990b220a23e4c8590f911e6642c8798903b216440e483390d2213237cc8510df11d76428875c8e77214439d481790c24792378c8610de11f3e43088368f7721843e747b98f761ee23d3c7bb0f4d1e4e3dd8792902b205c40a47fd902e1ff23f7c8170fdd1f3640b87cc866f210c19b482d908620ca3ecc8430fb11f2e42187ca903f210c40f47bd90ea1ef2412c87510591ebe43a882488e71ebc239483d8f5e2102406c7af10191f8e3d787e28f8b1ebc3e2480b901620fa3afc80b0ebd1c1641e8704900f20f440347f3907a1fca37ac8630de91f0643187c08eb7218c3ad46b390e21aca427c86f0d65213643386b2909721b4359484590d61aca327c84f0c9d1f9e426864e8fcb212c32747bd908a193a239c7e708e51c163f28472866f1ef419b40198e0a0062380c70100311bf637e80188df31be400c46f58dea0062378c6f10031346e02f8dc69a27040402e919e9a1f03948b74d0b8d0e441a680c6ad2235092e047824a87bb02441ee40a9811602a21efc09107bd094e0478252849b023c126424f811e093a128c08f04a11b8e35686e28dbf1ab436f46dd8d5a1b72370c6ad0dc112be33a84ae8a3f1abc28f45218d5e1482291c6af0a451476357851c8b9f19cc2e744b58cea12d2258c675096112b633a84ac896719d425946ab8ce21aaa292c6af0a4933f61e38138817b06cc05e4cf180124812673c15f2521338e02590a6999703c48554cc9809a42ca662c009199533060048cc8997b00246624cb980123302658c009197932b60048cb0995700246564ca7801232aa651c009194d32860048ca0993b002464e4c9980123262489c00919451cae0048cb88a971ba436340bf8a9602fc7fd901703c63eac042902d04e6197c7a0872b1e26036c01d928a8e57197c7a08fab0e423a9c81690170e56055c3bac4c120c51cae06f81e3010a09cc8f0871310c21dd41244721808e495a05fc54b122602fc390872a8eef06fc0b2814c8e431ddc7c88efd1fca3a4c32f87211e61337e963901c8e431c8466cc15709824072390c0df010a00d48f0871510c61c8404a47778cbe09d404382f71e463e1473d8ee5006a078c06f928a8cbf06fc0ad9178817f1cac489854b017e3a4c32f871782ca403a32fc1bf01ce3f940a681031e62197c80781db0e2e055c80e84f105e51c5e18289788cbf06fc0a681031e62130480e81570476037c13a91e10e2e21443c282a4817f244c2a5865f017e059417b8fa08ecb037c8f040bf837e0534015810305ee3c8c05f872d83761cb205fce7b006a08ec06f81e3010e09d405f82488e5b13247dc40bf80be021c3bc877710a2218c38b87650e5a01cc8f180bf0722174420d838e99af18dc3634ccf837e058c0a649138d96152a39ec41f075a406a365c1bf02c61b2a2a5c54b0e7a3fec8168fab202e1e0e4898f130f06215e7ec804b10ad1e0e139808503c609243bb88630f06036c65ac2370541244e0238857a16e40fa39ec73d0e571cac7cb473d84ea1cf442b8f911eba06cc08082bd1226242e7e3804b1215244e02f81df046e4b1242bc6ff05ee3d1a37fc2bd03c6021c02f827505ee09243bc88510eca1bfc11b885700963dea487c047121742dc8074893808e03948d84891808e215e85b8fa090131f447b547718366017c15e87708faf04042a8c05d1121152e2a585511ff640b47d58ea71ee21f5c0a888088faf1f5c404c19f1e811f5e08081b10ec3037c02f91a323c1154639e854b0aa209fc3b08e7b1f2e3d1c06f823b036e45d40a8879f833e3c8a3b0c2f7036609fc8058f5d1d26) (q (ReplayFast.packedGroup 6 0x3bf4019901b1176205c389807307220e5480c8057067212a486190bb06f122ee0e08dbf083622ec210841f2042407c0d18d809c1f165c749823b01b6383c7ae82cf02ca0baa707c03300de1c4c6d5d1b71b4d165e06d82730e5e05e47e381df046e00f404a8dab0e450b1e7c282c71fc9165605f87d11972165c7f485951d2d3836016820e9bfb0acc89487b3064916567cb900b1a5a067c7b18f3502a200d42ca4df1a2ee089a3b0d22921b61bf22cac085036216546eb8df08e9f10ac233459581ce070413c805f011640cc070876104723f2c2ca874f00e1165681980e707220e541cc9031206a17340be86a90bfe076c2ef85950c8d1d86070827900be01bc3a7c7131bfa205a2cbc7d1017e165c7f28e930ec21d3a693cd2725711d867c880fd1a5a3d740d881510ec134b607381c102ca34b40ed4e0b835606a46f1426384c61b1a2cbc0e70b2d381e19c83789c0300b41bd45979c021f4470585971c0d38161cc80748b2f053c3e880bf0606165c7028e7a9c0f38043e88e071c1708ec34e8e7a9c0f1f4405f83030b2e39ec0e081db033e3c8c6968f4702a238166ab92209c030b1c7c24dfd883e37f40e790369bfb106c21080d5052e40e26ddc495024136de36c86c682e705cc03b4db1a4524a640c34d9d9b760c6265fc3e10df91b5e36d831a8d3b0b1c05f85970dae08ec11b81e304e232fc37f869d02de339c17582491cd60aec3bc81b1020221b265fc271197e3c3479d80db0076351a65fc27104921df43938d9d01c6036c65f8e4d19963bb26cecd9d216e1cbc01880951dd932fe755872f1fb91b5e11d81c101ce36c436b814f1a1e076c65c8cbf033e06940d38e5d1a5a39ac0a98dc31d5936c6073869d008e1dba36bc23b03c636c40cf86d69b63039c0e08271015a038c1248779239236dc0bc8db11d5536de0738d0f03b632e465f8eab034a164236bc23b1b6e05e40b28e5d1cd603f436b8eab197232fc6f8c1a5034e378e31f86c68daf06c411d8cbf1972070402f8271010e378c75882970dae0aec68990db063e1d1436d841f1d5d1b5e0d281c10dae379e0d386c69bc7017c13880870842460a6dbc0e7038209c40438d0f03b632e465f8e5d034a069c6db80fd1a5a3aac3638e6b0b1a1bb40d88eaf05e6107c91545978b2e0b1c0f180df0d49378603780331e1937760f18dd9a342374e10f8dcb85760c626e4c0331aa9371e90b80729b8716543634d3381be0e646994db5a3ea09226c8c5cd0821355e06f82711aad35be3de87888b2f0b1c6c88597029e35bc06d8f0d03c609c412487791b57475c6d545979b2202fc6da80e311263aac0cf8e5d1d3a039c0e0814f03b6162c2cb85931d5a054c73582cf06360c643468dbb852e1b726dac0bf1b220b1c449819f1cba3a740d28cbf1972039c0e0814f03b616447558db51cd634b61678d2c9b6b053c0f1805f04e2021c0d881531d5a1624757841f24d6084c6d5c21f05760baa6c8cd9101b636ac7268db50e5e3c326dac0db04ce3c340bc89649b5736441638dab1b6936c665f8cb90382067c72e80fd1b6236de0d2859103b536d60f1827104921de48eb821f057636d40cf8e5c9b6b09c41248779239202b407e8e9d05d636c60b292291cd536ae0cf8dab058d36be34686dc9b57078c13882490ef247240568d0f02c605e479d8f6b01fa48a26d3c1b1020248a26cece4d1b2639726cbc7b90d65364e01d80949b2335bc1634d8786720e941be4d818db61eb26b8c6db052e0c826b7c1e30d4b09c43524d6d852e0c626b5c0fd036248a26b4c0eb07220e5c233840d1ffd359687985109ac7025400382489ac303ac20680a89abb0e441cc9005095217346adc33906f9355e0f080371aab0924964806e9aa300f40f08d47812a34de94482488aa3154412442c784e202fc1638ef301b634dc74680331fde351c0a781651eae353e0d88101012a1c8c8e492289a8f3bcc0198d4719ce3d5c1758d7505761aa480281551a26352e43787429a8f3bcc0198f2f012a1c8c8e482eb1a7b0aec1678f5702a2344a69bc6ff1e5e00ec04a871f248e09240f08fc30e5e3fba352d20704910cf635982d18f720c9a163c0bf1a6e34f40cf8f2f1fde351c7e180510576368c6d082cf05a20b1c3e88f571d1a054406f80351a26436c38c807107221a940be9005072e0e647ff9003067a1734206837a8d4b06940d386c70d4a0bd26a3c23d1fde1f447464d3d9a6e02fc69e8fee867b0cfc19e866e9a8706d440b4d3d85760b3c0cf8f571e5e1f4474680df02a200d469dc06f22e6344a69bcda31b423fbc0d281a70d8e1a941764d338842112236bc2970dae0c82698c6e5215134b618c831b052e34a6374868d0ac61b72693c7131a4746dc914490b8f2a1e223c1c7d11fdd1c5e3ae8778817f02fc38b46ff81da05b4024807685cb213c40a8580817f1d0437f80bf046e08ec7e3900f0e5e3a4a05fc063017e1d0437f82e51dfa0aec48587831d25347e07a84668f0709cc3c14cd990de1c52582c84521da0aca485c90b01b609cc01e81df043e21c63b1886fa40602523c1c03301b6473c04a47518ece436c09f46ff8e8209cc03180bf0576078c37f875104921de48eb821f046e08ec7bd8fa10e5e39ea3a8c1e304e609243bc91d7043e08dc11d82f71d4e3f6402592568dff1d040f1827300c6) (ReplayFast.packedGroup 6 0x1d0413f8169010a36fc6de805f017e05cc11c8fc70f3e3bf466f85970ee23d7402a815f020604bc2a281a10e5a35d22cbc0330e86436c90187190e8a025c038843f0b2d337e7e3879f1dfa3e4443787711eba03cc7e3879f02ca06fc6e4486f8066352a3cfc0e91aa905ce0b98efd00661cf666c806e82e7405c13f8f9103664b947ae81731e62057c49e8305060e24ec4a882d50c7a3f1c926828b05ea1bac36f463d83be4ae48b4821e82e709fc0d992e51eba00d4037871323421e7c182821f03ba077c8dd8fc682d30a7c05f8e9302d205cc807430d876201e20b9c0ef051236d20b4c0bf053e3a4c3a09017201e3e4407781730fa23cc477e803b061a21bc0d9827f010a017c3a192850ee2106c7ae816900ee01fc00d873d01aa073480f430d9f221f440d9827f010a0a2c8108efd02e63cc402f830d250a10842cbc64320350c3601d886e853f1d0405f81e304f20a7c18685970c7a3b9440482391ef63b9401986431c1e09249648070901300cc66f463d8b2e0a2431e8239249a3dea31ec597051209e49268f7b257218f438981af1bb918f61448279010e017c95c8713102e377431e81cf1f71165e004827903c620240d88597047234f46f08d811e19378600488090362165c11c8d3d1b46078c13c8d811db534f67468def1c3d165e69e8597101206bc14482791bc134f640481b1036a0a24004808b01d23aac69e84371c52387a755cd411c3d3a9e7108e1e8b2f20240d881af051209e46ee8713257201bc01980351d1a165c76d4e8d851249346968f4e901309e40f1805f1012021c12491f5250a3604321863b1e2a108478b4de19bba1c4c6f04d3d83960352404c28904f2070469e87131bba08e44044d3d85124ae4404c27903c6021c02f924d0c8618ec1248fdd10123f7a1a6c58b03b50c3614f834d017e1d041868d3c9c1f3ed41c88399072a3edc7d8833900b217341be837b094a105269ece0f1dc91e7e0b2893c861b359c7d5800901d23a3469e830d0e2601bc01a879e861b46841868d1a9d1b3e840748d6700123a3469ec2391a7a3dea746c0e91f5609e49728f47037e05940ed819f1e4600d403787132342346c182830f131a38fe34686e90ac61b821a6c0bf01e60d3271ec033072a0fe4718c0711c271dcc04b4dd3873201c46c8c71d0fc611321a6c29f0e820d3411c827903c602fc6c882f71b023c4a6e4c1db0a8206b412f820b0bee0bd26c8c2f71fb2355613080510152151c10586431b2134f602882610152151c393c1a508e119160e6814c88e31904363434d853e1d0413c81e3017e1914098834d036611c46e48f1288e306cc13c81e3010e017c0cf8f4101fa00d403787130e2a4684378870b1a3647cc2d38683024211b4327870f05850d3605f8741053e191413c81e3010e017c23882f71e2600cc03787130e2a4684901870b1a3647cc15d8683069a197c7a0434d81320d32238c0bf0e820a7c32282f7011609e4043805f037e067c7a0803500de1c4c40b841b01aa0a2c83384c9084e41921a6c0fd0de2061c04b81210b4e11c41a683368c8b1c9c13c8d3d22ea0af40808d271fb2021c02f86451aaa3c4a322ce03001249340d2828b034e067c8338f41006a1b1c03786450e2638c4830472785ee3dc214fc741017e0a7c3938e7b01de0a246e9463d884e107c7dd863d1f69374e7d08db5a16e1cbc05182aa82e703bc0b9472781e61c9c6c9c8571cd6368c74e4809a3ea108494247279012024c397827903c61bfc124877d0e4e364c79d472f85121cbc7094da383960a24167831882e701240b9480990121c847868163216e00748d24d5184f2078c043805f23ce475c6e9480990ae202476d485783820a2413c81e306320aec6d18d12853f1d0405f88571f5639ec13c88911dca36d46a88f471ef6058c14f4db5857a06dc6da86ff1e4536d613c81e301f604dc6d1cdb50e85215e3a088571b4538d6294884490af388c13c8d5105ee215a6d1cda31c470bdc7534da39b460bdc7894da3808e42dc6aec2f7207d34f60d981b11ee11e0e1f280968e8302fc7f28e23017e3f943c18e351de61d0469e8e8d01b200cc6a88fc30346068466c8da31b4201c46ae87d7200534f67c28e8d1e5e03640e082890066025439191c9063234f47f74e3984fa479a6aec055072a35747ff4e35817e368c7f28f851b420bdc70f8ffa9c63108440b4e2d8a861b1a70fc1c1051206940d386c70dce0c7a3c1cf85017e1e0c70f4e2384fa18ec8034e1f9fde03bc7f2872f05ee3fec1448e138b2a0aaa3ebc6450d8d1d5e0e787568e2f0784124871704051e6e27484750f351656180826a817f02fc81280bf0b2a403a16dc2db05b219ba19bc3370fc91d5e14b90bc8d3b1c2c0904595817e1a747d042c78fae092205fc0bf0b2a0b1c7f4900b1e021d5c74b8e0f84f2078c6c0c03301b2351a6aac03301b2337e0f182791aa91d5e0e0900b04f23c04076872f02f2076c7e582670a82354406e90330eae164c37f903520623cd425a8495158522ee88082f88d4b0fe404b459799ce3b2a1ddc3bb00f90b1e16382730b2a165c7c88ee503c6036c45d8e7b04761a9245dc72f1aa23dea2cbc2c704e6017c2ca80bf0d3a3bf406d85971d2608ec707814f11763d741678ce71e62055c66f48bb829e070404281b102a20554798901d243a))))) (q (q (q (ReplayFast.packedGroup 6 0x39147748edd201e351a7a5c11122723b662b6831a9dab03ec0808eba8c9f0aec0e081650c9e3b5476c8ed785120c6276ac6610cda05f40b28ed509991ce639c81208c9f19b40be866102ca13340b7864f1d723b5615d8e438cb2199c0d281a70d8e1b6418d464f85760594336817d0cc213343b8828f052609bc0e08d7102f2053c181831b0ada1b643278d57822244e2327cd57034a193a6abce431dae0ccc76a464f8cb2199c6f34333806a016c11d876503c61c4c38a91a10e1647cc34182c30f2e1c3c89483331aae0aca199c0870b4a43947bb86071e96193c07e83330de13dde7a38f770c9e03f42448120a03b070415d901b818a0c6280ccec11da63aec766808704e206c408090178842401a807c60721ca3b92803c05d23053f0e02c85cd041d3d3e37486dc9db716c4349866e8fff10c43ff4eb1838e0a3c18c4eaf89ce13bc1bc4e2781d202a270cd0ed0f6924ae187907720fa1b4a48bd07b0d9d241e2ce85be91eb167486248d78a7a1b1a446c53d09590ff644683fd200e17f4495488d91ae241c803892b11ea245c70c84cf0a52401c4958f4f09f2047444648f5a00e24ac46b8907099e140c27e888d11ea14ac08e8f4e9c3313ac47a4cf588ee12b246bceb10a761abc46b48e389fa402a46bd007125622be3388eae8fff0d041c743fd9f860ff21ffc81d10610e06053826c86ef0ddc010838087fb238c46b83ff11ea1ffc48b88af060213441fe9007125619c40418e19125233d270cc8d707fe23d43ff8917115e0c0426883fd1c4d238e46b83ff11ea0ff43ff891709a222bc1808e19069e238c803892b0ce2020c0538cf49c33235c1ff88f50ffe245c457830109a20ff4803892b0ce238647574cf599ea3aba713d007125619c40448e271d5f1bac363492f81d602a2494c053080e0cec1bc47ff91ae0ffc47a8089010a1fec71187ff120d247e3f7884e8fff0ff4357900712561bb43388eda8ff71ffc3d38f1487fb0ff42a0891687fb149c75785270112020c3fd87d9123e241c29c88e308820d3c1fe491f8ff21fac2688527200e24ac235849906a6247a1ffd007125624a449780850112020c80589071fb2149c2a1853d11c6245c2208f6b0ff61f641ff8615123f17dc48f500b8a6e11dc25750079f96215449487b1125d38a63088e28a00b1fa440d85bd0c9a1262801c47509ce12ba7ffc47709650bf618382fc9ff71a541704fe988ea12c27efc30905853f76425882d0c193f6623a84ae9f970c7478a4fc786de173a7e1c1171f733c543d090ed05693ec637786c69f5f49b434d4faba43e3c527d0c695028e13b42664f7588ea3dc62a284ac9ed715342894f4f810a0224711846b0ff21fac24d4f4986ce10627a2c8550d3124a637389289e8304b42594f3b8b5e16b40174f35887a1602798c4d309320d2c20c843d0b093cbe23b851c9e2f11f428f4f15810a021c17f4d8d854e3632789cf130db9388e2958e229e2718bc3168eec9e1b18bc06a4ef3a4f20c9a494c929122e158c34686dd0c5a18bc0408eed83b2074c06a4eaf810a02242a2853b1de524a67768eaf0a8e238c30989289de7241c71188f49ddb3abc776891f0c2224a2776c6ad0ce63b6a125c28f04953abe3568eaf0a4e14bc47a86751db71b1c758c301115d3abe04280871d5b219490f82fe9d5715b43704ea783ce0932714c089010e38a2746d1570d3138a62cf860c9c4711ac28a4e1f8d1a1b8a707c089084a205a6f0c08b25e9377600e82089b9314e42914d698e46040491490db0e3201c41c88d6908ce1e0c7794dbf8f564c3419d90ac9b6b36fc0d88db49b7f36fc7a281b91f5d36fe0db81b303763d226dac1b503663dd26c9c0e101b2037c7814d6ba36e1c7a6b1c673041d15ae2b5847d0a39357634686de9aab03bc6a5c04d2149351e11d8d570eca1c4c8d08d1b057a4882404c0df0476202269ec47d0a6a157428e4d2d84f2078c6a346a581ba00fc3524d27a40647d46b14ce7834606846e14cdf834a1b1a122c08500be09fc0d98244921f06fc0ed43c1878201fa448c2391a35215e34786dc8fa31bb436345518ac6166216ac2cb05aa05ce1a28169868619ba05fc53f082102be05f8169015e05cc74980e101b2406c77e8dbf1b7a1cba0b9c16901ae02bc2a88efd01ba406c0b9900e8aa3243c057c169017e02bc07085510c863ed22a8c169015e036407080bf0aa2190c78a4741900e15622a8c169015e038400480bf0aa2190c753455182d202bc05f80e10aa20bdc0048e030e5f069c0d287d68b2f10ac1c7455185ee4182057c169015e39ec06b88911dca03747da8fa102e705e491a40af82d21d0405f8173015e1bfc74e8ce710ae39aa14fc475095902be0578d93053e0a2406b81c10aa2058c0ed8541035a0c04155455190ae3daa14fc0d70e5d02be14f8e5d015e02b474e80fd03c634b42a88e6a853f1f4442b87211ed505ce6ae816901ae388c0bc807f0bfa0bd20b4c741017e0a7c0b481730b2e403a437c62d0db91e7e14490ee8e5b11ac28845978b2e368c7ae45978b2e08e47e38289249a3bf47c8886f1a260aec14487708b2f0a247c885971e62339c7ae872d1dfa00cc69d82bb0ee3070418c472d9e62339c7ae810103620a249268d271f8d165e7c88da31eba00d40378713236e35aa0b9c29f201e0a7c7c890170366) (q (ReplayFast.packedGroup 6 0x215276cc0910116117420a4ed78b3e16fa74bc091011a157c2904e9389aa43f273ec091011a14dc73e449b89363a2615a8e7f8f261fc273ec4770a4539ee045808f04d539e6019806e9cef13e473ac6eb1cc5358e6b1826a9ce720b43d14e719096207c2de4e6d84d639ae00d8025041d39a6048808d08fa15b42924e6585861c3c42f4d9781220234469c47d0a4523060198e3087e7008c064814d0262059c0b283f31182233606480cb063123066cb91051182234c46484d303ae2332460d105117e134c0eb88c09b2f023c0468fa520220bdc82148d38cfa0c1488643f3804603240a6816502ce0fcc35f83011cc622da1f9c023019205340b380cb0122022c046865f0eee0c640d686bd0a4e151c73188e91186234c1828f09207e0c9c1f98d969cc71a1c3554e61923e126272ec28d03da08ba72cc2872291395e02980a89cab291c51a8351144d394e35d86b503eb07cc0fa866e9ca3021c138926a925f0c0449746f180be077c3784e4f86724592726c3df261a14e478b4e4984fe06ec8f34e0f82aa04f22acc57f0ab135c633f86d09a9f03cc69bc1c101a934b607981c301a9349e825839520ad336619387b310e744a4159486990e6214a421d0850d3520e62cf85c290130fb41f38ec88c9f193c17947cf86a20f2c8364783a2ae41da327c6870382193a3b8cecf02aa3ae2327c1db09e21bb41e946278dda1a1c27883d385d61aaa1e7c0f501ce3b3204dc2bb01360baa1e4c03307da025a199c50f079d060e02a812e815f17a411a409b8cc219b40e082bb02f205f40b78165099a10dc80e8d711e96364c3278ed921ca02bc04d8e7b1caa39d473f803b04fa181c0c1877105260a247398e7703c6036c69b8096830710dc1f283ed07e239f41e48e788137053c0bc817d02de05943368661099a407415d81c11ae23d2c3278ed9086e364c87280af030606c408092290e86466c0c3809b00760f4c72e409b83620404914874324060aec199809a87a706c408080831cae398413e8425200e036c76b8e588667070421b8d9306650f262c583a108cd0cce08081b101060c64137829305120ccc7478e9301b60f248034333a4521d0c90191f5012a036c74b8e890796078c1244183838210dc6c98e6b1cde394c7388e651cc600ec07e827d0c0e10940068e6d0b164264364818301360f941f88467074239a20c1c7230e3e1cec3e781210c4e12542e8909d1cd10036212860704fa03741f680970e3e1eec1e883d3001a060c70742bf8e2a480c09ac0d9108502be15d901d0c9e02bc0e0866d02fa19840b284cd1e963b6418c80d900660aec0e08d71086e364c872816502de05f4181826f05260a2409a8f651ec63d4c7ad86071a5904d60a782bf026a3c647ae83331ead0afe7af8f1b06663d6209ac42501b200cc21b814f03ae15e436481350e461c7c90b87cf00de08ec7228f50826b036443440af8c9e036401981c10cc219b40be8165099a407415d8f4b029e353c057813507da1dc414982891c260afa36cd203012d0afe037807107323e6c11d8f88826b353c06c8033038235c421b8d931e963b648728fbb1f6e0e64038871b0e060c647c8827d01b20a4c1448f8525e63e5a057c2bb029e05f40b7866d0cc20594266901d0c9e353c0e08d71086e364c7a58ed921ca1b6405c80bb03ae15e418c86c905260a2409a88091e463eec05782bf1f2d04d621b8f8d1e3e3df47c981350eca0e8438a92030f05202606c8033101220e47948f9d1f1633643b2483981b200cc30388391a5a3dfa41cc0d9026a427469385d1107120267de8f871f32181c4044e43902a213a36cc0d900b6020c36c8e430e461c7c8e4922901f63ca478f8f2304fa383a721c0d9006610dc3c183910742025c0388713236e48a407d8f2107e23c8a36ccf251f6a3e4c7de80fb04fa1b626a7c03301b2353a3c1c0d90066162c3c184669ad3038420e90068db31094803464f8cc219b40be8165057607042668437203a364c36c864f02de05e47a58e431ad1391e07092b89b77010c6dd4e458c0e188a6c9c08f051e03526b4c14f020206c4914874910161d0c8cd8085038235c40eb9105030e141c18c831b04de0a4c14486c91b2639146b48e511c8e43947268607084a188a6b4c101036248a43a1919b030e141c86d87192392021406f90071ad200e401a8ed31d92109484a8eca9ad3037c0d8843700de08ec77c8ef7084a43946b44d93a4521d2440587430e1601747778ec31e0a3bec7248f07006a078c09086f5092a0cb477f8e4f0162364c84e85d10c49393e91490db0e32401c95c80710842109477583911e063c0402c840306f1391691490db0e3239147288e4f01c6405a722cd93203200d43b280711dee0e6477a46d98c9e19b40be866102ca13340b781790db1351e39d81208db30aec0e08f4b1ae2053c32c866706320c6c1498289051e15b436c8e450e73069c66f413581be017439c8f211e4e3ca478f8f231e3a00e41cb832f010e078c03887131c1e04d4378473981be03ec01a87390eca1c543858d471f1e048424a8f949a8f037c07d87390eca1c4c01a805d010e078c6a382bf0de23eec1978fb28e7300d47c48f83066f0e5c24a873900e10afe043803501f6017430286071f0a3edc3b282bf03c61c4c38a86f10e16048424a8489066d391676f8ee11d76) (ReplayFast.packedGroup 6 0x271a951c4dd09c22652950d30d08a6106294fc68d0cdd3d06015930c86e3150c1b88f40a4730c1491c529d8dca488294dc30924714a66014802b04a6034c9865273819e03449395297838e0c7a948c0f100f54a3e0158021025d430e66090c31189489e3209226a51b0d9c844528b823a0ad23e8c6710fa14a262698f310d3d4a1e17a8d7ca50b1a0418486d0a507074406a5281822e06040d64f318a8e215442e87e9102a3cc2859c5a50cf642ca93fc3070f6243c417c50f5a1ea388a93cc7ef104149de21a829124e7094c016930ca46f48dc43c526989a6135c5ed5265a2061b42931c8730d3d3ebe33c8faf1061497e42a869e9fbb16947ee525da14a2152792c46b1e49496e3428fb6a4b30c0c4345257829249562408114a4a7016410752519bc61062926c0e3016d349e6938ea0a497008410752438ca21b1a920c05504d948f606781daa2030bfc88082b2a4773634136460f8b4a1864307478b8f1641da91ccef320ed48de93687b0a46b06f406a523386e61062918c833246148be18e9072a45b13442698be4a45713442698beea44f17341365223a32a09b27abcf570941488634286e0a43718442cf8fdca43319e4746520da2ae1a7a905c2ed1bed1f5621287d49e0f1384783492b8d0224aa77fc47d1dfd0a9607182a49c93017c7244559883e15628f4c61123d11d4e07e8752a41300f404b4e938a563a4a7b2c6751ec9353e1448d4e9ed714a47b54e3d81ba38f21eac42507a91e76019879c9ddf14f477742c983de0b22106c0590419407e0bd901ea39f07248e750898a8e422241cc6111071179e34685e6815f0a5405752078612444a8dac0e523694816077876e907f002441f51d5810a1abc04491d48cab177432a4f198dda3c627bbc6e71eed3e260238f88a1ef1b9487b51fd89d20a7a8fdc4fb0b3147e62ae84ef0b3147de1438232a3eb00a400e820e85930b2411851f383ca08c28f8c1730b2d47be8b4806e9f1f078c7c751eb8ada3c5a8f4c3551071479629e84aea3c70d541a98a24a3c331241aa8c1e8e7b00cc39e51dfa2ee04f28eec1df04fe087a106c2550b9a079c10651db88ee147a8ecc5b3005d1c2633c8708a3a7177c7de473d81b21cf280fc0ed203d215e18f88570631473e219851b0af1472e08591a4a38f03cc0ed82ab238b15041808fb08cab197432a86630cd21c34143822ea38301348dfc3bd00f146ee30a85bc9efb19ec2ce8f7d0d3542ce859869aa3731c8c3ae8202a363458c28251ad8a8a12ca8d3c52b08d612628c7c8550a5611ac8c747098e121b3a862c1df2189465e10982209c87390c2c246d981f61b648cb51a38412173a8cfc547082d465e3a19228a3270aec758518f8fd2126234ec69d0e85462637386c6a30b06946f1475f8ebe080a8c1c0fb24510ca619492790d3d46068058378a2c715148b1517382fa0bd28b7c30710d105de0be8176a2d715147ec47538076048239dc73b0ea5459e33484b2a2cb150c8b1c47509653a3e13982791d1d45762a384b2a2b7216c34f474b8aaa20343a5511b86024262886c3e50895441e39a87e3089543f60ef821ea1db037c11d8273102e401c389800500dd43660f18862a1933bac2e250c784f247ca31ec2390c7921a643487b0a18b08dc80e50bf88ea223267eccfd197142f611c8fd0a16f150c14f50b58d3242ce3de8852a163167c30885bea157146c89c50a98b3a16f2853c27f25c9429689482b8a143150c7ec50998ce61b1a84bc6790d9d4226053841890270c1c40950878362461283ec5391b92066c20a506d83fe0aca833c78b0d3d41961849044a0c714a48ff5061823a128281cceeb05653dbe95b82a09e7f1f041ab47518ea2089a48bcea31ede054479f480f922e203a81bc309222640d619290338f7221f2818c255055540b629d86c6a0431b946854fc9847608e47e44d638d86358a80fc3c500fd40761398862a03306c40d9910ca02f077c14082209ee33dc40974dc79b8e1f7a807c04701ca01e21ddc04d0775400e868838e9f7b10e41c74fbb8bca45227dbc6e710dd3ed606880c702ce076a7d9c33b07b93e9607e81869f3b1a3c36f4f9b8e1a08b23eac3d10c42202c3ea48678362219a7ccc05d037249aa7cac47f069219ba7c9c51b21cd3e3e13c82269f1b06dc09f4f8b8a720f642b54f8981ca01ea3b5cf890ed51dfe124877f1f1320f43104edd9dba1882783cef30d3d179e2b18d291c7e1ba435684e71dc23c1c2cc865f05b211d433a84ad213a179c3374f87909620b43044f8383020bea7bfc22f004a03527bec855103616f27bbc6290d161b727b2c4751ec71a543374f4b8c2a3d2a7afc04900f93d6e1a98f57093a19342e18f599dd60ad27abc7f10f260ada7a9c59f0b793bfe0a386951dfe3d4224dc64b09353d4623e87ff0a393d2e1a885bc9e5307046c94f278c1245b4367448f8c9a123c2e1440190961f642004f258a5215342884f238602029c1344f2186120c9a78fcfe31fde181c7fb4f1d8d063c6e2d2908a9a031a2c6804f1989e2398a76cc53f1db13c1e23a85630d1a1332782c7e71e071fbc24c4f018a8e105277fc4f709993a5e29a8e969df70ad43c9885f0d313be630988b29def022c00d808f004a083c1354ef58116023c1344eef89f612b2775c81f0f1d3b8629e90029dbb202c935487390e6))) (q (ReplayFast.packedGroup 6 0x3202a19c6a9209148de2209236a863134c931542f94be086c63d4fb18a823ec291bc34f09a241ba84bd237212d50b604e8268a673271426c8bd4981b303499c542b8cf2210c248923087af0f5c85d5429882a0f5e6df83d7048d509e55484e3284b44144b45423a846135c26d8956a8472a6c271895aa193432415954218b3e3d2aa0fc243078e1832a0ec2f505c5506e2cc85671dd950662cf8608a82f4e2434c54158a5a3a32190c2890641504e1a58f7ca823158c7bb540ba81638fa73fce7f234d503e43c92848aa31ba42a8540d8a8222baa05cf1903ae076432742d186120b449425409a81214ac2968bfea81330c42998c0a9e270d541a98bb088bf1ba4789445188be114406a54078a8a12baa02c54d0b0549d63c9885f24e92a0e5418ac6a80714b46095401822e432a9ffd0390b7d4766348866f0b6316c48ec53fda2b616fa9fdc52f148520e681c88389daf184476b53f9899e3f62541cad308d642d454148378d0220da9fbc61115d94fd62a689c2a7e7134c297920ca7e3038c2245279a4f2469a9f7c6e70dbd456e40f915aa7db1b9c7ce53eb81c609dc90050b58cfa42d29f4c611159d4f9e3088ac29daf1a648428ed69acb359440c530ba61630f29f2ca390a5a29429f1c09101a94f8608b854527b54f7e0ff89eca7bb14bc2948c32a7b713ac7ec534189d64d449a08fd8a7b30474865480f901e160a9ebc52f26694f5690393d3a2060aca9e8c12909fe12ba9e7c61915214f362cf860aa78f07fc9e353cb85d21aaa9e4c52f0a5230aa9e3d0391dad4f161938e199c320ad29e1c21b0bad4b6e076807e956b4b6c55a51e9a19a47a29e0c4cd086e15e29dfc04f025d4ef608e84a0a777137c5e453b98c2e152497853b78c2e0c0c87b536988661eaa7d7d3691f5d4ed61e3834b08214ece1a7844109a21fe688491a68fd71fe43f591a6a103014c0d64e93823a3a247494e438882390a289c3cb2102144c32685490c12185c97853b18a7622ba9d7c547115d4eb621983dea7474e8c90c53ab89b6126a988c5490dc12fd69d092308fb34c445fa43fb88d60f2c268834f088212641fd87d90fd94ea6555861315854e9e0d693a581ce02a2435c14710d52fd69d285310a522fd29d2cbf70a5a30a29d1cacf0c262ab29d0cad90c262aba9cfc54d15154e769ce938ca467134c26b84db132502962a380a524654e7626a84d917b94e6e61e84dd17954e6661e84e113714e5e5a084d1161d4e5633e82c0a13f197c84f539396f613745ac5391964a135c585538f8a5e14ac5c3538d939a266c26889b6a717118420a53898cf219f433d8b50a34700b401085ad23454e1e2a2812903aa395c0d65385886610d49785383818203240ed5381811a022c0d64d69811235a29bfc1ad01ce076a9bec5310a522c52950d2a1082d4dee2968aaea6f319cc8c4537786de4dd619d83dea6e72bbc3098ab8a6e3138426e936fa20a2672721c4df1c854db65768613156d1ede23487b6a6d715149a8c47526a14da63d8923110a641ec2849318a06b4a1418490348f6f1edc2595367966214b458b536583f248429b1c1eb041114560c08514a6c307fc4fa535f9efa2b9a9aec33b21454bc637292f0a6b719e433e8b54a2cb045c8b2525da4ba1a7a9acc5310a5230229abceeb120d4d56298852918094d4e0ff89eea6a313ac256534f8b4a321262ccc590a5a14a460a4c5998b214c4605534d966e2e3c1848c6ea6971a4c2d9866ea69307fc4fb415980da05629a3d34716da14b45c353478a5214c45b55345981e14b46295343a10a1a62610c6790cf630829a0c34b022e4b4e9698838a67f1844547529b86124a6c2be83272066444a99ecc770a62306a99dc05900aa12ca616cc2d0a5a2fea8b6c61925c645b46b85339986614b460053378c2618445fc5335957614a455e5125a24a1a6a999c67b22e14cc614d8646a65f0d2c421c61110863d4a195c29b06553c0e7818820a65b07fc4f2532b88c21fd62a387f4a65314ac2998c04a64f43347a953258c2a0d54730532389a20d4c24c532190ee4c62983c429260d3036295853318194c7e02c837ca63b15042cc4faf9f5e4b8a98dc67b1d194c6630c867f0d9d4c5e2358e60a62b0d54802531388b24222988c52b0a6614bc601530b8a5614bc62d449b823a126a983c45d0f554c162698b3aa5e714fc9795303a072241a250ce8909414c060ff89f8a5ff14cc42552fd8d061ef297dc1ff13d54be64399076a5ef11f497ac695028e1332979c45d0b314bc634286dc9f0f185c7c352eba5ae4baa977c67b0d354bae96c83dea5d3185c32352e7909620b497152db8c224b6a96bc02d00424b5a96cc0d3018e4b62971c5a50c321822970c845103a46ea96fc0f705552ad6570861515694b6e3098ab0a5b30aac96052d786920cec8d152d58b9e17e41bc52d39dd60ada968c29b04c94b3e269849b89363bea965c23706494b263098611181d4b16309861118314b0621484350c8d4afe0ff8906a57b10a41ef52bb8c2a3df27eec6131fb9247e48f84a0a56f0d0421883de85a30b4443e4b2396460c2461952b388d642ca958c59f0c224abe86685bea55b0a5c32350d38b56434a955c543080610a4256847908ee4c3294fc6ad253d4aa60489075095a12bc19d92a7824e00ba895d12b0d3d4a8e9518bd709c6) (q (ReplayFast.packedGroup 6 0x1ecc83cc307064d41a696087aa8da70c043338fb1005a00ac158866d013a029c04990690e9e191c35e94630fb240bc267939327360acc3c4879320f6217c35987b1273a372497a94590a921b4c45d867f0c02323a817c7d9205e40ec835c30719b141a618081a70c6d40ee639918ea05f50d4a29945726ed40a65848b0b09a62c3a1dbc5eb076d404e34986d50cdd3f8618394729fb74be45884fc990e641e27dfc03500e1288e30387d4941f283c1828a229c8714c47214fad861e0be24fdc30f060e27ea7d3c0d3071d3e7e8148e811f923f027b9c477287d372618393929b6b12e43374d61a7ba4c2a69dc0c501860c7a25bc69510d60bd4a3543b79f120edc02984b701d202a42038cfd0a8e19cc3934cdf953e134c54d44b7876e12dc203945c96031b547b247099f3e1c22541ca832726404c9cd4a8395062c045768ab7152a2a9c57483070c3241ac2208ada960345bc5804a8395ba2bc49b9946527123a3236ac2ad28dd18de31b93bb0d8d12de1db86d519be191c35f86ef096d1b560298d60896f337c1db947f0b9a171c7c486730b6e4f3c2a3840d1f8e0d8432386b5096e3dcc6e4834b1f12064ca3d8d3b06360bb436a939327363ea43d8916f10a6416c3ca857f13de2b5ca1d8a788dab0c6c36a8a829a7751ec0a782bb25ea516c0a38db508d2034c068947d063e34ec9c98fa90f62217c3dc8f790d9a0c9a7bcc30720fd37260c98dc89ee70bd4a3b90111d42409c7e9905320ba09f401b823d0c0e1c5a36ad05d20860c1c36a4d3b9ef21b541838fdb20d23aa48178fad1ee6038c01b8d3a9ef33f8481d8eb71f7e3de401b80df1a7708f469d4dc99b92067c42b4db59b6a11a4a3e8fa72726404e8b78fa9954e2b6c2688ac49f4f521ca428f9fa2de1b526e4c1d1086e1eb26dac695028e4f04068838e896f014c7c48505096e064ca3d8505029e133c20680531f12022c0be838f097212fc26080d301a2106c337831f1b6a37247d382ad1f522a0c366905b204640fc8068f9f1ece09c40718089210d3e9e01780f9055e3ea454186cd20b6408c81f8e99201a3d9c1388d689b933e9c80982f7208912de04584bd096e19bc0c98549099e151c6e4817d03a21eb4069831f29061c341569426a90700bc11782af284f3ea454186d5060e45bc7e6902913ed4f3e1db945c9e4f509c57843eba6360fac36a916f15da186457446d5a79e2a4a1f5c70915da2adc57486d515b64db42d2867f07d63c9a98dcadd15e22bac9b994652635337e1db86730c6e014ca4080a90a8e520c06980d1063e337aa43d4850cf21c2434c907f10aa1fa4a4383071519521e9eb854d09322aeaa42caed15d22b6c56285a50cfe4f5c782548380a6520405485470c6a0a5c66fc06319bd2a0e5788aef15d616945415481818a031c31a547f876e093c0698e4ea8fb2bc457790b315d551ee23e943ea8f3064c3d65477a8464e72a3acadb0a9a2b42a2ec0e71cad40a6a2e9028876f17341db546f855e00baa34c42d08cd519e14a822ea77744b40315015a02a26442708bc0a02b136c26989929f533ea480a82f7208d43b65e58bdf17e22ef4297887b8c262c1236ac6cf0daa19fc1838ba48b03017c87643eb90f6205483d85310b020fac4325377a4c63254a338bf2876f029c1db8929067615149bb90a3086611dc0c9851e876f0c047c4867328d20edc9bfcfb120bf0bd446243b7876e4eeca3483011f12151433982f508e323142384e538a6251ba42bc1c326fd0ede9dd946900a6029c1db809d0ce648f41808545013a029c729863f1bc6119c03180d1085a215a729c30104ca394c3234245a0aa417c21282449ca7094c2a284751ca612fc0cf8fd8a8e70c3c581546b85c651ac16f547189be2782a37c4410b094eeea348053014e0c047c4867306f200b40d3946d04ca4eec1298fb1051e018aa36c64119fa1b1a9ddc053014e0de4016830104ca094c067809d03b54e769ce938d277630ea6f3c64119fa379aa34d10528d151ae14781cb063d51a602980a71c0d518e0c9852296031c24434830f1602186457f513fa8c62ea45cb8ba516ea4c642988613227d518ea3187b0a0b7416c3669040a8cf184c2208400a8cb14bc2988c00a8c7215418e82fe87f7184c1fd545d847a08dc7454f07860e3c1aa1cc0d50316070c28f43b7860250e43398291076e094c0688435005a4b74031945d06f1518634a8481055e19baa2fca030a9a2812a2ec54519ad513e2a29075005e049c257518f8fb2463c5cb5437835a074489c539ba89e50dc9cd5457a4c6515aa2dd2f508fe0e3aa2cc6d51ae2319c2a68c7aa8af2fcc1a78c50a8ab2d9c5bb834f1709514e9318c26a8a3029c7805397828e0b72596d39716594e4e9c98b65170613445cb5393a726135c2698b5ca89f2fcc62884d1190150de26b84d317bd463ea26943697232eb45d38b851722463c8755065860e0be2814cfe71f923a52122d06504893f5602b812e848b3a8c8228ff51f4e40a47ea80df1f92077c122544d971e15345cb544b966e2c7c5968b0f27662d02a24c79910f1511e08381090cdd511606380d103b53d262a38f48a88701ec0ea807ca5070754941544182e206b2a1fc53b0a3922ee1598307117550f61879044a7a74f4c942543b8436096aa1cc63b04c950de5ba8b8f17064ecc5b25435a4c6) (ReplayFast.packedGroup 6 0x199425788571aea231238bc7d917ea175a384c67324a10fae2f5867307d61bbc122870908ba42b485d836125b236fc9878fb10aba0654726470987d61c249b986ef25d62bc469e8ab915d62b4c33d94148e13175c1f586ef25d61c5c88e885f0f721c242a48f7320f22a445458a93150e184c7d7477b8ef632b238bc7170f9619e434c885f0f7241e45448a85069e2a1a38bc5d707d61bbc9758d3d0cf21a6442f87b910aa1fa483c871690fb1174856485b97062d941a78b748f972b1455b834f154d1c5e54491a715150fae2f5871707d6372412287cb10fa2bc49b98ab910b62b723e5c71707d60d2c1b787ca90b714c490647cb95e22ae456e89f915521a7c220885b0f960e7c03694249ec711e425947178bd60fac6e482450e2e0dbc43ec4170832024496b842908c24a8423b84b306e2049c339802f0b5e173c7b186430c72094491b47178bae372443e83eb0e2e11dc259812d024e39f438485491ee64b5c01785af0b9e2a360fc92628e2f2a3438b487d90fa175a546c709060e450c817854d26f64be243ed11d10be1ee41f5834b20f2216c3e5887c91a7090c17c487d950e2a144f28a8d08820e7c036910512a920a60e08d3b03b50fae4698af107d6372412285eb27521ffc20b45d7952a27dc5748aed060e19fc2d286190da221dc43c887d225220a43dc82b32596175a9d4c5eb07d6234c33985c706e60d849d488b7152a27dc5748aed060e19fc30c86d110f21e647b1943b15014ea61a588d3158a2b442359484a6db4db461d853117fd4db6297853318292c0ea26943d1605413e81e904d0d9a413a60bd465187a14cc60b534d81224d32469cdc9048a19cc34f88550fd20fac9b693c10d5e4ea420a8de3032a234a7b1c6af1ec550d618282faa783372412294352782105aa1acdc9048a4b5c95093c186964f02a13c30705f54db66f385eb26da4ea4a3d85490e114db62f587178e2e1c227fcccad0ef6018a393ca890a5e2a321f5c5eb1ff21c9c9b683ea9ff31c9c96b93ad1ff14f765c8869ea79f35d40d653c1958e469c56953b383f20aca17fc18104860bfa9d4c5eb0ffd4e9e297853116d14e9633986430c821b1c357930f0f560d8420c53a385be21ac17a5377853646a434f536d8a9251ea7b1c6d508fa3d8a823c0d327453fe623e92b7287d1c9e3ec87269b9315142a08ff927364e4c2a385271b922fd69cd937717e937266e4936d06793fe62a085470a8a14ec29387278bd61c9a618c21b1715215e02694428e4f215c3938307208d2cde5e98c6714ae30c46058b37069e086c7fc518b819e462a9d1c0c7055509460f38250a0973c4482b904b1a4e0fe45dd53a1838a042c0a6539f818a034c9c8c4670c8d4dfe0e391389bbb00a46ee534d867600ba823d0472742486456d5047a69a411a9bbc4d3275248c2613cc51184e32029a6c8690a9a4e8a96ac01f005a4b5298dcc3b182a0d3c5ee4c27992a2fcc61383fb18dd4c2e1478252a08f2adc5688ac528ea411a97cd3a1243149563038248a2f700b401486af227245ec06891a3a61e018a1dbc34707b909161db82450a8a11d40cf84b2a1db4e4426e9028a0b7463c3ec934d06122d042a6944aa08f4ecc553503f9d42409c11d8ff2848b09143398f8903ae06949bf502f959e1864566456b852608ba122c24508fa14ec35785eb0ffe14742b5856f28f1403614b86349fbf10dc1c7463785ce0bb20c4c189037e0452122c63704893e9e2a3902e95071a047ef4343860a2d5a122c24500a20d0c9d24857a7364c6a122c3430bd6468c12287270c6f151c31b4727a7260fac38bd39f151909160d382450c6f0edc31b85eb21d909161db85cf034e198c33987270b6e0edc2f583430c6e173c2d791a3034e198c3398fbd230a191c35f824503823e9c18f4245a14619ac7c4819f03261c5c2678fa7045e215c85c838f288a05941228f9f20b615fc4f748578a92215c4358a828e2f067c0c993a70062428c1288f89201a0e3c0699445045e21ac17682451f3e517c1848717208d40362a483ea8e2f40fc8068f9f1f9a181c13e8716a3470edc31b83430bd64e6c98d854721db165c817c7ff0821379e3d88b9190be1ee483c463786860edc8d143db87b610422e4d45517210d0e1db85eb0ce60c0405383430b9215043778fb10cc61abc2e790a304c218dc2cb86468b9340bc2d783430146029c04585c90da600ba2e4d02f0b92029c1a1902f214616bc18085eb1f1219cc8768de704c943b67d382528da714ec369502f876e173c10281f90686028c817939b21da31cc045939d005e050c0c9812324a943b62678f8901160acc3c9885f0f624e7401786d50286048c176817e8da712140c686d321a34eb4291502f876e173c0fc8343014e17ac04992b7071e10dca3d902e8da714eca1f851f07be06348684389a86a43b49318c5086870c047c4867306863ec446281d705e90d0e36985ad076e173c2f586730686022c18080a7013a097413083890e9e0d0423f81f9034e18dc32386b50cde19dc34a831b23e60a6406a81d124224e72485c2b312163f7a1a1c6d30b5a0edc2e7826103f2027405383010bd6024c33981a706820d0c3a786370c8e1ad4337902f098e50fa91bc31b23e60a64a1c418b8316147a369c5ad076e173c13081f90bd619cc3ff86d2a1db43b491b9452a2df)))) (q (q (ReplayFast.packedGroup 6 0x49965628adb09aa259a928c4e109b62af2401c555030e466c401523da0ea12b21b4c4591b1a3c8c84480a706020da413681e7005d48de02c934ca45f15b4a3d490b8d02242a913cc8924431854611480580b62012904c5e51c9d476e0dc91829c630e5c1f88e30866f00d419b51c38a6e476a8d4c3032621467e06f8072a33b1c64038518f8a6218547465103a2060ad2819d207206641e28aac5311065450e942944904b544fe335865d05c544ce89487bd1066149c3db50ed860a0b02861c67b0d3642b642a9087a25241b282ed3071b7d0a9613b82a4a0b7029c8cf50538c225062827c54527a1412e30893cca08b1ab49bc4f538c223d4a817c0db24113c363728f0c90af14d442b4cf58a6e33d2808c6890dda0ba42814fdb80ba470a7e4c395007201c27b9c7670e3201bc00382209e4b02148434f118a5a21122f3c53d0bcd3c3634286dd052e4882779c04900f11a2e34586330dbd140e28186aa9c3303d49274dc99de61a6a6c0c62d1e1934161ec851c8acf159c7db4c27851634b25face1920f12eb62ae9269178e137461c4b37809a01f2596c08b0122105a581c08d0122148a546c149226523860a482e28e13051c97a84bd8cda3fea1f5c52b0a6623821b9c52b262d0a7e5b0861916c509168768b2c840f0a7c180824506e61514103836f08322c0c2308a8d066a2314180836f0a8a1c22103c5eb06e60a7c18082450ce60fac5468207160612f47d881d700fa231225ec245053e0c041b983eb16062a3410282070a8a19cc23884bd20ea12cc25681291ebe2314363864104d2397459b8b5783824b7259bc4c105b92c0e2a282f5025205f425a44bd853e091418083eb151a0814176837308e2081c0fc85450ce641d425984ad022e049c0948f5f099e00bc15888c50b5a1b1c3378641097a09a41218b0303223c5a581c31b05da2c0c5ab8b371fb52d5e5ab8bad060a336259bd4171f9221545a1922f17312c0e92e88bb1605216e851806287d70a7c1808373048a15141b183ea88e315149c0812927050fae33985cd244e09b43638d550d5e428c67e43738bd60dca1c4d19d00c50dce14f8301048a0dcc17a83890a8e11c4103807d118a0c042a383ea88e319cc13682a900fe11c21c4c37305ea0a7c18082450ce60e246828207040a01f44628fb10d8e190413482530fd7031491e463f835a12de0de913887130dcc17a829f0602091435e853b0a8212dc103820500fa372412a8e590c7e0a6c282863b07124e4c9cd87eb273918fea2287aa896f0c047b94389a022414c7f98f111d42417413c81e30c0e36021b9c245053e0e241b982050a8e0c0433984b704d2094c06283350c7e467c20c8de30d5e23146ba9299286d18fe14f8245071217341b944b7848a0a7c1c4902f06e50fae2e687088713091414f83011e4a075c5fa826d03f209a40f38e5d04860fac1298dc9018a033c069828f052218fc2e68335096e216c9cd838922020604a20485b90b64e5c77f93cf0a92060493e913e90b70bb442d8549166e12ec8254b37a7264f54596485b9e2e413c0c0927d10b512de9b68e5d184e15e459b9397096e4f3c7d7c2af22712cde18d8b369e4b091414f830117ea09b413481e70d7a15046e44b3785da416c8278b37208a153498d4bf5853e0c041228bf51e4a3ebc5464f2587d63c940fc829b0a4e14ec2a08c27231e40ee1838dfc9e4b2fd414f8301048a2a325fac5cd053e091418085c725aa1f2a1a1c343175917267f582391d310dce2a383010ce609b454682a906e601ec3e580290c821b1c35788c51aea50da1f5c5c90a8e0a7c18082450ce62fd410283eb207609a41218253018a0cd485684191bc63c9486150ad8b9217345fa503b8b922fd4817c5471f5f0a7c1228fae87d7151c27983ea97eb151c14f8301048a19cc135826d151a397415482a706e601ec3e581f308e20bb45fa93ce8b930a7c12283010b9234140fc8faf03ae0c0413482431e4a498a7d7c3010ce6338c320946d0d8e4e94462843322a93416546826b011e09b433985c70c824b5468286c69ee71f2c793c5af25a93c969c9927f273517262a0829f060209142e48a8d03f231cc9cd92629b9309a412980c501a60a449c84bf5a52e21aa546c26b04da173c15385af04a505a634a81688b93150414f8301048a17245fa939b1b9200b454687ca9b930c041bc820726ee09b25fac29f060209145fa802d0b9a1f2a5fac5c9053e0c041228379040e09b414d87eba3521ec22e4c5410a760a7c1808245272617243f5802d0f9607e481d47eb86020de400f82070f9709ac13682a704a51c5e3f58f24853f17ac14f45d7860e499415943eb8dde3ec422e86af2852166214fc29f15e2175c14fc3eb0e2e19cc14f8dc9099e1f2c0d08fd88f973ec43e5866511192ae60ca88578aba3c5a38bc29f07d6075ca11429f87d6133c6e48717053e4e6c1b78ab9096a32045f9812928e10a7e38b83eb099e3724122829f06de105c9558418853f37241f587171f52133c42b836f053d1c5e1f587171e4e4e6a55cd37115b91c5e2eb871707d6133c6e4885708ee402c3ff81910a45215e6f393928e2f0fac2678dc910ae0a7c38b485787d6215c38b86bf06c60e3c823909d23a6191a42bc3eb0e2e0d8c42b9387288a0e3a42bc37506c60234267944f005244e40688e4e8f97) (q (ReplayFast.packedGroup 6 0x19d46a28d2f1a7e335411d849507f228d24ecc4730ca21964173829503aa3dfa435c67105d91d96239814f1a6a03eca39813b1ba20aec36b463781c2037c6ed43f384460da49c68473099e045c32886572886133421b854907e6113c33886730d7617fc2f285df0c8e03d423384cf01ea19d43388d970e8e515432c939305da21ac1818f29062a3c8c9cd8869064e2f249fb87b3092620ca227c6c10d8603cc9c086510cb219c46a793090c6d088e2398369072219c49c68675099e510c3288657099a10dc1f986730d8617fc2f2844f149a0e641118da51b3e03d423386431b0e103402c826d1ae6484426889d884470da41c884730ce24e3433a84cf2886194432b84cd086e0fcc2278a4d073219cc2ff85df0bca17440a7865927260bb415d886b0606379411187672342436c38987651be237f607d813a9be335143218d34844b077c15942238446089411d8dfc9bcb0a046f286431c6533366c486431af1088e0ef82390445293633a86710ce617fc2ef85e50ba211cc0bc814f193e32a46668cbb01f60a046c382ed00b20aec652813b03be37c2227c4cf0cae194433883910ce617fc2f28179099a10dc08b834b092a0e5c1c98ca9198603d42338643195e113c652820b23ea416c0539436889f19c433a8e19046e137452643f3899e045c361817f01da3e2481c807b1afa006c0268ded092a48ec4ec436988e6051c1f9847302ca058c6598035037e4e340a7811703aa47bc1b48df301c251bca20844e86d311cc0a7816502c632cc01a91ef28ca07540df84cf0e8e034c1b4946f01be4d4aa37c47302ca058c659814f066e03f46af81930f3a33921b4c6730cea37b41da8bc306d2289a8f7ccb30ce619c433a839107320e5c2ff8df31bda47bc321838d1b0e482402c8f9ea8cb11cc0ea816502c632cc01a81bf271a053c08b86730ce219d424a8ded28ca113c1c884d707320ddc63a8a5f1be6114c1b4444f9bda51bc6f980e100e21c743f1844d08361134227841f083a0f94a3b8dfaa8df37b42678747076a034c514836928a951960b28ded03aa06fc26786730ce2134426994411be61d1c1da80d3245a28c41b4c1ff06d151060b2857f099237ea9c6c1d708e54d4e3218dcc9c1b0164706837ca4234d4c56a49d98ce619d44ec89ea89cb139403850398ce6012c10781e704161b0c7c48ce304d127660ff8abe88e727642394e198ce619d461a81ff1489276607689b3876601fa239c47302ae194e33882f5196511ce2398671099e510433a89b7092a194c9c6867313aa253c0ff85f313b216743e8d0390b81194e338867313aa253c0ff81d30d821b0c32994650fa20da633986751bda35f410591f500b2083c016837f06d20df2239d47d1c3219d44a181ff08e626cc33d921088e7133ca208675128617cc4c884dd135e11cca1989b89c33135ca3e944128de3864a19893ea8df125433882f528dd51f6a2084cf0ce619d44d884d709a626544e3847313ae51f42a48869060e261aa3ec6c10d760eac2cc4e19899e19d480a899d08e71b0471f8d290aa20a5ca218e1880330cc42398018a8f70e5c1cc8e149bcb0a041398de4a8f309cc11051ef8ba2512c2ef85e500a601646ff8d9919ca35f480b80d923dd50de36186c1035a146ca1b54779bde1b0433986c30cea0cec7d9837f0a364202a3ac3a5197551ce0db9182a8e31674738546f874a37b2a36c0e11f9151ae0f39236a8cb1b0435d94638ac211542cc53278c224c9aa2fcd811a51372633e8dc8a8bb15d47db4747a8861d1aa2cc6710cea3ea2a2bcc43245a31d2a26c4d72899515633986710cea514e5eb922d1785365e36086730cea006c013808b018203346cb837d2542119aa26c4dd1869512e33986751ab5510e3288657038606fc26641458ca2195c0a281c30999510608b86c10d864e02a1fc615080150f6338811d13b150ee1bb8cba854b038c1525439899a13a47de543383fe31ca9e1c68327854b461829073064a090c96850ff8cea0c0487f4347868e1464986512b822e0ad4267912aa0df50cc8375005a00a3d12700c01f1c014f3e9e78fd8a85307fc96554258a860dbc2564c278876309aa0cc68d0aee1b823e8c7d105e9505e35c82651ff11a9e35382f4a82b19d435785370d8d4ffe3628268a47b151491e53eba3460cec0314fa188ea3e826b2c52b08d6167c1aa91bb079635929e8cee10a7a139c9e7c0570959438e06d90e28f0b1e1415040bf88ba02fa5d3c27f04492bfe5d3830f15fd4f3606c8072a7830a4412953b18d06086c8764f2981ea114c7945115a0e60c1488a53ad8a8612d28dcc1ff14f500f601e91b9205d1fce01b87f2a75300dc03853a584763dca9cbc02706f54e460808186a70f07b42f0537b8bba19ba3f9c23d00dd139638c87f309c94de60198070a6eb10a49ba5373803a4dca9bbc059005e0d8c1085161810e021476f42a584ee4584152537380560dea9b8c42127d54c6e0ef8220a62f1f1439443c181e20f02487c0ed121d4c460f6828d04594c1e024812ea5f303b40ed52eb98e230fc2698c848cab195472c85cea5b30cec9d642c580ba017c16252d7852a08ca96ac53723d54b2e908864927fd4aae06f8f6f00e549f620e84488423016410843498cd2147c2918349275949a635793b0a4a319b433084cc92bf49444af84d312b5) (ReplayFast.packedGroup 6 0x22c15482a71b6634540c981d11abe088c6fb8167286e34e46af8db30ca2196418c831f05760b8c3648d1326121d246c0841b1f6e202c6ff84331c8a37ba0c4c57b0b1237ec20f88010e261f6c8868188900337ec0dc91b723050626339867527523f241c883771bd9048e0918ce51b1e05f40c48cd1044633ca0c4c6711ae9048e091879d0312038409186c3028200dc338814f05ea363c04a8723242e01cc11c8d990bca47ba0c4c6710312053c17a86431be506260918188887f109c40b41898f3a3872091c1410ce619c41c886430c7617fc2e8812319de38cc0c485e51b49062606c8037047221c480b41238ce219cc1c885ff0c76050403b867501c20e541cc8189024610fc0a782f51b8237dc7ea93810982054469c443f8ce219cc2ff92b90bca19c46cc91731b51048e1cc8395072219cc33a87130e2a2004901813507ca110421f83ed06ee384470b843121ce12ec09185071c3606bc2aa41898ba2363c67d814f0bca337411c92b922d2405a0a0c6730ce235dc0c48141087a23041c883950c7636e42ff48c1828203846bb818904aa358c3398e6b054e23046c7814f199a33ac6748fc90e3a1f8c224841b083e34b467b4ceb831219cc33a80591b0d3336339867507ca333402c837e999b0f9467483e7256e33aa460c1411aee062412a8d630ce639ac03b82a9054e39b446083f9199a37063388e14918303843388675118204d40a7872905ea060c6e04e6d81c219cc338867500b20dfc1f288c1026a053c39482f51faa37069c087e302a2112469c841b0aad05066bb818904aa358c03b86730cea39b40a0934300b20e441bf83e508b233bc66dc0d91181050666d818904aa35dc36086730ce20e442ff86430c7617446dc8cef1b821064719827d0281336e6bb8e1d00ee062473680d919b62302736c6710cea053c17a8183270237cc0ab81511bee500c69c4cdb9aee336c70ec64319dd363e33882f519c9336e1f28d77031209546b1867119b6363c1f8879d029e385617a8dec9b1f333433882f51bdd336e33892bd0f3a053c135c2f51be506266bb8cdb04d60622666c14f0f3909ae6bb8cdb01b2020c361826b00b61b0433986710cea0aa414d83910bfe190c31d8ccd1b1e0e542108d8306ee17941f284151ae604d421882810e3e33e40d788169aef098470e8d7707220e548b38d829aef387470a826104b219cc33a80a3014e18ec6c38d831aee363c95b84211b0a38c619783e705c2181c710c7dd1c560f4270ec2610536333270ac261053603846664db987221b0412a90f11c2a10646dc8e1d04fa41cc2f292b70e3e367c708924703c649520c4c1890f39288e1708d84831319c40c442e187ce49f20a0d2b7028238820c4c14f250d050e01c8e3082830cbc1f88a22824719cc36182a91b1a33e40458e6c80ef19c40a0807702460bd203bc14100ee050c06c819f19c9050e01181431b1a050403b867323ea35f401b82a900560074091841b0ce619d40cf81db19ca15ec22a80951be61ca43f1844d07220e541be8dec828701dc33991f51afa00dc0a081031a72008c01486510cb20a9c0688d4f033e0b846f48ce5045a036404a8d990e4608e415e91d723b9050601186590cae0aa41538141031203520a0c67102820bd40a1920b1bed510618f943785ee37a2a01c1bf243905060a086590cae06220a0c14100463634905c3af0ce219cc1c685fe8283053c0a1807700c219cc8fa80f91b1600dc0a282bb028205fc6a4912f026e436c38c920b00e203843218e2ea41701dc015801d0ce619d41c8837d0c86385c1ca8e2ea25f0aec05c80ad036e18f470482cd1b510516338920a8287008c3288657099e088c9c08145028644bc6c653818ce20bd468a4dd381c2374a902c2231a2901de00e920505520a9c00e807726b2050401486510cb24e042f9822f05c64f1e0be816f271b331c1118c9aa703007403b93590ce619c42ff81410046194432c85e505ce0e346a753598ce20bb4659407780ee194a9a9d27108914d0e33986c30cea09ac6b1931ea3df397472c826a9ac700b40108d62a3cb164c282516780a6512a878c6c10ce619d41bb8059082a421619d837ca0e710f420c8ce9256e04d41f68e109c8b09f4722496b860e25aa81cc61515313d660778f37809a01ea794c0ef00fd08461be802d04213a0e00f802d06f9386630888b29bfb41dc8789072922b3b646f289150a5224126f8c54327f137962a1836f165923b6045808f0b29237627d91e487d70fac476852d11b937461b591fc9b2f09ec7ed43698a820da2697c1511e6d335618087ca996f07fc7414c978ffe165c20a42b1805a00ac1584c578a860dbc8b38fc6949b18449e349d99eb23d4a435d3431ea51d9635894288a971ab42a54473a6b2500c62b444f8ada36ba1f9d0850b810da62778550844711cc267811706d20fcc11183b302fd088e1f98369099e045c1119443070a113a111c3f3070a088a34ec6152595088e239817907e60da40a784cf0ca21aec32b9443099a0e941d58647044651d464f8495008603ec3b28cb70d3a51ca3b2ccc30a921b04338867506060a5c36d8de1192e10641fc8bff10d23002111c3f3099e0da432b8651070e1aec1d58647074a1334a21822308e6053c01a863700e21c4c8db876510d60aec4ec82cd052e37846fe86c10832))) (q (ReplayFast.packedGroup 6 0x36ca383c03904fb15fc67241f180b615fc20f8809102e1f6c426924f07ca439c283818483df334c6688cef1da207bc0f88cfb1d9e15fc76981ed1d8209f40438421101200b400f8707071e48241c883b31d92390402d8e2121ca11f438684cb1d721dc40dc915f1f913886210843d1d9620049278607065e3882383ced31d8209f40438809018e10c41c28ecb0c0e154c03d8e408aa715fc210805b07322f6c6948d3d17e22f4422685530e0d4b3621084251d9a4b34765531188420a0c8f352e59d8e06ec76880f325c9392602f8ec1010e3b1c3899217102e39247688ec525cb3b1c0db8eb903663aec08580b702ca076c2ae9138a4ab08ec8cf524f901210f47658801083a111a919c28b249d477e0b3921ca2d309f492a4ba78bca3afa312c2bd23be2e9a05bd247016e0e449198ecd1012189475f80d107320e547678ec91c9e12ec2e885df09823b447698eb925ca45a41408e0f1e4a3b1c0e38ebaa6133f2476440b7a4663b3405b841f03863b42902c27f1c1d02de9198ecd101202dc3128ebf035e2eb40df81bd0382390475c8ebb1daa3b1c042827f057a4ad47ed823b22d23f84761480981c2491a05bd2470ba248cc76686251d7e017c0d780d1261248141c787ff06723b2c0448809016d4c263128ebf04fe4c22902c5d101a20ebc902927d9c9e3b22902d20524663b343128ebf00be06bc01c8fc924fa1c4c10d91b7102e02140078ebb026e071475c51dd857a4772919d24724664c260e08ec6a5cb109c2118ed31d960d048e95233a4664b948b493078c723b4a972c6251d7e4b9411d9014a5cb189475f81af214e4af606f9014a573130475c527da40a189475f805f035e46bc0428ebb038a071c93e528783ea094a93ecd971d8d499606f92468fe7037c3f95247975a3902312c1bf175a1892905ce151d8d18969058ed31d721894720520ba41607b476081bd03823aec17b8ec6a46706fc75c520b819e1782902c1bf0ee145a690281bf037a070475c8ebb1d8e189475f91691091481621391cb1da207343b851cb884e45ce25d8ed08c4b0174312916981be038441ecffb1d8518960e08ec70506070c76886cd084e06f475d8085035e1cd441e86250ba23974897c2f71d81443698880871d8143c60708804a18b03cc761455781e6155a722c41d065e0f425d6c3b301da391241dced30842038c2e8826f01a60e1c41d8eb900ba06dc7078ebf051a3b04728880b0c42189430386cd1d963b4487284bb1759383e0db805d057a1d448f3878723ae004c1134751801e00443a8483b871620ea6d8c08703c6431480e8ebd04760cd47204bad8992157475c851b1d7606c476a900b0a0e3b3c2f889af029e36c2420c22722ee219a30dced3084e10947688ecb09763b3c25d8387256e4394850855d0ada17c49cd861b175a2fbc63f84d118991d9e75c81b91da206c475d85d103c63b3c3b38ec705123b0c14b8ed30d22034c0658cd319a20e2c6e38ecb0c0e210475e81eb005e044486b476784de03140db82bd044e1d9c86d813d1c1e053c03c8e40a1b31744767826f009a01647208ebd0ee203841cc93a90e26468486c8ec1051a3afc11c931aa1b33af42e8824321b23afc1438ec304ce08f44f342a184e20a8286cc1e104f208e411050ab829a3ae2839c3ab1d99406e25d8ecea02b190c7614ffb8c863b327f0c63b1da53ede137827104e609dc7608ebf270e3b4a7a1c2890382471a2acc6cd0ab139b607080729c8b01fc0bc8ec49c67038c2264e1d85a63b123bfc27d0efd0d1e21983469c2b0b347624e11865e352c7644def810e43626e9c40326e9210611b88409b8f146c8724dc184e6017c9004db99d7236d62648ed09b67472c7624d979d721dc49724d8f838642aa6bbc23d1d7935d60d7877702ca042c75d81b31d8e406c327483b850610841c784c9098217447688ecf0d9a06ec3128559100e20ea6b1c3a523a5357e37380d51b021ea47db49afa73a405491984e309ba26ba0b6c1c102d9256630a89589a3311d4a1c4d1389b6138461a4d0d860e293a5a8c307173d2bfe57f830516a1340e1838afe99f712fc6da4cef8986131c386498d931a25aa675c5e925ad2636182898c92d725ac4be43439fc20d0a674c30f15f515be2b7818a99cb107c6e94cdd92be4992666c6d51ff523060a588918d2a13320c5c53b031521c63739418900320047a183f11d9920061fc83e71d9505b62f48295087205b437386348b1303846e382e082db0a542f48439283218d2091c139238d01de09180770ca64f1c0918cb300ef19c403b817905e901de03b901f1bed01de90280770cea05b498343e9a40a37da0e8c67307d106261118df682fb00841c7416f9b16088c6834141810e365a091c1890ce20bd40b2816f05da0aec0a7812304b205040be8d0d19fe064c6818d130e920bdc1098d19059a2244684417d831219c417a816502fa0bb415d814f024609640a0803700b6088c6e28d49010e078407d912f026e1d0c37a832d0ce619d405180a706fe385c19792b71c49062609182590116050415482a7033e07449c08db30b1234e40c481db03260704a1b8d5e8313200432181510d821aec6f980e1031234b42cc48018af6054401b841b08aa37cc0708dd3031237da2c4cdb30116155c0df94450326517ca208d5e83a3053c091819f04b2) (q (ReplayFast.packedGroup 6 0x2e9c75f85d10e0e1ffc765842501120a045d68e411d82078c30388011d920ce47ef8ed122d2154c3be8ecf1f324ae2400c425072a38c2383c391174e3afc31d8ed3050202dc1d583af074a3b34764870719f220047608ed1010e07c2400c0b719f23b045d68e4100723b344048ba71d7e1084400809101aa132414487711c9201c2400cecd084220245d68e41016e3b2c4008e21065e181c2bd83d10fa6076c90b814f1f911c1e21b84311da23b2c04481f1874a3b241d78ecf07222eb4720870703e12e9e2e880b7050e3dfc823830123dd29560a7814c907b1c34117476f8ede10e40f7c1ef1b9d1dbe07980b71efd04f605b8437027a0a1c0798f7e827b12ec21b8cd319a23b0c2648cef1d721dc452a8713236e08c411782bb052604f40db8ec68e9308f4862455b899e02bc0a78771234a3b12292c23b04e6499405780b7242e475c03a876f029e1dc415d814c8893499422643239d9200e41cc823b0b123b2c38e87e30e2646dc1cc84cf047602bc21887ff1c9e3b246728ed109923ae43b883232452363c76a4323817606c42f08eba86333ae40db8d96846b0e5c84e8ec884430ce46b1413b815e009400d80270bbe0eac801410f829e471a07cc2bb258d02c605b8318815f2eb472082350ba204ec15d810f1d72457c015802319a633440588ebf057a3b1c05780ad037206c40998ed11d7610dc08881131d62353c7608ec303c608ec11091a10e26149403a40af821e3ae409d80b11d7e0af47638bad1c8202bc11a85d10576457c05b831905120a3c7618ec124ca08ec6f740b18bca08d2057d24702760aec0878eb9005202dc07c80b10ee2472c76980af1d7e0af46b68ec681f308d42f285df1d7e3b4c11d8421107902c605880bb046a17440878eb922be03e491490db1ee62e9a189cec71b263b0211ac02b046a0e3c839802b046a0e3c1c8810f1d7210f440483231da212ec2ad8e410ee20c4c05d81b11d760e947648fc90e3a1f8c22483e51f2620022f0c039101216242248ecb07ca3e4a189c02b06463b4425d810f0ab639043b888091d7203e4914831321b6108438c8ed31f92358c764455b805608d42ad43239012043c75c81b9083e491c189c02b046a0e3c1c8810f1d72457c07c83132452401c86d800323390c4e0158235071e043c6d1423582760aec0878eb922be03e401480d3018e106c21b8431085608d47688ecb1d9a3afc0dc808910120af47638ec5200e053c327413b821e3ae48af80f90276106c21b843108563b447658ecd037202244048786827700742f083131d9a04ec9488e4082770c8c76183131d9a00ac2f08481071e043c75c80f9016e04ec25d8ed1037204fc86d874910db053c90e4749a4ca17440878eb922be334c66893a51d7e1a442f481111da63aec2138f2482770c8c7619265005617841c785d10902437c087915f099a1dc409d90db274a2e9a191c3131d9a00ac2f0838f004602dc19180f72466186a189c02b0bc20e3c2e8810f22be20244368ed109763b3c5d68e411b6604ec3b883991d861d2486d831304261c6475f8071000e089a6d9c86d1da212ec767810f22be04ec3a490db0ee2084c1cc871914aa1dbc75f486d901200ac2f0838f0ba212040878eb922be03e46698cd10372107c3c380850ea23aec75f81110d21178608785e121b61c645d68e4110da3afc1898ec307563b3452a8da3875e1dc252ad2651f9248247644313805202dc1918287062521b65d68e410bc2436c38c874904260e448af876f10da3b0c058832290db043c1d783ab074a1dc49848ecc8edf08ec92a8007043d17860878eb90bc206e47688bad1c8204ee0878eb901f212ec3b8813a8bc3043c75c80f9027d0c8e0878eb900ba457c07c802b06460a1c14482851d7e3b1c76081b7010e21b48f388091d9a0eac1c785d11f1a45dc7c74323804602dc9764313a59a1784769410f82163aec189810f1da60a5c148912f1d8d043e0858ebb0626043c76182891d8e0a14897410f86463afc762810d021e00a4169922504610c8e18980c5003a0c8c11d876f1c810c8e93284c91da2109c19192468ab70ecc1c743238646042c75d808522be0c4c069810f021a00ac6698cd107aa14961c890d687ab4ad440285d1007249f2191c10b06463aea189c10b1d760c4c191c1b51b690c4e01180b7062603541e783231da6155c761842107aa035c9058ebf02163aec0428dc0864702dc9278ec70a4a05241914525804602dc18980d501ae493c763920b1d7e017c0858ebb010a043c8af802b0d921b6c76881b526363b2c211850f0e8a201c2ad43d580460c4c9278ec724163afc087810d0056334c66890d70766390411d8d4f1d850c4e292920b1d7e4af46d98ec10836031c9278ec700be042c75d808522be10dc21884391da23b2c76981b50a1e1cd418983d51c22390411d8ec51b463b0a292cdb31d82042c75d810f086e10c421c8ed10a4a3b2c769850f0c0e295295ec8091d9a2eb495e8e40a6374c341ef85390a3d493e0858ebb0052094c897520b9c3a482a912ccd119a61a46348937aa41700a4116515fa2be09bc014822d22be48947698283241548968af826f005217828afcebf04de09e47608db38052094a6bac1bb1aea0b3c7634ce5872215fc20f87e31c6521369128e328e0f06e40da81bb1d723aec7638707029e) (ReplayFast.packedGroup 6 0x3aec2e891390a7612ec7a884f505e9043e00380f309823b3c5d68e41000e043c1cc83ce821f132476884c11d9e2eb47208ec3021e3afc00380d70a4a1f7c09d8ecd083e15fc226413b81ea001a087c0af016e043c70e814c821f001c0628cd319a2051c26284cb1f35001e11a8007086e09547684007800e3b345d68e41021e05a475f823b24ca02dc0f88ec71b263b0409d85d1218e4684389828109823b3c2ad8e0485032eb4720810f02d23afc11d80071d9a02dc0f88ec71b263b0409d85d1218e468438981ef1d920e1c11a8eb9036206e475d8ed1011a130c25d80d521b21d9a09dc235000e3b345d68e41021e05a475f823b24ca04ec75c81b91da212ec7678771073201d472783228277001c766813b02d23afc0878bad1c8213042648ecf1da20e642bf85250fbe11220f8c1f1046b001c766813b021e05a475f8273175a390411d9265015e02dc1408ec1046a3b2401c839503de2014389808900224684765821f08620aec6c98ec7057a3b143bb8eb8846b0a04760808f000e3b3409d810f02d23afc1398bad1c82499402d80b7067208d48f380891d9610c46c980d51d8e0a4441d80891d9610c4727423585023b0404780071d9a043c05b823505160e3c6c980d51d8e0a4441d428b821e05a475f827324ca2eb4720805b027610c476580891b590a060038ecd0276043c0b48ebf04e62eb4720823b24ca016c05b80871bde39448f385d11016485c0f78ec9067208d43ff8fbd071e3b2c76980d30c0e0a9431183071aa23b1a11acbad1c82043c0b48ebf0476001c766921703de3b241c883a30a4907be01c83951cd9001e31c842b175a390408781691d7e08ec93280b7000e0a046c98ec1046a174484e8ec9007207bc3e9921723ae01bc0998d1a83df0eac21582350ba20e3c19681ef1d963b4c05b80070502364c76086070276334c66883d107ca1d3c2c58ed1036a3aec0ca8590846b07bc7658ed3085602dc00382811b263b0430381691d7e04ec0878273175a390411d876b218d001e0f78ecb011210ac09d810f02d23afc1398bad1c8208ec93280b7046a37bc0038312846b043c0b48ebf04e649940f78ecb01122eb4720805b027610ac11d83d5016e174484e82351d923b3c01c886d235d001e09d810f02d23afc1398bad1c8208ec932805b015e02dc4318861000e0aec15e91af14aa3ae2140cec703e306dc0dd8db883df07c42e8838702d202dc8e6810f05363b4c0f782991d8e0d04048842b02763afc1399265015e334c66890df1c1e3ae426284c903ea1b8c017803103de3b1c09d810f24ca05a475f82731c1e3ae42648ed10d9a06ec262834108562eb4720823b00b6334c66890d7050222948d74281815e02dc0a7814d05963b120f7c42b02762eb4720810f02d23afc11d9265016e364c76083ab0ffe17446e990c71b623b248d080390e2649541cb8ecf098212ec75c81b91da104ee0f78ecd02760a2c76984251d9607c61d587fe83df0a04768810f02d23afc1399265175a390411d81ef03e20c647638421083a3b4c76580910ead0a2e30d813b85023b4408781691d7e09cc9328bad1c8208ec0f781f106323b1c09d87568503043c0b48ebf04e649945d68e41047607bc0f883191d8e02dc20f842708463b347698ecb052e47320f8c0b723963b4c25d8ed1083e108c7668ecb0752473431587fe83df1324768841f084e4c1c7664133857602bc05b814f026642aa0b4c1f102d23b340f7828d1d820a5476980d3021e49945d68e412412179476487ff10023b2a0f8c1ef04de0a3476081691d9a021c5d68e410bca07c409e8ed082d30eac0f7828d1d820a54769810f19a633442f285970ffe0d147658607050247cc0b482c91d890a0614d8bad1c823af4133823d13e907be0f78ecd016e10ac06a80270bca0eac2cb42558aa63b120f7c5e503de179405b84391efd043e76190151d9a043c75f82870bca1dba087d0151d9a3b0c05b841b021e108420e8ed31d960a2c9f1410f9d863f84761810f04aa3b0413c90151d9a20245d68e4100b6162404391e723ae3e3c15d8735101a106c76280af016e0a04765809101aa0a2476382bd1d7205340b584c91d9e156476842819d86043c12a8ec104f240547668809175a390402d82810b13106c12a8ec103c63b14761810f016e02ec972828901aa18ec0488ed31d96181c3bf441b84aa3b0413c8bad1c823b1480a8ecd10123b0c087805b083610dc21884391da23b2c76982810aa735d40dc8eb88503181c0438edc84ab2eb4720828104723af412a8ec28503405476688091d86043c05b8ec50b1233e42a9841b086e10c421c8ebd1da23b2c76981df0112405c14082130e0e218a2c4cec5202a3b344048ec3021e2eb4720805b016e3b040438279218e475c109858f0b12035420d843724d63b44383cd751f323ae22c4cec10122227c2c48eca8b1f3b040438809175a390402d828b05123b4c76392e5262116262ef8ed30c0e22822a9d0151d9a3b0c5d68e41016e33e410684311d923b2c12bc039072a162212ac2852061043e7fd863b1da62e9c75f85d10e0e1ffc765842501120a045d68e4100b602dc6698cd11012154c1428cf9055610dc12a82570c823b4475e86c7047200dc3be8ecf0b1e043c8d7458f83723ae42c78fb48efb0e642bf8d911cd9154e404863b1da6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13ac224477783424f6a3b8c79905811dbe27f93ca8ed70ebc8e947678a8a47f23abc301115d0e0618083808e9308a40fb47358a664c52217c59d278501be217806e8e0f38fc0e0945e8dc71a3422f46d78dde4c7210ac67504291aae7be834b25de215489988528d2308dc871463d82f201fa318c6111525188e2fc82068c37150c256460b89520c322f4c5931a3d178684f85988b1f03cc0ed42b1856205ca2c4c6af2059156e55085598c222a922a9c68905d213e437586aa8a4b045c4f385f7154207fc15c878f103e42c455244cb88424932263c59d02d1112623a8fd9095a015c21cc33906f5106e1a5936a87df442c16043d58cfa45c21e8c56d25ed09063b68240879f07fc58243458f660c9a199c03f06ae4c5c04b432389c2447218cc52f27b10c4e17484f91cc50b9631886dc85af0b5c1728a3a861b015c947837c85cb395416b834f14550b5e8f18e548597367437042c9860a0c3c5b342bd87561d3a152c3e707de0b9214cc42306650a5e02a917e851b182c73982f8851718543098c8a85031a349f742558a9a203a106c1ff041a0ae2125c4d31d1908d6025807c845b073c680421f8dde420a10ac6ef11ad084e30a8611181105a61aa91ba827707c40b4867b18aa34040f88a5103e219ec62a8215042619f40f88b3102d20c5c18a8901027619dc30a8ac918061b9ca2e8d8d21f2357a10ac1f10cf63154a1482138bd6314a0f8c169027634a20b4c67b0cf2192462d8c6903e2318c52c81ff05661e3c40f85c102d217cc5ea420d9dd617020f6c1ff14b105a61a981ed02d107c633c867b0bd631a20f6c475186504ee09d86790cf631a463685eb0cf2318c33c8a4d14b105a61a583531866139c446413b8c5204ea09ec419082a0cec986413b8cf6315433d8563121219dc22f41379eda3cf40a88e9e82673ad475b86cd1d51043e0418271240103e623b8679201612cc267834b10d503de0c082f70a460f1c8b640bb88ea509205bc4ed1fb102c61a59312815f0d7c8d6409ba65603d491b841480df0a5c69b401392d60c3c4c6400f80920c32003c05326990016002800701e63edc7614005821e001c06b8bad1c820014037800f079e107c21080131da23b4c75f84bb06321b5c763400f81363b0c5d68e4104763afc04d8ec3175a39040078d768137001400380c5016e4b347f0406f800e03cc00282bb00de3afc0f8841f1da202ec0878eb9000e035c5d68e411d8608ec8ba84bb0ee101be00383cf00272eb4720841f08423b4476985e90279003e00380c51f750016009809b1d7e001470a8007175a39048a887491d79001604d8ebf002600140a78ec5059a0baa002c0050026026c75f800f05ae001c1e7810f1d7206e47688bad1c82334c668813d09861a42007c0070026031405840058026026c75f800f021e3ae400380d7175a390402d91af000a00dc7ed8ebd05760832007c10f1d72001c06b80c5175a390405b80b30006003c0378713236e372c09b409b816e02bc75e81df000e031400980f701363764389409b815e3af40ef8bad1c8200dc07b8013021e3ae400380d7018e334c668806f00e61dc41c88ec5079e03cc0f78ec31d9207b419c8e4f0972174486b901d01361d42057c0f7000e2eb472080af02760f3c099871303de3b2407c821302d2021c0448ec128d63b2a0b4cbad1c82001c0878eb90ee2035c7cc917281f303dc003810f175a390409d83cf02661c4c0f78ec900b205a47628771029e03e410f4169975a39040f78ec9000e030405781dd067200ba099c013175a39040878eb9027603dc00380d700b6334c66891a102d2205c09981b10372346c75d8ed11d82092c0cb8db71a7505a6043808500223b0475d9193043d04ee07b801302d204ec10a871d0fc6001c0878eb9079e06e476881b11d7603dc0608bad1c8202bc6698cd1098607b411685e11d9108b602c8339005e131c0f541ed800e043c75c83cf03723b445d681ed1c810856003810f1d720f3c0dc8ed101ae2eb4720807503db0e6480d413b82763b0c0878eb9175a16047204169821e3ae400380d7175a3904043808501663b0475d919322e903de0038bad1c8208ec8624013800e431407b8bad1c82004c11e823b042a3af40f28ebe8027001c06b8bad1c82016c0878eb91d8e06dc0f691e723ae47240b48ebf057a08d40098f8c841b079400380c5045905a60878eb91d8e06dc5d68e4100b6001c06b81ed102e1c4c106816883db03dc763810f1d72001c06280af010e02240088ec11d9607b475e81e7246e3b2410a820d0e26468411a91371d7d08d615e821e842b001c0628bad1c8208ec1168ebe841b001c5d68e4103de0f3a0f6c0f7021e3ae47638bad1c8208f40f68ebf057a225a0f6d10d01ef3b1c07b81ed1d7d05a60b48ec883db08340438ec103da001c0628dce841b043c75c81b7000e035c0628bad1c82016c40b871303e204ec0b48ec31d9207bc11e8fbb1d7907c61e7800682d3001c0639208827703cc00340f78576043c75c8ec7036e001c06b80c7175a390402d813b214e18f411d8ebd1d8603dc7668169102e479c7ed871323ae004c7e482271d9217447274169800e03dc766810f1d72035c5d68e41010e003c7608137041a436c76487191f9104ee5d68e41000e043c75c8771029e085416e8ec701ae02bc05b88491c1e) (ReplayFast.packedGroup 6 0x133ca008fd89df70a9435686e721fe1a345428ecb153d209640c882520953b9623a91d89dbb15d406a447b8a8a402c257847b0c7d39ce7b08f4d047a399a172c68d0aea0b9225ac545201612bc25a847b08f212dc7394ed5a6fe506489c4ed186963fa2767c2b303f20caa765c8330b0539ce739837a9d930604181926686570cac1c04dbf86024a926d1c1eb24a535962f382a4978b15045e24be99dd638125f0c30305012f6e342856309e201ba5ebc355131d2f16374941a854b0a942b6922f1eee1ffa5dcc6150c222ee2551c68f08bd1b8e74b855f0dc52a66192824305363c8a325ce610c963a32406c53306aa2034324864b1e0646ea43ac7351e891f9626d8eca8a2707fc2ce92fd10e90a9628982a50fca19c437386ad21222a6a3f2c5130ce20a9437386ad21221f945508a9d08d61b9c5428a9f0be23a4c551895715320c4c5384a998b3a0c1497e910e8fcb13c422e86ad0dce19c441d873907ad144e28987e51535144e3f2851315312c1e9168bd695332a842ac8aa727e62a7a3f2c2a50e0f1b9c35690910ca201dc1c08f2303ce154612993c1051e1b7a28ac301014e416c0d683c70a29144e15285510fca2a7429f845d0a261564295846b1db21174730834b0fea1c1a3f2cbcf17ca14ac9d581d713291546152845d0dce1ab484880a728a201dc9608dbe8a27133c2a842a5854a2ec45d78bb517722894308852b079d0a9615287e5177e2f0c5e38a9916b20f2c30a852d109621947ee833d105a43cc17b8512953317c45e247e5854a1f9454c8ecd17a12a661aa86150a663b3ca3885f117d11f965e7846b0fca3ddc2a4908f17c51f965e7846b0a662f845f185a50fca368c97847e58796184c7c342a5854a2ebc5d8852b176a23545dd85ff0c523ddc6808303039e2ee43088865243e3b2433e82f9160e090c54c8315131a0c046c6942d01a914468ca8268854b0a945e78bbf1e2614cc9938bd0854b14b47688615054a2f1c5e483cb109e1ff49998bc51eee1524288864b22e10a963f28f770a9218546b28f770a9214b45f782a528222f6a3f2c6e708d60d5430a852d1daa167c6b28f531da6152440f86170dba19dc3f24ed5a8e22fa2769c3cb07fd3b462968bc317ca11ac5f18613211e15247bb8be10cf63c6a767c355079635949dc83fe9d9b0d5429993269d971cd492f4ec9849634a45d9406f80de34a2763c6850a6e13f42af8e9700de157c7a74ec5a23e161230dc35f0c353b0e0538381054e0aa42a381ad1c62114ca2883d90f9600a425b4ec1822e319275fc6151e2132a608e8efa861708dc654421984320c2c1604ebd8a6e3ffa75dc18128693ae68d0871324a93ade3099170901b18544064eb58c2a16749704ea7822e2fd2744c4a91fa939e629e91fa8a03140417a4e7380ae4202736c28f180539563588f568edf1a243b74871862e21c2728c3ed02690ffe7a983ff20a53926024807a9c8b0c041324e418c0e4092718c08d246938b635d86c10b3138869188c75079e297a242c30104d9019e025848500f603148a481e500cd146604180891dc90ede28c8433076d387620e83ed088e49c404b4e1589f614f425a4e118a660d54a1f4485809607942fc820e89071abc3378485090600ba707c421089905060db81409a5f070c2cc406f8dd201ba13cc051041d092630a8eac83c7078c13c8248886b34bc74c43df886a0f7a6a1c0851a8538162ce81ff0b8137be43986989bb319d47164dd39fbe42e26e5c4d709a62a7a6e0c47d099936e662884d5190136de36f8c270dc136d65028a0d09a628026d9cae30c2a2ada6d8d3f715c536b60ff935720d9368e2a4908e8d170c543454d9d8302499a1f7c3ef064d1b1691f8418827b1b1409e4d97860a4444a1a415989be0562092c47509da0492095c68d067204ac1c74125895a04947d04d91a05e47448f6412586723f7a05bc475016e13b409283390959363e0e094189b0f03b419a4d7780364e5a2c1c8110f660c9c8d485829aeb49d415a45658aca23026b6c08b04cd0c7e18f82892559358e13980e328da08ec7b74d518d8a1afca314709863e1c22379c0cb0daa1bca69bc0590b9a361a666c0850a1e108c0c246f38d2a1bcc6664d1b81b239e2677c5db1c9d01be370806f0aa1339674491228c4b06dc3124cd3a0f635c2668cc350c2230e213fc55d107509ee13f827b1fc5315688188128eff109c3bf4c098786191a601c6610cb2199c336928690df0bec17c8da722ee431a095c57510dd0496092812b005d1cd630a873480df03d40374bad8a5e4c8a1a6c1c306992e9e21093f08da700a43694ab98a822ae2436c3a910d92cc61f38e4483e315ec0f8400f82ea003a552c1bf23bd1dee8cc877a94ab03649bc4a3b80664f32487c163121d28ae0a991da931b1a34a2e496b81064582484c47527a107160e2913092031abc872806291af1844a1545138a5a144a1e9c6eb07a5229630a91e88da7007436948a18a8a4aa21edc53907b5227e2bd93d687f714ac1fd4897855a4d2a446c3391ec521b621585e88e971d2c8c143a187421d3a39dcfa50e761d4a431c055222d21861488ea68e6706ec3668732909304b409385b090771bbc979480f852608ca406c53106aa134c80242a589a611ac42783730ffa0a942884809a52a09b2400c56d0fa714dc95b8f2e8efb)) (q (ReplayFast.packedGroup 6 0x1bde91c86f68dfb0f14462450d8cfa1a6442a881b21623d4c417861110a61e5418e91291d1a1c1428646f78cfa1a6442a881b204a1a5c17986f70dfa2df480b8b6f0c261e0a80bc47506021e6c053837100fa231487f864110111e0e34b82f30dee19f434c88551036409418090170f062e4a37bc67d0d32215440d9025105e18442cf90b11ea607e41a58dcb0ded40a60a28df923891bde7a9834b0b3e184433e90290ece1bdc50a8875142540a62cf86110dee284ca108a10a04b2a3c99690b090b3085433288c509663bbc7af455d8ade34f42ae917910b1407608e9066a03714bc53c5017842a139c6fc4a878c262a1a76ed2b7245d1c16308907710a619f43de8e8c8dfb19f434c885522524a2c4c344ef8a8213ba286c0451c52167c33e82b503fa42d4162833101fe1bf4382850d286915de2bb8edc90d71844435475b8eb6080a80ac2a517953b5e3098a7290d73b5c2cf886b200b07e41a58dca9fff14c41ea4ffb8b4a4bf20a1c0d9028513be34684ee80df1a34037480d89a62032761c3011d85383e0718e0e816702d4059434d81ea0d32369c02b0da52f9e1528be69e271ba47894519810a1462057c479015d3cc635c87ca8093007435c86b70d5e011c024863e900714bc94446918a5e3cc2087c2730d21026e04f809a81b7036c08742558a520952125c52f0495132e13b84ca8ea306d440140b381661d4265ac2711969245673e89148e8f03d43a3433782ae0cda7d4ccdf1f51229629988a49b9736fca0f905a99bf337c6e584dd15793f867f084db09ae25fa7f0c98109c62d62239c4731ea64d549a2499f86a60d444cf49b989ae138c4dc47bd8b3e210c24587bc9fbb31142978c769c4f2c9c2978b3a9b5f2b542978abe964b4f2461a45158696145224dc1cd12ea126c5924a39947229142988a34981f1afc132426184c2389a277c4ef00dd073660784d309c225c20e5c27325550456334866b0cba04540e681cb0dc1340e2bb8dae95ff340c57f4fdb874613327ead32917f214b46154fc9972614bc5be42cb8ade15b41654c0f92ea136c5924be392562f8c6074fbb9896136c4ed4c7d9896134c63e4fb7967a134c59449c79a26271a5bbc30516ed3ebe7d78b170a662c927dacb3f0a5e2caa7d7c5310a5e2c4a399c4270e653e9653d861114fd3e86318933f17392f669f38abe976f2f642988bb69f37179c1034f8fa08a081a5e7c52d179d1e0e29887829f1b0c0410a4f8781d609a2772c6751dc93e0e2a1938a9e0f2bf459d8b4b1e0e25da7bec4e309ae26c27b9cfaf05cd3d8e299852d1575227e44f93350a562b227b0c5451ba13d5e18a862f27d92efe1b18bbe9d774adc69e4c119d7630442998c36977f16ac1ba8bbe9ea31dec0314f4f839e15e2546c69515193d1627680ba9e371a5c1034f1788c2114c06a4f138d1e0c5c2b486e09e07184c1e592e69d7714bc2988bfa983b18543088c1c938f271c26989b09b2f0d74a274d758cf2463a654c61522a9315629a86c686d3118c1b444bd897a20f25f1c533186915be23e856e947314bc2998a3897bf19d433786b7095d2f0e33a86af08ee19ba3bdccfd0ef52f0602484b2977f19d483a901285170a2c60d4bb99a1e16525adcb5b17722f8a5b3c5450cd22124257427984ca09e41344b5d80ee462a5adcbb90c262ed2584c545279d2c1e48484e706f642fa037c56300dd24ae298852f17f121a622e838128a2422402c90848e23028c1bd42c985921c445ee82a517e62d945878be510d22f245838f1317a521a6297886912552c1e2a6903292570c3c3408f1b10ca47fc5e9921f0a9214ec75d8f168e230b2437782a517e62d9418d8b0f17ca0c3c4348711067a24ac5e481d705de37ac87f8aa69257124c5fa471185920a945f98be5161e0c3c18d88690e22075c17784e7208521a63088bee8e230b241528bf306362c3c1878f0317a61abc3888de9238a2a9a388c1d705dd17861a584b589ce42fa191c55d1b810b265848869160e0b242f08b5d220a25fc27083231256214c2a684b516b517869ee84cf0a8a3a9c7ec42c996120a941648869160e151433e86ef08ea3b8427390bf022e178415a85490e221e22583c2a516ce2c1c5ef923909c24dba583cee1022e35d2434cb090cfa0a941648ca918aa2c1c434939316ba24ac34c85490a9a21545ad831d0a763e0c78b486997862f0443485490a9a365c5df81810a763c5a5e1d3dd09a650cc5144b0797862d7c58393dc98ab0a9418d82c9161232a433e8f4516b231540eb897e9e8b075c1778de91bd64714a1193dc99530a945e58b6719524e6c91c4ca98cfa31540eb899c98ab136c6544b09854a2c445798b0918aa2c2c783910512d931565888b090a8a2bcc37784751dc2139c08b84ad0bc2152462a4b098cf22bcc7a281d716123bec654896c9e8b40a49ee44b5861e41ec90f91130a9212d417d4f2f8f720caa78dc54d20c53c4e8198d970a9212d60c091c288f712d4053847a9e070a945f9868117ca2f24235852b2116167c5f74efb9612136c4b645158a8e1452164cefb05922bca77dc305060e2c42764c17321ad3aae68085fe8d57167433d86aa9acb1ab437390fe8ab71a3475542a59aca156c15286e70d5a43fc3468a85153e14a454e856d25aa3b24370455b9aca1ab415286e721fe156c15285451df6) (q (ReplayFast.packedGroup 6 0x124e3098ffe858f19f434d885522521bf496483d5058e0ad42498c348dfb134c99b83d5058e24aa00cd2390031157610d8c5c8033004c8828019150e19f434c855d0dfa215200cc013220a0c0400c867d0d2e1a6442a855d0bf21bf43098f8f0a7617ac5b592b316e11bf6419824b0a662db22aecb7b16d2184c29891708a1323b46c6917d01a907f61808ea0803313ec33e80191f923adc5b740198cfa1a6442a881b2162167c30885bd008a20bc71488530f2a3a349a385070f1607f485a82c50f7a03fc00c44fba20a004a10bc611042e210a277cb25279214ac62944ad8cc24f0473686de8923184c29983d487b73a7475286071d210ade2998aae842f12448b841cd814e200a05dc47721a2470a009c217002602ec4bc84e309b613845868b2b167e1e6c29e84b5070e2c746e8834b169a4aec5a340bb8026085c33e80bb13121a6c42f87b9056e26d426989cb039a3c844ef41cd9c7e0c0c6e440bb842e138426d84e300260adc5c08bc711f230e42778c4f06123722009c21700260f6c05d84ad12ee25c426b896d039a2214277897d09f648c44b884d712da073434b861312a61e0c4b744fb8a5614cc4b9896f10ae115c0c98f48895b0f6c0098217017625c426b896d039a221427788d712f902ee00983db042e133c27d80bb12de184c26780bb12de11d42a28fd91ba212b408b896d06c6432c26e852d12ea15744b944fb80260f6c10b84cf12ee11d42a28fd90dfa12b21edc21709c2136c27180130d2e0f6c27d81cd1df61cd4284861314ea2c4c3c1c4631db9142645f84ef165e48c428485ef165114263d8885320f62154417861925c64c6483f83c70a1234f459147358026085c0e688bf09de2cbc593861124622c9c3b28a0089f7085c267801309c613842a284fb0e6a37447ec85e71622045c8a547359ba22c2a27dc217099e151400984e309c213ec7ec8117096a0d2c2f389d922962d2a382d00b19ea1bf608b834b13b113ee59d8b0b0c220e1c8fe941316790f6e45e8af315ee2bec27783870ece4e241a5836b10862bf2009c3db056e004c33e821709f61a6c429907b12be1bf4a11888309de25a494286190bde258a37ec21700260adc1ed895f0dfa508c441896109de235c4b446fd842e0adc1ed82c7136113ee1ed801312a90f6e161821709b60adc0098a88858f19f434d885522520ad492288530f2a0b1416342ef8cfa1a6c42f87b910aa0c748948704858f010434d8855105e167c714884303fa211c07f8331197e36ea009c01305870c146e440138d2e0bbc10b82c3110e0b1c4c08fe109a62614277831b002637a46f591c4858f1a5c177867d058e19d46b291c50636004c6f542c78a8a261426e897f1ba21d9c9978986858719f410b84db09c20adc7f088c916f613bc5c28c650d360c3c0a98e64856f085c2a2867d099e3b047ec42198ce6471210bc2b7042e29fc15b821712f2282c34f885522521a5c836901d168e40945954217856e0f6c4c4894d0cfa1a64429879510aa0c74182943521da37f410c82c32032085c16343db89f60f6c33e869910a61e5442a9129056e1bde4fa83051199161618d8dea89f70f6c33e869910be1ee442e881510aa44a415b86971d9e4a2c27d82f30dfa17e48128c39178e394c5fe44fb8cfa1a6442a912907b64a2c15b869705e613ec620906d149513ee33e869910aa44a442f87b91d9e0c0442987951aca1e0c27d88cd20da0c2464544fb94da29745328d7514790f6e15b84fb15250d861b083da89f70adc33e869910aa44a434b84fb173a40949458b8089f70adc50f867d215a1a6224dc2431f590ade15b849b12a60adc24d893b0d2e0bcc1808de512ee1bf481289ff241a184c4b785470e69126e24d82b709f61a7c42a91290b0a184c53986f70a8e0dbc2f587b7216629f22c2c5850def407453a458589f61bdc906869f10aa214c2f58a7d14f219ec2d2853122660dbc53944fb8d3e215440d89e3237242c453d449b89f61a7c42e8815056e1a5c17986fd204a27fc50286130936161421e8edd27562c4a76ec3010a8e4a347c74a058d2e0adc27d82f30dfa409490689ff8602149c7d787359f1e116494644fb856e1a5c17984fb0e6a379480e8b268e6b1a5c17982b709f60c046b287831bca3c1a27dc69f10aa20bc40d8a070c22167c9fe8f5303f20d2c4198dcb13fe5084298873513fa281450084fb20513a8629d88589bcb167c30881ff27f9233633e82b3224a08dc9ca46f78d2e379215bc6970dee0adc2fc8207131a34a471f862f119a3bb26f2c5f91f35349e8fb92d70c8d1bf62a08673060240a48e286fd1f1d0ade91c82b697c30a6c31d8be106490ade33e869910aa44a49d9867d0d32215489486f70d2e0bcc2f582b70bf2081c2828fd31a4e3a847f9828184664b5c14982809a4f2854945893c856f0adc37b86970bf2081c6938c571f8e04b40938de51e75349e543920d1dba4d1a15bd2390d2e1bdc812867d0d32215489482f31e4e07e415b90270a0a08d42f591f30b9a349c50a811d1279409e2fc86f69e4f0c0433985f9040e1ab437387071e4e1ce43e54ea1847208dc7508f29204d349e7f9903f0436190c6938b60a04b0c046fcc54510b317e47c741cb8476072a3c1c53d042a21643c18df8a02f0e2c2ff4705856607e4382478387762312382c30125a1) (ReplayFast.packedGroup 6 0x29fe23c944e94fb11dc2b8c5711a0929ee7a0913894f30d9443144578cb6490a1b2c02d2495001e7009373000d0d1e22b83651cf23bbc70a8347033e104a52fca5f0d35127e1aa849e93ff18541aa8995a2e2192473848cd934626c41a78994917f267c45f45378b6e27fa256c5b7119907ce0f984ac817714dc05d4749a3223d0a29ac6ef0a69186e2d9874888f311e430d4a758d5e439409c447b860211ea399c1b519990a0e141873281f314dc07c409b8a8e026a539c4cf1da1297e421885510a60d2c8994a19998e377c11e8d8a940b0f2c65c49ff86aa0d4480a49f18eca2f8a4bbc97713e125664ac896093df07fc4f9453588c614d48fc42ef86020bba4ecc6730d5e39f423b8cf5112e2efa2afc5eb0abd19ae29d89d88abf17e478d86730abe173c2d6866b0cd21ab44c690d68abf3c6c373812a86530a6c194445f9d2e157c22f49df81ba38724ecc56d1dfd273e0699126937307147b949b59fb2049c122437588ea0d8c546824586ea0d8c12249898a8a0074096863e8e930ab43a4497f871600ba077c0ef04d90afe15f8d1a8f6f134c3db48038dde200a4bec9b91796136c4ce49799a1a28524bbc61513d117262e48fcc8e9706e43a5497593de14bc4f5448395b2184456a41f79e7607dc2414971804a009c2da496f9bc20b7a362cd0f0bfe0ef4362496d8d5a46224afcc1918c20f2c6444825904a42c24aac5310a5e2aaa130c05104c1114622893e492a7286c5098a19101a285249dd2c5244d24ae35681f50aa1247e1aa8eb488a314a42988a3685bf114485d406780ce0b7c03c48f996a23232370cc4309aa31d21f1c3e30c061b7a2b9c1c10dc1062e2b9818a85bf34ec16f44f38ac613cca2d48d7985a14ac2998c06919f13cc037487990f20c1c67448cda58a4882464c533264922fe4c88bd7132922f6187830715e9123e425891f1cc2207c247487997320c145a147718d021b443b88878910f514ca26945690eb40e4550486b90d621d462148859df222a243ac34f06a63062435c35106a62ffa401c6af18a91f4e829934f0c111ede26d89ce8f1736e44f04435886a3d9a27dc6b70d5e018c9f584fa87b70f6c78f46f79fbe0e3c37b84cc8f0712ec3e945db8bb633ea39ad423158a13644b346f781a245e234cc02b06f91a46348894f09ba251a348c4e309be297a33ec5450a8e0dda2dec05906f516c67f981551ea9148e878880501b23c3a286c05706f908462e6821087b7143411d83da8a1b4024720902a89f710643d5449181a648521ebc84b103e0d4c2de864d1cc10c8e34a84f3028e0c8a1eac56315450bbe357853b2131091679d8b00842f206c4178f53276a414a0e6c45d07ae20ea05dc47701760cec29141299db616c48094019870236fc1429286802712440948019039a2c7459f8013220a3ed400c8129002644145958a7f259e1c1c08b935b26ca3b0a0e6c01902522cfc00991051656134c34b880d168e07345868207069e1b9c2f58b4d21d621543f491a705962cd20e6c013220a00640948b3f165620342fc8b468253004c0eb82ef0032004c34b8129220a17e41224129839a006410b82ef02520f5434b89fe82531a7c42a9129002604a49d98c5685df073400c801305de44141ead01b14e90bbe0e686b1042e0064009869705de441471394291b690bbe882869f10aa20bc40d86b11c4e167c9fe90051ea5073627d82ef07aa085c00c869714ea07342fc86bf040e17ac1658a7d256629da1eac30105de085c34b81cc85df13ec00c869707aa0bbc30883cf1b690f5610b80190d3e215442f912910661ee43088fa51d9e2bf210bc0190026143410b801909f619f41ea8613003245c433d85eb1f6d19f600c821709f61a5c90686131dae2c4c18085f91f1e17ac29d8b1b25662c5210bc0190026085c286d1051f5d126e9be936687ab2c4c2698b1685df4c1459342178032085c34b84fb108a49b434d920d0cf609142f98fb6842f18443098b188033006410b867d0d36215489488530f2a1bdc549424b8c9a127a10bc2ef0026075c00c8013220a2e04467867d172a134c34c8855063a085c5b980a70e0e1a445d5846b171a15bc7c58d8d09363c8a10bc67d00321a5c009910517022e54269869910aa1fa41808875173a17e45b18f8f069e14ec8d38b8c8163448c8d381170a29006639a80130032085c7a280b103ae17e466f9238842f004c0eb910501621cd410b861117b22b542699238842f004c058873503ae19f41ea878304962b5433e82170a191e0e00981d7220a02c439a8abd253614a456386e705962aea39ac019016219f434d885f0f7221548948ece8dfb167c4219005216102c600980190dfa3d1405886970bf2073410386bf0bd60b2c5448a9125662a2a165c68d05951bf60588fa10cfa004c88281d70d3645c44298fc90f7a2a22058c69701620064249c301039b151c42c40b18032004c33e910503ae124c34d885501622e4c5c48b7d08d60732058c82f10361a5c4358f5301624e4a249c3011dee19f42b78f8b1b1a4d941c04019803212460eb8012858f184c5b74019858e0064009910509262af42488aae8927134c2498aaa858f004c8828019029e0b1c37e873509ae12442fc8bb28e6b19f434d926d0d2e2fdc3098f1103fa30a237ec013029e006488282c709ba134c24985f9175d)))) (q (q (ReplayFast.packedGroup 6 0x1ac4a1489748e4f1fd414687271bce2bea54cc5ef040d0a36562852f15b503de18385270d6219fc30c85a51ae20a3443b831d108e509c23480f6951b4e9c5468b6c8feb19c43758a991586149c3ab86ad0d5e35843fa830708021f62561c589113d2a6635883010be217dc4ba8a051b5a36ba502cad70a5e2b02496cad90a5e2b0a3bac151057d1b1636a87748933004c5d4830516a5124e2fb849288bf49cc89d43cd8b3e2d0a10ccae9093215ec5d28ae904322d3c18284011616307c22f849e84332ba41e68c930e0e0862280c1f91e5d08666478c1f0c262ba418083cd19262e9410c8f5716162c140fc849f06064fb431688710a11127e35987a7160a07e484982f90536090c72244018802045c15a87892252487c3d98a9905f110062a380a7060236740d643cd88020acc89483cc88032e94183840105f20c741e6c7b30799126610c8c7a880307e4200829b048639145744401974a0c1c19287b9174a0c1c192903b0f6607e4894831d056a0be408b824308021acc5748dbf183e117e3098c8e8803090c0fc84011b7e2ba2200cc1f161614cc5b443cda0f22e9217dc307014e41e43d99129063a0ad494082fa843308641818ba5060e38fc64942198dde0864200845f0c8e118c22e8c1f079a150488d85fe8803086489684010dde15048e2911b190a075c03b8c49287a0ad43c4921f05f2090c7228f2303f2307c8f086150931100610c8675080244b48e2440184321bbc22f864708c6117460f8f8d079b1abc8cc83cd191e319c7c48a0484330c042a088590a820c0410c86ef0c76075c2008cd70b124eec39586c520d1100617a8de884331bbc22f8647087a118c22e8beb183e0864642861506a243240fc830104da024c7088401189214b4a0a8c6684330864377845f0c8e118c10342198d5a1bbc22f864708c608642ff445f8dde2e9403b849f19260c1c49680d108aa0c7c8e284550dde198c35b872b00c637ac22f84330bfe14042cc492d925a074c6c6449f80ee1ab48e2424b8fde092a24cc5330f1e1e4440f87ef0b86193424f822309312da67708c4896cf047472a8f5a8c7b03b431e42d58dda166435b8e2d05a92d462fb82a494ff17dc1bb42d5a3a6398c343802b08fe13340b281bf05aa0532539c0871c711d4607e850f0ea129be9a48ae293134fd44f046b9804200b427d921300c633f498594170d720d9227dc6ad1f1201ec06380f122a613ea35cc6b90d6e17dc7c748dd839e364a281c6ed0a0521762a2877c902b1a04160944922251ede18493c48def11d4275868726d6501c1b186f68f1714bc08e84d502c2160a3c1c54117b51dee2fb86228d271a6c3d886928e2f2fcc1838b648d2719ec5f646698f6e1e2a332c66f03d6044491b460394420c1c537445f8bf2117c2e791451aaa191a22fcccb19c6191a228c273046e43f2087c1df021e08dca3c4439a65a2a3a1f9c17d00f90ef61de8b36815f004c3499105015d03e602c80530f9502be07c83f30d2e0bd405783010cea47144018665118a262446e807c815f02bc07c8d6508be0d2c1f9843908a215143c18fd888a31a7c42a881b1ea6217440a8451132a18541098c13280a309222fc3f322c510e62a293f881f316dc0578ab507e610e433485b70c061c5c298852d24224f7c07c845f26011c5e4ca8a73241919a6a1489e88c0750a44fa4439815e16dc55a92ca87e70fcc2db80af025a17cc21c43f3a2563dd2057c675015e1abc23b8e7d06e2004c1f9838b202506360c68716815f02bc1f9c6690b36180c5b38849099e45741a5877b1d8607e41f9869e8ef7133c8ad8f5326c21702301ced908e20c045b440af8b6e11d4057860307161dec0478e6b1b7e2da23bdc3710cea404c009460388b20dc4230807b0c862dc4031877b014e3fe2057c47506e215142db84150026180c53f80af21ca17cca28914d19fa3fe2057c545082a11d41b885b70026180c53f84cf0cea404c5a880ae96e30f1c67846038cea225c872806328a2180c105861a882b022c048841496d33864a14889488a31d942284b51822e419a5a1c611264e4ac4425834b03f220b46e54b3f86ce081a59ec52d1e05233e2a088ce966b2fa48364b2f8636018a507ca0f09c2136c5224a0f9286134c4a349fb93f6283a0dec1bd03591a6600e86989653203c96b90f691c301e48e08bc08de7396413445af82922384379822e840b16bc10285ce964b3e242094b1b8a9a442489141bd837a163a470c69511c128e65e4853317751eb633886ad0dca424238bc2af24ad049658d81248e133c5c20c41e583ca28e2065d08928a20d2c1e387168193404406680cb0192024404684f9062634c435a86bd0f5a1c22528cb25148a14ac5284b258a524fea591c30124d12c760ff92b0963711d444b80b6897b1a2433884bd05b92c5e4a0835512852c4e0ff893891c30abc4704b119f2a428a543c4e9150e0db6096836d23592c36640852f18a12c2e63d8531183d2c0626c9060923f14cc48f4955970614bc5cb42b792aa0adc55e4afb95ba14bc56347f5a71e1fd23ebc7d708292bd6078841895e71e6c2a18124955f0c5c78b49898146262251cd4671cb2191a4f8c9f114712aae1a9835116d12a8e00d802706fa2cb2546c53316f52a260478d6c950f365c91e47f596f214a45bd47b78f6e4e6222dc45b0fe9) (q (ReplayFast.packedGroup 6 0x36c7f683390142053c06d8fed23823a2c0798ff302ae3cb42d8865f0d2a068408183991de203741d280571de23a2c0198d991b3603b4286837b09460f9404b8723242e28ec7cf8e6b14f103ce08580a1029e036c7f691c11d16054479681911f0206c42548ef11d16016c7f38083044234dc7fb8f9f26e103b62e68f9f04da279a072c0dd26a6025a06dc14f0142036c1c8839500fe3a2a06dcef1029e366407280db0e9203b206dc0db07f203749a986a481db3fac046808f1f020bdc7f140e581ce3a2c77880ed0f86039c7458ef101da0fe401f834b087a03940488fef08260cbc46a89df06ae13541d78ff281db0fe4391813481cb3f9c74583f9007e0d2c041814f242e28ec7cf80e51e5a015407680f3098a13047b840f380b636646cd8f550b6203cc2658ff70ed60cb423f84bf06b216dc53c40f383720d82076cf2d00b600ac08181051eaa16c47c081b109961dac7fb40e7829e02844d940db8842107c7fb8c271fe9035e1fc83328187343c77840b980fe02860508723018603140638de11de203b47458033017203d47f880d70d4a394404b8fed1fde0f947d940a181423cb406180c5018e378477880ed1d16036c90b8a5501cb05440ab82b71ea9028606180c5018e378477880ed1d1600cc0868ff50142198433680db01ea3fc40608d991b36041c0c88f81036a039c07281e910c60cb410785b70b9a3fb41fc86a5262e0d62072c0c3018a031c6f08ef1010603b4745803301e63f9c07a8ff1021a3fd420f80db01ae3e7c51d85230e2a09dc9018ff71ca2025c0728fee81cf03cc06180c5018e378477880ed1d16036c07a8ff100aa015c7cf8fed14761dcc35240b98a0e03d47f8810d1fea035c0738ef101da3a2c05c857f1fe607542608f5507b24e4416c8f8087b300cc3aa872501290b660768e8b01b606443ce81511e5907560868ff501ea3fc42bf8ff30372042e2608f548173039c778810d03aa02e408541d581ae03d47f880db021a3fd420f8555100e1f84226410d81ea3fc40ea8fed05b203b4745946d0e2646dc2648f55021a369c7f58f8128e60f6216cc0ed1d1612ec1ef41d581ea3fc40ea842104e308847fb41d583aa12ec7f941d584e2028426780ed1d1607542d8815705b2197c79641d584e23a2c086c0a101b6031c06180c51bc23bc452a8713236e04347aa8da71f02355c2b69296821b028416c810d03aa1912138c0c7018a03047f580e71de203b46968fe704ea09c40db84c91ea90f660c88f2c84e33a2c01980830142036c06b88051f3e07a47e140a188b60f640768e8b01b6336c05080ed1d1609c41efc4c90b610f6605080f51fe20f941f683f91fde4b647f643818b9a3e7a138c4bb014303d47f880c71b32366c7fa80a10afe3fcc0f7c3af097e12e47644185877216f2072c3e507f20f7c19d8fec814303d47f88ff5083e14041ec8fef06820e0477880e501d23a2c7f3827704e206147fb8fe30fbe0f7c90b80a1080e21847f68f9f03dd0e067fa80f51fe2107c1c087290fc606121c0cff50a020e041ec8fef09de0d0413b8ff707be0f9409a43d981ea3fc420f85570fbe1f7490b87c31c56480c27780f51fe209dc1388ff70ae23bc435283d88ae303947458ff701b603d47f882211fda00e41f381ef065e2cc41ac823d1049155e06d80f51fe2035c22383ed1de203a47198fe68a03042c22d42b789823fca0c2c0db01ea3fc406b844c821703d47f88ff5083e036c06b808302163d5402e81b90309042e07a8ff11fea107c06d80d7018e031406080ed0aae3a2c7f3805b00660adc7f783410ae2350c7c0810b109a01ca085ce8b00663f9c06d80f51fe2035c0608f9f0216295438a871d24061f8c28080968217042c6cc8d9b029e4e8434a84c1098a3fcc43181571e5915c606d80f51fe2035c3ed84470a03383c1fc8ff707b308847f642b79d1600cc07a8ff101b6277a0c2c817030a1f6c283844707ca0fb415b40db81ea3fc406d8ff307320e0215bd0e71fdd036e07a80c701b6177c07682b681b7031c6cc8d9b09760f647f68e4f067233bc2e885db0bc6130425c8f5501da036c277c0f31fcd036e06d845b81ce3bc206dc0f51fe23fdc13b829b1fea06e402e842101ae031c6cc8d9b01063e64141880b1fd618847368fe31e3e036c72686651f3d0f6607a8ff1072a0e060768e8a86c312ec7fa42b79d163fc41ca8e4f1fd90a3642a855f22524eca052c7f5014a0a341b082b710a90d863ec936d0d361ec434f867b182e304417fc4cf07a20e1c4d742c385fe06b215bd12926da0acc0fc855f13e10a360528a8d0fea4db41618fae814b1fd415b80a5051a255215bc7f5014a0adc05384930602149c77b845b03f20e0403b83610d5e0f621b0c6b106c10f663eb83d90ade363222dc6b125950d86a148a50856f124c7e482b706c2124c27783010a4e0bec7ee8367099e0f444e343678d3e498c280885e86c3124c7e481f71c4d0ade621852f18e90a36180852705f61c1c58641f7860a1002052c2b70fea1c9c4ba8daf051a227c29380a506ce17bc22d8b2d140a24b400990b308d2062c2b8818d9eae0352052c7f5051a004c393868f0a4e1fd444f82b7051a25d46d78fa924c607e42f58a0520ce045c33986af0dce3d5c1f1892d216611a4581818b107a3c5c1b080a50daa06340fb4975851a) (ReplayFast.packedGroup 6 0xcc7f68393092a1a9406b8723002a351a019c10d1fe63fc406e800f1e5a00ec050833900663fbc1f6841d012e0394394839107321f8c745844b009a46cc2bf8fdf1fe900ce01e80a1006600343ce410d9fe2043406e800f1e5a00ec00683b1097613047fa8f5501e603ec3a192030e161a9404b81211fda0f94243804d1c0d04367f8800f1e5a00ec0068e8b1c7a3fb4086808f07da04247f7410d9fe200347458e3d1fda037401e84bb1fde3fd41e481078e464724079c00f1e5a00342608106800f001c007916b001e03cc0298407067617e41bf40078142101c72b8301077224a400384eb094a3e3a084c00f1e5a003401e84bb09823fd47aa81b92306436c38c8a5519923a2a079d16b125100f61c880a101e6043401e40f3872202847fa81091e6e03ca084c391067610c43ff800f0142050c87385070a2e04247f884670bd63b841bb4109801e3cb4006843d083e04247aa874b088a04d40a6c1931de104261c8800f098204247ec804d06f1050e1c884310142100c2038ff11de2037420f81351eaa3cdc08441358106003c796800d014203ec0dc900704de38c2079ce8b021a0e440078f2d006a00347c0813507ca100c2038ff102123bc406e8f5501e6025a09ac7ff21ce470c2f58376821b0e4405084bb1fe60e647f890950806146c42b9468821736ac39b4107a3b63d52076c3e507da0de40298ef081530ec40bd807e807b3cdc745400f9b36366401e800f1de2028402780a9001e3bc401e81a91b32366c10f40a9a38a02a2019cd4b1d15003e37f8e8b0066003c7f68057007a00340c88f8101da3d5442b81071fe20ce4084808f07ca0fb48518fee82133fc47458399056d041e0eb80d900b615ec006858b212a3fd47f787330a1e09bc445842b1dd903b600681b101da162c7fa8da70e86466c9c885070a1e42547f740ed820206c40068d231fe23a2c01980d9001a1c7c38983c9012e29547f783e507320cec7578ff2807f3fdc13b8fe6801f003c06c80ec801f00f4050803f1fe6003c0068e8b1c7a164c7f8403f8142041c7aa8191021200fc01e800d072e023c0a183e51fde215c8734109831e3a2a083c03f020e1c9404b83e507e24adc7f74107801a04d2047ca5501b2384a01ec08f007a0e4400681071de20f0c3ce8e8a820f023c6cc8d9b1c15023e0478fed074a00f2047c10b1fe2023c7aa803d001a369c86d871928da0ecc745408f8142063c0478e8a81e735ac6d340ed8dfe3a2a047c00d033e053201ec00d014200f47f680ed02123a2c0478ff128da1c4c8db84c1021a3d52047c08f01da05c40508107001a042449f85f10bee190c7cf83650b2d023e04780ed02e2041c01e8fed01e63fc42f8928f0b2d053671e8ef0821305d4779410781da023c85740ed811e39d47f99393007a3fb40ae8e8b072e03b41528ea7273503b60478e751fe63ea401e8fed1fe6057474583971cea0c04745800d1f1e1e740d38ef080f717fc3218380807b023c02b83391ab600f40128023804617ac801403d80f600f206dcf1f133101ee04780571ab6171c084810700ae356c19c83791b32366ca23929f0d0e2cfa01ec08f00ae356c19c837903223e04050802f025e05c403d84931a6e08847fb8ff303ba16dc01e80a105560a141448fe305ee3faa01ece8b1f820f940068fe71f3e1fcc01e871d1de21f8c2068d331fe1023e0478ff1035e3a2c0768ff3020a05347aa8157001a06447c08da721b61c6406d41af820a05760508e4882af02841c983991fda3a2c02b807a829b04140768ff3011e3fc4050814d07260e647f68e8b094612ac0ae88e0829b03b47f9808f1fe2041400684c91fea15fc0ad8992826b436c086cda7021706447c04105874a1d9a076c4e9011e3fc407684ed011e3fc42548fed01e6121c00680a113263bcc745803928da1c4c38a91b70f820d5c1ad80150b6e0a9425d899d09823fd42a792291ea903ce0508395001e3a2a076c4a91fda045c1fa83f72195039ea3683e7065e3cfc38a408f8142023c3a780e701da3fbc1c88fed065e121c00691fd03563bc401f83f106ae1f1438e8a55075a3a2a076c08f014210a423380ed09d23fca076c08f0852039c2678cf507ba00b401088a081cf023c05083a0812b003474586431f3e0afa047c08f1b36025206dca55033e3bc204ac1a11bb1023e2a186bf011d0036050814f01ce3a2c04a85b1037e076c6cd800d1fe202540738e8b1fe6055c79681a11b32164204ac0db1de2039c745803301b2016c041800d1fe2053c31c86431fee3f9c13b80950e3e48741a681af087e3fd206dc1a5034e00347f8808f9b32366c6f1400d801a053c050819f1e5a023c74581511eaa06fc0ed800d033e3cb40478e8b02ae3fcc0d281a71b32366c6e1408f912600360a78d991b36036c7f6800d1eaa023c06880ed1d1616c40a88f2d09520ce41d1850d21be0e3c2d594471d1103b606d8fed029e02848e0408f801a036c7f6814f0142023c2d891c11d15023e06d8fed01da00347aa814f1b32366c1dd8e8b02a23cb4673858e801b06fc06d8fed029e0284006814d22f2007479684c11fe6055c8df8e8a801b036c7f6800d1e5a053c05091c11d16055c15b400d81da036c7f68ef1029e02846cc91c1067203cc046808f01223e047f18fef1d1600cc006827081e7015c3a486c481db))) (q (ReplayFast.packedGroup 6 0x3f1206bc5ad0b9d030e8158fd7047a3a9205cc5f9017234a410340b98abe188c316862f0d5a1bbc2a08eed223622da058c695274502b633990d2815317c469340a1a372278a04cd30115c9025e5378d7c812b2c4c4b04093852e4a52047cf5710e23c5a026cf570dce191c5578f9c8087086c003403d88d602c201dc5470602029c1618dbe802b00ec00a8c34807729140ff80a5256230e201ad07123ee099200ac5f71876004c5bd8c391876029400a8c3d246249fc019c6011ef100560198c3916f630ec477801519a2184c5fb8f570bd61b9c9f68c3706060c5c33d91251e2e4cc200acc3b014a45c433d8c370bd60052019cb7b1876029430b8f79187a00cc8b8867b0c5230da019cf79187a1a3c61c8abd19a219cc2f586e7186e19ec859869b08d2215442f892b22521ee41808be1056607e41324015986a50a4522400f8be22ca2006cf2b1e6608f472d4007800e3fb41d28014800f00cc7f980150722003c796804d1d1600d40038fef001a125407383ab1fe100ce00a8391009a3a2c0038fef001a0ea41d18ff11fda0384a36871d0fc60b8200ac04d1d16001c7f78089001e3cb400680151fda00ec7fa8423007a0e5c1ca8ff31fe213047aa80fb037200cc321900701be3f9a01ec03b1fea00547f6800f1e5a0134745800d1b32366c01e80f321b61c64a368fbf14aa3fc406f80991de100f600a8fed000e3fbc0078f2d001a02847f98fe9092a264401e83e503ae0f9c3a78ff0807b003400780151e5a3fb47f98495009a001c7f7803b1fea0cbc745803506ae1efc3e287bb0e3a0a6452a814d1f0100ee00a8fed009a3a2c0078f2d001a132425d84c302fe3fcc2588495072e264200ac00f1e5a0134745805b000e3fbc00680a104423fdc212803b1fe2038400a84bb09823fd47aa80f301f606e43a191c91ad229cc901826f04ee3f8c7f382ab04b239447784015807a005401d8ff1000e3fbc19c804d1d1600347f9839900863fd42bf8bb313264414076404380763fc40268e8b1fe60e6401e8339000e3fbc007800d0992130c0bf898f280e03b201ec04d1d1600ec7f880e1000e3fbc1108ff7084a003c7968035001a02841f2803d1fe60e64038871d0fc62e9c2238fe70afe3fd40e184c9086e05fc67c80da807b01347458ff1000e3fbc0078f2d001a028425d84c11fea3d5407d81b91ad209bc13b8fe728a20aaa00ac03b007a0054778403d801e15ec0038fef04423fdc2128f2d1b32366c39c81930b1a3e043a88ff480770134050803b007a1d3a01dcd9b1b32028401d8ef10856003c1f280431eaa13040478d37009a0252021cd9b1b32028401d8ef1000e3fbc1108ff7084a0134745809300863fd2049c04d1d1603640078f2d006a00340dc86d880771034029803a809b035c1d9800f1e5a3fb40038fef009a3fc41f380931fe612541c98097164a2eba04bc093001e3fa2049c0a1015101368a2804c811f42847708d1e809b001c1d680a11b32366c02681d70e9e151c8c28416809b0eb405c404788761b6c8064043801a02846cc8d9b007e10342058de300663bc406c8f25032a3e0201fc58b28d100ee3a7892f1f6100ce3218639007d001e01d80431de2001c2148405077e17a2003cff1000e3fb401d800d00661c4ca368e8b02f6011a019c03b236e00ca023c0c3008700ec02180470029010e74580d9002a003c79680071fda010c01d886d09760f947fa8107012d011e0bd83c0800f00ec00381091de100ee007808f1de2013402380931fda101c1d3803a812701340728f8101263fd40078f2d01fa023c7788ff3001a36ec39b91b714561c847aa404d81263fd40478ef1078e36646cd8e8b009a042c06f8ff101331cbc7f34093811e3bc405680a7001e3cb47f9808f1de202b42038fed092a010c2028ff107260f940728f8101fa00346dd873f0f8a0d6c2db820b001e023c77880ad080e4eb47f68f2d01ca3e0407e83e5080a3fc46cc8d9b0e721634052800d1fe636ec1f0871928da3a2c0218393092a1cfc3e2835706620d6c39b80990a920f1c7e085bb211a0ecc0c3809303623d52056c10d1fda0edc219800f1e5a03947c080fd011e3bc47f9800d1b32366c6dd87370132069c3d586d30692141c0c380ad036206cc19b8f551fd63a2c16d8cce821b023c0038ef082173a2c070804c81cb0534047c3c7011e04347fa800f002a13240bf834c811f3fcc0078f2d001a035c7f68495002a0eb404780931eaa03947c0810b0ea5039625b83410862437c0898dc70999035e0508d4a8127058c05c408f801e3cb47f98d990142023c2018fed092a0d0421890df0ffe024c23e80d701ca3702086ce8b01b20132072c00f1e5a3fcc7f68495214221f42f889af25ea004c5e4839702c63a2a06bc507001e3cb400684c90a363d547c081b10e75023e21890e708ce2ae4401404d9fe63fbc0078f2d1d1600d4006804d04fa3fc2026cff31d16013404780a10579023e0078f2d006a00341f2840508063bc47f68397011d0136745803d0af63fcc0078f2d006a00347f68397092a139201ece8b007a3f0400686430c723f9c7cf8ff701be09dc7b787f2807b0ed400780a100b2173422a845d007a0ddc6bb8e0120ea17a4257403d8816119c29e837680770cec8c090e6806712ec0798ff4802b3fc406e800f1e5a00ec006810d1fe6) (q (ReplayFast.packedGroup 6 0x173c10483010d5a42644388d8d031a191c9e0809d27fd0d5e60182688047006c2fc8025004e008a1a4c6431f0d04be09783e88683345468b86c686773bac85443378bda1bda029c37d00a609b20bec07f00fa031c0be43338d061ebc2ec4317814a4aba186d2db19810bde65382db809213ea16cd1f503050b0e6a78db6856f0314155c5671dd90a9e37485690ae50a666c080d50dbe0a243234297a17a3a7a146c6a90ac634a431c86d684fb1b940628f0d054e18bc32385870bfa51a2138d3d5061240dc11b881484bf0ef47af8fe884970d4c5b34243859e193a114c2b5022e4ecc761406f8a8201ba0c6c98d10e2063210bc67306021b9c2c440dd81ba150444185b70be2258c1058b1317b613c44b492db0cfe328c45789630b6e1ffc6a88d3d1c9e257405f84b512b2256c23588f481bb085c29e85b70efa13f429e86ed08ba11e441d80dd0a9243fc41f9450842f1bb433885b7060247142c48541042e117405390890d320c3431f42178b6e06cc4cf837725b632c2108c1ff057208341258790836706cc4cc41dda1262c14359829b03f21e9c469826483ab17dc07641b3836603b45268018836717dc0d941b583fe00620d9c99b036606d415280ed133a184491841b5933617ac4cb867b22e2184c4ab8493131d06ce0d98017040e02946b289568367266c0768765003106be30a8531079d03de26f84d9002900660ea801901ee25440c381af128214c429689471d8e25120d7c0f712a206d400c40f78032075429381af129207740d989410be225344a58211128e14a44a280f71279084630c84fd08ba20ec10b8549264106ce00c86eb03ba07540d785310a5a251c4a286af11c643fc08b80950365077600c81d5014a1bb44a18533128219c429589450d5e424449c401983aa1ac40d78949129e0844267801912a219e488e8855103620bc0ee89430a6625044a692cb0dfa02520eec211099e253c00c8951223a2154417881b0cf2075435881af129213a409092cb012a2534a1086fd128100664a781d50d6206bc4a486ad030e19d496581f9012a077423b86e3128e14c43468019128108464a781d50d6206bc4a4894d0b3e4b2c0fc80950422254433c87b110862154429834b105e08a46e58b16845307543589132842306bc4a481d50d62253c9658095129a061c38281dd830e1ab40ea89450a5214b4180894712821ba46ec418783aa250c052852b030d07560d7894910fe07544a0861503ba133c1148211129e283c2a0806f24622542114c1af129207544a086150422253c91889511aca025434e42118bfa06bc4a481d5128204841a8821083bb06bc0ea81dd0bfa21740ea8941035e25240ee85fd024218541eb894284234c9c4a641dd929e07540d789491282185490c8951160a025435686e721fe250c58b864a83670ae477581af129218542e2890706a206ca0eac93d03aa253c49c836703aa253c0d789491272029c180854703ba045c9fc81ad1286283c0c08495264e088c937821e83bb06bc4a481dd219507a6183840083ab06d40d7894903aa0776308894c83ab254449e81bf860e0cf20dac7ad127106ce4a585f5024106c62a0911a835f005c2fb81af03621a447b081208363253c146869e835f253c2af81f9141e17ac4a5867b1bdd061e371894482ff1abc22f40c985d2032201fc0f5007d05d6295872c82e314e453e4067868210c498788508097012c03341638c4a21ba0aec36b06e9055e2498868829b0c0428441439a261b8209cc3910e6904d602c8210824b13540b4835524f104860908135127d048650881250242041c27c82e91a6204e209aca110242041c44c81350f0604e209aca11024228a409a8139860e28ca09aca11024a041c34388990d5a1b94152878b144e15149a884eb1369049650889fd060a04860838121127e28448828a270bee17c40768a2d123e289420089e68243041c0928a270a8a13ac23a84af022e0482092c11d02434f145084113823a2fd2086c31b0d5e1ae442d410b8d7a1ad40924107821a07e40838a25145e184c518810b160904360838a25145e184c518855f054a03b4519859f0cf21ec4421885510a60d2c89982d682171a740768531002e28a2084c01701d9041e0838a29021228cc00b82a4821328c44f3849301da029c33c8107145221f41a58843145d041e2bd8a310212041c2f58a2d0cf60a3434d41078a8628a444c82a51466004c08384cf09c224fc34a847525ea2bcc05b81470a920ab4114925905cd041e0838a10821328c45088a29144e134c083c36713cd03f630886fc81e700dc75c845081db2d7c0768be7060e2a842008b5b093d03b65f38b5f060e03b45f2867918e649fc89281f904860a6c7228aa081db2a845f38b5f060e10041808bb524d22f3a073d42f168100f63f487f700790396309883281c311d454340dda01e01fc59b8af481b707fc52b40bd83fe253a05cd2510bbe47c200bc0b90bee17e42e680170a7e21f40d28f8e802f150400b86390bee34a431140178bee188c00b86730602152a00bc0b90dde005c32385f9228e474a00bc0b90dde15ec2e685f91b0e35ec31d85eb0caa098400b909904be411c3cf877b0dbe451c86f40178d5e04e48c892c3196232f43958cab1932329c9b483f9002e02f404380dd00be441a05cc5f7017103667489009047a) (ReplayFast.packedGroup 6 0x24440a588fc82e70c04934806323aa1bac87f80a5014e06447d5817311be219430a85f7120506460428089010e232c47f801521ea0bf2031c19d00c505262a0814900c7018c3ab417fa4e64a6489c40638112020c04386af23aa018c670817f19d9018e8ea917b0d5e029c37d930b04a6018c06987aa8293020c043814923aa44648ac4149a81a075c4408149115615043bb417fa53205fa0c7c017124505ce04280890ff63daa0aec089010a052e3fd8e22829304747dc412d815e2b5a093c309067904068368a4081f30d2c1aa8767157503be9ee857d1025023633a8505135e37da02cc059060211d42a2808d01de46b40d680a702020ce414240ef824e0c0402c8545220a4374077811700ce3594012867505e6004c07c831b0686410c74c83991bc64102093cd65004a0c6c093412985620e3a093c4a909ce0164882808d08ea4374077811700ce3594012867505e6004c1a1903d1d3203e41ca904101ea1d3c21584bf09760ac498d905a81f32d945f987b7161d03be03391051aca0094179801306861612033cd6500b2009423a867504f2199c18d806700c50236077910500b2009404682a91de60bac462864121fd02360778199060209b40968127011a02dc0178269004a3ac407c86eb00b215147c7836481f343fc0bf806281df03bc2a291051dc20c0408080f9014e06f43f592231e4504062a293db00b20c047c740f98a8a441423a91ad1dc20164180837b050a4cec0de848481770c044c6923a816f4a4c13640598602016410a85fd016e1d9c1b584e9004a11d4a038d65022e004c5cf8b490f6e323205bc5fd09d21e6c23a80ad016e501c08b84ad01f102de274900b0ece1e6c0c880ba815b009400940799146010c4614059804a1ab43cd86af0d6e47f49ae806309220e1c7274025816e02b4012910500f21e6c3b3835d02021abc8518063070e1a548a7941d00b2052489e83488203009433a815d00f21d9c34a84751b4501e60ae80790201012e356804b118901e62a280790cea1a54012847503d6057499d820e80f31adc3579105004a11d41c5838d21ca01e42598235033e3d4203cc475004a1adc99d815d06020dec03c84150c863bd203cc475004a1adc99d815d06f6468c35790e500121ab488282bb00f23d3c094860b098208d46508cf1193a231466280fb01120b340dc84231ea2329c67e825d081a3a3c65691bd0f0d04a623a8663220a02dc34a8bdf099a052437f834880f311d4273856512de0a241478f22804b44140ae80b70d2a11d433a8129004a359403c4025804a022c4b88f310cdd01e609480790ece0d7423a836d02e6049c05686950cea00bc0a58e5d0e1a0bd45dc88c4829711d403c836d0ece0d740b98127005e13a43cd86950cea052c7ed88c1070a4adc0c781f51b1a39120a5c0ad016e1a54a0e80790f361d9c96c847506da0d740b98127005e02b405b86950cea052c0c781f50d2a4e8c8c68e44831f0d240318d3b031d05ce274916a82530e1c03cc079015a0c0423a81290d6e12cc0b9826d1aaa417a0b9d00f20bd04a609480b708ea19d476d830100f205740b9859504ca073c142c7112359073e18086411bb105ce1808e7b025202dc7b285dd08ea19d444b81731dca073c142930b0d2a0b9c0a591c6839f0c04051826c82e71a540a4930b05cd04a60ae8101815a17fa03cc12d060239ec34a84750cea01e408081290e1a4a9a094c101016e01e47b2815d08ea19d409490d50b6904a609480b700f23d9489f8101060219d42d98dd3094e1a9c3634101816e01e434a867502e501e6094830100f2073c25a82bb194632c4650804500ba0a74016832d0f9606648ea891310ce04043a186f503be0784653920f19550a7635786ad0d6a0d5c14e824700c63d3c0238cfd0f510a7665088c50d5e1a5468c8cc521ca06e4031829d19fa32b21abcca1118a1abc15d85d121ca018c1669249194e33f448981df195a09cc42041cf860239ec0ae80b708ea12a444883390a9210dc7ef837b06ae1ab43578a75234620fc132828f1e9e073c4b7435790923d921a4c6af21ca23148d2806282530c040968079015a0bd40a483011cf6057405680b708ea19d446281290bfd05767b0854506023e3c056c4eb26d60d241b7836306d602b435a86af1a1617b49ae8063059e44d2056c34926d613ac05b830108ea3d9405685cb1cf605721a4c54509d64dac13c86af0692029c872838886930e9422442af856a1e3c865881f08e509e61808545115d0916011877a84130ab434a8301031a1544154827881f3316486540b7855a02dc10484eb09da13a4484830101f2028c3e580552361082623a8b0881c30ab4157897e816f02dc33390fe816f199c1808215060202dc23886d4816f1af41568027016e0384157830104120d240cf8245019e052c0e08c0305ba25fc37943498d7a2232122c1db0b1e03141ab42098d7a0ab4180820881c30abc156830108e2038401742098f96067c44640e18d7a0ab401380b701c24f6c17a40e1855a009c35e80e1055e199c104835f048a12a422442098d7a0ab401380b726a20bd20f9c615093d03be19c916280f3403c07780788047008c0c685eb131a1b9c2fc868f0d5a19cc095838f005a00842d681730b9e0824180835903e60d221acc6e7004617ac2fc898d071e00b4010812b0b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x2414602801318be3d5c3099171019e3f52070c0bd022207e42af8c0518a64d5462f861322e219ec070411185661e4c42f80bd0d3619ec2fc80e1870e317205ec111042650a405e8d65014a45c490680e1027504460f8869b10aa44a415981f90026084c05e868f1eae23b415540f981f20a943cd8707002604440528ac91576134c90693e9159504467ab868f08b2151c20a8f130ace0adc06a40f98bf2124c54e40e189a6359452140cf89d22f1205ecacf155a02f407c8994817b167c2988f630276297a044c85f25dd021e04380bd18dd021e569808718c602242fc8bd4810f07b404392451866009459c40898112296405e8c6f0d3e215489480cf20da318a067c0bd0722081a065c21b210e07fc12040bd8bee318c52c81ff0bee318c159878f103e42c463640b5823a02cc3a68158816704740b04089811202d463784d7016502d604485f718c6021c059d105186502261c889c52672138c26f8c3318de316c78c82eb004a2b4a043ca59010e07fc6378765275627140eb943118b5021e2fe8bd506a62964836878f103e17c47028c68810b0b4c6754083802e24ea040cd251936055467f406f814a2c12028c615160900464c589dd00de275402889c3010227342948967079a0042040c96706020144377854108ae02044d4845d014e514482e856705f62782040c9dd00de27542cf861112ce01444e18f11103a01640b489b680df259c0378493135101be02889c3002e2734294896713ba184c1e5884f10ca1ff41808df9136e11ac0ba89890bd6008c10c8ffb12f501464b3805113c201bc10b89d480df01444f086e3139a01bc4d485310c2a02f4582406f80a227840378d6512cd01be4ee805113c21b8c05286110d661e4c3d38b05056a07e44b3803b822e00ea028c30712ce014420089a880a31b2402886150ef62752028c96700c614cc0288675136d018e183849e80a314c44e68301100500f601e80cb10223cd2008c9a913aa27740288011136d014602c8966802302f445240038292000c037805100c5000e001808100de23940318013123222c4406801080df000c0318e29106249b440e869f1ea6133c1a5806f1eea020a037c063000638a4418881d1ea60d2c93687b1106a1ff40408085011201bc25a8ebb02b9020600180630026021404480811c5220c441a926d103a1ff43d8869b0d3e3d4c267834b216e020c03788fd1c46136c0f88323111d020e0448087014a486a040c063010222c448c808302921a7a041c0630026134c008408180c63f2c42a80518f6201bc49a4011804a23da001c01100061dec49040118006018c008883124da1ec434d89270cf605ca008c063000600441fe80510296249a028c0630d2e2a62008c089010e1694307860d124e184c45c849311d5000e0a4806300261a6c34f867b07fa01bc00184cf0d2e0e1c1e882ff13b24a8a001c06300261a6c33d83fd00a2000c30d80811b9e018c009869b0cf60aec0448087002207148728f5d01663f92008c0850112021c008408180c6004c34d867b07fa1a3c0428089010e033c18a822b137200468728f908007018c009868f241e000c00880cf062a26e2008c1c5241e094c601802926fe0b9a001d20f00a2018c009869b0cf60aec040824f21ca004400180b5010a022428c8f7b1f0a09641138f970ec608dc3ad408180c6004c34d867b07fa0aec0428089062a18cc70f90e51f0a02cc2648f4680a3018c009868f00a202040f3920f04a24654985825d019e26e4872851881031b9c031869b0cf60ff435680850112020c04382e50102356476f8f9104c6451c986408180c61a6c33d83fd05ca1ab404480871daa0444015848121ca0e1c6de90d680a301bc03180130d3619ec1fe869f0d5a1a5c35e86c10d1646540288ed528c215141c385ab110d0146360806300261a6c33d83fd0d1e1ab404080850112020c0438edf1f22014420480e1162101be031869f099e020403741738bd60ff20aec9111c4623f20a5c7b102933f2c42a406380c622d40318f150f4620b40a488e70926248c71489308293018c0a48f15243e016447d853310ca18540c7414980c6246c45a8149121a1fec04280891c463dac47d8d65126d052629d806311a222d4180891b010a021c78a9101063a07e43d9832b11ce14c4756861510b2248a031c14900c5019e08e87b680c7052c0338063010a021c45c82fd063a45ba0a5c063114d019e0318067029625ac37286ad0ce21ce20a5c6e50d0a0f8a033c067270a052c28d81c914f5052e9c286e50ce24a740e38a7b032a1622033c0630dca1a140428089010e019c1f18f9080cf018c03386e50d5a19c40cd819d0d8d019e37286850112020c04383e31df9018e03180670112020c28c8ced0602065c457406780ce020c031808719c22c8c18093af21cd019e0ae8b2324ee4bc40b992dd02fe05749788b2300c6021404480831dce3ba477186cd00ce052a0b9cb2324e505760e18b2300c605749b486870112020c0438efd0a3244e401484370af21b942a8415d8f5a15e4219842d1e01018e03191d502ba14ec3ab415d82e61b9403191d5014e064487f80a5010a021c0e7815d0492237a0e7c085010e092446d419182e61b9403191d5010a02242fb89031e2a1e9487f87fd1c4623c20b9c30124d2018c8ea86eb21fe021404481730297) (q (ReplayFast.packedGroup 6 0xb245f780ed0c2223641808f8b004a15bc0538d8d04da055c0fc806e838b081c01782a4820f07fc08341c3835602ec62188f30f0506ae05d8c4303562c9c0528a470be230fc10d8abf0f5a2fe462086130b4a0ccc43241ab8176310c3728313157e26c400a81ab17f2070c1528e430c2631020e1c0bb0bfa310a0d5c0bb0f5a310a05dc013004602ea0cac4d7032902ee05d81a786023bdc0734149858e2e7208ac301285a357a073cf570602039a05dc0bb014a04b442a81152252008c4198ab51f422f6424184d3029206763089361056505264568ae1029234043148303065201320a4cadf216611ac3358aca822b04b442a80bb022a008c052883317b24eac4b0861112c904567ab80bb06024e0c073c18d131a21c415481488177004c096885501763d5c3468567002e0c0477b8eec81771b8c1ea8ed907d6221441940a39db21b8c6f0905d05bd02762d485a70ebe057203dd2110565014e98f8052805f1dec01780798046004a017c77b0dce124c2fb802f03f217e42f5821902460bbc00b80a5013a01e46118bef189a31ac159922b069e39fa03cc017014a0acc582878900f201ec30987952762008c58f409d98fe21ec60a407b96ea184c5d4402f892609140174079947e184c535402f8bee0bb400b85eb0bf201ec01780791eb23e24242407b9cba33ac11991f7181e4e7a03cc02f0abe17e42fb85eb002e01e400380e700f6228c180820704da1b9c31d8d03017501ee0038219043601ec5878b1f08820a5a03cc5f90bee0c040d38f8e805f17e40e185eb0bee157c10c82050462173c2d682ed00f2197400b8301040e02747c780a30dce06740d5802f022a360436e94690aea0a620e1c20519a9052e14892c10c69048e6b280d6817f02fc5c181c716fe2854977885522520acc0fc855f03fe2df205fc5f716fa2e0430880bf014a071c5bf8a15219a4afa068c873025902fe50a80bf1706005c5be81c721862dfa05fc1c3002e2df450a81c7017e40445bf8af7043607fc341859d118e07140659087170a01ac3b68797104e08fc87d93c304ee0c4430e814a817f17f496d8981142a2d64036801716fa071c33881ff002e1ffc0688365067202fa068c7ff0dde0e3c2cb8fbd01a603440918646817f02fc5558e84838f17ac5be81c90be22e0c09688552252071c15941c9802617c45c141c783fe28520e2c59d0d06421c3cb882721f64edc9e141c38bfa2d620d2c0a5277a00520cdc6e700460b2a06bc023002617dc45b819b034a0d8c06b41a58bd617e44c6838e833711d434686ad0ce607ac6ee819b26ee46b20cdc0550d5a4d8a0cbd1570259065626e8014825b065409686ef0d3e133c34d86770d2e065c0cd853f08ba20ec13f81cd1a5e0c7c2b08de10c5608ac8da86472746439467e8659034a087a0cdc19b038606543d88197025a005c34f8ebb015e30340e28bbd17e23b3480a41c589ae30046278537264d070e0ca812d002e1a7c3d880ed09c6075c4eb419b8be6065e0ca812d002e1bbc34d867b0c921a7c3d88c87192218440cb8391033614d405e8fbb096a0d1c1a58c210a5a39c20cdc1d70259065e34d867b0d3e1ec45f684d7189600945754195825a005c34f84cf0d3619ec33b86490ace1b8ca0883690ac6179c27982a510763df427188d7117e3074738412d825a0654012869f0d3619ec3d88add09ba2aa42f98aea832b1a7c34d867b0f621a5c9cd85f318f904b634f869b0cf6008c09680a5032a005426b82a50be631c463c8b1d14b5065605280230d3e1a6c33d87b10d2e134c26e90150be64bac5248b1d188d04b6011869f099e11d4012812d09ba1384152879b220a1d9ca0389590696045c40082ae825b0094011869b0cf604b456a404b8cce012c6bf400380061d820c8c0030505063e0018804830f000c2c0417f80061bc20b9c0030de905a6001874482c3000c40b415d80061c020acc0030df1053600187868297000c1514111822207fc0904111829602bc088414b98e6053c2db82a5179625f408e925c822316dc15288730d2500d68f98034817302e4088814b0d52053473b895c829b1aa436480b913da4f7c2db820b017a01b480f8e8082971b2405c814b13da4f7c2db820b017a0e4469882e912ba01b41258e8704be2aea0a5c6c9017a133c69882e912ba137c1468ac8822302e44f681110b3a29dc84386830436209c2ec41118be202e456640e1845a3dda05cc7ad01720a3408840b981721ab42db898d06023bdc457827d25060382094c98d0d5a04a2070c6c9060235944c6814b10e203820a5c5b71dee1b9434282991b1a05260a6809d0a2102e636480bd1aca04ec0a480b901c105262b1863925e104ee1c8814901ea04ea0a4c685051a140a05cc391017104ee233946924b502e64c680b91a3d044669886c90b6e40844c684f909e2038469886e50d5a19c41808ef7041207ba070c0870d0a0f4c05284cf0dca038400a8b790b0644a407cd06d1485038605e80e106a60294043868507a6133c9de40e1810e1a141e989730be21aa400789bf0086061a05cc6850ce21ab478c8e3f09e2158c69482cf01720b52067d3df049502f604380bd019e0a942fe85f318d6318410c8a570c2236b2067c5f916a22f4a05ec0f9017a0a945d8855f002e07e45e68531160a184c5e840bd817a03840f8801708c6) (ReplayFast.packedGroup 6 0x19c4049407580ea014c2c5805b0446326c0568085197619cc3388675032a21ac049cfa9009e029c046c0770ce61b0c404404f80ee1b0c0279240810b016c33986750446042464d407580b602b403b86bb0c8e330c1c982211975016e02d8075198d016e02986730cea10dc02d80751c2e0ddc8b38339213613241f28cf30a1a4c7c6a48d2501ea1dd203ac4bb00a5016e029807700b612ec6ef405b815a0e54042805300ee1b0433986c30cea01d4551845d0976016c04687ff080a473c2e885e519e636a408780931b15023602980ad072a021403a84bb0992352431c8e3b04ee11841f280df0ce619c4712832f0bfe109402984370ba217943ea8da90c0e48146e288dd1c11021602984bb1c5d01d601f805280b7023c0a24053822a044404b80ed015a023404280750ce619d4029857b08ba11941bb805b072e194432c86710cae1334a21822302ca3474121810322f21da49d1405b8c72037c02d86510cae38ec13b8427099a05941218e0903761b343a0816880a7045403a808501da04440298639011a025c21581210ce619c480b4121815a194433886750cae0e3c26685d102420e5c4d7822302be3472090c0df00b619c471d81911c120b3c1764053822a0444076807500ee1b0433986c30cea0ddc206909d06720f94551850d263e014c07a816f024233cc6c8826f0e8d045608880ed015a01d403b86730d8619d46ef812f06ee0ce422e805302410446076808d039201d207ac5e503a1025e076808d00ea03d46a68097098238da04bc0ed015a021403a86730cea0e5c70d8377081a10ac69b920907ca117467b81d1012d03d632886570262072426640ed875601d2046c075010a0234076409781ee0afa046c08d08b2118c07a82bc811b19cc3388675015a0444046845d0b260ddc04b8df682231b0436186bb02b6059c0c4834081db194432b84cd00ea0ea40428dfb00ee19c433a8d391b9a06e431c8dff04ee109c076814f23c903b602d80771b9a037c0b0871302d2436c36086c30d761fcc8c181871afa0d040888006812f0e5c6f640858ca2195c04284cd00ea32cc1d481c8810b01d43388675010a025c6638593077e141204bc0770d8619c433a82231936040c9df818304da337409c846301590216659816b02be4e3203ac085012e327c03a84c1198d021604b807500ee1aec323863701da050c0a3811500ee19c405683af074a377c71b8df71c2e107c178808500720b3c6d48e09037609d411d818e828701dc35d8647012e03b403a8143028f1304717414380ee1aec323809701da051c03a8143015a13dc0a2414380ee1aec323809701da01d408ac3950442130470b40ed8ca2195c6a290e1015a08841ca8d3e81c701dc6ed8caf04ae375a04bc13100ee1aec32386730ca219c432b90e10bbe17fa044c077143101d63288657099e01d409884cc80eb01dc04480750c6e038c65740899a8a02241118d20811302240af8df2811319c413540758ce201d46a68dfb02ca0bd203ac6bb0d82133c2cc86730ce219d42bf8015022a1f7c90b809701da0e6405685f300ea053c0a184db0c2a510c60a81db074a4caa03ac3990cea005405286730ce201d49d4946d1f7e0ae4108879318ea022497540978d761b0426785990afe19c433a80a50ce6388404b41158afe107c3398675089a112c1c8839907260f94a1d4097812e03b664f8cb302ca194a04bc6750d761b0426785990afe0054338841f073211343ef921703aa053c26d866905ea03b404b891d00ee194435d87eb1b1e154408a41d58cea02947df90ca83a307440ea8ca5047635ca0eac23d0615074603b8caf1af208e46ca41cf847a467a0e4c6710cea164c86041b380ee35e406f867124aa01c46b9814f02aa35f417882d31a5504be03b8caf072e3752002cd09021e0012090c0ad0cea0654a2c4037806e32ec0228ca4806f00e401b8d82822301540e840978ce619c4105809680ef044403b8b5d0ce20bb43398675041635f45378439014202ec1908099061237a2088c6510cb219c40888289050e4e8a088c07721dd042602b8d5a81db00a400f8675025d02b608480ad02222d82056c109015a17dc15280ed024241b489487b320f217c45f6403d8a9a00f2088c5f10159042608881b30212174405683010bee03b409081c9053e0f3c5ad81cd8a8e0bea0e4c0ad0bee03b409081110cfe04240ff8b1d0bae2d8a088c0ad03aa04445f881090c22212c40f92bf024106ce05685f7022204240768a8502422aa433f80ad079e07fc43a852502ae29c40e481b30bad07260ff903b155106ce30b80ad0dd60a6c32391ab087a2a7c18381b3214a0d120d9c0ad062606cc08e8ec51be22a6a0abc67f04360c241f7411196a202b2084c0ad0bee03b409086b11b59041e29993d8815b041c0568111021102b605680ed02ae004c08340ad820e004c096926d039a02b44228559038f072400940ad8b6e071c05280ad020d07360838013025a21542db8b5b1066029405786ab176d07260968855225208a20e3c2a5020e2aa46f38a84822304440eb81b2838b179c05d4107820e00bc5534107854a2a9c5b28717020e10045dd4107854a1c5c5b280ed154e041c5e9852d03e5055e0118206820f2a9c0ab8bbb0d5e14ec1808f8f038a03b430a8107160907165dd8a390a6208545ee4157838a))) (q (ReplayFast.packedGroup 6 0x2e4043803106120aec01c85470be2301a023c055001e02e4043803106120aec01cc757063617f416d872a8063015401885530062075c0078a0303fe00e458a849b00a100e602a800f0172021c183840114ed003e018910500ea00c402a84f90072314c6158047001e0c2436482bb00aa294c56583010bfa17c40568c5d006a134410d831b1ff900e60eb8030801f011c15d8055010e17dc007940b18a5003e0438055006217dc05e8047159601542fb8c2b14a60e4415d87ad180a04ec1bb800f0be20d3c220855d200100c602d806300ce01cc02c8077006200e4599403180e60164018805b03fe41aa018c03100b6044c521408586123362040c4df015901ce0318acb0062015403984cf09ea13ac05680cf157501ce0338ac900c600c402a8acb0bfa02b49ef820b13da137c03692db1d0d019e03180670062015456585410bfa02b49ef820b13da01b427892db1d0e136455d9341159d019e03880ad0062019c01c8055060215042788059115e0c3426c8c2f149a290a033c62700a9018e02d86c900aa16dc01c80630dda019c0d884930bf60432033c0310b6e00e402d8a7700e6019c55d407380aa17ec19b40638b6e00e402d805500c629dc03993e10f6d018e2db805b008e016403b40478072011c02a405b80aa17dc02a808701722b2c02a8087017200c44828063017a1eb460286131c86016a031c055010e02e403a8c5e80632574180803100c607344d0406392ba0f944e0805900c500c6018805480c7268402a80630063021c05c803080c726b4299861300c501de052830900ee02044d68345225220cc15a811b0566010444483090d02015481983ef064e153c11287b50f322a0c001846d106e16e42d389bd0bda26fa040c30900aa1edc193811d0f6644a42fb80f9185501de184801513761e34945407394ee2aec033895c807301542fb8039159601cc03b80591faa317c03b8c050c2606fa03bc3010a820bea039c055120a1e0c043403980e601d401c805514a61bac5658059062630ac05a89bc807300e402a40758bee0152039cac9005e314a038c5fd00a9016e3c18c5280ab016c02a808701763594091807080b701540098075010201cc02a812d10aa20bc40d867901fa01dc0a7807300aa04b442a881b1ea60d2c308859f10a619e48998de700b501de0398611010a015433c812d10aa20bc40d808101fa065c03b81d7268d021602a8de71305020654580779bce015203ac6c90c4601540968b91171101ce02a8de7171901c65678055002604b442a881b15963d4c1a5859f22521b2405d80bd1e962ab48b282b480b701544c180bf0fca2daa02ac05b18c2036c02a8c0b00b6318430a8b0500aa2b4402c940880b700bc568405580aa2e3c183840115a10156043870715a1014e1a980ac809f17dc5c440478bee2cca01cc5fd015900de0ff824a806317dc4de4005800a00c40238039006e133c00290dd07d1011e03b86bb181100de002804701e20f0c002807f02f200dc0024047806201dc35d8646806300c400281790ce20bd201cc63d000900de0bd8df6806318e40028031078a1dac010914c806337cc6fb800504420ecc6f683930159001600280530a9201dc33986c30d7619c433a80310be60eac3238617006e1cc472e8ca504ca29bc05d8084806f01dc35d80050756191c2f98053008e014c32886590f024d64018c005075600141c8805300ee1aec32386370be60ebc1d283830062385c6ef8e2f007200dc6c58089039e095c38d8e250e060a8402382471b8a156c0a5403780ee377c00285f307221aec0f281cb1b5100c60028077074a19cc361805b009e00c401b9295011a082a027c05b0446001403b83a5075e17cc31b86bb009e19cc36180710e2646dc039820b03ca01d4040808d00aa4a52046c0a7256d020603b80811a2234846b18d0880e7016c002838300ee1aec32386170be6014c2a486730d8619c40398047048e156c0a5826514de021684b809880e7016c1118005074a013c02986c11a0e34ac0aa8da71aa63e4c0cc841880e300141c880770ce619d4038814f02aa020469a82d9039e06ca02dc0770d76191c00283a5075e17cc31b804f00a610dc1c886730d8619c433a805b0e62397414a8085006e09943ef8635242e02ec53781b280b7088c03b80050c6e0e44339867500b61f7c90b808d00e201cc0a7808105b20742046c08d006d02160028077074a17cc35d864700a610dc1c886730d8619c433a87311cba0a540b682651efe520405d8a6f1b12288c6c1405b80ee001431b839100b6023403a8085000a0e4403b8ddb05c2375a03ac005072201dc03a408d844601dc33986c3006200e494a819f1a3902160e58da105c2369202dc0770c6e00dc0e8808501c6016c002839103a201cc38d87030e2646848db8d411b0a36840aa8da701e632d48ee8d67057636f47588e02810b00141c88077006e01d66ea81cb1b3d016e002839100ee18dc0e880730e3a1f8c07182e103963692027c4c900a5001602d80ad00ea0014027858b00a5013e03b86bb009d001602d80ad00ea01dc35d8005009f191c110947a800b016c33a8671015a01d41118673072e00141bb82bd1a3a03ac7d4804f0119001602d80ad00ea133c33a8053085a088c1cb8077010a3474688840d213634dc90485d1000a05ba042c05b0cea) (q (ReplayFast.packedGroup 6 0x3c072802b012e14ec18081fd05f60432043c089001d020e06780e30056025c0728307080203b4299849e8093038c024802b012e14ac0728307067a0392024c02b012e141c04180df01c614ac024810b021a00f4915845921ca5142041c0cf01c614ac01580e5012e06fc015809701ca0c1c20080828027004c04340838026020a008c0130021045600982188227004c53741118026180a087c01326910436009893a8217004c6d84109802621aa081c0131b650406009834281fb004c62c40f9802623a207ac013123903ce0098bfe81e3004c58f40ef80262ada076c013184503ae0098b7481cb004c5d440e38026313206fc01318fd036e0098ac481ab004c56d40d180262a52067c01315d902f60098af08177004c45b40b180263142057c013150102a60098a3e813f004c4fb409780263252049c013144101e60098a0c80931dec015c013126600ac0738aec8057004c24c802b005e2bb2015c01300562ea457687071276127a015c01315da004c0248ba918fe00ac2988b5303ee308a033c54700cd01260e981d9002624cca2f40338d5a016a015c013006631fc0158529015100ce009893307a900ae0098c7f0056004c499803301ce00ee00980231b6100ce009849f15d900ae2938529001e36748f540298f3617fa00ec029003a00ac2d7401380f21dec009812d10aa0c748948079012600ec0248079002600cc04b828b1bce052204bc04900f2003c096885320f6215418e926d10663c4404b8b6f015e306a049c049025a217c3dc809315c900ce024807900661abc02d8ae5002604b442f87b9012741e40248a8e806701e4024803318ee379c5c940338026033c009812d10a641ec42a8079009200cc049809e8067004c019830100f21a5c0538dbf0f96483c5ab82ad0161027e04f8b9d01ca2dba04fc12d10aa01244198de70515024e0248092806701e404f80a5002604b442a80331065027e009812d10aa44a403d885320f601e404f879b015a137405d40339f4204b442a831d00922b94570803320c902ee024807901762e8421c8c72817701249ee8ae4813f012455a8833012714c499e80ef16dd01e605d8013025a2154894809300f235940e2807a812702ec6b28093013e3e8405e801301761e6c096885f0f721a5c19383031d55027e05d80bd00263d5c373812d10aa20bc936868f009238d4419800f122a11dc0c5817101960dc406a835f0daa027c7c18bc3078e166c57086090c2e0b0c02640bd802604b442a8049156a20cc2988ab08127035c05d40498092016404940498026033c04983010d2e02f402d81d705ea2314687804921d209b205ec0bb014a02f406892312852293c4ff8a4081a302f40968855225202ec06886150201034609680bd0b6e50cc5c88952819f07e406840bd838e024a05cc51d001d02bea1388130302152428591c3001d024e05c8013025a214c04980af017a033c3088b9115dd033e05780b9012620cc009812d10a602f4894881b1bce0ad45778ac7092e3d4a05ec631152e2a4c05f88330cf21ef2057c0af012602e440d80cf01b6178405e40cf812602bc009812d24da02e406d80cf001e38d43558ad681b716dc3088fa11bce2bba067c81b017a0d2c67a912b1d79024e009812d24da02e440d80bb0a8a024c73e800f019e3afc45440cf8116009c950834b1ea622ca049c013012602e4894819d017602bc40d80bd06964cac0c640cb8a8a019c23b8ebd031606a438440bd9ea64d7a049c013025a49b405c91290b6e1a5c55a80bd19523c440078093056902f62db8ab5017602bc3558ab2817321540968012816b0aec45e8b76812f003c096926d1e22065c7ea852b0eca28d2049c6e3022e2b6c05d8013025a3af442a834b10362b547a98ad8811b0d3c0564087973e025c0438c8d01262b8a043c09711f202d40078087067a14b40468c18810f025c47c808715c502a600783030dce156a04bc09715c602e400880b5001e31d474980a88173441462180b5001e11ac373868d017a31d405c8c19191224ec4af83fb211e4bfc0568549105a17cc36e86170fa502f649288ce81731c1c57140b595c62e7c357830100c61b9c646805b012502a602c8c42812f1ab402d8ae2812707a402c80a5127606fa046c40115c50226357805a810f1004041407789e20a34698403b85660ad40fc803a80eb135408e8b1a800b00140944073800a0ac2038c0050215019e002896c80c700142c4405b800a471202ac0052121013e0028738808f00146f14039800a1b1a01bc0050cdd00c68cb815c801f01542fb800f1712011c01880bf0072285a018c055001e2e2405c808700622be403880ad006e10f402381d7170e1bac187831b09a213e42f880a9142e30c47fe4047801e2e240078a17001e260c03880ad00da00c457c8055019617c45c54037801e2e2450b8047130600dc03880ad00da003c05f835309b20e7c3e3881b1ea62e32023c071015a003c50b805500622be401c80bf06a617c45c5859d043638141998818807300c40078af900aa413c2f884690a262e2a018c031006f003c02c8a8a806301540078a1700e202b40188983017e136401b804e8063154c02a400f807200c402a800f0172021c9ef8084807300e429380468073003c02a80b9010e00c409380390c2a011c2a38157146d00e6007861500aa) (ReplayFast.packedGroup 6 0x2e600886ed00aa4c04159878f103e006c52790c9120e014c2fa8a688163184453640af9482028c056c01b149d028e30a8106813f00442fb8a46810f17c400840639e320042024c54d00c5011e2a4854d00de1ffc05c40438bfa0042017c11d01664482015ce991f9a08f481140179cea0042009c6150025004600d80108027011ca3840118022004c052802b013d004e0158013002202940028301160a0774088802f014500460098087002600ac008879322521ecc359852b009a016c83c80050179004615a811d03ae0042009c0bf0086004c295804d00b60342009c04300561acc3c980170025010e01580a50d661e4c021801380260124159408781b600140588307005607a424f80f3014a14b4043409f960a008c089409784361dc2015c0430026184401540718036029202cc08d00f6469a01bce811e9a054479540258d020fba00dc0590036082c8828025006e0bcc00d800502020c6c04b8fcc80af00dc00d84b506963b8408b8105160e015c009838b056a0cec08a4057803600dc02c8102807f3db482b815521ba3a7a00dc105003600de27580250d0e00fa012c0250bee009400d85f9004b151401280ad115a02bc04f935100e200940568117006e1ab410583bd194617c405d4037813e00dc2fe86eb1bb21df201bc475015e027c9a88057035200dc424833f0bfa027c64b877c81772b8404c843915be0ad4183861919a61e2201bc695006d01c60648070806f00dc19c86d4815b02b404f80250b3a167c2f88ae6815b027c9a8834b015e045c0128005041a27945fa89f880e31dbc1d28070813f02bc0128117013e1d9c1a5802b0026044c969409fa20a02bc01282f50022044c1058f5f015a027a057d3db004a11d4259834b002600ac0878838815302a4828402980522332056c06d1d0102a682c850f1f45028e0ff8012812f01640894093873a02b2048c39b0159023e22180ac81170e54056406580ca02b2034c069015901ae03580ac80db01b4056408389b202b203dc4d1015901de2839138801f147c00740738a42003a037c53b001d018e23e800e809b1abc007404b8cb6012a021c0050c4500ee0e18c4480671ab4597400380ba000a014c5b7117d008e002877a8037081c002c063000a00a401185fd0bee00cc3738ab50a8e006c0478aa30ede4e0a00dc063004617dc0148ab50bfa006c373812b1f4d00a600280230bee006c01986e70d5a00a401d801521fe484403d878f103e2b544838ad6807700a401185fd0bee013401986e70d5a00ec3ab8d650a4e06ac18980ad0d0a0f3c00c80f71d9500ee01186e70bfa00ec00d812a8077008c01480330bee00ec9b581aa8077008c019803b03fe0f3c864841b014900ee011804d00523d5c2fe80ad0d0a1b9c35689eb112a1dbc00c84df1c863b2c4f48529275e023c0078477019641f41a589f5078e0ffc87792e88053008c2fb81a7009a00cc24380a500461a142fb86e7008600a43c58313012900a6019848700dd008e00d8033022a00140318023002616740148487014a01dc0028063007500a6039800500c6008c00d802901b501ce00280630046040c077800500c6008c00d81150066004c2ce8113120e4abc41185310f2601ea031c02f06023bdc0738004809b013400d81150dce1ab4031802f00aa359400980eb123e02fa031c0d1009b01cc6b286ad0dce01542fe80ad009a2aac1808063001e02fc23587570a4e006c019800501062eb458083131309020e3f687f1103e1e4c15981ff143a131c509404d80e6359405f86e70602018c00785fd0bee1ab43ab867d00aa02b40198b93009a13441a7844120de04ec749898680e717dc0398079951e10e47d0930280e7006c5484067943a2e6c5268ba2809b03ac2fb8b6e808f0d440564043a4222c12013c073071d001601385fd0d0a006c002403f88ea413c1e9402780361b9c01392d7101e3572013c03f0e0e009a01fc09f0036045402180ae804f006c08a8027015203c401f804385da010a01fc01b0501009e013802f00660354013802f01ae17e406d80ad00560fec007819b004f004c30a803f0226009c0ff807901260c1424f403f8026185400d93030229009e01986e70d5a43fc052401b8dce006c01386290c8d009e02385f3007e3dda00dc5f30c521b9c227898d003617ac2f88013008e00cc07e8d01015a0a6c18180e11b1a040c08990cf06a2020a00dc0ad008e00cc00d80270122030406684671cd2003c2f885eb01ea00ac07c801306f611043e740478dce1ab402a8d01009a0a2402386290dce019c82392df089e04f2026c0471a02038431480330dce1ab4323845308c217c42f58d93002600ac308859f009a376413480a500ef044c957404d8dce18a42f885eb01c2191c0268f171cd62a2405d404d8dce18a42f880e10c8e114c68084611b2600ac2f58013008e17cc026833504ce293404f404d8be23d5c68082ed052617ac180820b1f3e027a023cd0101c218a437386ad011617c48da8077009a191c78b840f080a011c149828f05da00ac1ed8301013d01de0458d011eee0a240748576806701dc00b801306d200ac05685b70dc634a42f3800f0c2e00cc04b81091da603ba04bcd290c5e1a344c682a70145022622080ac8107424c075404983fe024a015c0cf00b200ac04180490ef6042a024c0830092)))) (q (q (ReplayFast.packedGroup 6 0x2804057859d03ae07fc18b40098086002c30c85d10012007c0128017004627d4105806d196e2b82012c6190012498200fc6190012000c4b240098016186400180b9003e002400c802313a600444e581af134e009493d8054804b1cac02a40098016007c30c80b900121cac0118025143e29942ce8401019a016c87f8a3d00de29740928a4a804b002400580248013007c30c802700da0022013c307143d007e001807d00fe343c11a8f29003e031412982668013002c30c800301720034000861d0c3e174430b8027026613247ef8437003639bc94781b71cbe0d3408e8119001202540a6808f17f9009e00d8083060e02fa012c06d001a174400d8901002e3aa402d80ac802f000c0be40138c2a36b2005c6190046002c57080171525002e02180230c32004c0068025173a16740ff82b30f1e207c00585c0804b000c3648023004a274c0088828804b008c83581ff17ea045c08e847b1881004e1818043143e008c5328017080228f448f8013149614c402b8a5c802f4d8483540018cfe00042ce800d0176005c184801d150604c481983270a921ecc42384690999005e00080170a26186450f40178092000430c859d0cfe005c2ec882b0e1e0c3c16040178042167410d821d0086014c02f846d08de16dc3e8820102fe05643898779002e46ec0f1802509120ad43c4921f1f590096250811703f210e47618a12802f208441187cd0f260ad49458489002d0086358848d09160cec15a40178122391c049400b8036010c02980be80031864000821b002e008c5ce40018002008c50d40018c3e19fc184802100ba000400580ab058a242c3cc82030f6a1d743c28324804302ec184861d0c3e19fc00e825b1506174c10e8131206615240dc83270f661ed489488470f920ad4159846901fe010410184cd0eb2133c06491b702c205fc8c180690662024a00ec7990f6a0c9a00bc3090049000e0658002801b05dc0014009a1124fac02a400785d6000e0028063010e000c00b80390192008c00484c10976003400e8007018e02c403f88c4800f009c15d8073071e0084196807d1d36399c7518e5b008a01740dc80fb027e1d0c0b981df03c2001c72e8e90803b009c0258e8101620fca006c02703f20d9402580b1071d0026013801d004602e400180170072032400d83bb1d120ddc7068e83118a0f9474080090fd6013c8c390ef045e09347258e951f3e3a6413d8d908013005c00d802301920ddc7068ec28007005c0648009006e01b4032800d0052022c01180170072032426084bb0162426c039838f1ed2413479c832d06ca06e407d8fcf03f6000a006c037002e2a9400b80c900d601b403080270c8618e401180170072032400d82bb09761ffc2cb802d251e0d9405a800d01863e7c73980d90ad603ec0158141084e109482a40378012018400b80390192006c26084bb017a165c94780b90046006404c83650c86245c0238037009e121490840bd802e0324014808b017a12ec82680390036006404c804701a102f600b80c90072511484d40b5804e02f490782e31cda0b72058c02701a6273c0674027802e130401340a180de0332013c087004d012600d80be804f005c06480db00c6035c0028023004e026405a80c112ee02c400d80a505ae20cc7e788772422028421c9207008f012402340b18046001400b8377016212a400c831b13f610d2060c0230172231487f80cd06ee0b5c0d18f691d36231479c81510e7a013c78540b5804e036c06b80230172231400b820b06ca47d487f818505ae3a6c7b480b504c23c2c39e814f02a2060c79c40b58b2e02e4060402780c6008c0138365016903067de8646816b005c1c780392889009e03180db01ae03747cf86430052005c0608005118a009c24880b50b910376119823101a600b41c740b5816a21e206bc54707ca036c46280050172008c066820b01be349c06e904701ad037e06f8231005a165a06fc0050046082c05c80db0c860376003831b118a3e7c4fd90231f9a09cc6c8804f1e11036e80f801681af1ffc84d8410816b022405a88bd1641034606881a481ab001404c408d817e014c0468b6e81a3020c00a401181ba0042067c4bd002103363ab801081970ba400840c989ea0042060c6a1002102f6344801081771a1c00840b98dd60042058c4ff002102a6008804d0bee02a455f40af802217dc5938611165502a603787568147010c03d40818086020204ac01100521aa4759403f890e075c0524029802217f4014403989f20042014c0111cee004473a80110bee0254824801b007200a404385470ffe12ec01f8412812b004400d8df50d46025402a8a7e807f064c01f4095802200e409a8fd10bee0252039c38f00364a3a01fc0a900e500e600880a3015e04dc0d08043007e068c6fa86a3007102be008804300363c642609057015b020c0408014814737d40a780a300c6004496d87eb25f2243c0e085f50979028e0a786ff0d964b6c79e8f6d02a60f1482b4099815a004405780a314c214bc2fb85fd14ce01ec02980b106e6123c0268757013102be00880a314c2151c0378a4108d6010c03d88c90bee299a051c02314ce02e40518a4f220a02bc00c40a38176008c53380b90146290205cc0110bee299c05c80bb83ae006205cc0b10176006c527811d0172013429590ca8177298400d8319149d) (q (ReplayFast.packedGroup 5 0x10c02c4015801e00540028c76802b006c007803b0146006c007803b001a000c0098005003a2d2c672811700361a0c01d846b014a322c2d28f1d0fce3c1414587fd0a29003600d8019001e00140118021001a005401d8c7709aa00ac0174015803619fc0008025002a020412a80a8804b00040598877060e35c2006c0210046004c007801b003a016c021800d061a009401d8c4103d22cf45fc402180460014009800f13ae274c00e8b3d03d2268a00cc013001e008406a8023004e281c0018019004a0474016cce50039009e011889b1436000494293d310ee44a415a80410236007404e846b004d004e009800f004600145724013801e19fc0008013005a008c50d803105a2281a018c0030032047401891030da100c60118307143500b60118031005a000433f80372372175a01bc031001e004c0018307000219fc368887701662582018c02300f100b600780010436450c0118a8e80530c2404b40218036003c04f40138036003c0118abe801f006c00780bf002619fc0008021003600a40078013000219fc3648a350c2a00b497d801d0a5a25e48a0402d803602fc000867f0bad00a600d8013000219fc00780bf03d24bec2eb402183fe175a009c00f00260084002801b158d004e0078013005100ae021806c8053006c0028a4e8027006c00280131801008600d870701322934627400f817216dc01580050042045c08e8003005a25a4180891f1356151c0078055014e3b0c0d6804d23ea074c03b4021800a0084014802d149a2d52016c0010cfe00842ce9087005900ae01080430b3a014c10640218056006408e802500621ac40218053215220843f78020806300ac00c8043023a014c04184a0805700a4001804300a600fc9938a0a8053010c0298029000200ac341859d0062206c4238f5308d600744fa403180021a0c2ce802d904e1752015d087104e10ba014c0530b3a001404c81ff0fa1009e0008837281d0086029849d00421282012c0430105007e2a687f8803b0134050400f814e0c042a38ec3035a06f43f5944523ea02dc04d8e308013077c0184007810e0024000800714c6320c0008b9b0612003c0938601222a22ec17c82370f421e6412d400f84e20c241a285270a921a0418e94271f5a06042858605001e11a44234007800e053c0048001003e2874184801d1506096c19387b3063a058a00fc0010012007c3088ba3002e002200fc0010d9241b40ff878f0f12207c83d921f149a16fc57f85a322261dfc7d6401783fe0212004c0010012002e0438b44801300040438a09149a2d32000c0430c32000400480230036001c0058a0b168e014c59a400b964e) (ReplayFast.packedGroup 3 0x4f4c8a189f3023e046c1398877003a002423585a1108d006e00d8bfa803f006c623401980362b0200ac01b187d004e00d8a48801f006c625400b8002002a006c08700ce000600d80b9001e004c00080bf004600340018005130e2e8408e867f002a01545b78533003a016c5c980750086022200ac01b017e01345ce846b056a16946b7400d8ba2003c00980010046006457e821b008602e400d8301017e001400e8ba1006a14ac17b805b00aa2e4c5b7808d00f6022400f4001804600040eb800c8003003400180190026003c00a867f000200a400d80b9003a2c9c59d854d0d9e21dc3f487f702ea0f1c01980551632))) (q (ReplayFast.packedGroup 2 0x1e3c3c886b1103e1fbc24e864d13de170a004c11d01063392003c00300022744041811d005a000456f40038002000c64380d5149a3242001c003001a0004003800914c6002c81a93d3046e450a004c003000e003400481ff002e00840eb8070804300049588b4c8013000c0008a09113a1edc3409035250a) (q (ReplayFast.packedGroup 1 0x74000852d03d2006a001c0050002000c003800913b606d4008896300e2272400e805100f600f44d24009800e014c0008083023a002400e82b50942) (ReplayFast.packedGroup 0 0x218023010e00340008003000a003c00a80130032001c58e801e800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38369 : (runProg 6 (evenMask 217) (s38369,get4 s38369 0) p38369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h22 h26 h28 h29 h30 h64 h78 h80 h84 h90 h93 h96 h99 h107 h116 h117 h118 h120
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s38369 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3750,Z7607,(R u1 Z3 1)⟩,⟨(R u26 Z884 26),(R Z5092 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1950,Z5716,Z1950,Z1950⟩,⟨Z2723,(R Z6568 u28 28),Z2723,Z2723⟩⟩,⟨⟨Z194,(R Z3983 u22 22),Z194,Z194⟩,⟨(R u7 Z1148 7),(R Z5220 u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5852,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3031 57),(R Z6796 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4624,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5439 u96 96) u117 117),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2286,Z6104,Z2286,Z2286⟩,⟨Z3325,Z6986,Z3325,Z3325⟩⟩,⟨⟨Z599,(R Z4828 u96 96),Z599,Z599⟩,⟨Z1764,(R (R Z5613 u96 96) u117 117),Z1764,Z1764⟩,⟨(R Z2475 u64 64),Z6368,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3545,(R Z7322 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3782,Z7677,(R u65 Z23 65)⟩,⟨Z940,(R (R Z5125 u84 84) u96 96),Z940,Z940⟩,⟨(R u7 Z1987 7),Z5746,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2848 u56 56),Z6654,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z289,(R (R Z4176 u84 84) u117 117),Z289,Z289⟩,⟨(R (R Z1205 u22 22) u56 56),(R Z5252 u22 22),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨(R Z2162 u58 58),Z5964,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u116 Z3105 116),(R Z6844 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4679 u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1604 u96 96),Z5463,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2345,Z6150,Z2345,Z2345⟩,⟨Z3373,Z7060,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z4851,(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R u99 Z1845 99),(R Z5642 u96 96),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u57 Z2515 57),Z6426,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3593,(R Z7356 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R Z7736 u28 28),(R u1 Z43 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5147 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2041,(R Z5775 u117 117),Z2041,Z2041⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6713,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4344,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z5272 u22 22),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u107 (R u99 Z2224 99) 107),Z6008,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨(R u126 Z3205 126),Z6889,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z522,(R Z4757 u84 84),Z522,Z522⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5492,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6210,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3422,Z7139,Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4879 u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1862,Z5665,Z1862,Z1862⟩,⟨(R (R Z2584 u52 52) u58 58),Z6474,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3633,(R Z7491 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z7782,Z141⟩,⟨Z1114,(R Z5177 u84 84),Z1114,Z1114⟩,⟨(R u120 Z2072 120),Z5826,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2957 121),Z6747,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4524,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1390,(R (R Z5299 u22 22) u117 117),Z1390,Z1390⟩,⟨Z2261,Z6056,Z2261,Z2261⟩,⟨Z3260,Z6921,Z3260,Z3260⟩⟩,⟨⟨Z576,(R Z4778 u22 22),Z576,Z576⟩,⟨Z1744,(R Z5593 u96 96),Z1744,Z1744⟩,⟨(R u107 Z2432 107),(R Z6256 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3498,(R Z7238 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z817 1),Z4903,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1921 u117 117),Z5693,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u116 Z2646 116),Z6520,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3692,Z7563,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3755,(R Z7633 u28 28),(R u1 Z7 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5097 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1959,(R Z5728 u117 117),Z1959,Z1959⟩,⟨(R Z2740 u61 61),Z6586,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4017,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5237 u22 22) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2140,(R Z5858 u117 117),Z2140,Z2140⟩,⟨(R u121 Z3048 121),Z6807,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4632,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1560,Z5444,Z1560,Z1560⟩,⟨Z2297,Z6118,Z2297,Z2297⟩,⟨Z3331,(R Z6992 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4834 u96 96) u117 117),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u107 (R u99 Z1802 99) 107),(R Z5626 u96 96),(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨(R u80 Z2487 80),Z6382,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3563,Z7328,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,(R Z7694 u28 28),(R u65 Z31 65)⟩,⟨Z958,(R Z5131 u84 84),Z958,Z958⟩,⟨(R u71 Z2007 71),Z5761,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2856 120),Z6662,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z296,(R Z4212 u22 22),Z296,Z296⟩,⟨(R u120 Z1224 120),(R Z5257 u22 22),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2177,Z5978,Z2177,Z2177⟩,⟨(R u116 Z3117 116),Z6852,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4695 u117 117),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5468,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u62 Z2351 62),Z6172,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3380,Z7067,Z3380,Z3380⟩⟩,⟨⟨(R u78 Z695 78),Z4857,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u99 Z1849 99),(R (R Z5648 u96 96) u117 117),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u57 Z2522 57),Z6434,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3609,(R Z7361 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3837,(R Z7743 u28 28),(R u65 Z63 65)⟩,⟨(R Z1046 u22 22),(R Z5152 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2053 u56 56),Z5781,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2939 57),Z6720,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4432 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1369,(R Z5285 u22 22),Z1369,Z1369⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6016,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3211,Z6893,Z3211,Z3211⟩⟩,⟨⟨(R u107 Z535 107),(R Z4762 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1704 65),Z5497,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2401,Z6218,Z2401,Z2401⟩,⟨Z3428,Z7185,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z746 71),Z4884,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1873,Z5670,Z1873,Z1873⟩,⟨(R u116 Z2590 116),Z6484,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3654,(R Z7512 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z159,Z3875,Z7787,Z159⟩,⟨(R Z1126 u118 118),(R Z5186 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2083,Z5831,Z2083,Z2083⟩,⟨(R u121 Z2961 121),Z6756,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4548,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1430,(R Z5305 u22 22),Z1430,Z1430⟩,⟨(R u107 Z2270 107),Z6070,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3293 126),Z6931,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z580,(R Z4783 u22 22),Z580,Z580⟩,⟨Z1751,(R Z5598 u96 96),Z1751,Z1751⟩,⟨Z2437,Z6272,Z2437,Z2437⟩,⟨Z3505,(R Z7249 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5062 u22 22) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1926,(R Z5698 u117 117),Z1926,Z1926⟩,⟨(R u99 Z2658 99),(R Z6534 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3708,Z7582,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,(R Z7648 u28 28),(R u1 Z13 1)⟩,⟨(R Z915 u90 90),(R (R Z5115 u84 84) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1971 u118 118),Z5733,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u62 Z2777 62),Z6606,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4121 u22 22) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5242 u22 22) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2147,(R Z5865 u117 117),Z2147,Z2147⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6819 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4647,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1572,Z5453,Z1572,Z1572⟩,⟨(R Z2316 u61 61),Z6126,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3341,(R Z6997 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z4839,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1818,(R Z5631 u96 96),Z1818,Z1818⟩,⟨(R u80 Z2495 80),Z6400,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3569,Z7337,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z35,Z3805,Z7706,Z35⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5136 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5766,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2868,Z6680,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4239 u22 22) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5262 u22 22),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2186,Z5988,Z2186,Z2186⟩,⟨(R u62 Z3191 62),Z6873,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z493,(R Z4715 u117 117),Z493,Z493⟩,⟨(R u1 Z1668 1),Z5481,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u62 Z2362 62),Z6184,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3386,Z7112,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),Z4862,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 Z1853 99),Z5655,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u121 Z2547 121),Z6452,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3614,Z7371,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R Z7754 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5165 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2058,Z5788,Z2058,Z2058⟩,⟨(R u121 Z2949 121),Z6730,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4463 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1374,(R Z5290 u22 22),Z1374,Z1374⟩,⟨Z2253,Z6030,Z2253,Z2253⟩,⟨(R (R Z3233 u61 61) u64 64),Z6898,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z548,(R Z4767 u84 84),Z548,Z548⟩,⟨Z1724,Z5502,Z1724,Z1724⟩,⟨Z2415,Z6232,Z2415,Z2415⟩,⟨Z3443,Z7215,Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z4889,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨Z1894,(R Z5683 u117 117),Z1894,Z1894⟩,⟨Z2613,Z6498,Z2613,Z2613⟩,⟨Z3663,(R Z7526 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z163,Z3879,Z163,Z163⟩,⟨(R u7 Z1132 7),(R Z5210 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2100 57),Z5838,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6763,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4567,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5312 u22 22),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2274 107),Z6084,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3317,(R Z6961 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z585 80),Z4803,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1756,(R Z5603 u96 96),Z1756,Z1756⟩,⟨Z2441,Z6292,Z2441,Z2441⟩,⟨Z3512,Z7259,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5067 u22 22) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,(R Z5704 u117 117),Z1931,Z1931⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6548 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3715,(R Z7592 u28 28),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,Z7661,(R u1 Z18 1)⟩,⟨Z922,(R (R Z5120 u84 84) u96 96),Z922,Z922⟩,⟨(R Z1976 u118 118),Z5741,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2836,Z6616,Z2836,Z2836⟩⟩,⟨⟨(R Z270 u22 22),(R Z4144 u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1177,(R Z5247 u22 22),Z1177,Z1177⟩,⟨(R Z2157 u58 58),Z5956,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6839 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z443 26),(R Z4659 u117 117),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5458,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2332,Z6134,Z2332,Z2332⟩,⟨Z3355,Z7047,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z683 78),(R Z4845 u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1836,(R Z5637 u96 96),Z1836,Z1836⟩,⟨Z2501,(R Z6410 u28 28),Z2501,Z2501⟩,⟨Z3575,Z7348,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3820,Z7722,(R u1 Z39 1)⟩,⟨Z973,(R Z5141 u84 84),Z973,Z973⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5770 u117 117),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6692,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4251 u22 22),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5267 u22 22),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 (R u99 Z2217 99) 107),Z5996,(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨(R u126 Z3199 126),Z6884,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4751 u22 22) u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5487,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u126 Z2382 126),(R Z6194 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3413,(R Z7129 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z723 7),Z4867,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u116 Z1858 116),(R Z5659 u117 117),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2567,Z6462,Z2567,Z2567⟩,⟨Z3619,Z7385,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R Z7760 u28 28),(R u65 Z71 65)⟩,⟨Z1105,(R Z5171 u84 84),Z1105,Z1105⟩,⟨(R u120 Z2068 120),Z5821,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2953 121),Z6737,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4508,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1379,(R (R Z5294 u22 22) u117 117),Z1379,Z1379⟩,⟨Z2257,Z6040,Z2257,Z2257⟩,⟨Z3247,Z6906,Z3247,Z3247⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4773 u22 22),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1735,(R Z5588 u96 96),Z1735,Z1735⟩,⟨(R Z2426 u43 43),Z6246,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3488,Z7226,Z3488,Z3488⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),Z4896,(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1899,Z5688,Z1899,Z1899⟩,⟨(R (R Z2637 u35 35) u52 52),Z6512,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,⟨Z3675,Z7533,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3883,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u7 Z1141 7),(R Z5215 u22 22),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),(R Z5843 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),Z6771,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z387,(R Z4576 u117 117),Z387,Z387⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z5435 u96 96),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R u107 Z2278 107),Z6092,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3321,Z6970,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z589 80),(R Z4809 u117 117),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1760,(R Z5609 u96 96),Z1760,Z1760⟩,⟨Z2451,Z6358,Z2451,Z2451⟩,⟨Z3521,Z7289,Z3521,Z3521⟩⟩,⟨⟨Z864,(R (R Z5072 u22 22) u84 84),Z864,Z864⟩,⟨Z1937,Z5711,Z1937,Z1937⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6556 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3737,Z7597,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3752,Z7618,(R u1 Z4 1)⟩,⟨(R Z887 u22 22),(R Z5094 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1951,Z5725,Z1951,Z1951⟩,⟨Z2729,Z6578,Z2729,Z2729⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3984 u22 22),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5221 u22 22),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R Z5853 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),Z6797,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4627,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,(R Z5441 u96 96),Z1553,Z1553⟩,⟨Z2287,Z6106,Z2287,Z2287⟩,⟨Z3326,Z6987,Z3326,Z3326⟩⟩,⟨⟨(R u29 Z615 29),(R Z4830 u96 96),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u107 (R u99 Z1793 99) 107),(R Z5615 u96 96),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6370,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3546,Z7324,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3783,(R Z7688 u28 28),(R u65 Z28 65)⟩,⟨Z941,(R (R Z5126 u84 84) u96 96),Z941,Z941⟩,⟨(R u7 Z1992 7),(R Z5748 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2849 u56 56),Z6656,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4184 u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1206 u22 22) u56 56),(R Z5253 u22 22),(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩,⟨Z2171,Z5968,Z2171,Z2171⟩,⟨(R u116 Z3114 116),(R Z6845 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u78 Z467 78),Z4687,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1605 u93 93),Z5465,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2346,Z6152,Z2346,Z2346⟩,⟨Z3375,Z7062,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),Z4853,(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨(R u99 Z1846 99),(R (R Z5643 u96 96) u117 117),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u57 Z2516 57),Z6428,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3594,(R Z7357 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R Z7737 u28 28),(R u1 Z44 1)⟩,⟨Z1023,(R Z5149 u84 84),Z1023,Z1023⟩,⟨Z2043,Z5777,Z2043,Z2043⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6714,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4364,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1364 u25 25) u28 28),(R (R Z5273 u22 22) u117 117),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R u107 (R u99 Z2226 99) 107),Z6010,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨(R u126 Z3206 126),Z6890,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4758 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5493,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u126 Z2391 126),Z6212,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3424,Z7158,Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4881,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u116 Z1863 116),Z5666,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2585 u58 58),Z6476,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3635,Z7495,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z155,Z3868,Z7783,Z155⟩,⟨Z1119,(R Z5178 u84 84),Z1119,Z1119⟩,⟨(R u120 Z2073 120),Z5827,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2958 121),Z6748,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4535,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1391,(R Z5301 u22 22),Z1391,Z1391⟩,⟨Z2262,Z6060,Z2262,Z2262⟩,⟨Z3263,Z6923,Z3263,Z3263⟩⟩,⟨⟨(R u80 Z577 80),(R Z4779 u22 22),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1746,(R (R Z5594 u96 96) u117 117),Z1746,Z1746⟩,⟨(R u107 Z2433 107),Z6260,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3500,Z7242,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5058 u22 22) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1923 u117 117),(R Z5694 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6524,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,⟨Z3696,(R Z7568 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3756,Z7637,(R u1 Z10 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5098 u84 84) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1961,Z5730,Z1961,Z1961⟩,⟨(R Z2741 u61 61),Z6588,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4020,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5239 u22 22) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2141,(R Z5859 u117 117),Z2141,Z2141⟩,⟨(R u121 Z3055 121),(R Z6808 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4636 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u29 Z1564 29),Z5447,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2299,Z6120,Z2299,Z2299⟩,⟨Z3333,(R Z6993 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z629 78),(R Z4836 u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z5627 u96 96),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u80 Z2489 80),Z6386,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3564,Z7331,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3792,(R Z7696 u28 28),(R u65 Z32 65)⟩,⟨Z961,(R Z5132 u84 84),Z961,Z961⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5762,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u120 Z2858 120),Z6664,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4215 u22 22),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5258 u22 22),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2180,Z5980,Z2180,Z2180⟩,⟨Z3120,Z6869,Z3120,Z3120⟩⟩,⟨⟨Z481,Z4703,Z481,Z481⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5469 u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2354 62),Z6178,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3382,(R Z7085 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z696 78),Z4858,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u116 (R u99 Z1850 99) 116),(R (R Z5649 u96 96) u117 117),(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u121 Z2535 121),Z6436,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3610,Z7364,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3839,(R Z7744 u28 28),(R u65 Z64 65)⟩,⟨(R Z1070 u93 93),(R (R Z5153 u84 84) u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2054 u56 56),Z5782,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2940 57),(R Z6721 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4443 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1370,(R Z5286 u22 22),Z1370,Z1370⟩,⟨(R u107 (R u99 Z2235 99) 107),Z6020,(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨Z3228,Z6895,Z3228,Z3228⟩⟩,⟨⟨(R u107 Z538 107),(R Z4763 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1712,Z5498,Z1712,Z1712⟩,⟨Z2403,Z6220,Z2403,Z2403⟩,⟨Z3430,Z7187,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z748 71),(R Z4885 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1879,Z5671,Z1879,Z1879⟩,⟨Z2596,Z6492,Z2596,Z2596⟩,⟨Z3656,Z7516,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z160,Z3876,Z7790,Z160⟩,⟨(R Z1127 u118 118),(R (R Z5188 u84 84) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2089 57),(R Z5833 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),Z6758,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4551,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5306 u22 22),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2271 107),Z6078,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6948,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z582,(R Z4800 u96 96),Z582,Z582⟩,⟨Z1752,(R Z5600 u96 96),Z1752,Z1752⟩,⟨(R u107 Z2438 107),Z6276,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3506,(R Z7251 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5063 u22 22) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1927,Z5700,Z1927,Z1927⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6536 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3710,(R Z7588 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3760,(R Z7649 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5116 u84 84) u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1973 u118 118),(R Z5734 u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 Z2780 62),Z6608,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z247,(R (R Z4123 u22 22) u84 84),Z247,Z247⟩,⟨(R u71 Z1172 71),(R (R (R Z5243 u22 22) u96 96) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2149,Z5868,Z2149,Z2149⟩,⟨(R u121 Z3059 121),Z6823,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4648,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1578,Z5454,Z1578,Z1578⟩,⟨(R Z2319 u61 61),Z6128,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3351,Z7003,Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4842,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1829,(R Z5632 u96 96),Z1829,Z1829⟩,⟨(R u80 Z2498 80),Z6404,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3570,Z7338,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3806,Z7718,(R u1 Z36 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5137 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u71 Z2018 71),Z5767,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2869,Z6686,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4240 u22 22) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5263 u22 22),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2187,(R Z5990 u28 28),Z2187,Z2187⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z6874,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z499,(R Z4716 u117 117),Z499,Z499⟩,⟨(R u1 Z1677 1),Z5482,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2365 62),Z6188,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3388,(R Z7118 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),Z4863,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z5656,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u121 Z2548 121),(R Z6454 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,Z7376,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R Z7755 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5166 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u120 Z2059 120),Z5817,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2950 121),Z6731,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4464 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1375,(R Z5291 u22 22),Z1375,Z1375⟩,⟨Z2254,Z6032,Z2254,Z2254⟩,⟨(R (R Z3234 u61 61) u64 64),Z6900,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z550,(R Z4769 u22 22),Z550,Z550⟩,⟨Z1726,(R Z5504 u117 117),Z1726,Z1726⟩,⟨Z2417,Z6238,Z2417,Z2417⟩,⟨Z3445,Z7216,Z3445,Z3445⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R Z4890 u117 117),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1895,Z5685,Z1895,Z1895⟩,⟨Z2626,Z6500,Z2626,Z2626⟩,⟨Z3665,(R Z7527 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z164,Z3880,Z164,Z164⟩,⟨(R u7 Z1135 7),(R Z5211 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2105 u43 43),(R Z5839 u117 117),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6766,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4568,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5431 u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u107 Z2275 107),Z6086,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3318,Z6965,Z3318,Z3318⟩⟩,⟨⟨Z586,Z4805,Z586,Z586⟩,⟨Z1757,(R (R Z5604 u96 96) u117 117),Z1757,Z1757⟩,⟨Z2443,Z6350,Z2443,Z2443⟩,⟨Z3515,Z7261,Z3515,Z3515⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5068 u22 22) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1934,Z5707,Z1934,Z1934⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6550 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3729,(R Z7593 u28 28),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,Z7673,(R u65 Z20 65)⟩,⟨Z926,(R (R Z5121 u84 84) u96 96),Z926,Z926⟩,⟨Z1977,Z5742,Z1977,Z1977⟩,⟨Z2839,Z6618,Z2839,Z2839⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4165 u84 84),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1182,(R Z5248 u22 22),Z1182,Z1182⟩,⟨(R Z2159 u58 58),Z5958,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6840 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z450 26),Z4667,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R Z1601 u93 93) u96 96),Z5459,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2336,Z6136,Z2336,Z2336⟩,⟨Z3357,Z7052,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z686 78),Z4847,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1839 u35 35) u52 52),(R Z5638 u96 96),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨Z2507,(R Z6412 u28 28),Z2507,Z2507⟩,⟨Z3579,Z7349,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3822,Z7729,(R u1 Z40 1)⟩,⟨Z976,(R Z5142 u84 84),Z976,Z976⟩,⟨(R u71 Z2023 71),Z5772,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6698,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4319 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1341,(R Z5269 u22 22),Z1341,Z1341⟩,⟨(R u107 (R u99 Z2220 99) 107),Z5998,(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨(R u126 Z3200 126),Z6885,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4753 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u65 Z1692 65),Z5488,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6196 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3415,(R Z7131 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z725 7),Z4876,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1859,Z5661,Z1859,Z1859⟩,⟨Z2579,Z6464,Z2579,Z2579⟩,⟨Z3620,Z7387,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,(R Z7762 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1107,(R Z5173 u84 84),Z1107,Z1107⟩,⟨Z2069,Z5822,Z2069,Z2069⟩,⟨(R u121 Z2954 121),(R Z6738 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4515,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1386,(R Z5296 u22 22),Z1386,Z1386⟩,⟨Z2258,Z6046,Z2258,Z2258⟩,⟨Z3257,Z6911,Z3257,Z3257⟩⟩,⟨⟨(R u80 Z573 80),(R Z4774 u22 22),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1738,(R Z5590 u96 96),Z1738,Z1738⟩,⟨(R Z2427 u43 43),Z6248,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3489,Z7227,Z3489,Z3489⟩⟩,⟨⟨(R (R u80 Z809 80) u96 96),Z4897,(R (R u80 Z809 80) u96 96),(R (R u80 Z809 80) u96 96)⟩,⟨Z1902,(R Z5689 u117 117),Z1902,Z1902⟩,⟨(R u116 (R u99 Z2642 99) 116),Z6514,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,⟨Z3689,Z7535,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3885,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1143 7),(R Z5216 u22 22),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z5845,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6773,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4583,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z5436 u96 96),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨Z2279,Z6098,Z2279,Z2279⟩,⟨Z3322,Z6971,Z3322,Z3322⟩⟩,⟨⟨(R u80 Z590 80),Z4811,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1761,(R Z5610 u96 96),Z1761,Z1761⟩,⟨Z2454,Z6360,Z2454,Z2454⟩,⟨Z3522,Z7314,Z3522,Z3522⟩⟩,⟨⟨(R u26 Z866 26),(R (R Z5089 u84 84) u96 96),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1945,Z5712,Z1945,Z1945⟩,⟨(R u116 Z2706 116),(R Z6558 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3738,Z7599,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3753,Z7619,(R u1 Z5 1)⟩,⟨Z897,(R Z5095 u84 84),Z897,Z897⟩,⟨Z1954,Z5726,Z1954,Z1954⟩,⟨Z2732,Z6580,Z2732,Z2732⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3992,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5235 u22 22) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z5855,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3045 121),Z6798,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4628,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u29 Z1554 29),(R Z5442 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2294,Z6108,Z2294,Z2294⟩,⟨Z3327,Z6988,Z3327,Z3327⟩⟩,⟨⟨(R u29 Z618 29),(R Z4831 u96 96),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u107 (R u99 Z1796 99) 107),(R Z5616 u96 96),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6378,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3547,Z7326,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,(R Z7691 u28 28),(R u65 Z29 65)⟩,⟨Z942,(R Z5127 u84 84),Z942,Z942⟩,⟨(R u7 Z1993 7),(R Z5749 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2850 u56 56),Z6658,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4187 u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1207 u56 56),(R (R Z5254 u22 22) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2173,Z5974,Z2173,Z2173⟩,⟨(R u116 Z3115 116),(R Z6847 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z470,Z4688,Z470,Z470⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5466,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2347,Z6154,Z2347,Z2347⟩,⟨Z3376,Z7063,Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z4854,(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z5645 u96 96),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u57 Z2518 57),Z6430,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3595,(R Z7358 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R Z7738 u28 28),(R u1 Z45 1)⟩,⟨(R u29 Z1038 29),(R Z5150 u84 84),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z2048,Z5778,Z2048,Z2048⟩,⟨(R u120 Z2924 120),Z6715,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4367,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5275 u22 22),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R u107 (R u99 Z2230 99) 107),Z6012,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨(R u126 Z3209 126),(R Z6891 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4760 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5494,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6214,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3425,Z7179,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z742 71),Z4882,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 Z1864 116),Z5667,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6478,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3641,(R Z7502 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z157,Z3873,Z7784,Z157⟩,⟨(R Z1124 u118 118),(R (R Z5179 u84 84) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u120 Z2076 120),(R Z5828 u117 117),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2959 121),Z6752,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4539 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1392,(R Z5302 u22 22),Z1392,Z1392⟩,⟨(R Z2264 u43 43),(R Z6062 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 Z3291 126),Z6926,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z4780 u22 22) u117 117),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1749,(R Z5596 u96 96),Z1749,Z1749⟩,⟨(R u107 Z2434 107),Z6264,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3501,Z7247,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5060 u22 22) u84 84) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,Z5696,Z1924,Z1924⟩,⟨(R u116 (R u99 Z2649 99) 116),Z6530,(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,⟨Z3703,Z7572,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3757,(R Z7643 u28 28),(R u1 Z11 1)⟩,⟨(R Z913 u84 84),(R Z5100 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1963,Z5731,Z1963,Z1963⟩,⟨(R Z2744 u61 61),Z6592,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4031,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5240 u22 22) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2143,Z5862,Z2143,Z2143⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6812,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4643,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u29 Z1565 29),(R Z5450 u117 117),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2302,Z6122,Z2302,Z2302⟩,⟨Z3337,(R Z6995 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z632 78),(R Z4837 u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R (R Z5628 u96 96) u117 117),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u80 Z2490 80),Z6392,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3566,Z7332,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,Z7699,(R u65 Z33 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5133 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u71 Z2012 71),Z5763,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 Z2859 120),Z6672,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4232 u22 22),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),(R Z5260 u22 22),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2183,Z5984,Z2183,Z2183⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6870,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u78 Z484 78),Z4704,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1659,Z5471,Z1659,Z1659⟩,⟨(R u62 Z2356 62),Z6180,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3384,(R Z7097 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z703 78),Z4860,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u99 Z1851 99),(R Z5652 u96 96),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u121 Z2541 121),Z6440,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,Z7366,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3840,(R Z7745 u28 28),(R u65 Z65 65)⟩,⟨(R Z1072 u117 117),(R Z5155 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2055 u56 56),(R Z5784 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2945 57),Z6725,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4444 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1372,(R Z5287 u22 22),Z1372,Z1372⟩,⟨(R u107 Z2238 107),Z6026,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3231,Z6896,Z3231,Z3231⟩⟩,⟨⟨(R Z540 u67 67),(R (R Z4764 u84 84) u117 117),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1717,(R Z5499 u117 117),Z1717,Z1717⟩,⟨Z2404,Z6222,Z2404,Z2404⟩,⟨Z3433,(R Z7205 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z749 71),Z4887,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1885,Z5680,Z1885,Z1885⟩,⟨(R u116 Z2602 116),(R Z6494 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3658,(R Z7522 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z161,Z3877,Z7803,Z161⟩,⟨(R Z1128 u118 118),(R (R Z5189 u84 84) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2091 57),(R Z5834 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2963 121),Z6759,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4560,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5308 u22 22) u117 117),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2272 107),Z6080,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3302 126),Z6953,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 Z583 80),Z4801,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1753,(R Z5601 u96 96),Z1753,Z1753⟩,⟨(R u107 Z2439 107),Z6280,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3509,(R Z7252 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5065 u22 22) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,Z5701,Z1928,Z1928⟩,⟨(R u116 Z2694 116),(R Z6538 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3712,(R Z7589 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R Z7651 u28 28),(R u1 Z16 1)⟩,⟨Z917,(R (R Z5117 u84 84) u96 96),Z917,Z917⟩,⟨(R Z1974 u118 118),Z5736,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u62 Z2789 62),Z6610,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4124 u22 22) u84 84),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u71 Z1174 71),(R (R Z5245 u22 22) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,(R Z5871 u117 117),Z2151,Z2151⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6829 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z436,Z4652,Z436,Z436⟩,⟨Z1597,Z5456,Z1597,Z1597⟩,⟨(R Z2320 u61 61),(R Z6130 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3352,Z7022,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z4843,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1831,(R (R Z5634 u96 96) u117 117),Z1831,Z1831⟩,⟨(R u80 Z2499 80),Z6406,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3572,Z7339,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3808,Z7719,(R u1 Z37 1)⟩,⟨(R Z969 u67 67),(R Z5138 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u71 Z2019 71),Z5768,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2877 u117 117),Z6688,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4247 u22 22),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z5264 u22 22) u117 117),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2188,(R Z5992 u28 28),Z2188,Z2188⟩,⟨(R u126 Z3195 126),Z6878,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z505,(R Z4719 u117 117),Z505,Z505⟩,⟨(R u1 Z1678 1),(R Z5484 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2377 126),Z6190,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,Z7122,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R Z4864 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 Z1856 116),Z5657,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2556 u117 117),(R Z6456 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3616,Z7383,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R Z7756 u28 28),(R u65 Z69 65)⟩,⟨Z1103,(R (R Z5168 u84 84) u117 117),Z1103,Z1103⟩,⟨(R u120 Z2064 120),Z5818,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2951 121),Z6732,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4472,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1377,(R Z5292 u22 22),Z1377,Z1377⟩,⟨Z2255,Z6034,Z2255,Z2255⟩,⟨(R (R Z3235 u61 61) u64 64),Z6904,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z555,(R (R Z4771 u22 22) u96 96),Z555,Z555⟩,⟨Z1729,(R Z5505 u117 117),Z1729,Z1729⟩,⟨(R Z2423 u43 43),Z6240,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3446,(R Z7217 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z4892,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1897,Z5686,Z1897,Z1897⟩,⟨(R (R Z2634 u35 35) u52 52),Z6502,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,⟨Z3668,(R Z7528 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z166,Z3881,Z166,Z166⟩,⟨(R u7 Z1137 7),(R Z5212 u22 22),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5841,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6767,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4571,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5432 u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2276 107),Z6088,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3319,Z6966,Z3319,Z3319⟩⟩,⟨⟨Z587,Z4806,Z587,Z587⟩,⟨Z1758,(R Z5606 u96 96),Z1758,Z1758⟩,⟨(R u107 Z2444 107),Z6352,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3517,Z7262,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5069 u22 22) u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1935,Z5709,Z1935,Z1935⟩,⟨(R u116 Z2700 116),(R Z6552 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3733,(R Z7594 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,Z7674,(R u65 Z21 65)⟩,⟨Z932,(R (R Z5122 u84 84) u96 96),Z932,Z932⟩,⟨(R u7 Z1981 7),(R Z5743 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2842,Z6626,Z2842,Z2842⟩⟩,⟨⟨(R u78 Z287 78),(R Z4169 u84 84),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1199,(R Z5250 u22 22),Z1199,Z1199⟩,⟨(R Z2160 u58 58),Z5960,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6842 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z456 26),Z4668,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5460 u117 117),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2342,Z6138,Z2342,Z2342⟩,⟨Z3359,Z7055,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z687 78),Z4848,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1842 u35 35) u52 52),(R (R Z5639 u96 96) u117 117),(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R u57 Z2509 57),Z6416,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,Z7352,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R Z7733 u28 28),(R u1 Z41 1)⟩,⟨Z982,(R (R Z5144 u84 84) u117 117),Z982,Z982⟩,⟨Z2030,Z5773,Z2030,Z2030⟩,⟨(R u120 Z2914 120),Z6700,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4320 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1358,(R Z5270 u22 22),Z1358,Z1358⟩,⟨(R u107 Z2221 107),Z6000,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3202 126),Z6887,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4755 u84 84) u96 96),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u65 Z1694 65),Z5489,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2386 126),Z6200,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3417,(R Z7132 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4877,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u116 Z1860 116),Z5662,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6470,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3627,Z7391,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3863,(R Z7765 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R (R Z5174 u84 84) u117 117),Z1108,Z1108⟩,⟨(R u120 Z2070 120),Z5823,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2955 121),Z6742,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4516,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1388,(R Z5297 u22 22),Z1388,Z1388⟩,⟨Z2259,Z6050,Z2259,Z2259⟩,⟨Z3258,Z6919,Z3258,Z3258⟩⟩,⟨⟨Z574,(R Z4776 u22 22),Z574,Z574⟩,⟨Z1740,(R Z5591 u96 96),Z1740,Z1740⟩,⟨(R u107 Z2428 107),Z6252,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3491,Z7232,Z3491,Z3491⟩⟩,⟨⟨Z811,(R Z4899 u117 117),Z811,Z811⟩,⟨Z1919,Z5691,Z1919,Z1919⟩,⟨(R u116 Z2643 116),Z6516,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3690,Z7552,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z3886,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u7 Z1145 7),(R Z5217 u22 22),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5846,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3022 57),Z6774,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4587,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5437 u96 96),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2280,Z6100,Z2280,Z2280⟩,⟨Z3323,Z6976,Z3323,Z3323⟩⟩,⟨⟨(R u80 Z591 80),Z4812,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1762,(R Z5611 u96 96),Z1762,Z1762⟩,⟨Z2455,(R Z6362 u28 28),Z2455,Z2455⟩,⟨Z3524,Z7320,Z3524,Z3524⟩⟩,⟨⟨(R u26 Z873 26),(R Z5090 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1946,(R Z5713 u117 117),Z1946,Z1946⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6560 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3739,Z7601,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,Z7622,(R u1 Z6 1)⟩,⟨Z909,(R Z5096 u84 84),Z909,Z909⟩,⟨Z1957,Z5727,Z1957,Z1957⟩,⟨Z2735,Z6584,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4000 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5236 u22 22) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,Z5856,Z2136,Z2136⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6802,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4631,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u29 Z1557 29),Z5443,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2295,Z6114,Z2295,Z2295⟩,⟨Z3328,Z6991,Z3328,Z3328⟩⟩,⟨⟨(R Z621 u14 14),(R Z4832 u96 96),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z5625 u96 96),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2482,Z6380,Z2482,Z2482⟩,⟨Z3550,Z7327,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,(R Z7693 u28 28),(R u65 Z30 65)⟩,⟨Z943,(R Z5128 u84 84),Z943,Z943⟩,⟨(R u7 Z1997 7),Z5752,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2851,Z6660,Z2851,Z2851⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4203 u22 22) u96 96),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u120 Z1212 120),(R Z5256 u22 22),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2175,Z5976,Z2175,Z2175⟩,⟨Z3116,Z6850,Z3116,Z3116⟩⟩,⟨⟨(R u78 Z473 78),Z4691,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5467,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2348,Z6168,Z2348,Z2348⟩,⟨Z3378,Z7064,Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R Z4855 u117 117),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨(R u99 Z1848 99),(R Z5646 u96 96),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u57 Z2521 57),Z6432,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3596,(R Z7359 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R Z7740 u28 28),(R u65 Z62 65)⟩,⟨(R u29 Z1041 29),(R Z5151 u84 84),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨Z2052,(R Z5779 u117 117),Z2052,Z2052⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6719,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4429 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1368,(R Z5276 u22 22),Z1368,Z1368⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6014,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6892,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4761 u84 84),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u65 Z1703 65),(R Z5495 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6216,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3427,Z7182,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z745 71),Z4883,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,(R Z5668 u117 117),Z1871,Z1871⟩,⟨(R u116 Z2589 116),Z6480,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3653,Z7506,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z158,Z3874,Z7786,Z158⟩,⟨(R Z1125 u118 118),(R Z5182 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2078,Z5830,Z2078,Z2078⟩,⟨(R u121 Z2960 121),(R Z6754 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4547,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1393,(R (R Z5303 u22 22) u117 117),Z1393,Z1393⟩,⟨(R u107 Z2269 107),Z6068,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6929,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u80 Z579 80),(R Z4782 u22 22),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1750,(R Z5597 u96 96),Z1750,Z1750⟩,⟨Z2435,Z6270,Z2435,Z2435⟩,⟨Z3503,(R Z7248 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5061 u22 22) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,Z5697,Z1925,Z1925⟩,⟨(R u99 Z2651 99),Z6532,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3706,(R Z7578 u28 28),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,(R Z7646 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5101 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1965,Z5732,Z1965,Z1965⟩,⟨(R Z2745 u61 61),Z6600,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4047,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5241 u22 22) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2145,(R Z5864 u117 117),Z2145,Z2145⟩,⟨(R u121 Z3057 121),Z6818,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4645,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u29 Z1566 29),Z5452,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2310,Z6124,Z2310,Z2310⟩,⟨Z3339,(R Z6996 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z651 u93 93),Z4838,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5630 u96 96),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u80 Z2493 80),Z6398,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3568,Z7335,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3803,Z7701,(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5134 u84 84) u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u71 Z2013 71),(R Z5764 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 Z2860 120),Z6674,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4235 u22 22),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1277 121),(R Z5261 u22 22),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2185,Z5986,Z2185,Z2185⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6871,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z490 u90 90),Z4707,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u1 Z1666 1),Z5472,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2360 62),Z6182,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3385,Z7101,Z3385,Z3385⟩⟩,⟨⟨Z705,Z4861,Z705,Z705⟩,⟨(R u116 (R u99 Z1852 99) 116),Z5653,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u121 Z2542 121),Z6448,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,Z7367,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3841,(R Z7747 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5156 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2056 u56 56),(R Z5785 u117 117),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z6726,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4456 u96 96) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1373,(R (R Z5288 u22 22) u117 117),Z1373,Z1373⟩,⟨Z2242,Z6028,Z2242,Z2242⟩,⟨(R (R Z3232 u61 61) u64 64),Z6897,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z546,(R Z4766 u84 84),Z546,Z546⟩,⟨Z1723,Z5501,Z1723,Z1723⟩,⟨Z2411,Z6224,Z2411,Z2411⟩,⟨Z3441,Z7209,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z751 71),Z4888,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1893,Z5681,Z1893,Z1893⟩,⟨(R Z2611 u118 118),(R Z6496 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3661,(R Z7523 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z162,Z3878,Z7808,Z162⟩,⟨Z1129,(R Z5192 u84 84),Z1129,Z1129⟩,⟨(R u57 Z2093 57),Z5837,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2964 121),Z6760,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4564,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5309 u22 22) u117 117),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u107 Z2273 107),Z6082,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6960,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u80 Z584 80),Z4802,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1755,(R Z5602 u96 96),Z1755,Z1755⟩,⟨(R u107 Z2440 107),Z6284,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3510,(R Z7254 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5066 u22 22) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1930,(R Z5703 u117 117),Z1930,Z1930⟩,⟨(R u116 Z2695 116),(R Z6546 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3713,(R Z7591 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,Z7654,(R u1 Z17 1)⟩,⟨Z919,(R (R Z5119 u84 84) u96 96),Z919,Z919⟩,⟨(R Z1975 u118 118),Z5737,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2825,Z6614,Z2825,Z2825⟩⟩,⟨⟨(R Z269 u14 14),(R Z4131 u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1175 71),(R (R Z5246 u22 22) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2154,Z5954,Z2154,Z2154⟩,⟨Z3071,Z6833,Z3071,Z3071⟩⟩,⟨⟨Z440,Z4655,Z440,Z440⟩,⟨Z1598,Z5457,Z1598,Z1598⟩,⟨Z2330,(R Z6132 u28 28),Z2330,Z2330⟩,⟨Z3353,Z7026,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),Z4844,(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨Z1833,(R Z5636 u96 96),Z1833,Z1833⟩,⟨(R u80 Z2500 80),Z6408,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3574,Z7347,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,Z7720,(R u1 Z38 1)⟩,⟨Z971,(R Z5140 u84 84),Z971,Z971⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5769,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6690,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4248 u22 22),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5266 u22 22),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u107 Z2216 107),Z5994,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 Z3198 126),Z6880,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z514,Z4731,Z514,Z514⟩,⟨(R Z1680 u35 35),Z5486,(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R u126 Z2380 126),Z6192,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3412,(R Z7128 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z722 7),Z4866,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1857,Z5658,Z1857,Z1857⟩,⟨Z2560,Z6460,Z2560,Z2560⟩,⟨Z3618,Z7384,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R Z7759 u28 28),(R u65 Z70 65)⟩,⟨Z1104,(R Z5170 u84 84),Z1104,Z1104⟩,⟨Z2067,(R Z5819 u117 117),Z2067,Z2067⟩,⟨(R u121 Z2952 121),Z6736,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z334,Z4495,Z334,Z334⟩,⟨Z1378,(R Z5293 u22 22),Z1378,Z1378⟩,⟨Z2256,Z6036,Z2256,Z2256⟩,⟨Z3246,Z6905,Z3246,Z3246⟩⟩,⟨⟨Z561,(R Z4772 u22 22),Z561,Z561⟩,⟨Z1734,Z5508,Z1734,Z1734⟩,⟨Z2425,Z6244,Z2425,Z2425⟩,⟨Z3449,Z7221,Z3449,Z3449⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z4893,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1898,Z5687,Z1898,Z1898⟩,⟨(R Z2635 u52 52),Z6510,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3670,(R Z7530 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z3882,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u7 Z1139 7),(R Z5214 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),Z5842,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,Z6768,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z370 71),(R Z4575 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u29 Z1461 29),(R Z5433 u96 96),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u107 Z2277 107),Z6090,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3320,Z6967,Z3320,Z3320⟩⟩,⟨⟨Z588,Z4807,Z588,Z588⟩,⟨Z1759,(R Z5607 u96 96),Z1759,Z1759⟩,⟨(R u107 Z2446 107),Z6354,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3519,Z7279,Z3519,Z3519⟩⟩,⟨⟨Z859,(R (R Z5071 u22 22) u84 84),Z859,Z859⟩,⟨Z1936,Z5710,Z1936,Z1936⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6554 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3735,(R Z7596 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,Z7675,(R u65 Z22 65)⟩,⟨Z938,(R (R (R Z5123 u84 84) u96 96) u117 117),Z938,Z938⟩,⟨(R u7 Z1986 7),Z5745,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2843,Z6628,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z288 78),(R Z4172 u84 84),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1203 u22 22),(R Z5251 u22 22),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R Z2161 u58 58),Z5962,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6843 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z460 26),Z4675,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R Z1603 u93 93) u96 96),Z5462,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2344,Z6148,Z2344,Z2344⟩,⟨Z3372,Z7056,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4849,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R Z1844 u52 52),(R Z5641 u96 96),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z2512 57),Z6418,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,(R Z7353 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R Z7735 u28 28),(R u1 Z42 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5146 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2031,Z5774,Z2031,Z2031⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6708,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4332,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1361,(R Z5271 u22 22),Z1361,Z1361⟩,⟨(R u107 (R u99 Z2223 99) 107),Z6006,(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨(R u126 Z3203 126),Z6888,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4756 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1695 65),(R Z5490 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2388 126),Z6202,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3420,(R Z7134 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4878,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u116 Z1861 116),Z5664,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6472,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3632,Z7394,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3864,(R Z7767 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1113,(R Z5176 u84 84),Z1113,Z1113⟩,⟨Z2071,(R Z5824 u117 117),Z2071,Z2071⟩,⟨(R u121 Z2956 121),Z6744,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4523,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1389,(R Z5298 u22 22),Z1389,Z1389⟩,⟨Z2260,Z6052,Z2260,Z2260⟩,⟨Z3259,Z6920,Z3259,Z3259⟩⟩,⟨⟨Z575,(R Z4777 u22 22),Z575,Z575⟩,⟨Z1743,(R Z5592 u96 96),Z1743,Z1743⟩,⟨Z2430,(R Z6254 u28 28),Z2430,Z2430⟩,⟨Z3495,Z7237,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z814 1),(R Z4900 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1920 u117 117),Z5692,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 (R u99 Z2645 99) 116),Z6518,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,⟨Z3691,Z7556,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R Z3980 u84 84),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R u7 Z1146 7),(R (R Z5218 u22 22) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5848 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3029 57),Z6778,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4623,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z5438 u96 96),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2284,Z6102,Z2284,Z2284⟩,⟨Z3324,Z6984,Z3324,Z3324⟩⟩,⟨⟨Z596,(R Z4826 u96 96),Z596,Z596⟩,⟨Z1763,(R Z5612 u96 96),Z1763,Z1763⟩,⟨Z2459,(R Z6364 u28 28),Z2459,Z2459⟩,⟨Z3525,Z7321,Z3525,Z3525⟩⟩,⟨⟨(R u26 Z879 26),(R Z5091 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1948,Z5715,Z1948,Z1948⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6566 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3741,Z7606,Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38369 ok38369)
