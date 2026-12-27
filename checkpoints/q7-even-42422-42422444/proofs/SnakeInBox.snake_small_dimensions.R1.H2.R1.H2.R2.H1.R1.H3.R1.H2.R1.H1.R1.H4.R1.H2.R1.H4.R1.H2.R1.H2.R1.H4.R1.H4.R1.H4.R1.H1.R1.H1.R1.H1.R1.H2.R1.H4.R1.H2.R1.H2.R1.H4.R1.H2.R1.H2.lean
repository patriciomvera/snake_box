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
private def s26632 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116553870213127) (lf 90117) (lf 90117)) (node (lf 100617059360931) (lf 9371981917422762115126) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027448521) (lf 972878684917268506) (lf 14027448521) (lf 14027448521)) (lf 8121147495)) (node (node (lf 1269899) (lf 7379517368183718068248) (lf 1269899) (lf 1269899)) (node (lf 20669825044) (lf 8265123241897275113548) (lf 20669825044) (lf 20669825044)) (lf 12691792317210304249880) (lf 3211529)) (node (node (lf 5704425491) (lf 112155286831144) (lf 5704425491) (lf 5704425491)) (node (lf 1859779) (lf 134702523580428) (lf 1859779) (lf 1859779)) (lf 17114587355) (lf 3506491)) (node (node (lf 1220749) (lf 954875282731991116) (lf 1220749) (lf 1220749)) (node (lf 99739700883462732043010058) (lf 1103496271069052996) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1892553) (lf 3342703))) (node (node (node (lf 1335443) (lf 1117004867103031372) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 1144026463994478656) (lf 11745468587) (lf 11745468587)) (node (lf 14295916739) (lf 999900283486847014) (lf 14295916739) (lf 14295916739)) (lf 25233924214)) (node (node (lf 253963) (lf 7822338305145354944536) (lf 253963) (lf 253963)) (node (lf 7010591510958326464662) (lf 9150566961834990714964) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9150593986187708924056) (lf 3178773)) (node (node (lf 10256632912558071889926) (lf 954875276826345512) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 125907840344261) (lf 1103500665894404116) (lf 125907840344261) (lf 125907840344261)) (lf 15101305049) (lf 3162443)) (node (node (lf 1302679) (lf 1026943871886327904) (lf 1302679) (lf 1302679)) (node (lf 59928551710733) (lf 828755799051681800) (lf 59928551710733) (lf 59928551710733)) (lf 7315693645) (lf 3375485))) (node (node (node (lf 10000343173) (lf 1035951066443415563) (lf 10000343173) (lf 10000343173)) (node (lf 3288719399) (lf 1117018059967332416) (lf 3288719399) (lf 3288719399)) (node (lf 12544200349672429617172) (lf 972891881070067792) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 2089087)) (node (node (lf 1140957193) (lf 9150566928849641881624) (lf 1140957193) (lf 1140957193)) (node (lf 172627486654490) (lf 8486529214475047567450) (lf 172627486654490) (lf 172627486654490)) (lf 990912328639266970) (lf 3277083)) (node (node (lf 1261056275853246472) (lf 1144034160575987752) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1892547) (lf 134702523777060) (lf 1892547) (lf 1892547)) (lf 1892579) (lf 3490133)) (node (node (lf 2617548835) (lf 1035927976698970166) (lf 2617548835) (lf 2617548835)) (node (lf 936861435992506508) (lf 7453151215494289850380) (lf 936861435992506508) (lf 936861435992506508)) (lf 16040911023) (lf 981868287690473479))) (node (node (node (lf 40134926082057) (lf 981868287690604568) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819226791) (lf 9150566955237920948296) (lf 12819226791) (lf 12819226791)) (lf 1728663) (lf 17249067257)) (node (node (lf 1204243) (lf 116559775957032) (lf 1204243) (lf 1204243)) (node (lf 139650795946142) (lf 1103458883646619656) (lf 139650795946142) (lf 139650795946142)) (lf 1810645) (lf 3211569)) (node (node (lf 7969822186296669536392) (lf 112161729380416) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 14564335817) (lf 1103486374122078256) (lf 14564335817) (lf 14564335817)) (lf 1099004218327990436) (lf 3440993)) (node (node (lf 10773348921001831055364) (lf 8265096208204882935862) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14966972619) (lf 828752501322055700) (lf 14966972619) (lf 14966972619)) (lf 2023669) (lf 116559776407636)))) (node (node (node (node (lf 155659) (lf 125351036977159) (lf 155659) (lf 155659)) (node (lf 126455515504802) (lf 981894675969933376) (lf 126455515504802) (lf 126455515504802)) (node (lf 114912724066449) (lf 7231916400593078714404) (lf 114912724066449) (lf 114912724066449)) (lf 7986798647)) (node (node (lf 1206973497100812292) (lf 954846689523925016) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1396180759832092710) (lf 8412724216084984234060) (lf 1396180759832092710) (lf 1396180759832092710)) (lf 14564368537) (lf 3326217)) (node (node (lf 10268876947) (lf 125351036977192) (lf 10268876947) (lf 10268876947)) (node (lf 46734143692867) (lf 1103503963892465676) (lf 46734143692867) (lf 46734143692867)) (lf 9371954918371161129118) (lf 3408193)) (node (node (lf 1810573) (lf 1144026467081896012) (lf 1810573) (lf 1810573)) (node (lf 120410416455883) (lf 1103500669920936016) (lf 120410416455883) (lf 120410416455883)) (lf 16711983305) (lf 3424627))) (node (node (node (lf 1089541) (lf 1026937272601968724) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 1035944469373550656) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728659) (lf 972878685991010346) (lf 1728659) (lf 1728659)) (lf 17249018073)) (node (node (lf 1187979) (lf 8486421091800106762264) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651826838) (lf 9150593983432754987092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 12765570287955625001034) (lf 3326229)) (node (node (lf 10268893331) (lf 1035940071326973992) (lf 10268893331) (lf 10268893331)) (node (lf 125908377247941) (lf 134702523662358) (lf 125908377247941) (lf 125908377247941)) (lf 17248821457) (lf 3342667)) (node (node (lf 12819095707) (lf 1035953270164340836) (lf 12819095707) (lf 12819095707)) (node (lf 51132727140365) (lf 936849886690279432) (lf 51132727140365) (lf 51132727140365)) (lf 1648386740299874350) (lf 3473789))) (node (node (node (lf 11074117765) (lf 1117018059967332363) (lf 11074117765) (lf 11074117765)) (node (lf 4228243499) (lf 1144050653250650176) (lf 4228243499) (lf 4228243499)) (node (lf 121510330671253) (lf 7969903274725300846660) (lf 121510330671253) (lf 121510330671253)) (lf 1720444884563509310)) (node (node (lf 5435957257) (lf 9150593950447406153752) (lf 5435957257) (lf 5435957257)) (node (lf 4362592311) (lf 9371981937213971415130) (lf 4362592311) (lf 4362592311)) (lf 6241869901) (lf 3211559)) (node (node (lf 119307280507029) (lf 1144039658134208552) (lf 119307280507029) (lf 119307280507029)) (node (lf 48933703852101) (lf 1103500666968145956) (lf 48933703852101) (lf 48933703852101)) (lf 1859747) (lf 3391835)) (node (node (lf 11476967587) (lf 7822320307239519846454) (lf 11476967587) (lf 11476967587)) (node (lf 1695823) (lf 8781316788803793485836) (lf 1695823) (lf 1695823)) (lf 1958065) (lf 100059182333963))) (node (node (node (lf 79791760605869320014209030) (lf 1116976278524985368) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1450033) (lf 9371954905720602493000) (lf 1450033) (lf 1450033)) (lf 1108007568621060246) (lf 17249018081)) (node (node (lf 1812127763) (lf 126455380754472) (lf 1812127763) (lf 1812127763)) (node (lf 21475369022) (lf 1103473177297993736) (lf 21475369022) (lf 21475369022)) (lf 69825498701903) (lf 3391797)) (node (node (lf 10671579283) (lf 125355869110336) (lf 10671579283) (lf 10671579283)) (node (lf 14564270217) (lf 1103500667773452336) (lf 14564270217) (lf 14564270217)) (lf 1612353544697692198) (lf 3391845)) (node (node (lf 125355869642914) (lf 9371900852629469298742) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040845519) (lf 936849887495585812) (lf 16040845519) (lf 16040845519)) (lf 2023651) (lf 126455380754443)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918844284475113544) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 1117002666804314176) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027399313) (lf 972878685588357156) (lf 14027399313) (lf 14027399313)) (lf 17114783975)) (node (node (lf 13758505101) (lf 1035911484024553496) (lf 13758505101) (lf 13758505101)) (node (lf 101717107957927) (lf 9150611993433217990732) (lf 101717107957927) (lf 101717107957927)) (lf 16711885001) (lf 3260685)) (node (node (lf 14295441557) (lf 918844280247222312) (lf 14295441557) (lf 14295441557)) (node (lf 55531042086981) (lf 1103472078591655956) (lf 55531042086981) (lf 55531042086981)) (lf 12986944728738600517712) (lf 3547567)) (node (node (lf 1302559) (lf 1035944474071318612) (lf 1302559) (lf 1302559)) (node (lf 14698537163) (lf 5460866824533992112136) (lf 14698537163) (lf 14698537163)) (lf 16040878251) (lf 3408249))) (node (node (node (lf 4630585349) (lf 1144030862041055243) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 1026940568519524416) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972369429) (lf 909831590682116158) (lf 48933972369429) (lf 48933972369429)) (lf 25502253148)) (node (node (lf 1302667) (lf 8265096191712208519192) (lf 1302667) (lf 1302667)) (node (lf 16644513974) (lf 9371972926716181774420) (lf 16644513974) (lf 16644513974)) (lf 121510733373595) (lf 3277079)) (node (node (lf 12282224791) (lf 1008922871206674472) (lf 12282224791) (lf 12282224791)) (node (lf 7822338331541218279556) (lf 1103500666028621846) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 6778806339) (lf 3211601)) (node (node (lf 14966841503) (lf 1144040760733057126) (lf 14966841503) (lf 14966841503)) (node (lf 100344827939109294114947084) (lf 5682263784414951669772) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1958095) (lf 3383707))) (node (node (node (lf 13221798021) (lf 1117019160754192486) (lf 13221798021) (lf 13221798021)) (node (lf 7449600047) (lf 9150503904843137646664) (lf 7449600047) (lf 7449600047)) (lf 9003002017000365523092) (lf 140204310388927)) (node (node (lf 11879456909) (lf 9371972893730832941080) (lf 11879456909) (lf 11879456909)) (node (lf 69823350956063) (lf 9371972933313251541088) (lf 69823350956063) (lf 69823350956063)) (lf 15101305051) (lf 3326247)) (node (node (lf 119309428007063) (lf 918834391085056054) (lf 119309428007063) (lf 119309428007063)) (node (lf 1477229061658452036) (lf 1103489671985922086) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 59930162274341) (lf 3539291)) (node (node (lf 12013854883) (lf 9371846809433940754486) (lf 12013854883) (lf 12013854883)) (node (lf 6375989323) (lf 828755799320117260) (lf 6375989323) (lf 6375989323)) (lf 2105521) (lf 126453166161960))) (node (node (node (lf 109961364447364) (lf 918828892184739864) (lf 109961364447364) (lf 109961364447364)) (node (lf 11879702701) (lf 9371981927318366765128) (lf 11879702701) (lf 11879702701)) (lf 53332287332377) (lf 3260675)) (node (node (lf 14161191059) (lf 900819985864507432) (lf 14161191059) (lf 14161191059)) (node (lf 5033730115) (lf 1103489669972656136) (lf 5033730115) (lf 5033730115)) (lf 12913288357382577569822) (lf 3522869)) (node (node (lf 1269909) (lf 918844286689706056) (lf 1269909) (lf 1269909)) (node (lf 14564270277) (lf 134703731900490) (lf 14564270277) (lf 14564270277)) (lf 16040911015) (lf 3539301)) (node (node (lf 125355869642884) (lf 9371927874227233570870) (lf 125355869642884) (lf 125355869642884)) (node (lf 53331750363153) (lf 828753600967917590) (lf 53331750363153) (lf 53331750363153)) (lf 1859763) (lf 139649520484363)))) (node (node (node (node (lf 1597573) (lf 954875276826345483) (lf 1597573) (lf 1597573)) (node (lf 1333091880732508196) (lf 1008918473160097856) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6107603027) (lf 882806693175001126) (lf 6107603027) (lf 6107603027)) (lf 16577781943)) (node (node (lf 13758734477) (lf 8265042148516679974936) (lf 13758734477) (lf 13758734477)) (node (lf 101717107859607) (lf 9372062994310682837068) (lf 101717107859607) (lf 101717107859607)) (lf 136904298930389) (lf 3244303)) (node (node (lf 1237015) (lf 1026930672914726952) (lf 1237015) (lf 1237015)) (node (lf 117111478853827) (lf 134702523645972) (lf 117111478853827) (lf 117111478853827)) (lf 123710025212113) (lf 3342661)) (node (node (lf 4228112407) (lf 1026940573351444570) (lf 4228112407) (lf 4228112407)) (node (lf 44535388921925) (lf 828752500516749320) (lf 44535388921925) (lf 44535388921925)) (lf 15973761194) (lf 3506553))) (node (node (node (lf 2483200005) (lf 1035947767908483083) (lf 2483200005) (lf 2483200005)) (node (lf 846771849111306380) (lf 1035951066443415616) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12544200349672429731908) (lf 936856486981271620) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 2007261)) (node (node (lf 1695903) (lf 9371900836136794882072) (lf 1695903) (lf 1695903)) (node (lf 16644513944) (lf 8412724223781565628506) (lf 16644513944) (lf 16644513944)) (lf 120410684874907) (lf 3490073)) (node (node (lf 48929945346069) (lf 1144030862041055272) (lf 48929945346069) (lf 48929945346069)) (node (lf 8412670172896167501956) (lf 1103492969715548186) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 15504023779) (lf 3375445)) (node (node (lf 1843353) (lf 954863182198341686) (lf 1843353) (lf 1843353)) (node (lf 112713566560397) (lf 6493920523659648335884) (lf 112713566560397) (lf 112713566560397)) (lf 17114718415) (lf 3539327))) (node (node (node (lf 319495) (lf 83567179005976) (lf 319495) (lf 319495)) (node (lf 16040468655) (lf 8412670170690432434248) (lf 16040468655) (lf 16040468655)) (lf 16577716441) (lf 1153061708850118846)) (node (node (lf 14026940553) (lf 100067101294632) (lf 14026940553) (lf 14026940553)) (node (lf 140200551833759) (lf 9150621013826612281444) (lf 140200551833759) (lf 140200551833759)) (lf 15101305045) (lf 3244331)) (node (node (lf 119307280490633) (lf 1035927981396901942) (lf 119307280490633) (lf 119307280490633)) (node (lf 14027399365) (lf 134702523826218) (lf 14027399365) (lf 14027399365)) (lf 13134568224772871192612) (lf 3318163)) (node (node (lf 1351717) (lf 8412634131997808754742) (lf 1351717) (lf 1351717)) (node (lf 1712335) (lf 936849886958714892) (lf 1712335) (lf 1712335)) (lf 974947) (lf 109962706092039))) (node (node (node (lf 221195) (lf 1026915283241828376) (lf 221195) (lf 221195)) (node (lf 12282388627) (lf 8412670172889455689804) (lf 12282388627) (lf 12282388627)) (lf 66526963769417) (lf 3514795)) (node (node (lf 12013756563) (lf 1035927976698888232) (lf 12013756563) (lf 12013756563)) (node (lf 14161584323) (lf 1103463281961631756) (lf 14161584323) (lf 14161584323)) (lf 17114603743) (lf 3522871)) (node (node (lf 10403094669) (lf 1026930677746794568) (lf 10403094669) (lf 10403094669)) (node (lf 119311039013001) (lf 134706147819630) (lf 119311039013001) (lf 119311039013001)) (lf 16040911015) (lf 3162479)) (node (node (lf 88859811084653856798556166) (lf 9371954895824997842998) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12396644407632502259728) (lf 999900282413105174) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2007269) (lf 1026920777309929483))))) (node (node (node (node (node (lf 155653) (lf 116557561364544) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 9372062982216054931510) (lf 127005875298467) (lf 127005875298467)) (node (lf 15101206735) (lf 828753601907441700) (lf 15101206735) (lf 15101206735)) (lf 8121147447)) (node (node (lf 1400971) (lf 8043600154838469885976) (lf 1400971) (lf 1400971)) (node (lf 20669825044) (lf 8412697194487219961932) (lf 20669825044) (lf 20669825044)) (lf 15101272277) (lf 3227913)) (node (node (lf 5704458261) (lf 116553870213160) (lf 5704458261) (lf 5704458261)) (node (lf 14161633475) (lf 1103492968776024076) (lf 14161633475) (lf 14161633475)) (lf 14967070879) (lf 3522875)) (node (node (lf 1548437) (lf 981896880496263244) (lf 1548437) (lf 1548437)) (node (lf 12175202411205714526218) (lf 1103500669115629636) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16711999689) (lf 3482023))) (node (node (node (lf 1597587) (lf 1144026464867303500) (lf 1597587) (lf 1597587)) (node (lf 11611234467) (lf 981901273039798336) (lf 11611234467) (lf 11611234467)) (node (lf 14295916691) (lf 1071957877524906022) (lf 14295916691) (lf 14295916691)) (lf 206716307161176)) (node (node (lf 385055) (lf 8043699234030272217112) (lf 385055) (lf 385055)) (node (lf 9076653869361651925158) (lf 9371927890719907987540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1794139) (lf 3195157)) (node (node (lf 10256632915856673923078) (lf 981896874993221672) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 112713432342661) (lf 1103472078725873686) (lf 112713432342661) (lf 112713432342661)) (lf 15101305041) (lf 3195211)) (node (node (lf 1564831) (lf 1035951071141085280) (lf 1564831) (lf 1564831)) (node (lf 51132727140421) (lf 828759097586614280) (lf 51132727140421) (lf 51132727140421)) (lf 1957999) (lf 3391869))) (node (node (node (lf 11074084997) (lf 1035951068926492768) (lf 11074084997) (lf 11074084997)) (node (lf 4228259887) (lf 1144039658134208576) (lf 4228259887) (lf 4228259887)) (node (lf 117112149942421) (lf 999913478834339920) (lf 117112149942421) (lf 117112149942421)) (lf 69826438225983)) (node (node (lf 3288473613) (lf 9371927857734559154200) (lf 3288473613) (lf 3288473613)) (node (lf 21072527386) (lf 9150612001129799385178) (lf 21072527386) (lf 21072527386)) (lf 1810525) (lf 3227941)) (node (node (lf 10268893333) (lf 1117015860944044072) (lf 10268893333) (lf 10268893333)) (node (lf 1892559) (lf 1103489671851704356) (lf 1892559) (lf 1892559)) (lf 15504007363) (lf 3539285)) (node (node (lf 2885984291) (lf 1116992771199598646) (lf 2885984291) (lf 2885984291)) (node (lf 990906280989769868) (lf 7674512144379207122956) (lf 990906280989769868) (lf 990906280989769868)) (lf 17114718415) (lf 981868290979348504))) (node (node (node (lf 79790579942186610048679940) (lf 1008889885857480728) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040452263) (lf 9371927884122838220872) (lf 16040452263) (lf 16040452263)) (lf 2023647) (lf 2105599)) (node (node (lf 1543675923) (lf 119858310889512) (lf 1543675923) (lf 1543675923)) (node (lf 1144019320927797406) (lf 1103463281693196296) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1810637) (lf 3244337)) (node (node (lf 1269787) (lf 116559775957056) (lf 1269787) (lf 1269787)) (node (lf 1712329) (lf 1103489672657010736) (lf 1712329) (lf 1712329)) (lf 1892455) (lf 3490145)) (node (node (lf 125905692565667) (lf 8412670160794827784246) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040714443) (lf 828753600833699860) (lf 16040714443) (lf 16040714443)) (lf 2007267) (lf 119858311290970)))) (node (node (node (node (lf 286731) (lf 136347495432203) (lf 286731) (lf 286731)) (node (lf 126456052375714) (lf 1008916274136809536) (lf 126456052375714) (lf 126456052375714)) (node (lf 15101206733) (lf 855785095276511268) (lf 15101206733) (lf 15101206733)) (lf 17114800375)) (node (node (lf 9887797105876965343236) (lf 981868287690801176) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1396180759832092694) (lf 8486511192379956658252) (lf 1396180759832092694) (lf 1396180759832092694)) (lf 15101272265) (lf 3178765)) (node (node (lf 117108257235091) (lf 126450682822696) (lf 117108257235091) (lf 117108257235091)) (node (lf 46734412161093) (lf 1103512759985618956) (lf 46734412161093) (lf 46734412161093)) (lf 1843297) (lf 3440961)) (node (node (lf 12684796045) (lf 981901278542774356) (lf 12684796045) (lf 12684796045)) (node (lf 13893214411) (lf 1103512764549021776) (lf 13893214411) (lf 13893214411)) (lf 2040009) (lf 3506547))) (node (node (node (lf 872488965) (lf 1035944469373550603) (lf 872488965) (lf 872488965)) (node (lf 103915728511147) (lf 1117009263874179136) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698569923) (lf 855785096081817648) (lf 14698569923) (lf 14698569923)) (lf 16711884985)) (node (node (lf 1302673) (lf 9150503878454858579992) (lf 1302673) (lf 1302673)) (node (lf 9076653868811560468630) (lf 9371954912317672259668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 12765570287955624935450) (lf 3162391)) (node (node (lf 10671562903) (lf 1117004865827602472) (lf 10671562903) (lf 10671562903)) (node (lf 117111747289221) (lf 1103489670912180246) (lf 117111747289221) (lf 117111747289221)) (lf 9445746397716005191888) (lf 3391821)) (node (node (lf 14966579355) (lf 1117018063457157220) (lf 14966579355) (lf 14966579355)) (node (lf 59928820162573) (lf 972878683709308936) (lf 59928820162573) (lf 59928820162573)) (lf 13503584176538181550126) (lf 3506557))) (node (node (node (lf 13221601413) (lf 1117018061242564708) (lf 13221601413) (lf 13221601413)) (node (lf 7449468971) (lf 7822338331533634011208) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406084) (lf 7969930296323065118788) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1720444884026638398)) (node (node (lf 5436219409) (lf 9371954879332323426328) (lf 5436219409) (lf 5436219409)) (node (lf 8523358271) (lf 9372063002007264231514) (lf 8523358271) (lf 8523358271)) (lf 6510321749) (lf 3227943)) (node (node (lf 10268893321) (lf 1144050653250650152) (lf 10268893321) (lf 10268893321)) (node (lf 44535120437257) (lf 1103512761596231716) (lf 44535120437257) (lf 44535120437257)) (lf 1876069) (lf 3440987)) (node (node (lf 12013838499) (lf 8265042165009354391606) (lf 12013838499) (lf 12013838499)) (node (lf 5436465227) (lf 6272586616372495335436) (lf 5436465227) (lf 5436465227)) (lf 17248936145) (lf 109960491499560))) (node (node (node (lf 83572548509828) (lf 1143997876691861528) (lf 83572548509828) (lf 83572548509828)) (node (lf 1369121227842846736) (lf 9150611991234194735176) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 1777753) (lf 2105569)) (node (node (lf 10134659219) (lf 136350985551912) (lf 10134659219) (lf 10134659219)) (node (lf 175926223028272) (lf 1103478674856214536) (lf 175926223028272) (lf 175926223028272)) (lf 69825498701855) (lf 3424565)) (node (node (lf 14698143899) (lf 126455380754496) (lf 14698143899) (lf 14698143899)) (node (lf 1646729) (lf 1103512762401538096) (lf 1646729) (lf 1646729)) (lf 1892579) (lf 3424613)) (node (node (lf 1026915284114751620) (lf 8265123229802647207990) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1712209) (lf 999900282278887444) (lf 1712209) (lf 1712209)) (lf 2023635) (lf 136350985551883)))) (node (node (node (node (lf 1138821) (lf 1035937872303685643) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 1144024264971190336) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101206673) (lf 828755801064947750) (lf 15101206673) (lf 15101206673)) (lf 2089207)) (node (node (lf 112711552868493) (lf 1116976278525181976) (lf 112711552868493) (lf 112711552868493)) (node (lf 101717107957911) (lf 9371972922318135263308) (lf 101717107957911) (lf 101717107957911)) (lf 14564270233) (lf 3326221)) (node (node (lf 117108257235077) (lf 954873077803057192) (lf 117108257235077) (lf 117108257235077)) (node (lf 97926090784102505085681668) (lf 1103473178103300116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1585320401457348696) (lf 3178821)) (node (node (lf 2080595991) (lf 1117009267364134996) (lf 2080595991) (lf 2080595991)) (node (lf 14698504387) (lf 828739306377019400) (lf 14698504387) (lf 14698504387)) (lf 16040681643) (lf 3424633))) (node (node (node (lf 1409392645) (lf 1008926169741606923) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 1035947767908483136) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132995625029) (lf 936853188446388286) (lf 51132995625029) (lf 51132995625029)) (lf 2105589)) (node (node (lf 1433739) (lf 8412670144302153367576) (lf 1433739) (lf 1433739)) (node (lf 136351858475160) (lf 9150621005030519259220) (lf 136351858475160) (lf 136351858475160)) (lf 122610245066955) (lf 3293463)) (node (node (lf 819742003801809042) (lf 1026937269984591912) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8412634141899923931268) (lf 1103503964563554326) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 6778806307) (lf 3244369)) (node (node (lf 1302681) (lf 1144050656337707128) (lf 1302681) (lf 1302681)) (node (lf 114912724082885) (lf 6051198665889813790732) (lf 114912724082885) (lf 114912724082885)) (lf 1958063) (lf 3408255))) (node (node (node (lf 7231862348606289805445) (lf 1144040757645852683) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879702699) (lf 9371864833728054919240) (lf 11879702699) (lf 11879702699)) (lf 9003002018649834291348) (lf 140204310257855)) (node (node (lf 14026940557) (lf 9150620972045170425880) (lf 14026940557) (lf 14026940557)) (node (lf 8523341879) (lf 9150621011627589025888) (lf 8523341879) (lf 8523341879)) (lf 14832853205) (lf 3408169)) (node (node (lf 10268876937) (lf 954863188104085558) (lf 10268876937) (lf 10268876937)) (node (lf 1477224663142137864) (lf 1103492970520854566) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 1603340847750594628) (lf 3162463)) (node (node (lf 15235080355) (lf 7822338321638029361206) (lf 15235080355) (lf 15235080355)) (node (lf 7449731147) (lf 7453250294686092181516) (lf 7449731147) (lf 7449731147)) (lf 1712305) (lf 136348770959400))) (node (node (node (lf 109961364504713) (lf 954857689203769368) (lf 109961364504713) (lf 109961364504713)) (node (lf 11879686289) (lf 9372062992111659581512) (lf 11879686289) (lf 11879686289)) (lf 66526426865737) (lf 3293443)) (node (node (lf 10403111059) (lf 918834384642424872) (lf 10403111059) (lf 10403111059)) (node (lf 5570601027) (lf 1103496267042521096) (lf 5570601027) (lf 5570601027)) (lf 15101321435) (lf 3359031)) (node (node (lf 1269901) (lf 954873083708735560) (lf 1269901) (lf 1269901)) (node (lf 119310502109321) (lf 134704134553680) (lf 119310502109321) (lf 119310502109321)) (lf 2023655) (lf 3359079)) (node (node (lf 1368103) (lf 8412724203990356328502) (lf 1368103) (lf 1368103)) (node (lf 101553310987325458780586000) (lf 855785094336987158) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1728691) (lf 139649520590974)))) (node (node (node (node (lf 1204363) (lf 981896874993221643) (lf 1204363) (lf 1204363)) (node (lf 1333088032240467976) (lf 1026932871938015296) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5704933443) (lf 909828290939273254) (lf 5704933443) (lf 5704933443)) (lf 2023607)) (node (node (lf 7527046280383705464964) (lf 8412616101106624823320) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802102669463) (lf 8265123246295321624660) (lf 135802102669463) (lf 135802102669463)) (lf 119311307448473) (lf 3260687)) (node (node (lf 30238650343447) (lf 1035937872303685672) (lf 30238650343447) (lf 30238650343447)) (node (lf 117111747289283) (lf 1103486372243030036) (lf 117111747289283) (lf 117111747289283)) (lf 15101321433) (lf 3408201)) (node (node (lf 6375596055) (lf 1035947772606201946) (lf 6375596055) (lf 6375596055)) (node (lf 59928820162635) (lf 7231862342004387381256) (lf 59928820162635) (lf 59928820162635)) (lf 15973564586) (lf 3539321))) (node (node (node (lf 4630683653) (lf 1035947770391609434) (lf 4630683653) (lf 4630683653)) (node (lf 846773498580074636) (lf 1117015860944044096) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12544200349672429731860) (lf 972885284000301124) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 2007229)) (node (node (lf 1695919) (lf 8265123213309972791320) (lf 1695919) (lf 1695919)) (node (lf 4228210715) (lf 8486511200076538052698) (lf 4228210715) (lf 4228210715)) (lf 999920078253867210) (lf 3162395)) (node (node (lf 48929945346057) (lf 1008926169741606952) (lf 48929945346057) (lf 48929945346057)) (node (lf 1646787) (lf 1103500666297057306) (lf 1646787) (lf 1646787)) (lf 1876195) (lf 3391829)) (node (node (lf 1843345) (lf 981884780365217846) (lf 1843345) (lf 1843345)) (node (lf 121510062301381) (lf 828743704692031500) (lf 121510062301381) (lf 121510062301381)) (lf 17114718383) (lf 83572212170776))) (node (node (node (lf 1122313) (lf 900803493189976088) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 9150539933640156676168) (lf 11745452199) (lf 11745452199)) (lf 2023641) (lf 1153061708849987774)) (node (node (lf 1450129) (lf 11543248936) (lf 1450129) (lf 1450129)) (node (lf 105015575691422) (lf 9371981942711529554020) (lf 105015575691422) (lf 105015575691422)) (lf 15101305037) (lf 3260715)) (node (node (lf 12416393353) (lf 1116992774689718326) (lf 12416393353) (lf 12416393353)) (node (lf 14564270277) (lf 1103492970789290026) (lf 14564270277) (lf 14564270277)) (lf 1603340847750348836) (lf 3342687)) (node (node (lf 2751766563) (lf 8486421108292781178934) (lf 2751766563) (lf 2751766563)) (node (lf 14966989007) (lf 972878683977744396) (lf 14966989007) (lf 14966989007)) (lf 974931) (lf 109962706092043))) (node (node (node (lf 352267) (lf 1035922482496585752) (lf 352267) (lf 352267)) (node (lf 100067571941522) (lf 8486457149184428113996) (lf 100067571941522) (lf 100067571941522)) (lf 53332287234073) (lf 3547567)) (node (node (lf 14161240211) (lf 1116992771199516712) (lf 14161240211) (lf 14161240211)) (node (lf 15235326147) (lf 1103464381473275916) (lf 15235326147) (lf 15235326147)) (lf 140202833862863) (lf 3359035)) (node (node (lf 12684845205) (lf 1035937877001551944) (lf 12684845205) (lf 12684845205)) (node (lf 14027399305) (lf 1103492972131467326) (lf 14027399305) (lf 14027399305)) (lf 1892581) (lf 3260783)) (node (node (lf 88859811120682653817520134) (lf 8486529194683838267446) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12396644407632368042000) (lf 828753601236353050) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2007253) (lf 1116992772475125814))))) (node (node (node (node (node (lf 286725) (lf 123151745286155) (lf 286725) (lf 286725)) (node (lf 127005875364007) (lf 918844280247222336) (lf 127005875364007) (lf 127005875364007)) (node (lf 123709085556937) (lf 7231871364596804927524) (lf 123709085556937) (lf 123709085556937)) (lf 8523800679)) (node (node (lf 1663115) (lf 8412535036313332006936) (lf 1663115) (lf 1663115)) (node (lf 1499191) (lf 8486484170782192386124) (lf 1499191) (lf 1499191)) (lf 14564368585) (lf 3260681)) (node (node (lf 5704425477) (lf 119852807749672) (lf 5704425477) (lf 5704425477)) (node (lf 15235375299) (lf 1103496267310956556) (lf 15235375299) (lf 15235375299)) (lf 17114587343) (lf 3350935)) (node (node (lf 1810581) (lf 1008918478260535372) (lf 1810581) (lf 1810581)) (node (lf 12175256455500821782538) (lf 1103503967650562116) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 2040037) (lf 3359091))) (node (node (node (lf 1597603) (lf 1008922874092453972) (lf 1597603) (lf 1597603)) (node (lf 11745452195) (lf 1008922871206674496) (lf 11745452195) (lf 11745452195)) (node (lf 1794259) (lf 7969849215037097885734) (lf 1794259) (lf 1794259)) (lf 25233924184)) (node (node (lf 647199) (lf 8265060162915189489688) (lf 647199) (lf 647199)) (node (lf 9076653869361651925142) (lf 8412724220483030745172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 52232909905947) (lf 3227925)) (node (node (lf 10256632915856606773254) (lf 1008918473160097832) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125908377215173) (lf 1103473178237517846) (lf 125908377215173) (lf 125908377215173)) (lf 15101272273) (lf 3244363)) (node (node (lf 1826975) (lf 1117015864433901664) (lf 1826975) (lf 1826975)) (node (lf 59928820162629) (lf 855785093397463048) (lf 59928820162629) (lf 59928820162629)) (lf 69826438291535) (lf 3416479))) (node (node (node (lf 13221568645) (lf 1117015860944044043) (lf 13221568645) (lf 13221568645)) (node (lf 7449485359) (lf 1117019159478976576) (lf 7449485359) (lf 7449485359)) (node (lf 121510599237829) (lf 1071975470918910040) (lf 121510599237829) (lf 121510599237829)) (lf 1720444884563640414)) (node (node (lf 5435957261) (lf 8412724187497681911832) (lf 5435957261) (lf 5435957261)) (node (lf 1548461) (lf 9371972930014716657754) (lf 1548461) (lf 1548461)) (lf 6510321755) (lf 3309861)) (node (node (lf 84122774184073) (lf 1144037459110920232) (lf 84122774184073) (lf 84122774184073)) (node (lf 126457663258818) (lf 1103492970386636836) (lf 126457663258818) (lf 126457663258818)) (lf 15504007331) (lf 3277145)) (node (node (lf 2886000675) (lf 1144014369366474806) (lf 2886000675) (lf 2886000675)) (node (lf 990904631520952460) (lf 7969660049559096819724) (lf 990904631520952460) (lf 990904631520952460)) (lf 2105583) (lf 1008889888743620632))) (node (node (node (lf 79791760533807327459983364) (lf 1026904284635398168) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040583343) (lf 8412724213885960978504) (lf 16040583343) (lf 16040583343)) (lf 1826967) (lf 17249067233)) (node (node (lf 1812111379) (lf 123156845821992) (lf 1812111379) (lf 1812111379)) (node (lf 1144019320927797406) (lf 1103464381204840456) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1826911) (lf 3309873)) (node (node (lf 6107160603) (lf 119858310889536) (lf 6107160603) (lf 6107160603)) (node (lf 14027399305) (lf 1103492971191943216) (lf 14027399305) (lf 14027399305)) (lf 1612353545167495266) (lf 3514795)) (node (node (lf 125905692565637) (lf 8486457137089800208438) (lf 125905692565637) (lf 125905692565637)) (node (lf 1827023) (lf 855785094202769428) (lf 1827023) (lf 1827023)) (lf 2007251) (lf 123156845821963)))) (node (node (node (node (lf 286739) (lf 136348770959424) (lf 286739) (lf 286739)) (node (lf 126456052433063) (lf 1026930672914726976) (lf 126456052433063) (lf 126456052433063)) (node (lf 14027432081) (lf 882806693040783396) (lf 14027432081) (lf 14027432081)) (lf 2040055)) (node (node (lf 9887797105876965343236) (lf 1008889885857677336) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1396180759362191382) (lf 9150593979034708475980) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 16711950553) (lf 3195149)) (node (node (lf 14295408787) (lf 136347495432232) (lf 14295408787) (lf 14295408787)) (node (lf 55530505183301) (lf 1103464382010146836) (lf 55530505183301) (lf 55530505183301)) (lf 53332690051161) (lf 3506497)) (node (node (lf 14832279693) (lf 1008922876307046484) (lf 14832279693) (lf 14832279693)) (node (lf 13758980291) (lf 1103503968992739416) (lf 13758980291) (lf 13758980291)) (lf 136354878750920) (lf 3252619))) (node (node (node (lf 1409359877) (lf 1035944471856726100) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 1144030862041055296) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 972878686393663536) (lf 14698569875) (lf 14698569875)) (lf 9445854497302812229816)) (node (node (lf 1433745) (lf 9371864807339775852568) (lf 1433745) (lf 1433745)) (node (lf 136901614297241) (lf 8486529211176512684116) (lf 136901614297241) (lf 136901614297241)) (lf 12765561280206010400794) (lf 3211543)) (node (node (lf 12282175639) (lf 1144026463994478632) (lf 12282175639) (lf 12282175639)) (node (lf 125908377182341) (lf 1103492969447112726) (lf 125908377182341) (lf 125908377182341)) (lf 1859683) (lf 3457357)) (node (node (lf 12819095703) (lf 1144039661221429348) (lf 12819095703) (lf 12819095703)) (node (lf 100344827939109294114947140) (lf 999900281473581064) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1958119) (lf 3539325))) (node (node (node (lf 11074183301) (lf 1144039658134208519) (lf 11074183301) (lf 11074183301)) (node (lf 4228243495) (lf 8043699260418551283784) (lf 4228243495) (lf 4228243495)) (lf 9003002018649834406036) (lf 141304358756543)) (node (node (lf 9731940489) (lf 8486529178191163850776) (lf 9731940489) (lf 9731940489)) (node (lf 69823350956087) (lf 8486529217773582450784) (lf 69823350956087) (lf 69823350956087)) (lf 6510321741) (lf 3260711)) (node (node (lf 12416393367) (lf 100067101376566) (lf 12416393367) (lf 12416393367)) (node (lf 48933166948361) (lf 1103478676869480486) (lf 48933166948361) (lf 48933166948361)) (lf 59930162520133) (lf 3473755)) (node (node (lf 15235063971) (lf 8412616117599299239990) (lf 15235063971) (lf 15235063971)) (node (lf 6376005711) (lf 7453178237092054122508) (lf 6376005711) (lf 6376005711)) (lf 17248936113) (lf 125351036780551))) (node (node (node (lf 900803498022609028) (lf 94568201060376) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1369129474381430800) (lf 9371972920119112007752) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 53332287332425) (lf 3195139)) (node (node (lf 10403094675) (lf 139649520484392) (lf 10403094675) (lf 10403094675)) (node (lf 21475369008) (lf 134702523547656) (lf 21475369008) (lf 21475369008)) (lf 12913153249393756454942) (lf 3473717)) (node (node (lf 14698111123) (lf 136350985551936) (lf 14698111123) (lf 14698111123)) (node (lf 14027399365) (lf 134702926594110) (lf 14027399365) (lf 14027399365)) (lf 15504007335) (lf 3457381)) (node (node (lf 125355399856260) (lf 8412697182392592056374) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535523156041) (lf 7674755343157132083220) (lf 44535523156041) (lf 44535523156041)) (lf 2023603) (lf 136350985707640)))) (node (node (node (node (lf 1204357) (lf 1117002668079775816) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 954875276826345536) (lf 26940786663433) (lf 26940786663433)) (node (lf 8265082710607389065360) (lf 828759099599880230) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 17114783927)) (node (node (lf 11610988677) (lf 7527172385566955733016) (lf 11610988677) (lf 11610988677)) (node (lf 105015777091751) (lf 9150621000632472748108) (lf 105015777091751) (lf 105015777091751)) (lf 16711884953) (lf 3162383)) (node (node (lf 14295408773) (lf 981894675969933352) (lf 14295408773) (lf 14295408773)) (node (lf 97926681079912863791333380) (lf 1103475377126588436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1585320401457348688) (lf 3195205)) (node (node (lf 4228112411) (lf 1144030865128407124) (lf 4228112411) (lf 4228112411)) (node (lf 8043708269824413548682) (lf 828743704423596040) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 15235375275) (lf 3449251))) (node (node (node (lf 2483134469) (lf 1026940568519524363) (lf 2483134469) (lf 2483134469)) (node (lf 846773498580123812) (lf 1117012562409111616) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 51132995624981) (lf 972881985465417790) (lf 51132995624981) (lf 51132995624981)) (lf 2105565)) (node (node (lf 1695883) (lf 8486457120597125791768) (lf 1695883) (lf 1695883)) (node (lf 136351858475160) (lf 9371981933915436531796) (lf 136351858475160) (lf 136351858475160)) (lf 122610245066907) (lf 3326231)) (node (node (lf 1253401) (lf 1035944469373550632) (lf 1253401) (lf 1253401)) (node (lf 8412670170696942895236) (lf 1103472078994309146) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 6913024067) (lf 3260753)) (node (node (lf 1843359) (lf 900819985864589366) (lf 1843359) (lf 1843359)) (node (lf 114912724082829) (lf 6124985642184786214924) (lf 114912724082829) (lf 114912724082829)) (lf 17114718439) (lf 3441023))) (node (node (node (lf 73735) (lf 1144050653250650123) (lf 73735) (lf 73735)) (node (lf 11879702695) (lf 8043735289215570313288) (lf 11879702695) (lf 11879702695)) (lf 1777875) (lf 140203773386943)) (node (node (lf 1187977) (lf 9371981900930087698456) (lf 1187977) (lf 1187977)) (node (lf 69823216672799) (lf 9371981940512506298464) (lf 69823216672799) (lf 69823216672799)) (lf 14832853197) (lf 3457321)) (node (node (lf 12416393365) (lf 981884785868357686) (lf 12416393365) (lf 12416393365)) (node (lf 1477229061188648968) (lf 1103496269055787046) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 1603340847750594596) (lf 3211615)) (node (node (lf 12013887651) (lf 8043699250522946633782) (lf 12013887651) (lf 12013887651)) (node (lf 7449862223) (lf 855785093665898508) (lf 7449862223) (lf 7449862223)) (lf 17248690353) (lf 139646432772107))) (node (node (node (lf 1138699) (lf 981879286968041496) (lf 1138699) (lf 1138699)) (node (lf 97318457409680) (lf 8043735291414593568844) (lf 97318457409680) (lf 97318457409680)) (lf 48933972287513) (lf 3318163)) (node (node (lf 12013723795) (lf 981884780365135912) (lf 12013723795) (lf 12013723795)) (node (lf 1614019) (lf 1103500665089097736) (lf 1614019) (lf 1614019)) (lf 140202833862875) (lf 3408183)) (node (node (lf 1548443) (lf 981894681473007688) (lf 1548443) (lf 1548443)) (node (lf 13490495625) (lf 134704671424600) (lf 13490495625) (lf 13490495625)) (lf 1892519) (lf 3408231)) (node (node (lf 56628540153895) (lf 8486511180285328752694) (lf 56628540153895) (lf 56628540153895)) (node (lf 12396576851988690042896) (lf 882806692101259286) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1108019663920054450) (lf 954863185889493046)))) (node (node (node (node (lf 1335435) (lf 1035940071326973963) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1035940071326974016) (lf 1400875) (lf 1400875)) (node (lf 1745107) (lf 936849888703545382) (lf 1745107) (lf 1745107)) (lf 2039929)) (node (node (lf 253969) (lf 9150485864056349065240) (lf 253969) (lf 253969)) (node (lf 105015642841255) (lf 8412697198885266473044) (lf 105015642841255) (lf 105015642841255)) (lf 136903762026649) (lf 3293455)) (node (node (lf 84022336846697872777953286) (lf 1117002666804314152) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125908377182403) (lf 1103489670777962516) (lf 125908377182403) (lf 125908377182403)) (lf 15101321425) (lf 3457353)) (node (node (lf 6375858207) (lf 1117012565899018330) (lf 6375858207) (lf 6375858207)) (node (lf 44535388921869) (lf 7969732104954111623176) (lf 44535388921869) (lf 44535388921869)) (lf 15168258218) (lf 3187075))) (node (node (node (lf 4630814725) (lf 1117012562409111563) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 1144037459110920256) (lf 1433647) (lf 1433647)) (node (lf 12544182333624451366932) (lf 999906881764573252) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1810621)) (node (node (lf 927837191354318986) (lf 8412697165899917639704) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 21072691242) (lf 9150593986731289870426) (lf 21072691242) (lf 21072691242)) (lf 999920078253867162) (lf 3195163)) (node (node (lf 48929945329673) (lf 1026940568519524392) (lf 48929945329673) (lf 48929945329673)) (node (lf 1695945) (lf 1103473179177041956) (lf 1695945) (lf 1695945)) (lf 15369789635) (lf 3424597)) (node (node (lf 123155906756752) (lf 1008906378532094006) (lf 123155906756752) (lf 123155906756752)) (node (lf 114912724033677) (lf 7010429357724455305228) (lf 114912724033677) (lf 114912724033677)) (lf 17114718439) (lf 94568200732683))) (node (node (node (lf 40134925950981) (lf 918817891967893528) (lf 40134925950981) (lf 40134925950981)) (node (lf 12819226795) (lf 9371900862525073948744) (lf 12819226795) (lf 12819226795)) (lf 1777815) (lf 1153061708313116862)) (node (node (lf 1712273) (lf 109962706092072) (lf 1712273) (lf 1712273)) (node (lf 139650796011694) (lf 9372063007504822370404) (lf 139650796011694) (lf 139650796011694)) (lf 1843421) (lf 3326251)) (node (node (lf 14563877001) (lf 1144014372453990454) (lf 14563877001) (lf 14563877001)) (node (lf 1646789) (lf 1103500667370799146) (lf 1646789) (lf 1646789)) (lf 15369789637) (lf 3375457)) (node (node (lf 55528088969251) (lf 9150503894947532996662) (lf 55528088969251) (lf 55528088969251)) (node (lf 16040730831) (lf 7453340366678639755276) (lf 16040730831) (lf 16040730831)) (lf 811091) (lf 109962706640968))) (node (node (node (lf 614411) (lf 1116987275789402136) (lf 614411) (lf 614411)) (node (lf 2523172) (lf 9150539935839179931724) (lf 2523172) (lf 2523172)) (lf 66526963769369) (lf 3383707)) (node (node (lf 7748434236364146507923) (lf 1144014369366392872) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1663171) (lf 1103472078054785036) (lf 1663171) (lf 1663171)) (lf 140202833862815) (lf 3391803)) (node (node (lf 12684845197) (lf 1117002670294368328) (lf 12684845197) (lf 12684845197)) (node (lf 14564270217) (lf 1103500668712976446) (lf 14564270217) (lf 14564270217)) (lf 16711999717) (lf 3285391)) (node (node (lf 88859811120685952419553286) (lf 9371972910223507357750) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912858317001) (lf 7453250302382673575962) (lf 114912858317001) (lf 114912858317001)) (lf 2023543) (lf 1144014369366392843))))) (node (node (node (node (node (lf 548871) (lf 123154631229504) (lf 548871) (lf 548871)) (node (lf 100067236438178) (lf 954873077803057216) (lf 100067236438178) (lf 100067236438178)) (node (lf 14027432137) (lf 828759099465662500) (lf 14027432137) (lf 14027432137)) (lf 8523800631)) (node (node (lf 1155085) (lf 900803493190172696) (lf 1155085) (lf 1155085)) (node (lf 34638307581975) (lf 9150566957436944203852) (lf 34638307581975) (lf 34638307581975)) (lf 16711885013) (lf 3293449)) (node (node (lf 10182981044251920580612) (lf 123151745286184) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1613893) (lf 1103500665357533196) (lf 1613893) (lf 1613893)) (lf 17114587295) (lf 3375425)) (node (node (lf 1548429) (lf 1117004869317623884) (lf 1548429) (lf 1548429)) (node (lf 12175256455500754599946) (lf 1103500669518282826) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1876169) (lf 3391859))) (node (node (node (lf 873787397950750852) (lf 1026937269984591883) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 783720904639398026) (lf 1026937269984591936) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728707) (lf 7674728331454972461094) (lf 1728707) (lf 1728707)) (lf 16712130777)) (node (node (lf 81605370723245044590002182) (lf 8412634115505134338072) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076626847213796245654) (lf 8486511196778003169364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 52232909840411) (lf 3277077)) (node (node (lf 100615582834835) (lf 1026932871938015272) (lf 100615582834835) (lf 100615582834835)) (node (lf 117111478853765) (lf 1103478675795738646) (lf 117111478853765) (lf 117111478853765)) (lf 17248821465) (lf 3293515)) (node (node (lf 10671579287) (lf 1144037462198173792) (lf 10671579287) (lf 10671579287)) (node (lf 44535388872717) (lf 882806691161735176) (lf 44535388872717) (lf 44535388872717)) (lf 1648378493358686254) (lf 3441021))) (node (node (node (lf 10000375941) (lf 1035953265466703883) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 1144040757645852736) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 7969876249829001691198) (lf 119311307415701) (lf 119311307415701)) (lf 1720444884563640382)) (node (node (lf 3288473609) (lf 8486511163792654336024) (lf 3288473609) (lf 3288473609)) (node (lf 1564735) (lf 9150621008329054142554) (lf 1564735) (lf 1564735)) (lf 6241869909) (lf 3162407)) (node (node (lf 101715094462613) (lf 1035953265466703912) (lf 101715094462613) (lf 101715094462613)) (node (lf 1646665) (lf 1103496268921569316) (lf 1646665) (lf 1646665)) (lf 1859779) (lf 3359067)) (node (node (lf 11208532131) (lf 7527172402059630149686) (lf 11208532131) (lf 11208532131)) (node (lf 990906280989720716) (lf 8191020978444014092300) (lf 990906280989720716) (lf 990906280989720716)) (lf 1958097) (lf 1035911484024225803))) (node (node (node (lf 79791760605864921497911300) (lf 1035911484024356888) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8781505959783715651750) (lf 9150593976835685220424) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 2023575) (lf 2105593)) (node (node (lf 5570207763) (lf 125355869110312) (lf 5570207763) (lf 5570207763)) (node (lf 175926223028272) (lf 1103472077786349576) (lf 175926223028272) (lf 175926223028272)) (lf 69825498701915) (lf 3375413)) (node (node (lf 10404368998033136959498) (lf 123156845822016) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1777865) (lf 1103496269726875696) (lf 1777865) (lf 1777865)) (lf 13208400242012121219110) (lf 3375461)) (node (node (lf 94569074278532) (lf 9150539923744552026166) (lf 94569074278532) (lf 94569074278532)) (node (lf 1958095) (lf 882806691967041556) (lf 1958095) (lf 1958095)) (lf 2007219) (lf 125355869429860)))) (node (node (node (node (lf 548883) (lf 918844280247222279) (lf 548883) (lf 548883)) (node (lf 1035927981531652258) (lf 1035937872303685696) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15101206729) (lf 936849888569327652) (lf 15101206729) (lf 15101206729)) (lf 16712130743)) (node (node (lf 11611021453) (lf 1026904284635594776) (lf 11611021453) (lf 11611021453)) (node (lf 105015777091763) (lf 9371954907919625748556) (lf 105015777091763) (lf 105015777091763)) (lf 15101272217) (lf 3244301)) (node (node (lf 10268876933) (lf 139646432968744) (lf 10268876933) (lf 10268876933)) (node (lf 55531042054213) (lf 1103466581033435156) (lf 55531042054213) (lf 55531042054213)) (lf 53332690018385) (lf 3522881)) (node (node (lf 990895282450497676) (lf 1026937274816561236) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 14698520779) (lf 1103512765085892696) (lf 14698520779) (lf 14698520779)) (lf 16040878283) (lf 3375481))) (node (node (node (lf 2483101701) (lf 1117009263874179083) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059301) (lf 1008926169741606976) (lf 103915460059301) (lf 103915460059301)) (node (lf 1744981) (lf 882809992917844030) (lf 1744981) (lf 1744981)) (lf 893021)) (node (node (lf 1695889) (lf 8043735262827291246616) (lf 1695889) (lf 1695889)) (node (lf 12416630936) (lf 9150611997831264501844) (lf 12416630936) (lf 12416630936)) (lf 122610379350219) (lf 3227927)) (node (node (lf 12282159251) (lf 981901273039798312) (lf 12282159251) (lf 12282159251)) (node (lf 8412670172896167502018) (lf 1103496267982045206) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 6913040483) (lf 3178833)) (node (node (lf 14966579351) (lf 1117019162968784998) (lf 14966579351) (lf 14966579351)) (node (lf 100344237589254090412032012) (lf 5534689831825006821388) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2089199) (lf 3359103))) (node (node (node (lf 13221666949) (lf 1117019159478976523) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 8265060189303468556360) (lf 7449468967) (lf 7449468967)) (lf 9002984002601856041108) (lf 140204310388959)) (node (node (lf 1187981) (lf 9150611964845915668504) (lf 1187981) (lf 1187981)) (node (lf 69823350956079) (lf 9150612004428334268512) (lf 69823350956079) (lf 69823350956079)) (lf 6241820749) (lf 3309863)) (node (node (lf 14563877015) (lf 900819992575541302) (lf 14563877015) (lf 14563877015)) (node (lf 48933703852041) (lf 134702523793446) (lf 48933703852041) (lf 48933703852041)) (lf 59930162520101) (lf 3490139)) (node (node (lf 11476983971) (lf 9150485880549023481910) (lf 11476983971) (lf 11476983971)) (node (lf 7449747535) (lf 828753600296828940) (lf 7449747535) (lf 7449747535)) (lf 2105553) (lf 126450682626055))) (node (node (node (lf 109960827576452) (lf 900814493675225112) (lf 109960827576452) (lf 109960827576452)) (node (lf 11215908654132681310224) (lf 9150620998433449492552) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 66526963769429) (lf 3252619)) (node (node (lf 12013707411) (lf 100059853537320) (lf 12013707411) (lf 12013707411)) (node (lf 1597507) (lf 1103486371437723656) (lf 1597507) (lf 1597507)) (lf 12913288357932668928030) (lf 3506485)) (node (node (lf 981871590588432522) (lf 139649520484416) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 114912455598217) (lf 134703329247300) (lf 114912455598217) (lf 114912455598217)) (lf 1958119) (lf 3506533)) (node (node (lf 1026915284114751620) (lf 9150566945342316298294) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53331750395977) (lf 828752501456273430) (lf 53331750395977) (lf 53331750395977)) (lf 1859795) (lf 139649520484359)))) (node (node (node (node (lf 1335429) (lf 1144024264971190283) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 981896874993221696) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728595) (lf 855785095410728998) (lf 1728595) (lf 1728595)) (lf 2023655)) (node (node (lf 13758472325) (lf 7822320290746845429784) (lf 13758472325) (lf 13758472325)) (node (lf 105015777091735) (lf 9371981929517390020684) (lf 105015777091735) (lf 105015777091735)) (lf 123709622493385) (lf 3211535)) (node (node (lf 954846693886673028) (lf 1008916274136809512) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 97926681115943860034904068) (lf 1103478675661520916) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1585320401323098192) (lf 3227973)) (node (node (lf 6375596059) (lf 1008926174841929818) (lf 6375596059) (lf 6375596059)) (node (lf 1679437) (lf 828744803935240200) (lf 1679437) (lf 1679437)) (lf 15973761226) (lf 3473785))) (node (node (node (lf 4630618117) (lf 1026940571136852058) (lf 4630618117) (lf 4630618117)) (node (lf 846773498580123788) (lf 1026943867054456896) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 48933972254741) (lf 999903583229689918) (lf 48933972254741) (lf 48933972254741)) (lf 2105533)) (node (node (lf 1433759) (lf 9150539907251877609496) (lf 1433759) (lf 1433759)) (node (lf 136351858475160) (lf 9372062998708729348180) (lf 136351858475160) (lf 136351858475160)) (lf 122610245001371) (lf 3408153)) (node (node (lf 13745439023113) (lf 1117009263874179112) (lf 13745439023113) (lf 13745439023113)) (node (lf 8412670172895966150788) (lf 134702523695130) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 6913024035) (lf 3342673)) (node (node (lf 1253521) (lf 918834384642506806) (lf 1253521) (lf 1253521)) (node (lf 121509793849541) (lf 6272559594774731063308) (lf 121509793849541) (lf 121509793849541)) (lf 16040911023) (lf 3506559))) (node (node (node (lf 188423) (lf 94568200863768) (lf 188423) (lf 188423)) (node (lf 12819243183) (lf 8265096218100487585864) (lf 12819243183) (lf 12819243183)) (lf 1827033) (lf 1153061708850118878)) (node (node (lf 11879456905) (lf 9372062965723380514840) (lf 11879456905) (lf 11879456905)) (node (lf 140200551833775) (lf 9372063005305799114848) (lf 140200551833775) (lf 140200551833775)) (lf 1810651) (lf 3195179)) (node (node (lf 14563877013) (lf 1026920782142144566) (lf 14563877013) (lf 14563877013)) (node (lf 12101460473106039078920) (lf 1103500667102363686) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1603336999258325028) (lf 3277151)) (node (node (lf 15235113123) (lf 8265060179407863906358) (lf 15235113123) (lf 15235113123)) (node (lf 14027448523) (lf 882806691430170636) (lf 14027448523) (lf 14027448523)) (lf 140753461969072) (lf 11543248907))) (node (node (node (lf 106507) (lf 1008900884732313624) (lf 106507) (lf 106507)) (node (lf 12282388643) (lf 8265096220299510841420) (lf 12282388643) (lf 12282388643)) (lf 66526426865689) (lf 3449251)) (node (node (lf 14161207443) (lf 1026920777309929512) (lf 14161207443) (lf 14161207443)) (node (lf 13624713411) (lf 1103512759717183496) (lf 13624713411) (lf 13624713411)) (lf 15101321423) (lf 3424567)) (node (node (lf 1810587) (lf 1008916279237279816) (lf 1810587) (lf 1810587)) (node (lf 14564335817) (lf 134705074077790) (lf 14564335817) (lf 14564335817)) (lf 16040911075) (lf 3457383)) (node (node (lf 88858040197222780681601030) (lf 9150593966940080570422) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12396644407632502292496) (lf 936849887629803542) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2040053) (lf 1008906381418037302)))) (node (node (node (node (lf 1597579) (lf 1117004865827602443) (lf 1597579) (lf 1597579)) (node (lf 1342097980609806346) (lf 1117004865827602496) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14698586323) (lf 972878685722574886) (lf 14698586323) (lf 14698586323)) (lf 206716307161176)) (node (node (lf 647185) (lf 9371846792941266337816) (lf 647185) (lf 647185)) (node (lf 105015642841239) (lf 8486484175180238897236) (lf 105015642841239) (lf 105015642841239)) (lf 136904298930329) (lf 3326223)) (node (node (lf 10256524826167014998022) (lf 1144024264971190312) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 117111747322053) (lf 1103496267847827476) (lf 117111747322053) (lf 117111747322053)) (lf 17248821471) (lf 3490121)) (node (node (lf 1302683) (lf 1144034163663290458) (lf 1302683) (lf 1302683)) (node (lf 42336231399437) (lf 828753600028393480) (lf 42336231399437) (lf 42336231399437)) (lf 130857051963562) (lf 3219847))) (node (node (node (lf 9463472261) (lf 1144034160575987723) (lf 9463472261) (lf 9463472261)) (node (lf 3288719403) (lf 1035953265466703936) (lf 3288719403) (lf 3288719403)) (node (lf 12544200348022960848916) (lf 936859785516154954) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 140753864720572)) (node (node (lf 1187857) (lf 8486484142194890063896) (lf 1187857) (lf 1187857)) (node (lf 21072691226) (lf 9371954915616207143002) (lf 21072691226) (lf 21072691226)) (lf 999920078253801626) (lf 3244315)) (node (node (lf 1261056275853262868) (lf 1117012562409111592) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1892553) (lf 1103478676735262756) (lf 1892553) (lf 1892553)) (lf 15369789603) (lf 3473749)) (node (node (lf 1335331) (lf 1026920777310011446) (lf 1335331) (lf 1335331)) (node (lf 990906280989769924) (lf 7231790286609372577804) (lf 990906280989769924) (lf 990906280989769924)) (lf 16040911055) (lf 94568201674776))) (node (node (node (lf 40134926016521) (lf 954846689523728408) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040452267) (lf 8412697192288196706376) (lf 16040452267) (lf 16040452267)) (lf 1827027) (lf 1148553160883421374)) (node (node (lf 14027202705) (lf 112161729380392) (lf 14027202705) (lf 14027202705)) (node (lf 139650796011678) (lf 9372063008604333998182) (lf 139650796011678) (lf 139650796011678)) (lf 14832804045) (lf 3178801)) (node (node (lf 14564139161) (lf 109962706092096) (lf 14564139161) (lf 14564139161)) (node (lf 13490495625) (lf 134702523875376) (lf 13490495625) (lf 13490495625)) (lf 15369543845) (lf 3408225)) (node (node (lf 6778331173) (lf 9371864823832450269238) (lf 6778331173) (lf 6778331173)) (node (lf 1695947) (lf 7969876222341210996748) (lf 1695947) (lf 1695947)) (lf 203417570787410) (lf 116559775957003))) (node (node (node (lf 1155211) (lf 1144008873553674264) (lf 1155211) (lf 1155211)) (node (lf 2523156) (lf 9371900864724097204300) (lf 2523156) (lf 2523156)) (lf 66526426767385) (lf 3178761)) (node (node (lf 1220629) (lf 109955995140136) (lf 1220629) (lf 1220629)) (node (lf 1728707) (lf 1103473177566429196) (lf 1728707) (lf 1728707)) (lf 14967070927) (lf 3440955)) (node (node (lf 14832328845) (lf 1144024268058640456) (lf 14832328845) (lf 14832328845)) (node (lf 1663051) (lf 1103492972534120516) (lf 1663051) (lf 1663051)) (lf 2040039) (lf 3309935)) (node (node (lf 88859811120685952352403462) (lf 9150620988537844842550) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448525) (lf 936849887898239002) (lf 14027448525) (lf 14027448525)) (lf 8523817079) (lf 112159514787904))))))
set_option maxRecDepth 524288 in
private def p26632 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aea6dbc081035636da6e4c1df18b9371e0d08299026537160e382630ae315c41044dc3834202f234dc1c703d9029e053869b0efa1d5c2764dc187b6175a6dfc465055536f634d80a69b770dac0374db987b202f26dbc0df1b6b0f6c05e4db3826600546a64db1828a01aa353c77d0d4d36be1ae83449b2315d41044695814e364434a4dad842a34ca6adcd5b04f9349669280a69a03091c68047238f3e1c8a6d5c08304a602f26d4c055014e1a543ce867f00ce00140f84da784e602f26d2c2550179368e1a583f29b37065403c8d9a9b43033c05e4d9f81b602f26cec2870d9d366e07482870cdd366612e82e09b2f02141eb80df01790236015808c8d3b029c34e87590efe16aa6cac2731b27023c11d46998d32029a6c8c79d0e5e0fd234cc6990d06019a34fc69f014d363e32184f09b1b1a0c3994d8b8d2a029a6c4c36708d107c60f881f89b0f18ac15947878f4a1e1c2ef4d2980aa084c01780628dc71a0c3714d0d813208e2367c0551a521d6436781f7001a00146864d2980aa1a1c3598d289a4b34940fe4d858d5e1afa34bc011014e1a5c33647178f1a1c5a6c1c1e903da36060e482369aff03ac6a34d7d809208c46bdc1c903cd35e60aa82b89aef0154060808900ca35d6341868e9ae70b2c1734d718f661bf63d286fc8db71df436d4d6f8f221ba63d286e904fd35b631582b89ad71cdc38286929ad31e4c3854d67859634fa6b2c79105bd358e024818e9ac318846afc6310f221e943d146d58dda1e0c36a4d5d84fe356e37887110f360b7a66fc41908ee131c66f46798cf21d023a4c7a50e913566301862099831abc36c46fb99821bea6a9c2e91aa61c226abc5db0c91188e28987610c451e4e3ca87929aab1a74053473b8f4a1cea6a9c7a50dfa0afa383c2e70e0e1bea6a8c40b0bad353e16982be8f5f1ec43d78cd68d471a8c3cf86809a9b03540a5806a9a9709941704d4987ba02f26a3c1ad052e04ca6a2c6031a6d350e06c837b00e535060d880bc8d971e3436546838f1a1a0a69ac059042a34d208fc057023d19be02b866e9a7f09f465982be9a7b1ec437d4d3b81ba14940de4d3981720b9269bc27d19aa1882647c041191d34d601680628d1b1e7c3464d338dbe09aa678ccf10c9119f633e87af0c91341e2aa85df1a0e1d9a695c07b00b20714695821f0daf1b243cf86d69a4b34943654d3180b234aa697c0c304d534b634c80a69a5707140fc4d2980c6000c08e46e18d1a1e7c3704d27810a0f5c05e46e58dca029a357c78d0d5d34963c686988dcb1a6c646811c8cdf029c34c866f0d5e0492136c0a70d3a09b433ac6750dc91aae3ce86aa9a4716040374d1380ae344a690c13500d533fe03180a719fe19fa685c77d0d811b1e68586c69a3f064c08e4d1d84c20a9a68dc79d0d8d1af63cf86bc8d2f1e7c34b4d1984ae0b8268bc0ab04e934560d182e09a2703a4688c0a70d3219bc357811e9a1f03ac09946b18d621df43664d0d823a018c3558d0b8f3a19fa684c79f0d45341e3d887849a0b19d43674d03807e01aa0f8c6cf014e19d434e41e983d2005c0f8416f810205ba680c1c503ed05be079816e8dbf029c36f8cff8f3a1a5267ec26119f7071c1034cf9838e082267bc15d00e133462ff8cd10c8d33d601281e686df01141b74cf38c8e33c63d7867d0f431e843184cef810205ba62cc5ff18b133b61a28ceb87ca11a216fc5ff0c410b7616f80b705b933a605c82e099cf131c6574ce58cc616d432c46f98bf60c7c26f844a8cf719ec37c4cb399661bea671c5fb090e18b2670c1d103a617d266fc43b19bb1d0431186798cf21e62668c7af0cfa3342048c091078d336e18383c699b3180430f4cd78bfe1922651cca30df533563c88cd38f4a1ba233bc7930cee1c2c1734cd18f1e187a667c26905cd333607f827e99971adc0a04cc98ec619e438682e8998f17fc3114cc5839a009a383c67d0e0d330e3038648998319f465fc70705d132f6174828b19771c1c379c7b10de532e6288873b0f4a1d7a65bc5fb083a1224270811108991bae37582e90cee1c2a65ac7af19671ec43734cb189c218fa642c27f0c6232143754caf883210ea656c4d50c7d32ae0fa82888f131e242ef4ca9881a175a39ec7950e79329e30586588d7319e435c4ca58e9e1d943804ca38f621e3a650c0db04e9327e3ca86ea993b09741134c9b89aa0e3c1df4c998a221d863c987950ec1325e30382cd051108be0e4822f044d3256232845f01f914a617e8528992709ac363879d0dbd324630b8344991f03540a9806c991b1df4358456b868a15ac2b9c5730be9322e05a80269913156c643c6310ed632163ca87a6839b072c0e685f49907057c2504c8187d202f263fc4db078531f62f485ef08d131ee273851498f303540ae837300d931de0ab84a08ea71e743a94c7589b60f1a639c5f70c1618b2638c0d700dd31be1ba806e8a5302141ef83948a4714a4291863e98db11a430b8c6a98cf021417b8c6698d70f641ac8c6985ea0d121b7c0d906de01ba633c3b307ae0e52632c63105ce1e8c3d2870898c7138c630c2c50c7d1d1e25486310e8e1ec43d04c5f839e089a62ec6210aaa1e443b4c7a50ed1316e26d863e98b318843238c578f1e31563d887ae98a711e43124c518c06188a211c4210846009a627c2c9057931360e7825b041d) (q (ReplayFast.packedGroup 6 0x3ad442788478bee2076333863e8f4f034c04d475180960ee417b83308e9b1d043d3472d8ea21c0c74243af875e137442043af898639f4261807d00ee1d3439688471072135440e83ef06160eba423c74b0e7a11b42618eb5109e106421c830f108d0ec675a884f1606214c03c807d00ee3adc41c8ea90986137c26c881d10820fbc255874d0e5a0ec42d088478b0a211a75cc4e7098a144a75bc4d3083e113275acea70f222c0c16f88529d671cec3b485530bba10e2758c41d09061132160c2cb05813abe30d82a49d5b10742274eab859a0a2a754c41d08993a9e37e8e849d4b0ca42b04ea3871e3972750c0ff1d3f3a1437f8c9f04fd3a76335863e9d3734f47424e998a76165a74bc4d5071e12ea74ac61b025a12242344e9389c2112a255c4e709553a4603c807d1cd610643a5873d08753a3e3c8861e9607198c5814e8d822a114229fc53f0a7a009a745c3eb0a213a262378439060e0f1c1f585169d0f109425e4e8580f201ec1614da784e2369a741ce830cad39ae2638e6a9d0716ec2dc8e749d0316ec05e4e7f9ad20ba2581cb03108213e430986570b7216ec03a8e75837606d405e4b039cea18bc5818e7f0e021d3c73ec07900fa138426b8e7c9cff184c03c807b0b5e196416382c09cfb20e4735882a9cf30b1c1744b039cea18bc309807900fa01dc03d8e79108e168440e87e90b5e0b1404c86570cb218fc58184e5058e0e3c16088390e021d3c2554e798bf239e273dc25d045d39d673a84c3099620ac2fd8e798c7e39de16287e89ceb01e403d8e738f4234f41614e718b5e1962737cd5f0c3d39b61ed8413017939ae20c84ac9cd301f41e987649b4301fc6d04e6789aa13026dac1a501ba36d2732c6ab0d15398e2a085969cc313fc21284ba9cbf184c32c4c6f808a31ba72ec42509a213cc25d4e0b818a00dc7054e5b830a060c2934e59830e18fa72bc1a103790de61bc80729ba315246e84e5584263402729c6150cad3946334863e9c9f13e4295429b85260a6c17fc30105fe17d2726c4db077d392e3ab84ee9c9306240c385d49c8f0f641a24e45883a112a721c41909511eae3d580629c83070469486c703ed38fe1b4806c9c7b14740de4e3b8c26199427c865a9c7300ac1a583a71c6f019471acd75011538ce1a780651c631a2439b83f89c5f06bc0994e2d8ba218fa715c5cd0c7d38a665d82e68b87170c32b4e278b5e166a6f4c247038a01ec02c8d2d0d9637a2712c4c50f09388e1258d2c9c4306c416d4e1f89be18fa2eac5d50c7d32060d88c809c3b15042ce46f9890a107437c4e1b8b6202f270cc2c50471385e17c8334990309946404e158a761672709cd09020d384635d81669c1f09f4706ccb30579382e1d3808a86e70dcc0384e098d56377a703c02503d9381613e8cd30e120b9a701c6b103fd380608f8671991a19c26ffc3d9082937f60c6818b1bd937ee2c281e89bf30bd41984df7804a0cca6fac34f00d137ce21b81069be3193431f4d85823e36140b34def8caa0b726f6c5cf0c7d37ae68d8de983ee379e14282da9bcb1a0c03345278a4e18fa6f1c3e718d1362e063834f1b15378630986569bbf064c074811e9bbb1c3c3184ddb85ea0d7419a4dd98caa09941714dd784ca0b6a6e3c2f50669368e3188d9b8e1e0ba217cc2fb05f217d26c7c1970ec9362e1e783f498e719846394d778cca184c27c86569a571aac08f4d2581aa054c020806a8f63037420a47ab8f561a023d6c785193e09f2364c6c90f571a3404447a98d9a323409247a58dce09f23d1c61b05551e7e30d82a285531abc09242a1854217b415441f180b207c23cec0591a491e560648da28f1b0f546c74789849a366a3c1c0771aed023603b808c8f03091c695406780aa019a031c05500c5019602a806480d3015403441f780b207da10fc07b043d059e03c8166811301dc044438380fa0e0a0fdc05903f507fe02c81fe83f301640fc41fd80b207f2092c0570249048602b81208247015c091411d80ae04721c0c07d07010e1603e8384811701dc045438780fa0e1a3bfc14d1b8d1df63ca87888def1e5437b476b8f2a1daa3bcc7a50f451cae3d2872a8d871e3436146a58f1a1a923b2c79d1b151c863ce87788e231e74390470f8e221c3a381c7110e051bc638886f08ec71d943b1474f8eca1d3a3a0c7650e811c7e3b2871e8eef1e0c3bb472d8f061cb238ec7830e391db63c1876c8ce71ec433947738f621dca382c7050f011d6e382875a8e6f1c1439b47198e0a1c623acc7590efd1b163ac86c48eaf1df43ab47458efa1d12336c79f0cd91c563cf87148c631eb431847a78f5618c23d1c7a30c611e2e3d486308f0b1e9c31845df8f16177a339c7850bbd004633980108ce319c4008466d8cda0042680c0591a01347e07480571a3d340e0668d0299c718346714c9d81063272117c083045d0e560428394813701fc04d42278106089a62fc08318bd11362fd844c8ac317e42b044538bf6114a227c5fb089d112e2fd844a88a317ec228462d8bee18b26bfc1471afd31c60218c7098f3011463c4d4d807e35326eac1a1029a04ca6e9c1a10286343a6e8c547004d34d60638d349b9f171431f4db38342052c6d94dcd842209aa690c03f019a34826e5c5090db71094260465d8cc61972360c6db0d811ca638287289b6301046d846bb8f3a) (ReplayFast.packedGroup 6 0xb1474e4fd580320bdc7b44fd38bd2178c2f78ce104aa08227e8c0451f9f0dd40364f9b8b42154a7a0c6010a5e3d0431046c38a5e3e6c31041e18d1e1b0c0f04fbd9f7a18927e6c4e108a13f2e263841908713ef63c884c708323ef27e4c0ff1d613f0668281f89d8b038c7628fc09f8f079c2b04fc589c60f127e1c6630cad3f06356811e9f7f0a146834fbd8e7610e27ddc4cb0a2d384e70986ac9f73198c31f4fb78bd617cc1554fb5830e37b2362c6c503c135a6071811e85d70bac6b486249f673adc1984fb189c23eaa7d7c15f057135b60af8d6c9f5b138475446bf8066041a352c6a50d7d3eae20e84508d6b13b43ad86b49f1f0b147c74fa9872e0fda7d3c1c103ed19e633c86249f4b031c10a82410eca344433f800300c53e8e0e281f09a63091c6984e41842639027d0c7af05bd3e7e20e84989f3b084c6074f9b8ce61e3a7ccc4b719dd3e5e29785529f2b09346ce4f9399a60a0a7c8c4df1d513e3e2fc863e9f1b17fc3224f8b871e165a7c4c099078d3e1e1658cd69a27064c6894f8583be09f27c1cd6f0c493e0626585129eff13146784f7d82061102371cf0b04f909ae371826a97f30b1c1554beb8e2a0c4a3d4c7a903fd20e65d68bf9026e2faa3aec8390eb93dee1668cc31ef30b9c7bbc70f0f713dd611482749ee7135c31f4f718cc2338a603c2150426301a7b7c37d00e53db612081f09ed7070412781f89ed33a4c08b4f6787e637966f2873286e701141b94c8b99160d127b2c3e706893d8e2a0859e99f315d467c4f618cc6170a7afc0b9015e053c0de4f5d87723d6e17b83949eb303940b34f578c2a196225ac4b519dd3d5667082068e4f0e0c2d387590e4d3d4e02b819b1aa93d4621383050be93d3e25b85289e9b091c0ff4f4b833204927a4c4d5071239827a3c0cd00dd1b467a386d08dbb087c36e8f478e0a169a784cf090b4d3c7673f86248aef13e46bb8e3b0cca120c7588f1d0a56374c14f841d0bf6112c63585770be93d160b182be9e87082400e80bc9e831e443b485529e7f16d430886569e7b107479dc61b0be93cce2d08f329e7301040384f37861e0a0421e85dd0ab23c2c13f42818e861bc41404f15825a186c78a8f348877176c21d4f35884a0ec425d4f33861a154a798c1a31d8508be29d8e15045e165a797c38f07893cb629d82210b313cae31a838b07853ca626284e709513c9e1628099046d3c9616682e89e4702140418e1c99cb18446724f21810a020426b84be9e3f123477f4f0789b63c1a78ec41d09f2184c2344405810a020c70a807f003e004c20245df8bbe3c6e3a084389e33138c1e14f178b46191a78ac49308d13c162688f04880b0f141e1840506693c4e13f86f10f36187a788c07f0026020c00e81ed04713c3e03f8083046d3c3624b844a9e171db43764eb189b23ac2784c7591aa93b5e76b87909e0f021403f840b07853c16042808109ea12fa657c471195d3c06042808109a63c0221dc43b1e0709fc37887429e03107c2604ddd80fe020c11c4cbd8056018a618c4951853199c77f4c018f161db42a9482184722036009801d03d9201e04280831c4d1fee30187fa85171fdc14547fb8516187c3fbc67b0f351fd60158e368743006c05881330232053c0a683a10fea02c405982da8feb203465b87f50ff6200c23781b9100d1fd665b87f508de06e43fb480d810602046008c29057630d23fdc603059232f21d0c01b016204cc0a6814f074218dc1628eff0fd90e8600d80b10266053c059808500fe02046e98dd505b6063c31a84c309c63bfc41087fb101a0b245ea8c3105d20e846ee4eff8c1a18b277ec77d0f691d363a684389df716bc2eb4ef984b6073c1044ef784aa33e277ac04b01353bce4998921061a244a778c7a11ddf34f415e4eed83aa075c2fa4eeb80f608fc6aa47a7858a1e9a6d7c2f51b5d3ba6126819d1a5913be28784ee9dcf18143234ee581b63b8e0d180bc9dc3036c76fc1a501793b7661d834b18813b6e12982290392089a76cc2e90e123b5e669827c8f5f1ebc3c74ed5873a0e645df4ed1856e18340d18ed09da72f1409d8bae9da306f424686691d993b3e334860d091a3b36157862c9d9703740678bc29bb30a146ec82ae9d9300ac1ce808a8703129c1c04e69809a045a0b2c579041d001e1e9824b018a0e74045868b0e220e0c1c2800702ca39a2763c6810d1a0236060808c9d8b1a340454ea181920f2c6884dd98be217b42f9815f029a0a140d1846907ca3a847618dd89be700ec6f94ec38106097405e4dd9834637642cc4ec18d4a041a75fc1891cb11a8e1a684370d46019275ec0e301d22ec275dc25705b51a8e35181069d6b03e46774ea183460a14748c0ad05b5344602b8d109cfb01442af81ec9cef014401343b187be0ec2683c1a918af097416d4b038906122c198485381a2026a427cc9f0e1521061698c5118ae192241ccc550c8920ae29785548fd314bc68347b78ec61eda3e3c4d90c7d126626c844a875f12641d78eb50b16213a24cc7e910723ad442784991082214c23584c51d6a213c748849502061f1a24cceb5109e1fa441c846b093e12643e3882b098e040c7484853890e20aa409c41f08951fa673b84d710a508be12f822e87630bf41a243af9d420eba19cc09904750cbe197801906710ebe40983b110561fa416283af10a7))) (q (q (ReplayFast.packedGroup 6 0x44d689a847308ee21ba89ac97308fe21ca460c8c1099222aa899c2b9054144c6869861e85c7095c171512f89f23ff2894d1291c7544b63da904c9c9f1994727512b89ba211a894cf1f037206ec7685067859a419c8264aa19542131c2648a7c95432a842678a869d071994741512789c21132892c6f10f363562891c5511f953f8e37185548a87185c2fa85431fc51ebe2ff87aea243132c497511f88d63aa288ec4851d511df6303877ca00f11bc26590068cb3198c32c511b8cc63d5a88cc0cb048a34ca88bc311061e293a847d08f1555445604280bca22703fc888c4e12215443e0ef88e2a21b132c2628aa2a217121c7545109820632123aec75d0a25441e26590a0a20b4004881ccb504f94406088849d089943fe3028cf0a1fb132c2628a9ca1f711b41878fcaa1f30ba4427c84f04fd126e0fa856688130c7c24d43fd87fa102287bc0d500e5410e1888fcb2086156a87ac46907ca1422879c047022d43c60818440a1df11ec52d50ed81721052875c6110cb143a62d182c7194d439e213905e99730c2c1f7846d0e9732e47e5473d8e961cf47e550e58096063a657c1031e0632ba871c4d7108d33d60288cf5066143862718846a11b11dc8464a9b89ca196a540ca81153533763018cdd1f95326664c861e8f4704b43d14a9b953613342628a74953729dc2648a9aa1bb437444e50df88de11cc23b8898a1bb11c423a8a66a1b72aac23c8a5ca1b32aac23e88b8a1af180c1444c6d9ba631b286aca2508f2281a44ec8c9113a11b445b502589964092869c5ff0c0618045004fc7804a006429e8fc6a1a3138408881b71dea063a867c3e107c641e2866c0a9016206f2865c08100fe063a750c07d1d41432626684c51145431e0c780cf0379431626684c513a93ee62fc8fb8a18711f423c90c1996e227a24dc4e10222126c22950bd882e42f285fc4e1216b107485a4f79a09a0b347bc50bd999a11424f5c9eb0992275a256c163095941e63309078a07b40f431250bb9e1620aa85cc4cd098a2a0a85bc1df11c942d6243844aa16742cc26484c5151942ce55e84cd150d42c630c85450be942be0ef88ea828301840a050ad89be025c19583c6a15742ac50c84c9145d42ae26284cd142d42a60278332a14f126c22650a595a2133454950a389a6107c028804d08a142864c584c5131919de33b8620a13f09a4176509d9e361dba84dc1df11b5024620684e3012142662d083110e99425e236830f087142560288334a1271374295509186223aca540c4c7099e132c540508f898e132c55f508d820610ea83dc46f13e5136e26d907aa1171b8c41544419e061102844c1df11d93176297860118b9421e3048672a10b0b1c667508383be2382840ced718a141fe212907d8c3604b4234507b881614aa83cc60b0cad41de3008620a0eb0fac2d185d6860b009400c8304a0e302ec0579070a0e71e143b58f9aa0e309d48354305860a0bdc7e3506f8ac2161c198506d84d208d221dc43b1e2541ae1eb83e30bad41a62d08f40a0cf366c3dc5065990e1552831c0850846112c22682f7021a009a66accd50c4941868308a6508fe2312830c47908fa226a82fc6130be93a3626f832b1d1941761649018a0b719848055059859a406282bc1a905c1415606c806ea0a7008c00c8116a01b17448064409881202f2828c10304fd39462fb8e5099bf040c66f4e8988de3a24312504f85722d02826c607059a191a825c1b30179412607f8163031d3a2627187910f321cec3b18e88a08f369c2eb504585960b7c65182bc994b329473550438e821dba80bd0170f69410665a8646a07f3b5c312503d9f261e4281dc4191e5140e621485f4a06f182c7b05035858e3e82819ceb30f2140c62f7812f01f940be097842901f940b62738fa0a05737b41e3502981961a5276ecedd1755409e00c81eca04b11bc2205023809a08ea810c0b703791d863b0862499670b0c659827ca03f369c11d47078e0e0af23d7c7af0c3d407602883c6a0370c8c1e34d6f9ade314280cce7f18a1405e3c982dea02b067c05e4d658ef23592809c6fd189d4046236846f14d5403e30685f4a01b157c11d428185021102805c60b0cb540262ff8e6ea00f357c312500585622dd2801c6171dd93d9e0648f668e4f0f4c3934f1d88fa3c72420c60710813c562128f1484df032c1374ee980b23ba2277c3cd09dd1afe07286be9e7b00d40454caf898e32ba797c4d51e5d3c362fd8f3c9dcb095c77244ab898a12aa71cc0c51c711e360ce878c8f0700ac3c14c7b898a31ea148c4d91e1907460e8829083d701440f54f6f82ba3dba7efc1ab1fbd3e262718f88880b136c20245778c2615da0b2c26302c940061668cc29fff035c6dd44b5835612d27e9c56d1fa53c7e3348f1e9ffb198c79f4f47807e3d1a653c661194d317e12d8c5e9ff712147224497892e14aa7fcc2c71ead3fde12a820c9feb008400a81ec85230a441054ff3838e082a7f8c2ff1c8d3fbe36380629e9b07147a64fed86220c3c4884feb95660c4454a47ab80561eaa25ac0fb09693fa635881229fcf070412681f683d708a42af81c903d53f9620f84bc9fc715140134fe18ade3d923d5c0c10f5512e607d84b919dd3dbe06a8f6e9ca70b8472982da9fbf0f8425b85089fbb03cc6a34fdb8a8e0e342cb4fd981b606f413a8fd789ba) (ReplayFast.packedGroup 6 0x1840818b9490db21b482282cb043a46ac668486d92c6357408181b910d908be2bd853b1ace15847d583b1045d3eae29d8fab1acf359c8ee8307065226cc4c489a711da25fc31283ef0f2e1c741ab8061226d385618e842108a1359e2bd8d669af716b42cc4d67a3ba47446be853b1af614ec6b38561076246926b3d14d0a7647742fc831d065a25b46b38e151d32087404185a30cf645668bf91589acf25b4196831d0a7617e4042867b21a1192e1658e0d1ace09f410e81630dce166425e8c550b461394325467b91d6476433d50d1865a434431b91cca29b14ec8ee91d11afa45346bdc3291d4a0f1c2e385991af6107474651eda34a46c48d781c923653eae2b091dd23a217e47d551cda39a4592868d0d1236145368a691dca1a346bc05d80b9044e008467790d122a14536663853b229a15840ec8ed69f5718fc2e285991af604547d5514d998e1e5c38e8307229a1e4437e853b059633442d185992377087415e5165a39646ea8a6c96112be236c4b383ef06ae018465b886ca073185c81c467b935e256c8a686f50cf61bf43dc8c4f22ca47ae10e91aa986f30dc55484cd14f930de26584cf1519270e8ab8c37138546f629d91bd236d47a61d891b6a37b1584027906ea2d345a455584cf151d46e604291bca0df46e483751e79d0e3c540b1895d23cb0b2415f51e392c6132c4b351e19cb218928eed1d11afa47848ee8e990b8e0f0a8f0d1d10bf2477474c8dcf045e46da8efc1d904f90b0e0b1821d058547762bd83b0a3b7132c2668a1485470a8c3d182b8a3b345f479d514182da450279dc4251e75372e6e584bea39302ec8e451d784a609642cc4edb8a763b6c8db83050b9241bc2cc801723ab094c11351d383ea28ca8e8c4e309c2135c31a91cfa39e471e8e391d0a1db02ac87651d1987646bc8db4d17816e345a8e7cedb239547366bd91b0a39714ec2b085c91d32166417b8253072a47260578274a38f46948d78c3b8b6241ac74c4bdb97b6310461d8edd074e29428e2cbdb188230ec76e83a714a5470e0d380f30265470605680bb082a175a76dcedb0a7617242cc51bf835233ba8dec2f7004d46ee17b906b072946e617b8560a36f3a6429d9181236b005c012906ea36702ec11351b18a7616642ce85b1235f0c141ca51ad86060e528a5c53b2295459e3248cc322cd35f66be85f9234d46ae2d18598a34f061c8a144a58dfa1e1c25282bea30709841044d7d9afa109426b857b076212ec73085032305467e1f2834482d30aac15840fd82d2068407e51639cfe0b7a755c6071d553f1e1648a029afb3f1c8cf91630bf214ec2b08049234a469c2718d7ca3530b7c72cc79b0e1e46626becd7d0b32171472c51a7813602bc1ca51a58a763a642ce81c923013f1e8cf91631f8d468e1c98e98a33f14ec8cf51a182d612f28cfd1630ac208c48a5519d99a6466e384919985960ba28cbc2cb1db146562fc8dcf1d31464e4e489cb08de273a145c5ff0516331a8c8c90709ce24128c7c61922fa17d28b9c2cb22e5463684089d098a73b5c629490f805a019247ec8fd0592243a8afc2d3057923be16982cb11dd301e8af8b99180e300a886c2cb1455423e886908ea31702b405582e0835b186c3d182b9035946062ce85b3044d45be4bb846f12e5458e8b19181077245ba8c4cf0d22fb09dc8be4c59859631628c3c97d134a11b44c95139a27226ca8c2c425229d460e0b98dcaa303458c2fc8e990b8a45bc2718e58a2ff2694273899ca2b3405c8ac516f819e3bd28acd15912d9457e8b7915ea297452c2cc517d84f2009a8bdc3db082945e61318208a2ef45dc44b847d14ad45de23b846f11313e9602c8fa4a2eb17fc30f878f18aa3e1a8b9c2d3138506b615381ad054543be23d88d6a1bb437444e90ef155106b612e81ad05c145c60a78f31054145a626584cd14fd458e04c9163058a17e474c8f2d22861d448b48cb722a145be10b8211173d45a63a8808f00fe45a47ae516b85963c728b4c41f09c202f40b581a50979458e16285f9158e135c6e74ac78b0e2b1a89fc61b085209e42fa4ac78b0a17e41628ac709c2373a86dc4e10846009c086844c97bf063c0d98cee958f16b48a58593043a0b142fc85c50b8e172431f84dd22e6062411d81d90abe2b1c89f8c48958f2f7c2d18ac721b6356c5ef4ac7a2c60b2c56387b30dfa0af289fce0d21a9436e89f8a3a989345ac8b490da97bf2f7c8b7903f22e12f7e5ef8c4b18920e748b751738bf20b142e2863f09ba452c11085b1010645ca563c64b1dce2b1c2738ad2a2e7412c250517194e60c2c55b516fa07e2a628b6c0991e31435686a8a11145611b451d50d5a1aa11cc2378a0aa2d729cc55b846d15ad45a6239846f14d14596826916522cf18144ff51658596191a8b1c2cb19a1458616582bca2bf30546038ba2a2bb013c08b515b85a626e28acc2cb057a35c43255157946a139c51d51558dee1ed28a9c0ef01e217d28a8c0af017206f2825c1b72095453e26b84ba9c1b09f41658e0c986f0b4c61b5103a20641328a6c1f5192d452e16285f90b8a172431f8189046d44fe5088a1f227e28aa8a4c62b187144fe1f7913ea28f11bc81f5145928607d4569514389ba3a728a0c42d097944fe185846d1895405e80b8f8ca27b023c11b513b918611d4531513992fe11fc89bccb710fd)) (q (ReplayFast.packedGroup 6 0xbee17d8332a38b3bb464e456d8ada17d23a2c21700c512063428745090146f60158064979700548de46df80f601e45e5426f848a1b7c13751bd80460cca88cc3cf223146de38c869286f303641bc51b5858a44aa72bc0d51cad46ce0e7825b040d46c60208116a32303540de4671959a2ab42378ad8851b0a348c880570ce146be1c78e66a357098c10651a59a6e17647f151a3818e09ac033519587960fd20f7c05103dd125e26c840f0cd6125a8c8c289051a066408f4efd9dfa19228c6c3e1072945fe2f985ed08d145968b2887708de21ca8bac993134a11c443e516588fa11dc4c6475589da059c35e8754a2b3137c1e3514f8846112a835d06b0b62165a6a0c40d1a810e4e1c984ba8647101c6d38f271f120264162832304760724013514d80a246e28a0c50123091a6602a8698a27315d46d75137833635a271bc34d073e38da0ebc22703ae165a351c02d0d45440629d8598a1df16bc2cc4fe589a63f9254dc2c7153543460638066a1871a140324cb5996a09fa7bbd0011eee466285ec4cd0ef1429e06582eca0e30dfc2cb411189c20444853506f82c6353a311c4cb08de188a820d04d22aa325a339ccd30ce61de426190bca0770dc4228502b85920a22810c601202718843c8900d99a63e12805c1d9043a08d22e6c6370b9a08ea137c24504dd3f1604c8fc49fab13848804f3d81863cf26bec6611af919ee268867a9f93135c8a0481389a6204a7e3c60f0cd20ab424f430386063f52372c0570dc93eae1a5803100c93b76366868500c600140fc4d1380f2344a3dbc5110f6e1922740c4c90f0915de26c85769afb182c32b826520153526020806c893f127c3164cf581ba3522676ce7f0c4116e62dc8e8098ff13ec7b04c5384b23b82427c84f23312f6e2738cc2958f011403849c380fe02141e24459825e33b2202c12f054d08be2f98eae819b033404d41e389ae078a0f2c1b105c1078e8a784c11cc206ac05e41ad8af608bc16285f9228635f411782c5035a10144e18c7503c6079427085f9158e1164211844b0c7e174411b8ef917b6068c6cc4bdb88ba0a8235cc6b9027d270e27082b90222057c2294459845e35f4162840518ea078c0d68ac703ca076427085f90846114422580ff021a11ac013827b0a7a18fc2fa85d108b208dc10e89c302e23a1a4e1c2dd0562270c6298bdb2319314e5018a4905923b625edd13118a61e444fc90131479270e81e8e0d1385101611782c5035a35f42708404958f13848658111219910162fc900d0c7d06b62bd822f058a35f40d684e3080a33d239ec0ad204106b61178d7d058a1cf456385f90c7e174411b8ef91afa08bc1628cf5057208dc10e85f903ca01c48a191510f624334250863f03c617142af8e991f56468c013914102da13940d2818f1b3203bc0d68bdb18fe3b748e24bdb89422f6a76ec4a1057231fc7d091751dba0b4c4da4fab872a008c780ce691d6f063c716c19f19dd2f6e86e8bda8e7b35f4117873d1e02101627182c50abe101261dc27919dd1cf62fc8d7d045e0b1461d8e2d046e020c110863f0e7a171475b4c3b9afa08bc1628e2d046e020c31a82211876412a716ce2d1f553ef61658e049f5708bc1628d7d158e33d2795cfc714913c6e60b821317493c0627182c519e938b6716822e9db70ffc7954eb79d320e448254e4587c2412a716c229229533d611d85f91c5931fe86a9045189131d629d8560958f135c39ec22f158e192e1d88e9886531cf481d422f8af608ba182c2cb208209f2117cd7d065231d418285f9045e11ac1948c750c96450a63ac3290cd635f463a85f90652474467a83290cd6473a325ce450c9531d62058f0718ea31fc83881bb036a02f42ae8ea58b66475c2eb4e4583063ada6aec5b30b3133d68a18cd982ea19ee2798e86865308bc23591d10cf633d4624832919b2114c56b8a73022243ba67ac67b045e11ac8e88d7d19ea0ca41e283c708a6112c04281150bde108c75281c90b8e166267ad1d1045e19ec8c3846b19ea0ca4722467b845e19ec89c8c4899b3430c4d3467b845e11ac8e8867b19b2204c8c38cf5a352435266cc67b045e11ac66c8eb7030647441d8919499b333d48f4467b8cf614ec8f685608cf708bc8e8867b0c6e11ac8d891ed043a3be48e59165238e3a6419685a322b23aa480b8111057201c46038c59232119ee8e885f90a7646c48f6863f0b8a3a6486891af236a46ca202c5f9205508be2bd822e860b102c1948c74845f0c144d98405045e18943c88cd31f9209fa202c305045e35f4202840b18ea31fc183838f136626547de899e880b0c1411791d11db619ac8e389b3132a25bc4d8860119b23c4c3c881030dfa21fc27991e6860b08bc8e88d7d080a0c142058329078d0c16202822f0c9617e429d8d5d1e02469485183050cf53c0629d85f90ac20c74196867b9e0219ec4b64d5d880a08bc7e48d5c8c9714ec33591b123da020c2b091cb22ca30ec8378e98880b14ec1178d7d080a1584325886d881631d2325c1d90a7647448f6864b1ab6264c4c3830b12f9192e6ad8993130e25b4267827d0c961bbc20b8f1a880b08bc6be886d081631fc1c584050cd641bc7d585d6a0df16cc73a4fab881631fc1c584050a76475c73a4d679f962592436c22f0a7633d48de91b720de0114436899311d625f40dc82b910fa) (ReplayFast.packedGroup 6 0x372a3d1c08501063d8a36ac13717c91b3636a827c86470094011827a83f718bc62941b58a0237820b4cef91fa61662021c1b508d603fc191804302d20dac0b0416980860c8c23580ff03f6480c19e816883f7010c19e81fa87f716848d241fb836a056c0218323026a11ac2f086330bca480c234835d06c6175c0fd922515ca10dc01d80e307f62bbc709922287f72bcc27286390bee17ec16382650caa368457083c7074e29f47d08a7e83f7010c23583230bca178419f863306c6175c1ae8469240607ec0da8135005a0e84032867f0d560fec36682850f460a541328da116e218e41e385fb165e2c945958afb042a10dc1d389208f4706d42f085e70556098c0db8f428d9b17dc15843fb836a04d459380e3244604845b082851bdd0e8606480c716cd010e1919201036a11ac07f85e10bca480c23483e5008605a42fb85f90c6616342ba856f0bae037420a846b01ba17dc9058db90bce0ac43d18f311ab905a631c863b01b6432c2f085e70bee3b946d2816883f706d419183470bee48042fd846b240617842f2846907ca010c2fc863b0b1a15d41d083fb069e07ec5aa8b5101ba10542e98ddb077a014411d8b3d19ea11b463841fb86460d1c0da85f7240217ec23592030bc2179423483e500860e841fd834f0bf216342b785750ac604d42f390d505620a143d182c7168e07ec3668d1b191a19fc69a8b6b16e3038c0904b6b965e174c59341fd838209f20fdc1fb03fa08547024b47849e2dac2e98b8a95ef2d1c2e98b3e83f7070410981fa87f717ec2fb85f90b1a15bc2ba8563036a056c09a8ae515d22bdc57880e3049e376c1588051050a2b9c09081c11c050e8623585e50bc217dc1a385f90b1a15d40ad846907ca03fc1838437069a0d245748af301ba10542e98aeb07422b9c0f48ff51f8a02645ef43a18bee17ec728821108f224da021c46b01fe18ec0b080d51e8e010c0378b41002601145b78437203e31c2191c1b5025a0e840da814d02962bb401681a1240204d407f81b71fde0c8c5b980c9241e486c1fd4323836a04d40a6814b15da00b47f78b71036e06842358db901760c8c90780c7216d483e0da814d02962bb409a86a301ca2cdc0b9878316010c8e2fc85fb16de0db452c832312253fbe57685f90bee17ec1a3834f069a16345b98b6f1fde174c1a18ddb227201446034b71836a06dc0a6814b15da00b40d09201026a03fc2fc85f70bf610dc5b7922107f60d1c239834f065e2b3c4a18b7307fe0c8a1fdcb6f241e2dcc06480650d121cdc1fc83c907f20fec1e683cb072e2dc45bb520f96de11ac6dc836d0176245c191920ea44305345b781b7034211ac2fc85f708da11bc90d8b731b720db405d9011123a0c8e0ef8322a4370534287846516ed48060dc81b4a16f174c5af4e0780a2381c19a4cf5a16e2682638c5f90bf633d4470448189020192021c5f9008607b40e481e90c763d1c638823699eb077c4c741b599ea06d2728c5f90bf62a940ef893099eb035445ac36b00e506d60da813d113b17dc15c8aec836b22d42fb846b240217ec45b8437036a22742fc88cf10d2077c2c088d30a5e1b8e3718556836b17dc2fc88cf10d2077c0da86390c76486c72883238bf217ec5b78b4103d23fd402881ed004a0cdc1918334916b48ac91085fb10be077c67a88b51a6f180469b4cf588d648042fd885f0b02225c23c88b119ea452445c522188e648ac90092212452452442d5221886e17dc15c9220a457480423585f90bf622cc239846f1136231467a88d1245613947d082cb111d48ae31c863306c614aa914c46b0bf645dc44f8cf58c7238ec6bb8e4f04ca480c67a46c38c021b0a5c0c34d069e2e025b5c24f04822daa913c24103f13fbe2b192050ade15d4025805116f22d3c5808b411ed603047f74bdf8c7618e40c784b717bd2dc65b886390bf218ec2fd82f71eb60cdc25b90e4a44b0d745785223833235a2910c35d16dd487e0648faaa43b07248a6521b8c7218cc27bc4f7080614aa6aec5e31ab948662dc8d76a42f180c67652158a0a3d826dcd2031b71484e2fb85fb230d48465579011159d481e2399206a41f17e42fb85fb241b29948088a58a417178c904c083010a1672903c479154948162fc85fb1b8d480e2f085e5034a0684234412b8bc2179409581a508d1480607f86390c76432a8ffc5f70206234a8fec32f15e109be065826ea3f7186415551f98a8216628a4c1df1ab5126e304849aa0db15042de85989d670b2462782e7043a41b2658c5fb058a32c266ac0ff04fe11ac66a4c4ba292312a6fbceb31d1d35ee00b8df6995335ec75447c58af62314431857f11921f14629c1df23491f162bd88c50f8a168443b88a50a8216f48f790ef0cc63ff4672838b03623b0c6d38ca887d30fa462951f78c26141c32d51f585a6180c65587f705bd47ce21291ac9ca3394415c4f8d89ce3e328a7c4e1229d033601f80cc9d2b107474a4cdd88de33728f8ceb109b2120c6bdc04f0895324e2a08d7a8187030c6494e4d881639328f7c5ad1cc547b612681fc948f291c16989c0a3d3030403351e78c1207d48154f3181ba0ffc798445389be114a0f0c1df12ad00d601a81e11e791d160178744a3bb00bc03251d7842a3b728e8c01f0665473e0748166844b17041128598a39b3bb411351cb87c23d6a8e3c1cf0ae1)))) (q (q (q (ReplayFast.packedGroup 6 0xaec5db50dda36601ec5db50b781921a62827c0db1771370e06d8dc2a00b0f2c17883829e570dac06a8f2a8ef72f241e780cb0ac608f405d833f0ef62ebc02b81991fde2ed412d8bb71dd63ffe3ac85a69fdf066402b82870f5234b433786cb001a07fa3d4c00900161ea23bdc3410ef53f7610e85c123f13f4e0998bae9f5f0d8c5e14fa988ae2f127d1c5d3177139de2e98bc285f30be473b4f998b922f227b1c23d047e09041228bb7176a471c5e44f6184ae068c7ec4f318192019a795c07302b62eea757c0cb07f11b7614c8bba8497092c36e4e91852a2eea72ac07b1f451e0610887809a67090402c8d329ca32ebc719c465178d384e7ee8bba9b3b2ebc7698d9c9c0b06947cc4de5842e2eca6e0c1911baa05340798bb1032a2ef47488ed08ef709441e7834508ca11742b18bc7178a190c0ce85ab09de1d5c3bd4da586ba3f826bcc663017a16e46e08f60916343748bb90df08fe11e44584d298b422622438c5a110e1347e23b847d15492fb651b846f144d2f7e1658938948f0b2c5134a01948e0b245004b8b93fa0b245214b7f85960b4c4df4b5d8596291a5accb59129a0b4c4b74b5985960b244ae4b4b88be118c6704b3b8af246aa59bd1731e552c6e62889fc937b0b4c4de4b159366269c23789948ea7140c3a94b0f879a38ca585c96312ce11bc4b64b05a2ca45d2580c4670be92bfe8be8eae95ef186c234475389ae4682364c66323ed1a6e27183be82a7054c5f6839f1785054e1d38399178104260648de5104101ae084806b113a38140848aed00d717dc035815b057101ae0358f6f16e901ae709806b0bf6054c8d8451b9c262dd21f6c5f90d350b860218b7482ab00641a241299692010c588410985c217dc15c814d02aa0ac41428135021208b409483ed162a2c340b98b0f1a3e1acc15d8d0516360a5472a8b1287db0b842fb82b902be0424021822d16ba178c138817316760aec5be90ef1a290b86084822d00fe04a4139827103020b847288b590a362ca41f681bd02e6068c7988b3687db1b242e981370c7218cc5b980c907da3b8429546c98a1604dc01783c908062dcc0648e3307da2dd228dcb5900fe370c0d0915102e648647b18b3685c304d40848181045a01fc139827116b22c640b981b3166e010c5ba814f1e622ca459b8b590bc2179c16d82e1050a0a9c3208d1f1b4a1acc2dc83c90eb22f7c5bc43ed8a16146c5bb83cd0d9219fc3978fa907d91b265bb819b0d5635a21f6c5f90bf647747d58347065e2dba084c10916022bdc0af83ed15f2010c58343ed8bee35e2084c1090f060fb406481090c7604a401785f7026a0ae457b80890d1e1a0c0338213169e15d469a43ed8bee0fb409a82b90ba62dca1f6c10907d91b1e1ea876487db1e0c7e94109825217e42fb83470ba617242c6856302122c145c583ed0aea2d521f6c0c1005e084c3648f6a821317dc2fc83470b1a1724094806b0bf603241a5834f0d8e04241f6813505722d2c5ba915d1ca2117409b8b2887db17dc2fc858d1a5215d42fb8b4f1f5e2d5a084c34f06960d1c2fc85fb0cfe1a043a9868d011a0e5c1f783ed073a0cbc5bf8b8307be14a422b810909462e140c884ec8d8f158c57b8b0b026a15d457f82131a521b1c7b54b4b8bee2d2a3fac0c10fe93f4e2e98b0495ef17dc15c8b0082532bdc0944b4b85722dba57ec2b916e52bde1148fd282533fbc57e81291fde2bf406080770c7608e402a86390bf217dc2fd827304d20d1c2c685d30b922bdc5a5834b079e2d0c1978575072e0f0c59e808d07be093c3458dab03221d927f7c22d1fa717242f185989c6f0bc41cc882119d71cc4391838282531e0c2fb812890430e648ca4129826a413a093c0311c6d04262fc863b04e6369c6d5807f104101ae2fb812700d6042415c406b824e01ac09480c103022c02094c01b0252369c093806b0bf23fd45a0802f04e6008c00a8109079217e42fd8181037a2c04285840301122dcc349873707f20d1c1a5833516dd04a603585f91fea2d04017812701d62ca400d80210bc2179c13880b91dca06041528b6d1602081c0608089169e1a3c10982870d963f9a093c01b0bce17941398271024e03f405e41278bee049c15c812919d62dd27b1c2e11e630aec5b64127824e179c2f280fc824f049c00d8da719d70d9c2fb85f906861632093c135025201ac02d85f91fea03845a4802f02560a140938161166233ac08e8c8d0d0a3cc403280c90ba62e22798c06b004600542fc85fb068e0cd42e98b8306962e22675c285014602740cc8e4116fa0a545ab412b8bee4012094c01b0bc2179423580431ca204ac0948ceb1b4d39462fb82b9163138ce0648e329c27010c58c406b802a3ffc0354dcb83be250a035c27304e200540358d67024e00842f085e71b96160410482a71c0b057c0aa8e0395ea010c5714dcb802a01ac6b385f90bee1634093801b0bc2179c2ba82ab06863b926b3c5f705622bb2035c06b113935766b583f49a6b3be477b823899470ae47574c718a4a12825f2c04b24092f7e12585a896e30c3c6b345098a1202c405e4b6b93d20b245164b618b4225c206bc0d7095f011403743b7876e12bc8e541ef866a00940f74b47802e009419a4573883a15ca592cc511946313a57dc4df223d2bbe03f80831c312b861928ffa816302d405880850102) (ReplayFast.packedGroup 6 0x8c1728bc708ae01641fe8b911da6447c5d780e1023e083c64683cf0d0a2f247d58da5177d0ff6011812107f90b9688f8059175e066c1e691a1041f008c0908345068e01645d7917701c2083c08f8d11191a0004861420f804604841a280590ca1048607b828500b22ebc8bb80e1004202ec05783c907ca0f7c1ec820f178e2f045e18bb5033601f488f8287177a2eec68881351da103de02c8baf22ee038407b83c907ca0f7c1ec8bc717822f0c0cd807d223e19ba07bc01505ca03dc5e1812120aa2e42090c571177203dc5e1802305ca10a41a28059175e03840d7812108ae2f1c0cd8125191a1acc394c1351a751ace8d8856300b22ebc8bb8af923ae2ed42b6857901f22f245d883d51a2504862b88bb92362008c17283450ac610a4648805922ee11a47698121191a475c76a457181ee2f0c01182e5068a06bc06f8dab192503de01182e5068a158c02c9177223e15c45e38457178a3cac5c8872902423b4c1a78bb90d66323407b8d050d0a2ed4032800503fd1ca62b88bc708ae2f1402c917702421acc6468ed31a0a0d3c34282a909de2ed22b8d11f00460b941a28563085201645d7917701c22be40cd83cd0cde01e43d48bb1176a03e42b642e580b20b9464686851e562e442b88bb501ee2ee41b18bc3055219461b38ed2855346c47d59139177d03de01081af0552095407b45719e562e441728c8d0d0a1acc682834722ee13bc2b88bb9013e0aa22b8c05906ce0d8c1ae8ed324162f0a277c215232a00140fb42e580b22ebc172819b178e3cac5c8812180b22ebc07084571da60482172c059175e038409242a980b22ebc02b917701c2008c172825504ae094c5da8bbd176e066403d82a91a5a447c5e18363068a158c7a586b11e990b9600d81af1b3d03de6cb8571179101660798bb100b203dc5e4826504be437c5de40f781e62ec402c80f71772095c5de825321bd03de1728bb5177603d407b80210532486c10542e580b202b400a82e5042a36ec5c842e5a36211945e383d505ca46821fec36b06890b9617280f3176201e48bb8059017603dc07a802315f20e141c3c3470ad50e166d486990ac600c48e342e581e60b945d8405981e62ec402c82e5832e38ca02cc01b035e0e1405e8ecb00b22f246e18bb9079e0e1c05f9219176a03cc5d880791a6501660d783fd177a016409782e480b3006c0d78385017a02fc1fe8bbd24322ed402c80f3176201e407b80f522ee2be432086510caa17d45e381970b1e2f041e884a71b7a1d5c278438780360e141fe8bbd24322ed407b80f500462be42b5836b172208547728bb8870b48645da838701e62ec41f283df07ce2f1c0cb8384870f447c5e18f2b23ee2e421c2cbc1079201e48bb80590d3e1ca474c8385094e0f945e343858792008c00a8387070a0bc41cb8bbf06ba0cca1fec3fd01e62ec407a80f715f20aec5db859116010ff600d81af07fa02fc88f80bd07b22f0a1fecbc901e62ec40ca9219176a016403c9177244232546de875701e62ec40ca8023003606bc232845d178e2f14321878d09de128c2538bc31782391c1fe8528a443185c07b80f515f215042fa4c9581ea03cc1ea8c95178d486636e9218a4372be42b6c6170ad948660108206a2ef486411e8021040e486490d8bc904a245da90dd219047a00842b85219976a06bc11e824d177a091c5db824f17922be42c8913f05b537060ce8dc1052e2ef27f4c3470a1e0f3439b8eae9b1b36347574e138336065c0ce8baf17622ef47f481351c253fa60188b0f8a1e2c3a3cac0550a1e0f3488f87650e5e1e547f483970a52128c053520f83a6073c2cc4ceb879e0fac5e081531fd20bc46754d97879e0f4c5e18d97178148061e782511a5947b65de819d178e036c8f64ee980b22edc03d8bbd0cfe1a0c3b28ee9178e2eec8f6cbbd03322ebc0ca8bb101e606bc0a681bd09e633ba8cac21521a13fa688f83eb1782054c1e583f29dab15d45da45ab850e3fa48f641afa3423b541a391951786447c2d58bb501720d3c1a58bc5177e36bc22b85630ade11745e38bc9175e48040d7824f1fde344c5de81a91761482e7d58bbe9dab46545e18ed5079a06945e34ed5a32a2f0c88f8ed50b562ed40c88f2b0342067c0d18b91175e2ec475e8bbd00f209341438da90dca08540d78f991771447e06491a09dab46842b19195178616ac5da8059032202e4905911f068a0ec417a8bc100fa3b5434a520b8b562ed4126920aa23f158c05c8367223e471e6d78bbea23f447c8ca8bc30b562ed402c819100623eac8e3867f03ea1aac3b2807900122ec408e81a7175d3f9e1438fe6a32b46848ca920b83462ef2900c3d507a22f245e082fd1fc146568ca9201035e48162e38bc8a40316ac5da9201042a3e8a900c5ab176a06447ca91f7818e3e8a8e3d11f0b562ed402c819119fe01e45d881a7035236745de51b1818e46823a2c0c70e8946867958b908b57068479585aaa2ef3a445de45aba2ee2f245d785ab172145de8bb81cf176e067c0d18bb105762ef28cac1a1175d45de05b8570a23f068476941af835e06840cf81a3175e2ec45de85ab176a447c3c441af87aa45d45e381af1da545d61ea917388ae2f1a2d5c0570b56447e06380c90e0b39dc5dc45ab83462ef412881a5178e190c1ea819f176201e40c8869f0e0a16ac2b18ef921bf)) (q (ReplayFast.packedGroup 6 0x1f46d6420f800a2f0c07d80f702a62ed41208f2b172208548d88055035e01ec72a8eeb1a5a158c3ac868302ca2efc17a81f11eca0d145e480bb04de16a41658de9177907c67958b9101ee054c5da8215000a2f0c3418165177e0d1c1ad83fc82cb00c41a58f30800b171c1ec8f2b172203dc0a98bb5042a46c40d7800505523b0c5db81650ac631ac5df803103e21c9434186cb00c6046c68041f186c60f640b28563068a0bbc1318bc1000a03ec57c8383072e37fc28e8bc7032e2ec40ba852282cb2f241ec81af000a0aa47618bb702a62ed407d80f704823cac5c882150da234c2002c263178201f41ec80fb01ee054c5da82411e562e4410a91b1035e059472a8005041d059607b8153176a09048d88263178201f47958b9100aa03ec1ec8215070a06bc2b18c6b02ca2efc5e280310e5233fa002c0fb01ee054c5da82411e562e4410a91b100aa01640d781f10f3a0014142828719fe1c145d742a9977a0a4e0cc819d1ca1098e1318563067e054c0d78d2701ee09a45e482a904ce2ef417e808507b203ec5da82412362016457c8c911fde2ebc23084651dda197c013802905522ef407d80f72362054c5da82411fde2ebc2328bc70c86067423082fd07b23cac5c8821500aa2be42b582930faa33fa149c059035e04d4099829317750aa61ec81af1d860d8c12dcc93076103ee12d8bc301f60f245e483d31782098e1b183b084b70aa45e380f702a62ed412091b11e562e4410a825b04c60b945de83cf07962f245e0808519010f260d783c901ee054c5da824123623cac5c8821504b6098c1728bbd07cf3b0c64940fb85522f1c07b8153176a09048d88f2b1722085412d826305ca2ef407d8c80855303dc0a98bb5048246c47958b91042a096c13182e5177a06bc1e683d507a22f0c5e48bc104ca349a131c1af22ea2f2422b8bc7079a0f445e18bc106c2349c2db83b084b711945e383cd07aa48145e1411b850a01640d7813502363f4a0a9c25b05522f0c0a98263179202ec07b91b11e562e4489c8575177e0ec45808bc084b7054c11e825b176e0aa45e1807b1e562e442ba879502462f1a154c36302a6096c13185751c8e0ec4180859e84b31e345dd41538cde15d40d783e71e8503de5dc80f7176a09542ba82a881ef3e8c5e18bb9035e1f4407b83cf07962f245e08259222903de5dc8f99177203dc0a98bb7048e3e8c5e1911f1e562e4402a852102a62edc0e28bb901ee02942e4824b17911f460a98bb7048e3cac5c88bbb1f462f0c88f8bb901ee01541e483e507ce2f1c5e485210f1b37040cd8bae8a4301ec78441539e562e4429082131766054c5dc45219f462f0c88f8bb901ee06bc5dd878d1b5614841e483e507be0f9c5d98bc717822f240e0807d1ed6093c6828b4b03e11e365dd8fa31786447c5dc80f71e562e4402a81af176e01ec1238d310d9634143c687d1017a0f241f28d55178e2d2e6e08f53175d1f460428e1d0fa11e365db807b223e3cac5c8805504b2095c5e48bbd23da4802290cfa317862ee47958b91035e36ac0f583df177e2f04084c031069604220a9c2531ee903de73b85c917921e345da856302a60ec45e083d300fa093c7958b9100aa06bc57c911f1696094c6d5827507ca08a411585d1178e2ecc31f8213005e32545e2852101ee33fa290c19b175e14847af4c95869e143c7188f30969717242b181530762166a580c3d3069638da0a9c3470f1a2ed42e48bc9049e06bc1b1836706ba2f0c5df8b011b56054c5db8bc700f61e520a9c1af1b563cac5c880311786447c3c68bb5079e054c04280bd08ca095c7698ee900c9054e5e183cf223e3cac5c881af1782054c67582f10a160e0c39281bd0d0604d47d54b0187ca0f7c5e38bc100fa1e561ae8bbf06ce2f141a38f2b1722384c3ca478d8ac606bc12a8f4323920b1469a4705826a04ca359cce104110aa615483e70cdf483c6c842a981b606bc7a14123835e0f94091825501b63d0a091c45707ca2be45dc846516962ebc76982a90cfe1aac1058209050a098409181991779194610b904e89df11ac02c81351da6351c5dd43fd842a09048d88059035e1a0c365806909de04d4769828502650fd68d883f8870f2efc018834f042a04245e086890e6e19fc355834f08d6085402c83df076236bc5df8fe9178e11945d78ed3070e047c7028ebc870f02940c9857117610b965d781991b3907e61b183b11c8e0c042cb4165869a31ac5df412185ea369207dc059003a004c00f856f06c6322a07bc1351fb103861428d86813f06bc16d40599e562e44090856301ee0a1402c8baf22ee008c00d8af901c22ed41438bbd013e02740cd819302362f1c5d883e501f203ec6838ee5176e2ee40e2821503f2346c33f838700d1027e02c8baf01ee03845da8287177a3cac5c8809f0242158c1429177035e0b6c12b825d17722edc8d882151ca903862ba8120813f468407b828500b22ebc01081af01c2027c7699175179205945da82871bae2ef2070c1210aea15bc5da8bc9042a0f3c382409f813e0294090856300b22ebc8bb80e1023e323476e8ed4841f2ef47618bb68243008c09083451f5e008c0908345068e01645d783eb223e0b945e3845707fa2e44769820f014a064c5d8835d177e3eac344873707ea0e5c7a781528ae300c488f810907ea2f041cb8f4e841f) (ReplayFast.packedGroup 6 0xb967f68ef28553012c70b429d85920b4c509429586c637fa149c0e50d450a1e1e8838084df01346b142638cce338a12cc5af041f184c32c420789ce1d720ffc5a1133107de2ce823907c63d720f8c025044e097c7ed412383be048c14141eb8c22182c2c641cf871e389a0d7c1b119c905963358c5a82a719ac3e3411d8b66386a07dc3111f3503de07d80f71aed03ee30085ff0bb22afc564811d158a25040ef827d0dda1db42ab80fb0b02298a091cf0b0aad046e0ef894081f70c3c08d80fa823b17fc300857b1591046e20e8aa281ef03dc2ff86010b5a2b2207dc307061e2a8c241849881ef16d43008abb0c0213e441d85fd1d05038604283e11dbd037e5fb8be9026e2ea2052ce9905f6165a050c4891d51027e8af8d4f043e1b040b3406381d2361202cc0270846003618d8fcc801709947714009808238fa002c04b2371000e1c58e628003000400280db1ec62ee2000c0f7000a02fc7958b910002002c0018ecb079a0f3c0048bc717922ed422b82e51bde2ef2001c00d17723cac5c88215176a00345dc8f2b1722000c6f2400d8002001405681af1b2e3e62005c00501b60004142800b176a07ac1e68bc7014a03dc5d78005017e3cac5c88bb9042a1b3c22b8ed28017001476580099e562e441e683cf178e2f242bc8122800700140568cf8800300340058bb500023a440028f2b172233f43288bb28003002c5da800d000204d45dd8295055d0006000800d00162ed4001829d000a3b2c07b8baf03362f1c7958b9115f2048c22f856c8007001400680ad013d0006006800b176a000407b8baf000a02fc7958b9100aa33fc001802f0dca2ecc14281f0800303dc5d78005017e02b47958b91035e0284000800900c619fc3558de70239002e0d7800b1766070400280ad001a037c02c8deb0cfd01660058bb303823cac5c8802f01be003407b8baf000a02fc0578af900c6019c769834717763b2c06d816517722efc0e782f51b5e11542b1856b1eda37643d4400b81be00147958b9100b203ec765800b0cfe05945df80e11a0a046c03d807d176e48745e0411b9e562e4400280f7175e3b4c05f8f5322e5038606f800501ee3cac5c880fb1d96002c33f8165177e014408d8bbb1da604d407081f682373cac5c88165177e00140548059037e0bd4013400b801a3cac5c880f7175e03ec06f8005017e015457c8d1b00161d9408d8193033634045d88bc7176e39ec0bb8df12315002e03d807900162edc5d88fbf03ed03ee06f800d02a603ec0ff86890e6e001407b8baf1d96066c5e381931762037c0548f2b1722016457c845f039e081c2b88bbe840f014417a802708c607320e7c00501ee2ebc765819b178e3cac0e78b9083ff001407b8baf1d96066c5e380bf1e562e4403481cf869e3ea207dc0fb177203dc5d78f2b1f4a2e420a9c0f7175e001405f8f2b172201ec03c80a1176e2ec47df86ce81bf00147958b91042a413a006c005209e037c7958b91001a085c10a81ff1766071c5da400d800a02fc7958b9100aa03dc5d78bbd0332073c69686cb0d5e054c5da8287041e00347a541f1838e0014056820682a703dc5d78bbd03323cac5c88055000a02fc0e787650cfe07c40a941cf81be2ef407b8baf000a02b402c807b00fa002c5db8bc1039e2ecc0e4914d177e07fc0f8867f1a36083c67d8bb4841f0a1c0fb41ff800a02b47958b91042a081c5da41f1800a3cac5c881651d95073e06f80f7175e2ef47958b91042e073c5da82870f91073e86e80df977a037c0e78bb482a7054c5df41cf83e201ec5db81cf000a02b46c841f181ee2ebc0cc8005017e02b47958b9100aa1d9433f81eb01f6054c5dc8bbf02ca085c67c8bb283d73b2c0024153800a02bc89c40fb81b6001206fc28501ee2ebc5de8199000a02fc0578f2b1722015407d8f951c8208545d98bb901be2f0c0a987651a5a1b9433f86cb001a3eac0ff8bbf0ac636ba0a9c00501be2f0c07b8baf017e3cac5c8807b00122edc08e81eb191a2efc3428faa81f73cac5c8800501ee2ebc769813503e60a845de80bf00b206bc3c48fef1762158c67784d708ae3cd424882b881ef001406d845d178a3cac5c8800501ee0d3c76540f788ca2f1c22e8bc51e562e445dc80f7176a001405f83fd0e6603ec5e183cd0a1e0fe207dc0dd000903de02c81af01ee1b7409940f7800a02b457c812d08c2119c7aa400583e200141f28259178d00160028bc31e562e4407b8153176a08548d881af041e2ef47618bb701f6158c6988d1b0cfe098c22e8bc509de37d2131c1af041e2ef47618bb701f607c45d78193176202047ee80bc81f707c40028bc31e562e4407b8153176a08548d880fb175e066c5e38457178a3b4c1a780691b5e0e1a07dc005178603ec0a98bb501ee3cac5c8845d08ca2f145e3834f0a1e0ff439983f4841f0a4c0f8c005178603ec07b8153176a09047958b91042a46c402c81af041e2edc0f88bbf00620d2c0b286990cfe01f40058d1b178207dc1ef82851d862ef41438bbb1baa2eba0f8c20f176e020c0028bc301f603dc0a98bb504823cac5c891b100aa06bc17a81f11a5a01f45e083df1d8602f45de825f0ef601f45e083df1b5d07c61078bb7010600145e180f7035e07c413183451d8602f45de825f0ef5098e07b8153176a09048d88f2b1722015407d83df1782))) (q (q (ReplayFast.packedGroup 6 0x43bc2cb825d1c89375e35c8d41858a198c631806b1e1e3c9c2f185e10b5e151483582210bae350432b44ad858a02647e2818f06fe12b26ead1ef0b1936ee2d78d76949b0bec44d454d8f0e15347e546b99b761ae45258a05149a131c408860b0bee198c2d7854520f20b1c0d88da504ba0b6c2e18dc1149e1f5417d8da7114a175c1f58cc89b83198c63f8e6d208d170e12e81d70b86471235ccdbb0d72295452c84c90b4216bc83c8da5043a182c2a282c71de11ae66dd86b90c1616bc358854520f20b1c6d2821d1b820c442d08f970ab6077c48d4dc19dde1d9a35cc60b0cc616bc2a29079058e06c42728da5043a097416d82bd0e020bec6bb876311361ae45324da59c4e36948774dbb8b1a1ac629491ee8b8717ac8d684b30b85002e0058d768857198c358439388560e4c0134dad9ba217d26d5c119197136a61888a069b4b151c8c64cc99992145a6cfc2c705793676716826e8ae30c6c2b84d9781320ce4138827309c6063c69883ff071645b26c8c1031e252ba61088ae88ec3139c31145138ec2144a268c4d11d39363e0358fd69b0f058c8f24d859a3619fc8ca4d7f8bba155a6b5c66521d51d762d0875c9ac7168429790729aab03fc4274d53888e45726a7cf8b0bde3a5a6a3c04f21c9097e2cb859d04be4732140c62f05011b2616c86c88fef0b2465587f720ed350e1ce808c9a6b01040374d33858a08d2698c081202934be31986390a5534b665d91869a4f2b0c2738ace9a3b0f7c8f94d059aca2b3c1fe89429a030b1411d4bcd80ee01f45e644b389660f848d64cfd87960e741f98d6b011533ee2118450885710b4215802699f30f3c1fc4cef834a14aa005c665001533ae02481ec848f168473941c5838a091c10f4ce38a92088c2cc46d58daa2e92670c0791b1d336601782131ecd335e29781df0aad331676b861e997b17ec70f4c7da33e31f265dc47308de25da65cc42508d1325655b847115ad321e4d585a1130d31b60ef90bb1f09316e1c78e6297f3058c6a944ef89de0ba25e4cd43078d2f1e1648e2923cd2f161bf91ee8df70b2437d91e4828311ec0a0410b883a122408541138c260bd408983448217112c0858e948dc33cf43708d2e82170bd48cf40a1883a0284244810b05ea112a5e1d17d004e152478647598b421d625e0c01323a12a6e3af870915360ba233cc67916952a6e54d8512977f13947bb43e387c60e525ded12504fd2eee12080cb243e085413544f78c7a18dc27b4bb98b420ff25dbc2210b352bfe2f89030816702cc8be8afe976b01442af8dda976701e425383d1014d2bfe30d8d1d15fd2ec60608cbc8017196c0058e4e975f3c0c67345ab833216aa152c5f1054922964528a4f08e22252452c46d08ea2292126ca4715610926126824918252e2e65a8f8684970f541254b7f96fe2e2a5c8c37b0bad1ac62d781b48a0b0afc15e8ddf0d6234c2089c5050b85042e0858113004d1a8e2d086a2801703740054b4b8996425a2b9c5fb0ae52c060d28e3c95f3137466c478986c21e2255dc399200903de28580f68a8b198c738400982b20022112c5450449249e06091bc923300ac8f4483b8296395a3ecc139226d1f5630992148dbf01dc36f41a7883a47c20b7c1a702dd1f460af917083c710940f147c999ae459a3e3c6671d991ede2d090428f53132c65c479d89c2418a3cac50b220d1e3613b90b08f130f642b346b58d6a35a21acc3591bfd1a967ac86a50d7d1dee0268cc48d3b0674321869c89b719ac26d477784c208323aec4cd062211bc6fb47598f0a39bc3b585d91e651ca66c1823a8e4b144425483eb06fe1a6a382d0330c4915b6243856c8dcb060c88546dd8dee0a22368c60919551b3e1b38fe08d9713847fd441f858a211a088c41f02211b061f587b686730b1419c46b988e23e02351c4cf21210f76297849a80170f74005466f8c263a0a32fc52f0b42321c79946598a5e3cca328c66b2125054e2fd81528c5b3d0418390770f2219cc3c740c38422030a2fec15b00e516de0f183910ea602f22bcc587035915c626f844a8acf14943d8451598da14aa191c0db037907ce19182fe829323740a4894f199a1bb43bb85850afe25e44bd852f03ea18242b4414992be07cc4bf81490b0a15fc46e897912f6077c3028e0d23d60c12168c60f055a1254333862c83e703fc46e86610c1e16144bc81df0506334c3848e711cf2257a0a4c52d0c1e03fc3ec87db0fba199c46e81490c5a15fc4bd858512be25e40ef812305060c1c37686e70dde334c3b6877718aa1d8c38485550c5e16842a3854912e207cc6bf80eb1ce2009c4bf80470c0a3cbc4ba82d110da25da168c2e909ce145417682cf05a21914233c3cf205107ce2a4870912f623742f8852d08ce0ba413482c71ce20aac4bf81f322f218142b385d70c860fac205851512ed05262f885ef0c1e17dc2b882ad029215fc15245718c562374437846b0be217bc30785f70b0a15fc4bc82a50232077c07f82830d721bba152c2a5054e098435940fb8a5e03ea2b6c41d1d52112c290c04f05ea0cca277ccbb05111266280907e88cf1b4c384821905ce07cc5fc44638da6086a1fec1df0f590fd628083c9884a3a5a1c3c70905d10e1601b8313236e022a1c1c52d0bb23c5c2cc438188fa331a17dc2ad092a3bfa172c2e5124e3bcc172830b1231) (ReplayFast.packedGroup 6 0x307c09d8bf097b342dc34c80c117b139be64991010b1934e62cc859b010a37423c5c04f066907be2af81ee8e9b02ec69c42a7a3060a9a2a9c78b0eda0c3c2a985dd0e99112e30d848f025a112a337c4f90cdd14fe29f91889cdb28641888a249aff0c1c0ec8d7e93d743144f54e57a0f6278a279c73b09e539562ee843e99cf11cc3ee44ad99ce3f2c07f84ac9ca30b142718e329b530c346d44e4f83ea2b026c9ca151f96285a577caef1b4e364c05e4df59bea43f42638ab89c83133c4c24e1d8132387271fc2cd242d38f616492169c6f08748af4de59fee46ac2eb426184d217246f282e6841f08348d58261041d38ce2c38cdc96bb08545ae434186821632718c2c51d6538a618585da9c3f1ae452e41278182049a005c61300151d76237875c9b2f0b146cb4cf9819633e23fbc6010fed2c0606e8b0094db1ae4536465b8cca196a5e6c07917990036210800c8e4b13143924e1d89963a22061c241018507de0fb859899ff015467f430380460c0a103c4c5040d119e12284668eab065c3aa45b7884a16da149c13d0525373611f8dcc9b7303746dc4e1b9976461a14ec61d053932ee8b78cbb08f22632450c30f061a228245cc47308fe22e2029c09700a5385e55884cb15a1384e4f184cb13e538164d084cb131d1f1623c847f0f8937d687e8aa4895b0c1c2564925924a24c426689209be318dc11a485382da19ea119c23310a537864688885059a223a5aec2412345141e2838de09513180c30089fa94032d745004a0b946e132c513467d8cfa282c5444def956a11dc46a4dd9956a11bc56a4a559a3e29526c8c9df099e27a26c3c2c91441352e6a589d7099e27826a5c4cd0996274a678c9f908de27a234ec3d50d3933ae237900899bb3ee40d64cc1858a054a65fc603110132661858a92987711fc23988b2977f30ec15547958f2a42842638996977b3be45de4ae181260f0a22cc4e115c110a6214845895170b5c2dd911a94d329a454584cf154d2ef610482550469116630d8458971706a46a54a798c3a06b2537c40d07fe02f232dc61505b213f432d4a698996133453d4a55918a11bc4594a138632436a359c5a1217908be11786b29417133c5524753884a1d4a0ebc1d70b35249626584cf1249104616c82d70801010602084508803100420880bc94130b5c05e49cb846a33ac11b42a9877e0aa41e149c980d6345a4dac5ff098a139c64c46fb834e120c1998f9e801713e4005467d899a132c53c4543884e150a2a6c09506650ace14e82b314ce1ae45398a11139e29ac2a68a5b0cfa37c4530454d899615342d08a510cfa29841c791ef14de32fc20b8bbf1d2d19f62738f768a9b0b4c3038df50f4233c45308d3d09ca135c6c38e8685670a7435c8a7305ba273c16982b316da3f5c4be42b383720aca28ac4831f3d13ce20c854c889713cc65c43819982377a14ec44b0df626d414e8515141632dc443847d070221043c784e71bde282228ad1e108d613846aa8ea8853b112c35c829d0df626d427086030cd6107475884831f3e03fc28a827f09ca19f437349b58d72284c4da8a6920ba11f486049b59d6203fc5de46fb8896180c35c829d136a27244e586fb21aa282c420861f09ca139c3c88a090dfa135c7a28e868df72e2c52b8fa109ca139c37d8a5502c6135c7434b8ba3c211bc8a48916939729645068cdd23c1272635c82dd053a112c4da86031392281c44081b9110d27260dc82b316da3f5c89a91e0936b1ae452e8a13136a312482e49b58c0622040dc889e910311dc6c8444b8d7227444da89c90896272c8b58cb71101112e4e889c909c226d4335841d1d62120c07f844b0a2a13945c549c98bfe26d470281b9139237646c888809c0b464c8f04def85a6315469e8cc309ca37bc15f4df78e1e37aa6fac4e71efd37c67bb86fb09ca37be0b18fe49bb3272423b8880895b138c25645c18b7e170405e429d9bb20a744da4dd985920b2c4e8486f846e073467542ff85fe15aa35cc86f0d7237bc30585fb04c610743ea8545051e37642b54def8d7221bc131841d1faa0aba2e1c6630b5e170c2a24de984ba3692437c86f0d72379c4be462d8a5e18043164de78cc632c2437cde91bce198c35c889b10de37bc2d08895058a32f26f7cc5310b5379e6f386630d7232c46f78df112fa11f44bb4df192be41744be4def8d72198c658866312be253c4be89770b5e3d5c1638f1c8b87170c6d24deba13e0ce26f4ccb70d7134361628d0c9bcf15dc35c4de5858e083a6edc60b09f212340054dd98a8e439a6ebc31111291ae635c850122823ff41d841cf8b5e0e3c0e78f8b03ae17a4696c25d0a8919be30a8e8289eb3c1427a866e92f70b9c10e82691e4d176e3a685db1cdd1d7626783110eba17642ed909d1f351f763518e8e8f4b077c29790870f491ae63ee86b912f617dc3318c6312e525ee3ee85f70d72198c6318d2d12f225d420c866312be25dc2bf8caf12f621bc65f82fb129d32fe29782c9210e32fa696c48d0372182c63f8f070f8e39d416b85448fbb1f746eb89728fbb375c4ba86b91bae36ec69687dc99bb404453247dd92f2131c20c866309c6376c4be87dd12ee16bc846886f0c2609646ec86570c7637943618cdd12f6253c64982d708be47326f2c551207d376e4be900712ed37662d786630c7e17842f185450cae)) (q (ReplayFast.packedGroup 6 0x1e8e4d384cb132917062e085988db717541e1439384460e4a085c6f909be042a36bc0951e5519f68bc8ef70bad17ae33e89248b630c3c1868a1489e7179c8a1448b8026007c19a89c28813198c2d78efb0a8a195c0d88a6e8717133c51241699426453a087c1690c3a152c1c5840701320b1427185c70ba6173c2c68ce30f460ce46588cad1fea07b475b810f19e10e2e0b4854b03e3075404c82c5067207ae78d8d8283ab01ac2e88c6282d305a4206840703aa01cc30e82b70816152c0f5829d0db61e3c62a85c70ba639bc8d981e910ee301c47288ec83ab05a4203840b196e32ec0b485c70a961874203858d0a823e2c0ea81eb8b5e07ac6968e6e83ab05a4203854b053a102c36d87910e76399c27988410cca2dc482e8954837717ac2f789d082d318740b48f070cd606ec5ed854123de3a941c58e74837705a46dd8e671e0e19ac27181d508d633bc31081bb0f36047438785d704d20bb44a641d582d2152c30e81b90b0207a41588f0709c61b5c0ea85b30b6239d20eac581068e142c1cb80b1091631046088c1f188a33645d541698c3a102415b8d1709c605a464d8f230a82324c6ea85fb215a1074747861703aa47340f880b71d4a043407c8637218d37562a5829d10ee0b7430e84a116b230d264dc61d17b7152c2c641698a9607a430e8409056e345c2c08c9b02d22f6a64dc6f922c92f6e16e86db0f222d646058c350df20dc45ed8551185d10262a58409053a345c16e861d056207a46ea8c9b08f233d44de8c0a9bab0e3c6ea4c9b9a2e399c2a581e90c3a0ac416e86db0f1e315465b84f316b223940ef8c0a89e7423c27944098812345c30e8c9b16b22c548b18b0a993718741588d1705ba2d642498c3482d3326c2a581e905ba3bb41ba8c35182205a447790889a2f198c77d8d171d76096243bc47f08f221da18dc31b071a1a6a78dc4e3012e4072780c4e3012e406a772c2211e4d3a5e1c6802699e30b147804bdb8f2a1de21c9c4d71f920e4a465c8cb21b1239647288d905a6074c5ed88e2908326344a9884105a6139c0e9898a8db70b7c31286210c061b6a5dbc77b1413009481340059af62f2c00249f994122a5a4e8cd2d21dd1b6e4fc8cf108f21be44e841d399a23b943d740b184163be40e94093871e135405884251e921b6c74b81ab1e360f0c0498509023a2eda78dc5cb176e29ba115c40b0cd616b464985d700d608ac0b2494d929a426c6a24e678bfe180c4ae44f38c421e4430e8d61132a2c54279899e995b13541c78cad0bca178c25d8e671f1606ac2d9811d14de2b82674cf8d19d23ca2504cad50eba2ad2332c30f1e3516e63318efa89f7199432d86150b72195c7ab84fb141110fe188843e9b8319ac30a865b0b5e201c6e04f318d72294a6f4c541231d37065458dc10cad17662d083110bb1197632e90ee980310ac6f445d99ac21764600475988f21d626ebc8a711660c2c44d48a19142375a74ac5f71d2910a601184288ae317bc2cc4421884215c25d9d0cb20951a760cb8bb284a3094434e43939e620e4a33cc46f0cf13cfe21586b09e7b16846294f33899e3cca79acaf516d2085c5a44f338b421de24dacf8d20ea26d2789c3110ab5074e0e985988cfb07ec33e48e79e26239a798c081010a12fa438c87110f138a60ef88e894f3133c2398e288ad715ec2c38a790bf23cc42b0853d0be217bc3ea856a9e6329e4331811299fb031467e4ce98b4641c25dfc6150a8914fe05d8ce882df05bc5df42a58bde0a92196cea9021a0cb418e853e9e57138400a81151d6d3b1e23091fa985b16bc8804bb19d8e2ec2465c46f119522e645c8a5d08ee227a5efcbdf120505a65d58c110426085c60f8c2d0b9205a278dc4731f953c5e2d089509e27168446f4bc99e36302a35ac19b0d6907de11181f691c3239426588e08daf340c2c68375179119762a385af0cba389a32ac6d70389194e32986551b813c0e26684cb130108ce02482329bd316bc33186131bd20962483c9091202241c3ae89029bd338846f486569ac70c446b14d6b8b5e389c2cb85e91a5916f633285bd23f23cfc6b582211e0534b66968e2083cb09940f24e218cc616bc71085449e1317bc2a3833308a13c165578471159d3c0e27e82da9de716642cd85470729388671086569de304742cc4e539a5226b20f8cdd103e2009a0f2d05703ca12f232ec663231a0e5432e80b91ca53bbe247800a9ddb0ddc1b88c9a8b87198c2d786130856170a775c6630b5e170e2e186569d7b0b243fd49bd9d7a0b2c4de4c99993229b2774c5a112c10c7e203831f22b13b9627285a31a9d3b8e267909899b30f3c66c4de38762378c2cb4edf89c618fa765c3b11d9600943da4dd7912e375c44d4edd85a60b2c4db4e95884e403a0f8c1f11d293af651e82c913f11ed62a38ebc8dbb181c32386dd0f693b56906920724213b4e4c785a113012d865b089789d9b3b347698aae96d72dac165915a9da70c2c1878a909d9b0c341878a7c9d970d147b283b10176075a75ed1810b2d3a561c6859c919711dc4654c95992a235a730c3911cc12fce86986208dab1b545f94e83a33e0d1474184689d230ee42ca82368a87150481c8543004d3a3e2a085729d1344d44c9847510f93a0e05c8d0e9cf739ec434847910c539ee23f847b128539e627084e3065d39de02883329ce3) (ReplayFast.packedGroup 6 0x34439887230bde091461180dd183a048455d8c1881a30e2c06e8c1d017e0fcc1ce8bcf01a23abc60a4499814e17aa079c45d183d029e06e8c1d18420f341c580bf00ee03cc5f880570336029a079c0dd183a30841e6838b017e02bc05680a901aa370c5cf8c1500aa00ac24c8c1b05fa166c6708bfb01e6363403340f3973e00ac60a838b01ba307405f80a9180e03cc49386810d121a3439b84cb011503ce0798b4f026a470c30d845d08c2307c3bd813d17c5166e1c580dd183a02fc39783f3099733e41d38c230242306224ccb9f0056037460e838b19f9029e3b280a70e5e128c1f98397073a132a1c5c0dd183a0e2c60f834f0931132e2948c1a8717037405784cb0ade03541c544cb815e115c2658c191b5e158c22e8bf10b3617be06d8c148b37166c2f5c0cf179d166e06e8c1d1846091461083cf017e01dc7ff8f528997037460e834b093303545cf442d88ae30821c5cb9f183a0d2c6d78c1887131e442b58cd323bd0be604c8f2f085a0e3c7c58ce30b3617bc2f885e30bd208848d789ff05f208ea195c8e106560e2424c838b0f2112665408c370c420b7c312860122d229a42358499067e22c2161c2c3031d0e2e6698c3704fa07642b585ea87130cac1c588e1186e38f46a5432b91c20e2419589d110ed0e26470832b099602644d782c509863c4449d81d9067201ac1c4862f0f450e2636d83890ea6369a49dc62f23491c1e13487068f47314c49d44cb935e282c26587a3135e37d416284c31982385c4e1846b093229524e1c625207e270c3cd47a3935e282c3d18e1289972abc2658ace93a30b142618cc11a8227423d1c2c912f51e5654580bc86571e8c3ca81cf06551e8e4708a9523c646a43d14a959326132c4d2442d82da10b48d7438ba3b60e2c50c4393858a08ec11a8095072523862fb866711c22a54261841e952b3dcc3ca48e18c5e0b142bf858511c22a546368e04952b268c2658990948b04dc5d8479fa2fa1e7a4ffc4e322da36dc25d49af8b0a394221fca4515ee2b7c4d7843f13fe0b244bd8c00938707646fb48d3858a3652428c6310e061eb40ec8c65057a09a410e8d32887f2bdc56f8615135e29144288bbf058e0b5c16c82c511a610fc6a089c30f5a31940ec826915de02bc6bc497b952a03fc13f86e719a634f4384897b05792a562718099058a2fe40c748d395ee2b7c5df82d70c2a26bc57b8adf148a214421f86630b5e379c6a08ad30cae2acc54a8d990b42234c56c8e451d312efe57b8bbf15bd333e3848cce95ef2bdc13e8cd31ca92bde52282cb15ee0af437e8e558e123bda57bc1d915ee09a410e8d33135d2bde52282cb05ce1c3c52282cb05ce3ef438481d919a61bf413f82bd01fe087457b8631135e343454a85a11ca92bde10e81d915ee34344d74af7952a270c2678af69def46645224e55a2962b62660c2cb013246643848cd30dfa09fc82482be887f10fc1638a45059638ec56f443f998219ac26e8fd71f1e2b640dc806b156647fc13f86e71a7a0af410e8d331e4e076454a8feb0b4210fa697c7411ca910fe26786ed0dde1db43a085590bba10fc021843895ef3ac455948e5883a239457b428182060a0479b45fd81aa17f214dc6691a5e0a6a777c5850d713bb6304860514053a0e2c2832e85373f8477f860d0046109c234814d03420a6c0994e6f896e4632711c07b1c451d5607284a70ea9399e85789aa893f19a424f4e4189c215b26fdc607051245546614dd5859a43e218ec41d090e183485f9127063a3a0a6ccc4cb020611c43748a9a9a5b13746ed4d198b0a15e264ac62105be3252539ca730596284264ac60114e1232e4658c9499f70b4c4ad4cd5a3b204ca5e5c90d0596252a563c57b0b0e0ec236bc24104223e9a061c1c101860844913438da13625a20aac15500e10dd61ba8ac680ff01fc04283c284f709ec2a0920923de13842a5838d004a006417b879d19aa33ea1c6c581071a18642a0920923de324c27085fb0c3a10743c685f51bd209e408a8ca908a200148a68bcb04420b1436b823b14260e441398d30979718642fd8c9318be471465b845d22650e362a0920923de0e3420e85fb1d1a37a213dcc930bf6107413d9003022a04342a0920923de185e17e802684f716042a5810f0bf6150420e84e108a22f2c6bd861704f617d20e4c1e90b0e072464e8dfb03d209640d64321864206b268bcd0d19e33c6c0f64cef89ba3bba431c86308fa11dc498486390be11bc4314ce9815a02ac16d48fd8f221e3c3a48c5519d106960d181a520b508e6110823891df23bc47e4cd9a2a21ec2656cf5107290c9e3bb91ab194d014e08a805280db40ec226404180da3f4402042379b32346411b40b3825e0c9c059820899371d242544c7d9e8e0f02193c61b064d311652d84cf14a130462fb866118c52f6e13c902e8e4b0c1c392431b86362f0a33eca6d09ce297a0e3c1c70cf92eae7c4916d060e0dfc194493b975624c4263893a975713148904b71858a438a307c41d0f1a0282117c60f0bee08bc1504ad790ba0c4442f440583be215a193c279080905a6242832702d1284e27081151a8e3f32193c115064e3f324e8cad709962ada4e1cad3099a2a524a6c4751ef924962678d6291cb04bc5e148779456132c51d4841858a024c65645478a8e31f2195cf031c822632029c32b00a5))))) (q (q (q (ReplayFast.packedGroup 6 0x6fc2a58035014609d4129825718260aec60b4035973e300c1cb8007182a301c3a280350d122f3c39b83bd1b163072020c089183a06445cf80d1183e03d40208bf1028a001c0b88bfb1bbe323434280a6832303d40c6c0a31a6905160518349069e30645cf804f00dd010607a80d1183e022460e80a3031a0d241a78c19173e110c2248145008106360688c1f0112307407a800708ca30842878143113104f664681339bbe047e0b88bfa81eb0d7436540d1890a022460e80d10912022460e8447183203b42178007014622646a48b9f0062487c33f86810d561c541898317001e152c35c8457113e117461084eb023e2fc2076c0a3069600245cf40d1888e306407f83a3074a3212067d21f07320bc45f586808113028c0448dff019e034460d834718320bc421780071ff606345e78037073e0c4c38c8689124e0d945cf40d18112028c1eb841501a2121460f40d181120f5c067846b10260e5401280190f39033e04480a306b102360038b9f0ba6301c5d8408981120232053c92703022f3a046c1831979022626f86370119001e051813501a22e7c0448e71034206f40038c1d011203445cf8c1f027a2f8c0c18b4f0a4502260538bcf01a22e7c01580c100aa01dc0038c1d026a171c2e98c23182a0914044868b1a762c040c886c71841029e0c38189000e3074046cb4f1bd9001e0038135014606045f1808d173e04dc5f881a1037a001c0c08be3011a2e7c09e8c1f030e06245a78526811b3484003c135169e023460c800717e2029c05c80cf173e39c409b8be3088e0bd41ad878b19220d1429c91531aa5033e0468c19026a028c7e840a7800e023460c81350146029c7388fd1173d029e0468c19014e001c5f88135169e0dcc5cf813717c6396c19140078342023460c81350146001c0998d0f002a2f8c22e8c1f027a3f3c5cf4007811a30640038be3026a028c7e88b9f027a03ca003c0a7011a30645e7813501462d3c7e882f5019e0204041808517f6304c60d8b9f0056001c14f40cf809e3d843cf40a7811a306417a80a3026a023460c8fd1173e029c60f813d17c639c46e9861b030603ac1a78bcf018a0d740278bcf173e00ac5a780cf0f160ccc221839701161a3c3418919180e03564068bb6814f029c0518135011a30647e88b9f026e2f8c0b88bfb0326111c5e78b9f00aa305403b8121176a308c6039118819f157c603823b11b902fe0628d5d0115023609a80a3011a0d1c1a58073173d02365e78135169e023405f8f61019d02fe05f83a7018a357470540cf982e02040418bfb0576304a046c0d1173e2f3c046871701a22e7c5e7808d074e00dc18383eb019e021460d83c105e2204467e831308e20d9c60f408d874e1a3c04640cf982a2e7c1d38037060e01dc09a86831232301c0678be3009a0354076846108ba3da2076c055169e2fc473880ed08ce308c36782ef084e116c18a854b176d03b60cd842c81ab2f8c02a802301d603b45f88e7117f6064c23386cf1845034609a80a3116902fe1e783cd18460fa461040af874e0e12055cd03179d02a603980a381521a3c05580ad015e36845e780d5173e00ac05180dd183a02fc7058d430116306460d83971eb502a60548be3015602b40578da1179e03545cf838b0d06249c067c137027a03cc5f840a9815602b40578da1179e03545cf802b01ea308406885ed0be60e2c06e8c1d01522d3c077817117f6065c067819503961dec17781ed0a96157c60c83a71c1646dc18a4195815602b40578da1179e01dc06a8b9f0056036c60a80dd183a03d461083cd0716301c48c8bd90d02091411f868d1846304c6a185931835033e06d80ab015a02bc6d08bcf01aa2e7c1c580dd183a01340278c07183224646ba8e0a8147128c06e8c1d01ea308405f80cf179e03545cf80a30a1e307c0ca845d17e20bfc8e781e517f50bfe0158d0b0d2202220f2c0d5173e0e2c0b88783026e2f8a0cac0f51842037460e850f183e066c053c45d17e1028e0678bcf01ea065405180a6832b02fc06e8c1d071603d461083cd09da1d5c39a83f881eb037460e81951832079406a8b9f243e19fc355846517e203d46ef8c1717f6488c17f41e581aa2e7c22b81e4832b037460e8195079e0a7e0908c22832b065422b8c1e832b0654068846b01aa2e7c1d48e71027a0a7c6e98be2875306545cf80f581a20e2c05780ab015a36845e789270cfe1aac07a8bf11bbe2fec75a850120ad03d6068829f01ea06dc7174195815e02b40548c17019e2f3c06a8ee1182a090c0ca819908ca2fc217fc17117c506565cf802b00ee03441c580bf0d32301c0e58e7c81a317ac0ca80d5173e0e2c3fa80d101aa2e7c17f81e588ca39c20cac0a9015e03440568ee1182a03545cf807700aa13941c580dd183a02fc1cb839d07520eac1d38c1b18320bdc8e58e6f17f6079461183cf048a0edc493867f0e421d942d485a7032a43fa1dbc0d5173e0bfc60f80a9169e04d4738813d17c6013c26580eb1ba107961cb80d101ba30741ce8c1b074e306417b8e6f17f6472c25983b7169e164c2c78c130bea193c0f244cb815602a402780eb19a9079615d81e5182d11562af8c0685ff115c068c0dd183a02bc5a78c2101a2143c60f836708b6115417f449986e239da068cc210932034460d85ef048a08fc61185931825034606e8c1d079a) (q (ReplayFast.packedGroup 6 0x1040628bfb008a30840048be301ca021c5e78c1f000e37cc35086ab0fb235345f84041808a30840438bcf06fe2d3c5cf804101de031c60e80499c923052022c087179e011404c800917c6307c0438bcf008a0ee460c843700760ed460e8349072e03145fd80e5000e37cc3548719062e152c0f48009010e2f3c02283b908a630645f180c517f603941cb83b5183a2d3c75f851f0656001c60f8df30d4e1a1490f8b9f00760d2421b86a90e320c4c17983170d421aec272837f180615443a3836b02ce02bc0c98bf0808b0f840048be3018a2fec0728087179e307c00380a301e23064022809b019a00645cf8df305260e54350809d09463842022c0f11832021c5e78007014603cc01f8049173e300c070823d0442304c0e1821f0db21a0c90f8045183903ce0628087179e06241628bfb010a00240518b4f0c7e03841108c130576305c640864d0b3234e457f82dc81e3021c0028bce81df2e7c0648040818b047c043c37f010e03c46108009001e11940b08b00810f307c0048be3000e2d3c05f8c19086e003c1b28087015e2fc40628bfb01de1afa062ce2d07620214010801501f2150a05fc0a318dd02be0a580a8810f00245f18c1f169e028c05783b3183210dc17e83df19220ec40438425017e031465c40f1973e030402040c580122f8c60f8c19086e3e44436857f0af622c476a907d021e296c1a6814b173d02fe251800917c6001c23284b717e22fec0c986a4815f0f7c294841515f21342022c0a3169e0d8c1da83df234e1052020cc1f183600245f18b9f005a001c0208b0f1839010660f8b9f008a01040518294808300245f1802d000e0e5c1da83b3179e30641a68040808b2e7c01a850b183e00245f1802d000e30641a68437090100d65cf80351806001c2e985c7182a301c61180c7048a09ac3a2403586da002405180510abe100c2058035065e2f046bd84230ace113201ac3bb082a1364197403385ee3ecc294402b88ae0344610400f983a03140048be30066001c0788c1f005630641a484371c1602bc347800f1d8100ae0788c1f183a03140048be30066028c17a802b18360e741e5808b017e1a4c1a3834f0e6e2e7c1fb80451a46143c8cf8c20805700d4051802b000e1e0a078cc1d01e203140048be30066001c1b4845708ba30845f880d101c61ab43468d091c16022c0838c19072e10bc0228df881e330740048be30066001c5cf8e39183203c4020839d01d2306a078cc1d000e2e7c71c8c19018a00d422b8c1b18423b24076c68f0d5e03460048be3000e11740764005800a00247d6800901a2012c1dc82f70b0e0cda002c0a307723bd416283710ea20014243844519b903a60048be3000e00d422b845d18422fc40cd8d69191a1a144938c79173d03467d68750806b0d1c05180d101e200d2068c3470146308407484af01a103a61a382f707be0ec400480a3022e14a425184b101d2307420a857b1d620cba074c00917c6001c1f583cd01d22fc435a83f101e6047e0b98bce81d30d1c004845d01d23aa40228330822f0d1c1ef80a307660ee460e8bcf018a0f340798bf1095e03a2079c07700122f8c00380a301c6066c688823d1a6103465cf80f1068e00245f1802d000e2fec079839707660ee460e80e9179e03145f880d1011503ce1d885291fca15ec19740f1868e028c22b8c1f069e307463383b3096e19ec8bd40ef9c121a82076d13717e1029e1cb839d0662012c5e7406386d205740394035895e2e7a004cb4f006a00245e780a3008e018c0048bcf006a062c5a7816480c73f5c04d402b98de2e7a004cd25173e00ac0048c19009e00d400381b902e22fec0318bf101d6374c33d80a7183a0bd40748041072e0e745818c1b010a472c472811681d330745cf834f01e5029e0dc80c100aa142c003851d18ce308460d869d094e08f43e183d91ce9018e003819300c614746108ddf0d5a1af48e784a3094e319c60d406381d2064c0038d2b183a2e7c01580c1000e1a2c33f8ec90116249c60d8397069e0bdc5818c1e806f308c1228c148013002406080a6801300d40518037183e00240038b9f1c72149460e40378146018c5f8817101da00dc01a8007069a01040938397183619ec29440ed9b622e7a031c037000e03b4348808b072e0e7c60d8529094603bc5fd819300c503be2948035169e05ec26840ed800e04f2020c927018238d201ac041006a0d1c00380ed179e0dec3c18b9e81db01045a78dfc8083010460c835d0069010608f8c1d00822fc401a80071bbe3234342921f06d62e7a020c0a31b6201045cf40d19cca377a053cd25173d0106003818101e100d600380a3006a306405380ef173e010460e921f0cfe1aac22e813317e1010602080a702ae028c068800701de216c2bf85850ba6301c5048e4680830104053815701a200d460c80ed183a15fc8298e4681e338e45e740ef82b23522068c0a7008231da053c0411852307c86a8035183206345cf834d014e1ae46aa8c48814f01046148c1f1c3600d460c8c1f031a2e7c1a68c29058a2e7c0038cdd0f0606245e740898b1a174c22a40358082013c17a8dc7006a0074037c01b0af6322a01ac0350082013c6e3855d01e203bc0278dc705ea0cc45a7915320be183419040358082013c6e382f5066205c45fd80a3004e045c0ab806f135e2ed40908c23183e) (ReplayFast.packedGroup 6 0x15ac0ec88630af6219c3008cc482e31eec1318487083a05c442e84df08423e44654810d17860aba0b8c58510ca15fc433858b020e0e5c2d086590ada1dac2698e8110c105a627a886082cf15042a341338bd204ca0b0d2091de100de06e803682b3131c72140038b7e000a0a5c5ab0a09051627e8652827b14ec78441338bc60a92093c2c515dd047e68f8f04822f0d1c744410b80a207ba083c107022e216a083c8ff0216041c0508495055a31cc08f411791fe041c05087cb022e34b408f411791fe041c48b8117023f0b2c48f411791fe042c050860d0f96198435c8d991226138485a84870659042e47f88f10592041e050810710b623fc65b89130b0a15fc01d891b124a24444bd88dc820f0284085891309c2121c20e844d01fe041a085c103020f43e447f40f98206213a050c8dd0142244448e80f903b215ac01d85a10d72247c47f82df0f1e1e6c3c98c550e1e3e1c6b98e8109ca09a41c9891481f32474050891107f600ec13e8d5b0dce247c079cd3d019d028646e89af0142245c115858c8143142c48e80f9014215ec48d860107121882050c4df122e1f2c35c803b123e043c079846b08fa216c30d841d20fa042c050812d09ca09dc1019035055503ce07988fe81f3247447f8917122611bc079c9c311b903c60178d850dad00ee078803b139a199c4bc82c521c6297c8da8cb114ca29646578a4c80772834536919d01e203cc01d889b04fe414407f911114b103ce53687b30f72334c37e870f04fa313c0798d72807729b480084e50372299401d867c81e328345368a6b0bfe18843cd870f1ab6076482280f11ae503ce0ec80f1843a09a4699897881df27d456a82cd147103b68a289f680671cec3a4803281d30b646d340e58a8a421420440e186563592068c41d02d1033e616821d1b3e0962066c2b9054d032643e8103132503160ef893e8183077c43440bf8d661e42057d17f0ade3fc2055c5851b7615e2054c9b3059625b2053c61b0545028e2bf8de4813b078446c409ba11226b2046c40510f1022e1378d82810f429c7dd40638596074a024c41911f9011654586c914dd01060fa8004807f1f546d3403b8afe162c1d8918480671064256402d89c60b1404c82c31a1900ae0158033154900ae016802b14ae15fc5538667131a17dc195865f18c629da01acc4d1fee08d2019c585005500b62c5802b926200ac5528aa9001e043c79e8a7680572aa42b581d9001e35144f0400f9552289400785a318b216bc555400f955228948d48aab001e2a94015821d20da2a9c3009013126100ae5548a2523522aac0078aa50c2a209401585a114ee2a2c88d8409058e1c1a015caa9144a46a4555800f154a314c498400fa20208742b581d904fa1b9c88d8d3d1b3d00262bf8326800f18047764005800a30641ae800e800b00ac60f800f068e00245f1803f173e00b40028c1b000e10dc0678363183900ae0078347007e2e7c0028c1b000e0d841ad8c1d1832032490f86890e6e2082007c03f173e001460d807d00122f8c003800f183200cc61083d1006a0d341a58c1f183a11745f880e3033600ac2e98d11018e305201ac0331842003c60c800917c600fc5cf8007169e00d40688c8d0d0a487c4878927183a031c0248bce806b003c60c8005183600245f180070146307c7568437112e00d41cb81b9073237fc60e4035800e00240078be31832307c21b803f000a306c0198c2105e22e7c01683130e261c643888689050e249c08f8bfa8067003c60c803f173e00245f1800708ca115c22f8161183e113c21b834d112d003e0048be3007e2e7c02a80051836001c051812118460f4c0198c1d0192003c22b845d18422fc406880e303361ab43578ea11c461a3411e82451826305413a822d1a862f3a007c035001e00cc60e800518360bd401f8b9f000e307c1a7803b1842143c5278899196e029a01dc033183a00fc5cf8c1f069e00d417a800518360024003846508be058444a9127014d00d601f8b9f0066307406480051836048461183d305ea00245f1802d000e0e5c01a8c1f069e0194344873707e6143c6108e63233d00d601f8b9f183a001460d800917c6001c051845708ba30845f880e303363a8411e8245182a45b413a400f806600d40078bce806b002428580051836048461183d317c62d3c75f81730a3e2fec3aa8c20806700fc0518033006a37fa019cb4f014600cc5e783d900120e5c01d8bf108ba01045da803f011900ee5a780a300662f3c0028c1b0242308c1e9803f173e011401d8c20808b00fc5cf80c100122f8c016800703363b12019c3bd009600ca01fc0bf06d600245f18c19000a306c01f8c1d0732011460f84370692018c63e8a4a80c701140048eac808b028c031403f86de00fa020cf911d621ec201fc00506ca028c5a7803f037237fc2718fb5078900fe1b280a88077001c0518b4f006e0ef41dd8ded00562f3c0608d1302ea2fea01bc51d22f500ce6ff87a7228500ae2e985c7006d0016019803b179e00141eb83b506ee159a002cc1d000a30640198007005619fc90f8b9f02ba00fa015c0330d5600aa01fc0ab007700cc01d803f001d00ee5cf80c1001e00245f18005183200ec019878908ae0e5c61080ed011500fe0ae8378800b00cc00280e9179d00ce0048087179e010401f804518320ee41af8032808b))) (q (q (ReplayFast.packedGroup 6 0x34488b832b0a9616840c6829c81c303843ae80d10a960a74070830f0cf2177423786250f221da42ab81d9014a1e6c38786fd0832043c07782c51d6630048f089de81df260c21581ec81c3034408780e11496274c23c8c510f22403449040e181c203442a5829c81c30cac3ac40a586560344087861d21aa03840528a151372281c2d08da90c060fbc7a0861f14521e443958bc507590296087875d12c21ffc4db8a05058a180c33c85b10c3e177420c8791142e02943b486fd09ae1d4c7308a210aae369c0ec8e3704690386068861d21aa0cac0878a191cda00ac2d0870481a30294068818f03ce03842c080ee81c3168483b906918ba1e443cd831103b21bf438780e1132a38c44f440ef83ce063c06880a5021e27e419585a1057603bc6d142bb85761d744f242bb8b4208e61668da283cf063c06885a1014a016427086cb067e447418380ff1e8226c46ea8958831f03442d0818f00b21b2c19f83071e8225aa0c7c0d1014a063c51e875d1459063e0c785ff01a216842c08a290a5e043c2a58dc9120d063e19580d10b420c447a08ceb0b0228e2068c0a5021e152c0c78a2112c226dc068833f143a47d4483418f814a043c0c7805909c226244a8911d01fe37520c7c18f014a043c2c081e7152e41dc3c88cd303ef3e1449641e7821e07dc53d89d320ee0b343c88fa10dfa139427381e714e907de23791e083db26244a8898105be0b3423787910f5e1bf427284e71306079e26b906f1d0d063e052810f025f2a3c0878e3f13ad02960878c00812f47842868f868127138c34d83c7012e0352040c5fb094222c45ba405981a20b1420e84e100b202047e6818f0132029417a81e6810310740408e93058a03442708cb700b2284c08681e30bf633746588153058a0bd4854812f0126454464881f68103379c02582dd0101067e0f983448103111c23582c501a2138465b8c8f01fe078c6f3804b0bf60adc31f8cdd056602047c18b36810330bc5d2834b0b9e30ca02cc0590ba232c202cc05902f20b1411d8115021a02040f68027033e199c06884e119ba28220cfc4e10bf618fa052c4e1221603441628cdc80b31384885841d1f9a379c06882c50bf618fc2bc819f00b2006417b85c50149016620e8fcd01a20164199419f89c23ac42fd82c50c7e32dc20e912701a2024c04c819f1a763ad478c8e8f076107de0e6854903ed08c6437823484470b143ea901e83db360411d40d18d960c941628f110df217ec27080d10446338c2d980cd1c5644f42db40cd804a152411180cc83cf15347e641e3858a1384423413d803a3462028c27b0b19012e025827704f2014409e80850c2d04f602585f10b2e138416285fb1b9d03f62d0885081ab021474b4051822a016402840cd8b320f8c2ce405980260b1404a8f2b2146234c11c85b680a3012c13c8277058a01446ee802705ea3ec2028c04b04f209dc2f88051058a10742708fcd031e46e4118859c80a3012c13b82790102009c2708e1503d9012e270804b03ce121465b80d51e1a152420e845100a204f420e84511d620b1404c90cd00b203f469d83231d220f0a025c1e7090e32dc747861b058a10742fd8ddd009603346d6409387ea024a025c0d51e1a10747e682c51bba012c11c8e190b2a0b1446981e31e55079e06a8fac825f433401340d58c363c34086853b058a10742fd80d51bba04546d640cd825e09e4010861b019a328a089d141237d00762bd87d50b0e0d14563853d003a171c2cb401d8cc600742bd85870faa0d140128019022614f42b081e700df1b2400fcda70b7100760098587003a007c03742ab88de2a7a153cb190c7d0a967858f96853f15f418e4293866a012c11d42878c121dcc2b442819fea39a213ac0ad18fe39d2137cf9d175109ae31584f91aee171c32842638cc202b46be82710b76175c28c858b22f5094e88282cd1ef608446fd423f86ea3ce4756422d861e0a0210fc2971da1080e13f80ff23be365a0f7c7d50d921e520f2c5f9058a198c7b941d3a36a13743df857f10f610146ed848d10fe1814423887b0a960ec427b8e5d1b5e21d4726851510e221cc20c87e88397077c14181231a5e1bba0d0c1a1039600ec0d681cb007616bc2bd864a834306840e5c887032e152c35c9197113d06fe63287ad0c6209a40ec8703237608d20d0c5850075065e0ef800a82f7168426683fc82e311ec23a802a8017002c0b88192801721a4005862f02f621940cb88670a5e180483b8f410f221e3c18381a10327064c42f41a1801618bc33941698016217c19584c702d1065e0c9885f10d205ec13d88648327002c21784cf098e0cac42e8ea310c1002e0bd88650f76064c42e85a1032e11ac0d081bf10d2218c26e800b1aca21aa0dfc19302f621940d0885f10ba15fc6b18866834305ec432819310ba16840b888691aca21ac6f3808d07f5065e0bd8193032e162c720819310ba05ec43281970b16041c2d0855310bd065e434819302f6219442e85a1201221ac3d6808d0cc632c442f8ad70bb5064e42c819310d2215c4e18859032621a442b8099058a06840cb886283430c7c0a98e7b020d065e0bd8865021e215c6e091a910d50656165897a832717dc2718857058a20720c8c2cb1b4506362398704831713747c7417b815616140bd818b1cf61164083418b90d20e24312417b90d2) (ReplayFast.packedGroup 6 0x7c135803e803f02bc2a587d5058a3c4442382632096007a079c7d5033d007e32082c51bce1f5400f86c901e5007e2a58f11003d02be32080bd1bce05a40c680af01e5063627c85c720f105a61a3818d01ba05a20c6c60b04d6127a057c347015d05a620a917b206d02be3ea80af0f6100fe639803f0b8e115c83c403f98e6190401f86c91ee2125424680f2807f201c01f85b881e7044c30587c7065611ac33080f30056288c54d8cd301ef3e1449740f3817a03cc187832b0226182c3e3846b21e103ce089860b0f8e220c2bf862b001222fc0208168815f182c2fb8f1f1c76123427c8d77052e02bc14d40dba21e08b205ec113017a03dc35c88070b02162c561818d081e16e406d84fb01e506362c58abd100e160449f81df146a03cc30a8a8b04fa05ec6698a870e120392079c20f01e503de2c38eef14c103ce21f893f056201044f740bd817a03dc07986b881ef06340d581a9081e02ac07b86630d6216bc2dc8ac104d224f45e386771ff227b20d4c18d0356078c0ec856b15062ae485c86b1158218042d788370cc618846b087910f3607fc37e870f1bce0b1475989ed0c2a3d5c20881a883c709f4378879b031a18843008587067e2b020d5ca3101e715ac0ec827d01e61b9a0c6c1ab142e16840c690ab0b0235843008a328357063407086151516201c2a2865d058e104410e87070b71063607b86210f22334c13e840f0b72363c88740bd831a1ae437c80bd146216045198d3703be241205ecd410b0202f408789ed15821fdc49e40bd880e160430a80bd132e06a62a285b9058e09a433b82eb0c020aaa05eca8b0c2a101c271807f0cb631fc13a80bc831b161c4d7897482fb1e6c83b411b8b7a0382089c113159605f42c58a628227267c0898ac502fa161c53141138236044c6a28aa3009627c20bec17d1282063456586250f22334c0d48f85158906a60c68347035906362bf818c831f07d480681df08c506362c28ac51282077c4cf8585158a2504564827d0dda1db466b830f03c62a8a0a0c10302fe1adc0a0417f82061ba20bec17d031a2b2c239817e831b05f42c28ac5022605fe65b8aa282fb0d1c461913b08fe11ec5518acb157e3c7c157804b133d044e4a0811303be2b2c0fd908d118606e48a38abe8227162c531830f12823e14376876d0afe335c56440ef85322cea067cb2115c604ec58640c18b421eb203dc89300f603bc46088ab019e030446740cf819e076463a853b0af6161c6f140cf84fa1b9c69e80cf232e235a077c0ef11ae350443e40ef859625ec43e407b90fa01ec46b80ef03ca233a077c07b11ae13d446480ef11561334060c5a101821eb2077c07b07ea235a03ec0ff005901ee165887d00f625ec455407b8c8201ec2d08d19119d01ee43e807d099e01ec2fd88b680fb0b2c428407b899a232416284d080f300cc5d5875f1d1501d603a8ea70f22188430083af0c4a0b7c03c807b0fe244bc3f28479067e1f6a03dc07b00ea3a9c3c886210c020ebc89780ef0b021ae203dc0751d4e1e4403e86210c020ebc31282df009620c42398581102d01e603a807900f615ac0ec8cb281df01d403e8ea70f22189423c84730c4218041d7861d0f8a32dc007407d80fa3a9c3c880751ab23a9c3c8807500f201ec3fe8cb303b2188430083af225e03842b587f880fb3a9c3c880750bfe188403a407785f20e3c2e58f1880eb03bc3f580ef058a044c405807500fa01dc74287010e9e05f441e84f510aa0b2c0bf881f01320e3c17c8bdd17162f320bfc0ef02263a1469e8059105e133c3d085a103cd05f6077807900fa39ac02c882e822703bc42287eb022620f4396807900fa39ac255882f1bce2152089c4d701de202c3f582c5108a01e403d8e8519661bf40ec87091bd6207c2668e730b4238cc42440ef81de044a0bbc1031ba9044e0be811302ee01e403d87f105821bf48cd417d82ee1f5a089c1130b5e41e2089c11302ee05f40bf86df0cc217dc75f417f8c1617dc2c98ca708be47120bec1130c1605dc2fb817d0b2641e465384b5238905f6089817f219e198430585f702fa12dc0d58eb5195a138c0ba863e82fb182c2fb807700f6416c83c8d7d03520b6c25c8bd1051e163c2fa41138cc205dc2fb811302fa06340bb807900fa01ec5fe825d0b5e075a0c6c60b0a8905fe33085f702fb05f40bf863e8227182c2fb807d00ee01ec5e98bcd0226416c65384b50b22097a089c07700fa01ec5e98bcd193a00840894177831a063c5e682c502ee211a0c7c18f038b0b14870418f96e214a20c6cb71031a198404c81c519620cac03c807b03da063c123881a83db01e403d8247103107160c6866100f201f42c288351d0a1c04658874f1cd6209a0c6c2c521c6199c658807900fa071441f818d1061071616290e30cce32c4195809903da3a6c0e2881b0f4216842c2883483db01e403e807b100a20cc0158ca5058103be8da912b03721ef407787df09ba1b920f3c0ab1091071603c807d0e5a12aa0c7c07d00f206363968e6a81df040c74f40e1814a016407085a1014a03440778977061a3d04097c27b134503be07080d10a960a74266875881c3034408780e112e225444c286030c421e443c786fd0de611e43018961164a40ac8f282c91d7a071478e838081c30164052c10f014a03840778c01025d03be08780e10056)) (q (ReplayFast.packedGroup 6 0x3e146698709233215fc538407989ce01e20ccc4e7043505262bf8062827f138c66040fd820e03f40e2819f0076052403185f718da16843338c6314a503f608380630cce05242fb8c6300c6161401d813f01fa2ee4502413f80c6199c0a485f7020e06240318667029217dc63180630b0a00ec07e83fd0b420524333880f149e069410c804b05f6292c0d088a502fe040c35b87090ebe04fc17480871f02145c0cc82cf09d2079a10dc4191df9086603185f707fa168463189c68293018c2c281c501fa00ec4af810712fe181403183fd03be2d840a481a5129e086c10c83048437077c7de897e8433168c031866704d2175c6a883eb12ee0b2c10c8f93070d086603182fb0342040c6648afb12e5069630281f5059a13ba0cfc58500c503f603185850076041c3178c6c8143133c884406382b20acc07e8159033e02840d280630407000c3c881ef99a6080a031c0fd00061e643b187910e921cec35c897f12e632ec4bb895f00c625d420c84e70e4a3f2a031c06301f9069602581a4835b09c477241a58d7203f44bf91a912bd028607e8159033e000c3c8803b0142012c4b886b312ed028607e8159033e000c3c9803b06561e142d08f3101fa4524050419f8076067c0dc81a082a7379c05240fd81fa02244be40fd8d7225f45088a7301fa25ec52840fd8d7229cc508803b12fa054c53084c901f9056613181ac82a725f40d28a5109ae0b1466e8153007616840ac87ac82a7294462284cd02a6299a0d2c1a5038b098c35c41a5902a3a8c420415983be0282076c0d7014a2abc4148d2c81af029455780d7131e304460040d7814a2abc33082fb131e029455780d701da33640d283230b7103b6052858b155d035e0528c11155d02be05d8ce304423cb468b8ef2814b36ec06b80a50656184c33185af0a8a195c0d884e504c638846748ebb017609742dc8c931c4e0fac544837f0c421e443cc87490ec610ac0578da5080e03b4288802b02b2265a06bc1c50c26198c2d786570a8a0b6454580030f22334c06b83db23be049a06bc5af100e1f5406b41c59b760cac0f78dbb04c6184c33185af0cae201c54580030f361c3c3cc87630f221d2419581c500be039476941c58b5e075c1bf84e502b210ac272899708de14441f585b904c22592097c473025d06a629b85350d8a00420c4c4dd18c104f667a827c81db18746bb8ed4815742541494089935e02242c380ab1a3230b412c8229044216e4876801d05b503a60018bf2811326bc04440d78cc63d5c07485d6811304f42c282b1015615ec2c380ed18ea022406b8f471a0103b677c8b3b041a3fdc6f891c0811331d42b585870b0a15ec0558189000a03b404487d3058a06b411d86630b92141c1114089800a10fc0fa8089139e27741f7826e8313161c2c282c5031233720a2c6551e99046e1668d9a81731b3410d405f80be28ac08d8a29120641dc3c88cd304fa07642b581df144d017e4818585144e077c08d8a2900be02e44dc80e11456051413e86e70de6240c3048b6b1955051608d8a2904e6240a05cc963023628a429780b9142a16847f140b98172071451540b99dae000a02fc90300be28ac0558a2702364084514405f84da02ac5138903023602e47e38a29137207d40ef86090a5e2004139818f201a28b402f86d30dea1dd410c8cab0936091416a85a5035102e62c590f71112240c50380610156289c08d85f703be02ac1d880b914120bd40a240b98cd60d147238f65017602e47ec85d6828b39342d88b9a823715fc51582750156289c401890312c6046c8a48a2c823733947fe814505ae046a13ac57b144e0a342bf8a2b00061e44669827504f90a362bd8a2701c215fc515427583be240a139c52f0c12403437a8775195643a424d426d8b16281a135c32b21e200aa131c5af185a198c12c801d0a0e315a0f7cd5f000504be23c802a800707bc09786210c4a0b7c00182631d62060c0a942638c0206e46f7400383de04bc335862508d60b7c2c091ef0a8216b47918263117209b468e840b09b6000c135426d88963c8c2d6854123de19ac83e85290686102c135cd511d4a3b82131c5fb083a136475881a71bd2183c18141ef9b7604be09781ef00961894310860105be269c23c897f0b0226c20f7c6250c42180416f861d189216046ec412f8c4a18843008a8b003a1b240978263005611cc35c8581108607bc20089a304e616e2131c6c90faa007454586250c42180416f846f08f2387c2c0882d1322369c20085b8825f007431285fb009604bc23c86b90df2170a097c04b003a1884300812f134101d603a8e0084a301d4128424780ea33fa11fc075051907fe03a869683f701d434c41ed80ea3e920f3c0750d29079603a866c83c701d434f41af80ea36f20d5c0750ec9004603a8010835301d4136419f833e077c083419f835209ec0cf41a99ab604d42a586b914ba22e4081903c833f152c35c8ed719290636055858c815f3b0c2cc8ef30bc6318a01acff30069007e00f80af031a18ac0cf8c3110e9067e3158641003e238c887854b03d202f40308f6f17310636320801f031a238c887854b03d202f41a38c73055a21d4030822d173a08fc4c5418d8c8202f42358c73055a21d423d826b132d02be00f88e3015e14bc4aa900d0c1207d43ba8568815f15fc00f899a807f06bc7fe401f9822) (ReplayFast.packedGroup 6 0x31e03580cf162e2c7c5dd8b1280cf011c03380c380d618cc2eb85a300d213942fc863b0bee16bc2c982351cce022e80b809a80cf011c021800106ba0114034863916222c8c09d8ddf166a3d3c0bc83c680cb00041a3806b0bf217ec03281350276033c593828103ce0682023c00106ba0d9c022808b008601ac00083a1068e17e42fd80470e661a0c061806500ce04d406782810425030e061802e811700042c085e31df21672023c06b00020e841a38047018602040458001068e01ac5b3882116c90206000834700d60202061c04300d617e431d80290062360c0c08b1c81172d745a9882116a9011e03583a1005e084c045817d008e00041a3821300ce1a1c33a867f1a361aac5968b4516a604ec6ef80f11b9a3f9c59c828516b6341c5bd408b80020d1c035802f01032d8c5ae8b50808f00041a3806b0742084c03386890e6e05f44108b5d16a9011623280688003011401d80810002011c28e8068808f01ac31980468003011401d808100d618cc00080478bae04845c04001808a17ec2fb803b0102010c2fc834d00020cbc14a8b1d01a6386c02380c28003011401d808108d617ec03483db00860d34035808b163a2c5c1de8c69176a44e42b180010251022e02285fb0bee031a040c08100d21474022804315c600ec0458af10bf217dc2fd812f1d9a031e70d80470132030e03585f90c761ca2023c06b0c76011c811408b808a17e42fd804301fa2b8a040c045007601ac31985d715e60d240908af0808b01140408af4808b01a42fc85fb07ca01140408b83065e2f9417a8c6908ca0e5c583878b212a2cc459081171489020622b8068808b01a4035804508ae2da2022c03b0696031c034806b0c7217e431d85fb0102122c2058457008a03741d883b51fbe158c2ba8b0716ae030c0458b4881bb01a401d834b018e020422b85c7171e09141cb85f90bee2e1c178858d0ac61c9a063c06908ae2e22040c03700d10116022812a80d3047c08c80dd020e00ec04080ef00d217e42fd81430a16102c209832f018e0d342f085e70bee179423492030086053458e821f01d6343c3bf82a2818f171c06380550bc217945c7824507aa11a40a6821f16fa06743218e4b035d050e08f806901de041c08c81430b8e020406e83d9028e17e42fb8340828f00ec2f085f70bf617941a284690ac605241a688b10086051c58e4149818e01542fb8b8f04a22df414b82b08287047c08c810700d201ac31c85f90c7617ec19783bd18d60bd41cb848b0f16425405581170252052458386e1047a36e208fc119020e00ec034806b0bf218ec2fd8b69033e0cbc17a840b0156052208cc1070102071403441178aea084a06ec107010201a408b8b3301ba11745c640dd820e00ec07780690bf217ec1a68b85065e0ef41ec8bb522720e5c2058b090426037208bc5e10bca04640e28468820f0d8c034408180d203bc040810681bb05c45d840818102101c20780dd052902062fc85f70bf600ec08f808108161494197811716e9047e31c863b0c66050c0a782e1054d041e2f085e508d201a41b080ef16ee01ac2fb85fb16522d7c0cd85c716f209141ea8107026a31c2083c05500d62d7c06381ab0cfe06bc64686390c7618cc3a28d6903da2d0415381070009045e1a68b6e81df17842f280ef08d201a45768361038903be03485f70bf603bc08b8af50a4a0ddc250411780d618ec2fb85fb00862b8c07590f31cd208ec5828117081e00ea077caed02a2051c701406981de047c572806908ba2bd2077c11f00d201ac31985d7074206f410b8219039601ac2fb803b06ce0d745b48b8d16ea2e0c1e682b501de00c414b8b5716fa0674121821503f5085e03586330bae047c0de8069042e086622e8b88842f01ac31985d7023e06f40968069042e00ec249812a842f01ac31985d7023e06f403481cb8696048422e8b82837b17842f28b2f1b1200ec090834b165505f60358b6715d604245b2411f823201ac31985d70bf217842fb85e51b1215bc2c6409180d63cd2034c5e10bca11ac034811908d101a6035809100d20e840658aea81232cbc0488043163d0246048814716e502462fb8afc80d317dc0348b3316ee053415c40698c6618e4235852b0bf217dc2fd850f0056086c3998683042e08641a7803b0b0201a409a811f08ee16849018a8d037a0d740484069869e17ec015832b0bf217dc03491dd243e243c14181cb0de22b3c0be8670842f18cc31c846b0a56143c2fb85fb065617e468282168437143c1e685f90bf60fe41fb8347069e0d241cb91fc842f085c10ccae515da053444e42178bf618cc31c846b0a56143c2fb83cd00d60d3c1fc87330d06085c09a85b91195085e2fd832b121e3212109c213042e2b9c10a8b3c842f085c574421380d62bac59f82131699079e10b90d0838b17dc2fd8525190506860358b3f018e17dc8ca8065167a04d409d8b41056a0a64591419f80d62bac1a68b6280032c4c0618000829300ec2fd812f242500be0178af1007a2b9a017c031005e2d0a083c04d07d901ae083806b139217dc15885f90bf607a45a08e67071a027405282e301360b345b641078bc2179c2fb810704ae0954151410780d6328207ec04f1b8d018e4d784dd058a3c443358e9d035a178c035906b1ce900ee07e803b0292283a01dc0fd00c6161435c803b020e)))) (q (q (q (ReplayFast.packedGroup 6 0x14c033810f008d00467e08010808f01640d38853008d019e01d802f00be0c3c23980e100a613d4032861d021e0cbc3ee8a2100ce13d424782dd1dba311a033c4f5056e0b7476e8c2e80cb17fc30189c480a700ec01780090062029402f84730cca1d043cc8cc718a22712018c02f01c200c408a810d021e0164023c5150df635ec8dc87b4806300bc75880e0805f00ec0178031137e011c51b847900b20e348404047806200bc01d85770c3a0b745bf8cb709060adc447847f186900c601780310aee00bc01d8031008e379c4f98479013a40fa023c02f008e0b2465b9061203101162d78fc2806300c44d68045008e014c830905880a732dc0174047808a00c401d81b910f211fc82e404592ae00c602c802f807600bc09a80a50062017c40489bf148611cc00f8d6f0f221e3c080810519a61bf439d86f316fe435c3d78cd10516093c0fe819b013e3f2c184807480870b342399018806300c40dc812e806302945bf8e7f003d00be01d8c3b014a00bc01888851bc2406444740318bfe029400f879b0e1e220402f8f2513c500be05289fd11a232fc558401f998e2c6a004c0650b0a00245188045003e017c0218904803f01940048a31003e044c01789bb00ce00ec01883eb008a06e4517866705a60b7423684950afe028c48291d3184901160048a3100122414004888b00ce00ec030802f137601940c7857f146500c60048a3100ca199c4828045111600c4000806700760184004805f061e11d41ab89650e360b1439d86a31dbe364a022c067007600244828065005e26ec021805f061e15fc519852f03ea335c1438766808700bc00489bb00ca3f542bf84170f4a28ca017c02f0063002402c8964805f0194004890500ce00ec017888b00be11d40188046805f0b440324009808600bc0328009003e044c88780c4808701142618042808b0024032801f022600bc11c80450b42010c27181a51245011600485a100ca107c271857f1509010e20f8064805f019401782d1005e06e400488f503be010c4ea89eb0181010e0328009003e044c165897b12a900260178cb7010200bc032849500862ae454e804500120b34320828500ca24f44cc82c50b1615fc01d8ac1006a11b40fa82dd1849010e0dc802e801301141428065022616140049129157100260898065005e161405e8045133201942c28a9d127a0d1c1428c11150605a419780090afe0c2c1f78e4f184d00be048808b00a601ac02c808f005e010c4f6402f80d60164017809103be465a017c02f012203e449740c5859a3b62061c47b007501ae0458999005e0194035846b0922121c01d80db131501ae0298997011600bc03289990b1600ec88781e911c611ec03090f71739014e0328ecf011601ac01780c300ca1f8c4cc858b0076443c0f488e300c2123421490f7173a11d44c58e4100a6102c18d40c38afe0192045c065011619a40c5802f0a96010c0488955018605dc4c540c380ca162414f408b8a96010c04880650186255404591131ba9030e2a58091008a016404740458086011403240918002019408986610c16007c01780811332062465880d71b322ae2017c875058a00bc048813f1145024643a8059072e01948da88bb219200bc04788830122010a017c0650226007c01740918182077c0c9408f86560b340478091115e0e1c669877904fe040413e80390f820b3430380651eee13bc17484eb03fa1c2c37b8eab00ea106c3be854f0a6a22f42be88be81230b340328dd505d2040c3848cd30b0a03dc54e408f859a00ac45d86eb20a1022e4aa898b02ee21d2021c0650b0a010c4cc806ba36a0192021c06b0102010c032893d0cce266402c82fb153a050445e404380860192040c58500c901ae4cb80891571019e2c5806580ca019c08980a504c601ac6f3899880e72a2c30a80e480d701ac033811300ca02946f3827b133501ae033811300ca02946f380bd068e01a62b18eca80cf019403386410af201aa033c00100ca019c0708fd700d101ae8d48a3080cf019c034c96523520192033c059011201948d48001058a019400187910ed228c402f8fd7145e1d7450b84e30132075470e8ded078e35fc19c406580ce2b0c0628065150e019c56185a10f5a01944ce80591541019e044899c80cb019451a82cb12f62672032c1131a822672026c30f0075011e2c28a30808b16144f640438b1600ea018c1df045900be2c288bc800300040178045008600c42358001191e146a022c06b0c662e42018c001008a03641bd800100e6056c0188000808b00bc03586330bad00be017800102b617dc15c40438bfa0002018c15d16e900be2e38001005e0df4367801919ed00be5b98b75000204841b58b6f069200ea000c00100d2139403585f90c7618cc2fb85fb005e16041b185d70b4600c46e28ef915ce08d473380a5011500c6035863300020d8c2eb806907ca178c01882652412412c017889c806301a42f085e71b7e359c017c00106c600041b3835d005e2e0c5c4803100862d24048810901862e1a021c06b16d200042c083470c66071c5ae8b56805f0004035835d0c66175c03485f90c76011c0218029005e360c04781e88087011c021800100d60d741b38581074218cc2eb804500d217e431d80650cfe1aac03381e9038e0204063808f009a360a047c0850132023c29485030239) (ReplayFast.packedGroup 6 0x14c00f80ef014a0cac01880331aca314c49c85d9125900ce01880030f22334c05280330b4207da019c0030062152c8a48e59120d00c600f8203021d00b625d8008803f01540198051005a00c4001801f00c9015607b8051810e014440387f280a3021c2a5861d00aa25bc05286f900a10156018808700061e6c387806500e60152043c54b0062000c0328cd3010d00ce018800300ca334c2a58033010f09f472c838c806700cc0188f070cde019402accd31f0a23b2019c0310006019402a8033003f152c72c8e53003e18b413d89b080ab13d430a80f8803f394c00f8778806700cc032403180ca152c01880e10b02043c02a8b5901d21e6c38782e9006700cc4b040658a961e443d98003006203840dc840f0b021374335810f00aa434c032808708d614ac83b84e51bde28043244087800644c2032c4dd0cd602040c1911c80ab029427a8d6b0376125c1f08f5b052100ce7748f3312c609ec316896a805b03844b38003017e2582014c2851dba361a013c5a11e25007e4c484cf1329003e0078031037203442498cb7014a00a42f4854121a62dfc013801f00be28dc4df8bed0c461fec2728daa804f003c01881b901a232dc01340298052187400780310372034465b80a5036e06cc16e8b7f24120584825822103920ac400f838d181500a600781b9196e02d40db80bb0b6e00c406880278012009c0528b7f003d009e052805f00ca28dc3b08a42803f00c406880a505d21c2c3c9801f242e395a007c1b9196e02940db81b300061e6c3878147004e003c235812f08de00ec02f82ed04d200cc0168425067a00a2016c12d0c3643d4234833d09ae00b4284403380be02940a8402d8c36088408c4029836606e465b812d004e003c016846f00be0294001879b0e1e06dc0a382ed04d20ba4163846b0c3643d47db8ef91e86052410089ca804f00a40dc8cb7004e00b6097833f007500a60dc8cb70056000c3c886fd19a609f413f8027028210c40a481df1e661b0c03e8928804f06e465b802b00061e4437e8cd3014a009c351814f00fa28648d48a8e804f06e40078cb7014a050a007c1b3037206dc65b8147001e000c3cd870f0f321d8c3c8873b0dfa334c3c980a50656145c28983cd004e00a44268a4308760bb417480ff0196090c0ce81e30eb613c47128fcb04fa0e940ec8a93005a26b2014c147037206dc65b80030f321d8c195851309ca04b430d8eb9001232e48c284d71e2a124c0ab83df176608143e8825a804f000c3cc8763196e06e419585170a260f3427287970e3a1e4439d8769025a186c09a80331d7213ac0048fc9197210948c284d71e423c54249815705fa028c01d83df1766009c1f8830f16960d5411e8029204a177420d80e700aa091c2ab81dd03fd00ce65b81b90656029400187910a261e643b18517079a1e6c387873b19a600cc3f7896f05da021c1748243033a06bc3ab84f104fa448c3bc4033836e32dc0dc832b014a144c272812d0c3606cc0198cb9084a461426b815f097a3c541ef81731a62081411b82a0806706dc65b81b90656029400187910eba1e643b1851707d61cec0d9800921f600cc01d8823067a0474057904a801f187402f800f02b605740018791014a47844e186b314fd057602f80a51562291c8b1415b86561874007851309ca000c3cc8763014a1f844ca90091d723b4c004811d1a9d051e0018793037232dc052832b0c7a0b140c381750f0a05240a7814712c605468d48994829f269c8f08966828f000c3cc87630f221cec0a34149814a187458a91a91615051e28b851307d61394743800909ce3f2c66d8e52828728dc8f08ad082831874338860117da0294676824d08de46a4568413f861600ea095cdcb1c1d04a66b882be823f2904095812915ba047c4d5412b825226ac0a0807b027e00245678caf0255050665b89ab027e00243098aaf02862b3c0a08a911482212c2a28045058e06c42728da50f520874110803b057a100437e8ccf0b71050e4258cee828335044d5413f9356290416280f10cc62b74077811e826703c416281cf190d04ae02c8aae825303bc4d541279be20884093411f832a2a4402c832b155e0b2c567919903221c2438687490ec6047c0048d27083212a41cd8c7a823f1bf4162884b09ae1d4c7308da71db2402c15e411b858a03c2079c1df0b4200ec186855b0ede1c7c2a5839707d600ec08d835306a211ac079832f0a423eb2079c5d30aea03cc604411b87d600ec7238c6b06a60c04606858d0ba63a5460481d101e70854602407d84fa09fc0ec807c800300040794119800208c208bc00103e5044e0008c608213000436d4107800236b207ec001055103e60008eea81ef00042e140f180023dca077c0011fad03ae000825e81bb00040b240db800238aa06cc0012389035e00091cc81a7000463140cf80023afa063c001227d02f60008f3a814700043c6409f80023f62048c0010ba9023e0008dec811700040e64081800218fa035c0010be9019e69c859901d60ae4099404789aa0022021c0310c3a0562018c031008e00ec017804300a700047eb80e08087010c4a9810f1e2e29e44a84043814a180c310810f0f221e3c3cd87690dfa1bcc387804300a60c34834855b19ce2dac17382890f02313a029c6030c421e6c052811b1311010e0528d2900863b4a023c02f01c2)) (q (ReplayFast.packedGroup 6 0x32dc006804b057201ec06a81e91e72047c024400da2163ac4074804b011e003406580a7099a0332006c00d083a3a34885804b000201dc5e18bdb010e02a45fc40cd819a1eb2099c6050a5e0662097c5a100a203a2096c4c501da01e2095c06f00ea142208ec11d187d00860108dd6823f01845cc411d9886129c5ff411b83be03a208bc05901a900ee1a5803a80bb017401d4111869a00ea030c061007503c623a803a81db11b401d4009897a0022073c4bf00110396260800881af0e3c00440b78722002205ac16b001101d627f800880df140c004405389ae0022022c425001101060768ab0806f015c03a40218a96228200fc0011a31007627283c9016d0006000801f1516007465085b8803b007c545801d0c1601144038db4800300742c586630042182c01b82fb0001008600e8585058a00843ea8f1100de007a010c01d0cc6034c2c58dbb19b1007601b8dbb01b2007c020801d01d214bc010842f065604746dd8021085e0cac05a801f008200740298a8b0c2a198c07385af100e0394022800903ae1c24272841906fe326a010c053003e010400e803700420242029c01f0082007406580a7003e010400e803701b236ec074852f01aa20ac8328771099a1bc409e40419b76198c04480d31bce03a4029802b008202ba029c6630236034c04480e9003e185401b80d9124a15140228da5058e087415e86ff193e3e1402940b5816a00dc06c866301ae02240698de701d20294492805e81af021c05ac0d71bce198c069858b007602d42d882c501e2002402f8419083e130c01b8dbb003e04445a5894d05f62232088c73f0e861db4378827d03be242c07d8900816b035c6f3805f0cc60b1407880090b16161420f8e7901a600ec6dd8a37016a11b418583ef189605a4657888e81af162c01b8eca816b02942c28a1a808305ec007403f822e0d1200fc01f0b16182c01b8000805f10747ea87c6803f00dc331801f23561ddc72f401f805e350400f402f809200dc06c803f00a9007e01b80d9003e014c056802f007f0ac4020402f806e083a00fc26301d2168405a80d5007e077c00f802f0592214205ac0e90b4200dc84580d8807f36ec3318cb1065500de331803f006e16d42eb403781ae160401b8ffc807f16042da8663036a1f54403857b0afe03a406b8dbb016a339401d8269058e00fc6d380cb01aa3224186811081af198c0698ce5023e095c3088ffd1926117c06b411f99ca00fc2da86630bae0ffc20683e6823b0354832411987de00ea088cc650149043e0ef802e81f302242d080e881ef05b40044003800604aa074c003023d039e001813280f7000c03d40c980060322054c003015103860018cfa81b3000c21f40d58006399a068c0031795033600190ae8197000c64340bf80062cda05ec003221902de0019156816b000c85940b3800628ea057c00314f902b600189dc814f000c4c340a58006287a051c0031519025e00189e6812b000c4a140938006252a048c0031325023e00189a4810f000c4b6407d800626ca03bc0030fd901ce00189f680db000c524406b80062a62033c003140501960018ab680ab000c4ad4053800624aa024c00311d500be001890c803f000c47d400f926e000e029802f058a000c27180991e22003c0f880910476360c7fa8d9c802f026406984e3058a17342e580db03d5003e04c80d3058a01da001c02f058a0154004800f00ce019400f80cd002e000c30e80e9205a0b1c5bf806b1ab607645de8059014e017c2f8804880d70b2c816406781de00ba032c01f00c9003e01780550012007c00b800315b6180402c8ab119be003c4684055803e005c01782c500063c440338adb20ee1e44669827d03b20b1407884d700a9019e01782c509ae3c440788d5b03b2015673087530087369c093402f802e18742bc8017003e01cc8d489ac80431be42c640178006187405281530042005c30a84e104c616bc54580450b1a075c37c80f90966044403680d700cd005e0108153014a1384001861d002e045413185af1516163403682270ae10086052804302a603da001c0030af6007c2c0802e8007000c01080550d622be427940558006008413b80238456324c2d6866b23aa3542001c0030f22334c37e802300fa008c2d68c5b0012008413c827723de035464985f300061e3c62a879119a618642bd813d01b2317c8ea82270b02446c05b803b02de11e403589b50c6a18dc02a406b803e26b202ac27904ee023c6a38092804700842f980030f2218642bd802300aa324c2d680d922361de40438e5280ab0154001879119a617448ef82c523de3c8c010823b012a0bf48be4055858a020426b86b08047000c3c78c550f221bf42bd8023003e0cac6498de7043a429402a9161146d008e2bd80030f1e31543c88cd3027a3cfc02a40218042008c1628541017a031c001879119a6138c04c8ccd1d6d008e01085410af615cc05e861900d6105c011809701361504904861900d602b405b8225040a170464e8ec6813716b43358ca11aa1025e001879119a604f2011c54100120294001879119a615ec47e809b04f900862a0861900d634748f740158042005401180b280871be40214087a35201ce00f896880cb46a451b4055803e133485280971435014e30e805184c615e2019c4e500630f24004401f8062016400f4031803e) (ReplayFast.packedGroup 6 0x381c6cb40178012019400b806100ba00fc018803b003e002401a806508ba115c0148c6900860d145fa8c3d17ce0bbc504819b01c630340ed8036807f171c0fc401780b6002401a8065001a117422b803f1c8e414c02a801f001600bc50485d31072005c02580cf1a0233d201fc00900ca00c401d803f08ae30f401a800d001600bc00b8072807f0024032803522a231a2014c01b017614fc037401b8012117400d402580a601b200dc0230012019403e801d00f6000400f8025005e00a401f88e700a2003419582e50ef230343d98cf5013a0e3480080178036005a028c01f000200241978051088e002c16e88ef0da900fe00f8055196201b419782e5030a2fd45d38be7026e1eac0678bd68053009403e807b003e015400481e914123fd4658849905ca2e9c5fa802904662f5c3d58135026e39a45f340299c8e015401f4025803a007c0128a09005100fe7b285d6805300241a2803522a1009600e807d00f6009460385d3006200240318001007e1d340148bc8804b083410580bb004a0d12014c029137901ee271839700fa000402a801f00da07a40408de500fe472403d40818102082c0128e468103000400f81e900aa01f42e9807f800a0b7460388ef1856302c12086e1019e2f5203ecf6f001101ee1d88c69077d00a608c80291dba277a039c07304d501de000802e80eb017c026813f143501ce078802a8007074c001406f845e000a036c41f000501ae625800280cf0ab400140658922000a031c62700050156333800280a31274001404f800616144c78053083d012600980ec808f004c06140318006162c0184035892a000a018c0031862000c61480030b0a011c61c800d0062008401184e30762115c01a83c0808f000c0068629008e034c741403582e600d2023c0030062042c60785850119010e1a2800d20a500d608e80e68063000c018803501be060c009804f030a18a404040358006004c0068f1f08ba310407880c3005500c609a8031003a000c87b873d232220ec0d18583045d00c609a8d251b6643dc5f48bf702720df4620402f8062010c001802f128a138c029892d0832004c0768ee30069011608c874a806b16144a4402f803e2524022802f127232dc01a800a805f011c00f8949008a00bc49640478372002a022c4e30087000c20f88ec806b24b40178031801a24e2017c5a1014100b600185851265008e2bf8002803b3c7c001401b89ce011200bc4e509ce014c1d8802c8027162c001400f820605fc66540099852000e006800f00260cac00180088027000c009800f0656000416287ad037e0344044811a801f004c0078013002e334c38480ef2332000403e401784fe040c0dc807a8027004c07780868027000c19586310de20144074810f04f9003e048800100ca0b2c001885101de0caa004c7ad003e0352003c1f50db9000e0018007003e032a003c0070006003c00480f90149003e16280830026006c7878d3900a6036a004c007001e014c0048112801f003c1628007000603e402281d9000201ac056861b011638347de821d04d2452c4e54009808a002403a806f00850026029802d001202dc05a8042801f0b2416280030002001c04480e91e2216840358053022601147bb84e5005a002405b8163016a34fc6d381d9024d001e0018001000e03e40354007800e000c07c80ae800f000c003812f01de028a003c08901d2168405282cb026603648f7858106fe013407683288007008c00b8001000e0144074862f00060194624804d08820b1407f810309c6034c04c81ad00f63b6c5d94003802e0144074862f001e007406c8c9323de08741bf80d700060af427387010e061d3c3dc8d570951003e0038023002e014405e82cb001e02ca00ec6050046005c00e864903de1eca00ec1950039008e00b8001000e0144074862f012201f470d808f009a008c8f780d90a5e181401780470bbe105c01880e509ca058c01a861b01d617c407e80a90d8100d607081290f9100be302862f0832177a011c37f0652035a00bc00700c6063401182250135003e271812d01a6026416280d7005e04241e285cb1fb602aa003c0170002160406c8007017e003c033809300da07d4277400f80920b1406e801700020b7405f858101b2001c2038035001e011c018806f00fe015403a8da70b660884133400f81b20144074852f001e01dc0398199012d003e04a8199001d015606b803115c204aa024c001002e0144074858101b2001c297807d01c20154024807783ea1b446fd86f509ca129401840178c360144074833b0002101c2c080d90a5e005c03b8091010e02a403e860509c63c048be80a7011e066402280d701ca03dc08340a7800201f40dc80c9109d005e02880a7018e101c00b916d1e023e2467191b8814f101c2a4916d19e216546864085801a0caa02cc13f01da3f2a025cb9917de04dc5f0402f808e0f0a006c059009607a465b800d005e0adc0258001017e0b7408b8c0a809f2fdc620813b191e2ea2025c0f502b200be243800d0c1a00ba006c00d0b0a00340ac8587001b138402580850fce0034053804f21690216066800d014e14b485a804f01060214090859e819b029c85a8307001a03fc02580010246236c42788ec809f0434027861b009610745e18dd105fa03aa053c00d022a043402580a70d960c6403b8bc2814f))) (q (q (ReplayFast.packedGroup 5 0xfc83388f6807f00640058103007e32d4323403f803e0b2c4844031803e00fc01880050c0a010c0f08304808700fc00e802f00320b2c00286050c8e1ecc0bf8878807f007c00e89688063007400281f52082007c4b44007859a001a016c00d003a00b2017c00d003a007c4c7401d801a007402f802f0c0a0014018800d007e007401780050c0a190449085a10086420c01284c917be33ca021c00d00be00143028304807f003401780050c0a007402f819521060c12018c1df060900be00e802f005200040068994805f007401780308067004c0304031801a000449c402f801a00040188a7e80530154069401d80aa00bc000801d02060064019887f124a034c456401d80aa00040148033003a138c089895c803b00340008029006600740ef89df1b220302019c0050c0a0074297900d008500be00e80130a5e0134091401d805e002c081801b006618bc009804d1f2e1dbc3a0801c806700bc0058013020601340788440805f01540148019124a23cc06988d88053004c026802f000a00fc304852f00961da4669878701f600a420c80251eee00cc46f404b800a182429780438eea159201fd00d0eea0f72017c04d0a5e000401781df0dc500f6002877d22590076026843d003a110200dc01301e1005e273874a8023070400840158046005c0028015135201b44a38a3f04a6014c27380ef1599005600a8135002e001401e890b059a006c7558c9705d21c2437e814a807b00f4002801700aa00fc2d0804301a62872021c03b002d00fe00286411f0a077c37686e70eda315469e8555140214cc661824b22bd00f6002801711d225ac01dc1df0189005e0028017006f008c4fd4017800a168c32082dd004623e44e08a0103be3e1470686ed0dce08743b68c55002e004c0a283830162309405c81110aad001600985a30ac600dc00a83b1002e165c0028166806f004c034801900aa005c2b185a3002607e41d885d70b2e09c40b38131013d00d609f80f121e100c62d08c6c805303ec00e852f0a96335c2ab8029086209fa014c44101fe07641c68d9712010076317843508660a9413f401b8dee1c2c1744005829a001200cc0670009005e6b68004802b0abc002c001003a0012004c04d193100160118017001200d4032801f002a117422b8031006e00a400d828500860d1400c82ef00e22e9c5cb8bad172a00f402b819b01c6049435681e50382070c0028ef9174100de5cc802902a900c650480290689005600d8015003e015400b8009006a019400683731aa60cbc7038b47072e2e64018873d019e34546508209044e2e4c5d18c07174a092437040318012003400f8065065e) (ReplayFast.packedGroup 4 0x24d2005c00d156900260028036800f008c02a8005000e138c089896a800f004c00380090372008c006805f099e001401a8890801300140044007800a001c00581190013008c50e4007800a001c004400b800a00260118a38800f003402f80ed001a0cbc003805f009a0014011806b121628740ef80f30f6e00940f44007800a008c51f4005803a00bc002801f00260154006805f0002009452184c701de034c51b8a1b00ea03b408c8016800b007c00281b9001d00160078019001600bc00e80090c0a0014003800d00aa00944f189f309ce19143d9873b01a62764009805880130074004800115a10026006801d008201240068055003a0104195800f003204d4005802f000200944fe8baf020a0404069800903ea182420c84390bbe1ce429a85370de608fa004c0130011003e006800b003a000400f801b004200ac0208ad108e200cc007402b801a1814002802d0056011c103804e805b00140bf87b305963b9a010c0ef005d006e00f8001005e007446880ef00260034462832b116603b4012812d09ce229c0108044801700bc00e802d00ee007c01888f70032002c00d810300732ebc0124031803e1f344848005209a440c3d98cd304fe00e408080250352106401e402f805e007400f8001135900be00e8605000a00bc018801f1212)) (q (ReplayFast.packedGroup 3 0x260128005099206540064003800200140048011002a23540cb800310f602144638025018203b403c88a8802b0044026800501e2040c00a802504fe110437686ef0c5e1db43a0843d0bba38a42ac4015820603c45d740118012001446680f1020600e400289a8801300140048adb00ee3e140ef86ed0eda26c40138029152d002600c8007000a0054008894700123de488182112081004600c8015000e00440ef803b003a06e4042401d800a03044ac802913b5004600c800511f21f3c6ea86071ef24134881904111d2041408082410f66009400884190a621e1a006c00d14f5006e0068990802f0034556400f801a) (ReplayFast.packedGroup 1 0x26007c0118007000a000c000800b002e003c0ef801b00121eb42d080290019))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26632 : (runProg 6 (evenMask 217) (s26632,get4 s26632 0) p26632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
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
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26632 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4429 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z954,Z5502,Z954,Z954⟩,⟨(R u120 Z2062 120),(R Z7358 u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4801,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5725,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,(R Z2264 u43 43),Z3352⟩,⟨⟨(R u26 Z450 26),(R (R Z5116 u84 84) u96 96),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z6062 u28 28),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u107 Z2439 107),Z3595⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z5258 u22 22),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1893,Z6610,Z1893,Z1893⟩,(R u120 (R u116 Z2698 116) 120),Z3825⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4548,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),(R Z5607 u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2117 121),(R Z7594 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z308 7),Z4849,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1388,Z5766,Z1388,Z1388⟩,Z2294,Z3412⟩,⟨⟨(R Z517 u43 43),(R Z5138 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1750,Z6154,Z1750,Z1750⟩,(R u80 Z2493 80),Z3661⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5292 u22 22),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1934,(R Z6819 u28 28),Z1934,Z1934⟩,(R u62 Z2789 62),Z3873⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4655,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),(R Z5641 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2162 u58 58),(R Z7759 u28 28),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3211⟩,⟨⟨(R u7 Z335 7),Z4881,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5823,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,(R Z2346 u125 125),Z3446⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5171 u84 84),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z6362 u28 28),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,(R u121 (R u117 Z2544 117) 121),Z3713⟩,⟨⟨(R u1 Z814 1),(R Z5438 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1973 u118 118),Z6895,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u117 Z2864 117),Z4017⟩⟩,⟨⟨⟨Z161,(R Z4760 u84 84),Z161,Z161⟩,⟨(R u71 Z1172 71),Z5685,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u107 (R u99 Z2230 99) 107),(R u126 Z3291 126)⟩,⟨⟨Z387,(R (R Z5063 u22 22) u84 84),Z387,Z387⟩,⟨(R (R Z1603 u93 93) u96 96),Z5954,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,(R u126 (R u78 Z2393 78) 126),Z3546⟩,⟨⟨Z596,(R (R Z5236 u22 22) u96 96),Z596,Z596⟩,⟨(R u99 Z1849 99),Z6498,(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R Z2611 u118 118),Z3760⟩,⟨⟨(R Z887 u22 22),Z5466,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u71 Z2018 71),(R Z7085 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2949 121),(R Z4216 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4445 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5590 u96 96),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2069,Z7514,Z2069,Z2069⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4828 u96 96),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R (R Z1363 u25 25) u28 28),Z5732,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,(R u107 Z2272 107),Z3359⟩,⟨⟨(R u78 Z467 78),(R (R Z5121 u84 84) u96 96),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1714,Z6090,Z1714,Z1714⟩,Z2451,Z3615⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R Z5267 u22 22),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨Z1899,Z6674,Z1899,Z1899⟩,(R u116 Z2706 116),Z3837⟩⟩,⟨⟨⟨Z35,Z4568,Z35,Z35⟩,⟨Z1103,(R Z5612 u96 96),Z1103,Z1103⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7648 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u116 Z3114 116)⟩,⟨⟨(R u71 Z318 71),Z4854,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1392,Z5772,Z1392,Z1392⟩,(R Z2316 u61 61),Z3420⟩,⟨⟨(R u107 Z523 107),(R Z5143 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1755,(R Z6194 u28 28),Z1755,Z1755⟩,(R u80 Z2500 80),Z3670⟩,⟨⟨(R u71 Z745 71),(R Z5298 u22 22),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1939,(R Z6843 u28 28),Z1939,Z1939⟩,(R (R Z2849 u53 53) u56 56),Z3877⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4687,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),(R Z5652 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2180,Z7804,Z2180,Z2180⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4887,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u29 Z1554 29),Z5831,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u62 Z2356 62),Z3500⟩,⟨⟨Z576,(R Z5182 u84 84),Z576,Z576⟩,⟨Z1829,Z6386,Z1829,Z1829⟩,(R u121 (R u117 Z2551 117) 121),Z3735⟩,⟨⟨(R u65 Z843 65),Z5444,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1977,Z6900,Z1977,Z1977⟩,(R u120 (R u116 Z2911 116) 120),(R Z4131 u84 84)⟩⟩,⟨⟨⟨Z166,(R Z4766 u84 84),Z166,Z166⟩,⟨Z1182,Z5692,Z1182,Z1182⟩,(R u107 Z2238 107),(R u126 Z3302 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z5068 u22 22) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5978,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,Z2409,Z3564⟩,⟨⟨(R u78 Z626 78),(R (R Z5241 u22 22) u96 96),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u99 Z1853 99),Z6518,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R (R Z2637 u35 35) u52 52),Z3776⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5472,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R Z7132 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2955 121),(R Z4235 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4472,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,(R Z5596 u96 96),Z971,Z971⟩,⟨(R u120 Z2075 120),(R Z7527 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u78 Z288 78),(R Z4833 u96 96),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1369,Z5741,Z1369,Z1369⟩,(R u107 Z2276 107),Z3376⟩,⟨⟨(R u78 Z479 78),(R Z5127 u84 84),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1729,Z6114,Z1729,Z1729⟩,(R Z2475 u64 64),Z3620⟩,⟨⟨Z705,(R Z5272 u22 22),Z705,Z705⟩,⟨(R u117 Z1911 117),Z6713,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2758 117),Z3859⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4587,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,(R Z5626 u96 96),Z1108,Z1108⟩,⟨Z2140,(R Z7735 u28 28),Z2140,Z2140⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z324 71),Z4861,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5778,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,Z2330,Z3427⟩,⟨⟨(R u107 Z538 107),(R Z5150 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1760,Z6218,Z1760,Z1760⟩,(R u57 Z2515 57),Z3690⟩,⟨⟨(R u71 Z751 71),(R Z5306 u22 22),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1948,Z6885,Z1948,Z1948⟩,(R u120 (R u117 Z2854 117) 120),Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4704,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1149 7),Z5661,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2187,Z3255⟩,⟨⟨(R u71 Z363 71),Z4893,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1563,Z5842,Z1563,Z1563⟩,(R u126 Z2377 126),Z3506⟩,⟨⟨Z582,(R Z5211 u22 22),Z582,Z582⟩,⟨(R (R Z1839 u35 35) u52 52),Z6418,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,Z2579,Z3741⟩,⟨⟨(R u65 Z851 65),Z5453,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1992 7),(R Z6972 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u120 (R u116 Z2922 116) 120),(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z4773 u22 22),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u120 Z1212 120),Z5701,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2255,Z3323⟩,⟨⟨(R u65 Z422 65),(R Z5090 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1666 1),Z5998,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2427 u43 43),Z3570⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z5247 u22 22),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R u116 Z1858 116),(R Z6546 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u116 Z2646 116),Z3783⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5487,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2048,(R Z7217 u28 28),Z2048,Z2048⟩,(R u121 Z2962 121),(R Z4251 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4515,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5601 u96 96),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z2089 57),(R Z7589 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u78 Z293 78),Z4842,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1375,Z5752,Z1375,Z1375⟩,Z2280,Z3385⟩,⟨⟨Z493,(R Z5132 u84 84),Z493,Z493⟩,⟨Z1740,(R Z6130 u28 28),Z1740,Z1740⟩,Z2482,Z3641⟩,⟨⟨(R u7 Z722 7),(R Z5286 u22 22),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1925,(R Z6796 u28 28),Z1925,Z1925⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z3863⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4631,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1127 u118 118),(R Z5633 u96 96),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2157 u58 58),(R Z7743 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z331 71),Z4867,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5817,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,Z2339,Z3437⟩,⟨⟨Z550,(R Z5156 u84 84),Z550,Z550⟩,⟨Z1764,Z6270,Z1764,Z1764⟩,(R u121 Z2535 121),Z3707⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R Z5433 u96 96),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1957,Z6890,Z1957,Z1957⟩,(R u120 Z2859 120),Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4755 u84 84) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1165 71),Z5666,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u107 Z2221 107),(R Z3259 u125 125)⟩,⟨⟨(R u71 Z367 71),(R (R Z5058 u22 22) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1598,Z5855,Z1598,Z1598⟩,(R u126 Z2386 126),Z3521⟩,⟨⟨Z587,(R Z5217 u22 22),Z587,Z587⟩,⟨(R u99 Z1845 99),(R Z6454 u28 28),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R Z2585 u58 58),Z3756⟩,⟨⟨Z864,Z5458,Z864,Z864⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6996 u28 28),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u57 Z2939 57),(R Z4205 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4778 u22 22),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1277 121),Z5711,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2259,Z3337⟩,⟨⟨(R u65 Z430 65),(R Z5097 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1694 65),Z6030,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u107 Z2433 107),Z3579⟩,⟨⟨(R u78 Z683 78),(R Z5252 u22 22),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1862,(R Z6566 u28 28),Z1862,Z1862⟩,(R u99 Z2658 99),Z3818⟩,⟨⟨Z940,Z5493,Z940,Z940⟩,⟨(R Z2055 u56 56),(R Z7254 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 (R u121 Z2996 121) 126),Z4347⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4432 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,Z5508,Z958,Z958⟩,⟨(R u120 Z2064 120),(R Z7491 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4805,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5726,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u107 Z2269 107),Z3353⟩,⟨⟨(R u26 Z456 26),(R (R Z5117 u84 84) u96 96),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u65 Z1703 65),Z6078,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u107 Z2440 107),Z3596⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R Z5260 u22 22),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R Z1894 u53 53),Z6614,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u116 Z2700 116),Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4552,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),(R Z5609 u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2119 121),(R Z7596 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z314 7),Z4851,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1389,Z5767,Z1389,Z1389⟩,Z2295,Z3413⟩,⟨⟨(R Z518 u43 43),(R Z5140 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1751,Z6178,Z1751,Z1751⟩,(R u80 Z2495 80),Z3663⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5293 u22 22),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1935,(R Z6829 u28 28),Z1935,Z1935⟩,Z2825,Z3874⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4656,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1137 7),(R Z5642 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2171,(R Z7760 u28 28),Z2171,Z2171⟩,Z3231⟩,⟨⟨(R u7 Z337 7),Z4882,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z5826,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,Z2348,Z3491⟩,⟨⟨(R u80 Z573 80),(R Z5176 u84 84),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u107 (R u99 Z1808 99) 107),Z6370,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,(R u121 Z2547 121),Z3715⟩,⟨⟨(R u1 Z817 1),(R Z5441 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1974 u118 118),Z6896,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u117 Z2865 117),Z4020⟩⟩,⟨⟨⟨Z162,(R Z4761 u84 84),Z162,Z162⟩,⟨(R u71 Z1174 71),Z5686,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u107 (R u99 Z2232 99) 107),(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z5065 u22 22) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1604 u96 96),Z5958,(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u126 (R u78 Z2394 78) 126),Z3547⟩,⟨⟨Z599,(R (R Z5237 u22 22) u96 96),Z599,Z599⟩,⟨(R u116 (R u99 Z1850 99) 116),Z6502,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,Z2613,Z3762⟩,⟨⟨Z897,Z5467,Z897,Z897⟩,⟨(R u71 Z2019 71),(R Z7097 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2951 121),(R Z4224 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4463 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5591 u96 96),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u120 Z2070 120),(R Z7522 u28 28),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u121 Z3045 121)⟩,⟨⟨(R Z269 u14 14),(R Z4830 u96 96),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1364 u25 25) u28 28),Z5733,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,(R u107 Z2273 107),Z3372⟩,⟨⟨Z470,(R (R Z5122 u84 84) u96 96),Z470,Z470⟩,⟨Z1723,Z6098,Z1723,Z1723⟩,Z2454,Z3616⟩,⟨⟨(R u78 Z695 78),(R Z5269 u22 22),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u117 Z1900 117),Z6686,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u120 (R u116 Z2709 116) 120),Z3840⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4571,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1104,(R Z5615 u96 96),Z1104,Z1104⟩,⟨(R u121 Z2126 121),(R Z7688 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u71 Z320 71),Z4857,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1393,Z5773,Z1393,Z1393⟩,(R Z2319 u61 61),Z3422⟩,⟨⟨(R u107 Z526 107),(R Z5146 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1756,Z6202,Z1756,Z1756⟩,Z2501,Z3672⟩,⟨⟨(R u71 Z746 71),(R Z5301 u22 22),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1940,(R Z6844 u28 28),Z1940,Z1940⟩,(R Z2850 u56 56),Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4688,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),Z5653,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2183,Z7808,Z2183,Z2183⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u7 Z344 7),Z4888,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u29 Z1557 29),Z5837,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u62 Z2360 62),Z3501⟩,⟨⟨(R u80 Z577 80),(R Z5192 u84 84),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1831,Z6398,Z1831,Z1831⟩,Z2560,Z3737⟩,⟨⟨(R u65 Z845 65),Z5447,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1981 7),Z6920,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u120 Z2912 120),(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z4767 u84 84),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R (R Z1205 u22 22) u56 56),Z5696,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,Z2242,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u65 Z415 65),(R (R Z5071 u22 22) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5986,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,Z2411,Z3566⟩,⟨⟨(R u78 Z629 78),(R (R Z5242 u22 22) u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6530,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,(R u116 (R u99 Z2642 99) 116),Z3778⟩,⟨⟨(R Z913 u84 84),Z5481,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2030,(R Z7134 u28 28),Z2030,Z2030⟩,(R u121 Z2956 121),(R Z4247 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4495,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,(R Z5597 u96 96),Z973,Z973⟩,⟨(R u120 Z2076 120),(R Z7568 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨Z289,(R Z4836 u96 96),Z289,Z289⟩,⟨Z1370,Z5742,Z1370,Z1370⟩,(R u107 Z2277 107),Z3380⟩,⟨⟨Z481,(R Z5128 u84 84),Z481,Z481⟩,⟨Z1734,Z6118,Z1734,Z1734⟩,(R (R Z2477 u16 16) u64 64),Z3632⟩,⟨⟨(R u7 Z716 7),(R Z5275 u22 22),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u117 Z1914 117),(R Z6721 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2761 117),Z3860⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4623,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,(R Z5627 u96 96),Z1114,Z1114⟩,⟨Z2141,(R Z7736 u28 28),Z2141,Z2141⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z325 71),Z4862,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5781,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,Z2332,Z3428⟩,⟨⟨(R Z540 u67 67),(R Z5151 u84 84),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1761,Z6222,Z1761,Z1761⟩,(R u57 Z2516 57),Z3691⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R Z5312 u22 22),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨Z1951,Z6887,Z1951,Z1951⟩,(R u120 (R u117 Z2855 117) 120),Z3882⟩⟩,⟨⟨⟨Z87,Z4707,Z87,Z87⟩,⟨(R u71 Z1158 71),Z5662,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2188,Z3256⟩,⟨⟨(R u71 Z364 71),Z4896,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u29 Z1566 29),Z5845,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u126 Z2380 126),Z3509⟩,⟨⟨(R u80 Z583 80),(R Z5212 u22 22),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R (R Z1841 u35 35) u52 52),Z6426,(R (R Z1841 u35 35) u52 52),(R (R Z1841 u35 35) u52 52)⟩,(R (R Z2581 u52 52) u58 58),Z3750⟩,⟨⟨(R u65 Z853 65),Z5454,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1993 7),Z6976,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u120 (R u116 Z2923 116) 120),(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R Z4774 u22 22),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R u120 Z1224 120),Z5707,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2256,Z3325⟩,⟨⟨(R u65 Z424 65),(R Z5091 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1668 1),Z6010,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u107 Z2428 107),Z3572⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z5248 u22 22),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1859,(R Z6550 u28 28),Z1859,Z1859⟩,(R u116 (R u99 Z2647 99) 116),Z3784⟩,⟨⟨Z917,Z5488,Z917,Z917⟩,⟨Z2052,(R Z7248 u28 28),Z2052,Z2052⟩,(R u121 Z2963 121),(R Z4252 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4523,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5602 u96 96),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u57 Z2091 57),(R Z7591 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z296,Z4843,Z296,Z296⟩,⟨Z1377,Z5761,Z1377,Z1377⟩,Z2283,Z3386⟩,⟨⟨Z499,(R Z5133 u84 84),Z499,Z499⟩,⟨Z1743,Z6134,Z1743,Z1743⟩,(R u80 Z2487 80),Z3653⟩,⟨⟨(R u7 Z723 7),(R Z5287 u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1927,Z6798,Z1927,Z1927⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z3864⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4632,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1128 u118 118),(R Z5636 u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2159 u58 58),(R Z7744 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z332 71),Z4876,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u29 Z1461 29),Z5818,(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R Z2342 u125 125),Z3441⟩,⟨⟨Z555,(R Z5165 u84 84),Z555,Z555⟩,⟨(R u107 (R u99 Z1793 99) 107),Z6278,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,(R u121 (R u117 Z2538 117) 121),Z3708⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R Z5435 u96 96),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1961,(R Z6891 u28 28),Z1961,Z1961⟩,(R u120 Z2860 120),(R Z3980 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4756 u84 84),Z141,Z141⟩,⟨(R u71 Z1167 71),Z5670,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u107 (R u99 Z2223 99) 107),(R Z3260 u125 125)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z5060 u22 22) u84 84) u96 96),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5856,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,(R u126 Z2388 126),Z3522⟩,⟨⟨(R u80 Z589 80),(R Z5220 u22 22),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u99 Z1846 99),Z6470,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R (R Z2586 u52 52) u58 58),Z3757⟩,⟨⟨(R u26 Z866 26),Z5459,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u71 Z2012 71),(R Z6997 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2940 57),(R Z4207 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4779 u22 22),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5712,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2260,Z3339⟩,⟨⟨(R u65 Z431 65),(R Z5100 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1695 65),Z6034,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2435,Z3589⟩,⟨⟨(R u78 Z684 78),(R Z5253 u22 22),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u116 Z1863 116),Z6578,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u120 (R u116 Z2693 116) 120),Z3822⟩,⟨⟨Z941,Z5494,Z941,Z941⟩,⟨(R Z2056 u56 56),(R Z7322 u28 28),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u126 (R u121 Z2997 121) 126),Z4364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4443 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z961,(R Z5587 u96 96),Z961,Z961⟩,⟨Z2067,Z7493,Z2067,Z2067⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4807,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1341,Z5727,Z1341,Z1341⟩,(R u107 Z2270 107),Z3355⟩,⟨⟨(R u26 Z460 26),(R (R Z5119 u84 84) u96 96),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u65 Z1704 65),Z6082,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u107 Z2444 107),Z3613⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R Z5261 u22 22),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨(R Z1895 u53 53),Z6618,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u120 (R u116 Z2703 116) 120),Z3833⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4564,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),(R Z5610 u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7601,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z315 7),Z4852,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1390,Z5768,Z1390,Z1390⟩,Z2308,Z3415⟩,⟨⟨(R Z519 u43 43),(R Z5141 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1752,Z6182,Z1752,Z1752⟩,(R u80 Z2498 80),Z3665⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5296 u22 22),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1936,(R Z6839 u28 28),Z1936,Z1936⟩,Z2842,Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4667,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1139 7),(R Z5645 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2173,(R Z7765 u28 28),Z2173,Z2173⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z338 7),Z4883,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5827,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R u62 Z2351 62),Z3495⟩,⟨⟨Z574,(R Z5177 u84 84),Z574,Z574⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6378,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u121 Z2548 121),Z3729⟩,⟨⟨(R u1 Z823 1),(R Z5442 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1975 u118 118),Z6897,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u120 (R u116 Z2909 116) 120),Z4024⟩⟩,⟨⟨⟨Z163,(R Z4762 u84 84),Z163,Z163⟩,⟨(R u71 Z1175 71),Z5687,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u107 (R u99 Z2233 99) 107),(R u126 Z3293 126)⟩,⟨⟨(R u1 Z392 1),(R (R Z5066 u22 22) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1605 u93 93),Z5962,(R Z1605 u93 93),(R Z1605 u93 93)⟩,Z2401,Z3550⟩,⟨⟨(R u29 Z615 29),(R (R Z5239 u22 22) u96 96),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u99 Z1851 99),Z6510,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R (R Z2634 u35 35) u52 52),Z3763⟩,⟨⟨Z909,Z5468,Z909,Z909⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z7128 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u121 Z2952 121),(R Z4227 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4464 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5592 u96 96),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u120 Z2072 120),(R Z7523 u28 28),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R Z270 u22 22),(R Z4831 u96 96),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1365 u25 25) u28 28),Z5736,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,(R u107 Z2274 107),Z3373⟩,⟨⟨(R u78 Z473 78),(R (R Z5125 u84 84) u96 96),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1724,Z6102,Z1724,Z1724⟩,Z2455,Z3618⟩,⟨⟨(R u78 Z696 78),(R Z5270 u22 22),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u117 Z1903 117),Z6690,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u116 (R Z2716 u84 84) 116),Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4572,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,(R Z5616 u96 96),Z1105,Z1105⟩,⟨(R u121 Z2128 121),(R Z7693 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3120⟩,⟨⟨(R u71 Z321 71),Z4858,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1430,Z5774,Z1430,Z1430⟩,(R Z2320 u61 61),Z3424⟩,⟨⟨(R u107 Z529 107),(R Z5147 u84 84),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1758,Z6210,Z1758,Z1758⟩,Z2507,Z3675⟩,⟨⟨(R u71 Z748 71),(R Z5302 u22 22),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1945,(R Z6845 u28 28),Z1945,Z1945⟩,(R u120 (R u117 Z2852 117) 120),Z3879⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4689,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),Z5655,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2185,Z3247⟩,⟨⟨(R u71 Z361 71),Z4889,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1560,Z5838,Z1560,Z1560⟩,(R u62 Z2362 62),Z3503⟩,⟨⟨(R u80 Z578 80),(R (R Z5209 u22 22) u96 96),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1833,Z6406,Z1833,Z1833⟩,Z2566,Z3738⟩,⟨⟨(R u65 Z847 65),Z5448,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1986 7),Z6926,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u120 Z2913 120),(R Z4165 u84 84)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z4771 u22 22) u96 96),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1206 u22 22) u56 56),Z5697,(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩,Z2253,Z3319⟩,⟨⟨(R u65 Z418 65),(R (R Z5072 u22 22) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5990 u28 28),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R Z2423 u43 43),Z3568⟩,⟨⟨(R u78 Z632 78),(R (R Z5245 u22 22) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u116 Z1856 116),(R Z6534 u28 28),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u116 Z2643 116),Z3780⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5482,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2031,Z7158,Z2031,Z2031⟩,(R u121 Z2957 121),(R Z4248 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4508,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z976,(R Z5598 u96 96),Z976,Z976⟩,⟨Z2078,(R Z7578 u28 28),Z2078,Z2078⟩,(R u121 Z3057 121)⟩,⟨⟨(R u78 Z290 78),Z4838,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1372,Z5745,Z1372,Z1372⟩,(R u107 Z2278 107),Z3382⟩,⟨⟨(R u78 Z484 78),(R Z5130 u84 84),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1735,Z6122,Z1735,Z1735⟩,(R (R Z2478 u16 16) u64 64),Z3633⟩,⟨⟨(R u7 Z719 7),(R Z5276 u22 22),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1919,(R Z6738 u28 28),Z1919,Z1919⟩,(R u117 Z2764 117),Z3861⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4627,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1124 u118 118),(R Z5630 u96 96),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2143,(R Z7737 u28 28),Z2143,Z2143⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z326 71),Z4863,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5782,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,Z2334,Z3430⟩,⟨⟨Z546,(R Z5152 u84 84),Z546,Z546⟩,⟨Z1762,Z6238,Z1762,Z1762⟩,(R u57 Z2521 57),Z3692⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R Z5431 u96 96),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1954,Z6888,Z1954,Z1954⟩,(R u120 Z2856 120),Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4731,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1161 71),Z5664,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u107 (R u99 Z2217 99) 107),Z3257⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4897,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1572,Z5846,Z1572,Z1572⟩,(R u126 Z2382 126),Z3512⟩,⟨⟨(R u80 Z584 80),(R Z5214 u22 22),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R (R Z1842 u35 35) u52 52),Z6430,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,(R (R Z2582 u52 52) u58 58),Z3752⟩,⟨⟨(R u65 Z854 65),Z5456,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1997 7),(R Z6992 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u120 Z2924 120),(R Z4187 u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4776 u22 22),Z194,Z194⟩,⟨(R (R Z1229 u84 84) u96 96),Z5709,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,Z2257,Z3326⟩,⟨⟨(R u65 Z427 65),(R Z5094 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6014,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,Z2430,Z3574⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R Z5250 u22 22),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨(R u116 Z1860 116),(R Z6554 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u116 (R u99 Z2649 99) 116),Z3786⟩,⟨⟨Z926,Z5489,Z926,Z926⟩,⟨(R Z2053 u56 56),(R Z7249 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R (R u121 Z2964 121) u125 125),Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4535,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5603 u96 96),Z1023,Z1023⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7592 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3071⟩,⟨⟨(R u7 Z304 7),Z4847,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1378,Z5762,Z1378,Z1378⟩,Z2284,Z3388⟩,⟨⟨Z514,(R Z5136 u84 84),Z514,Z514⟩,⟨Z1746,Z6138,Z1746,Z1746⟩,(R u80 Z2489 80),Z3656⟩,⟨⟨(R u7 Z725 7),(R Z5290 u22 22),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1928,Z6802,Z1928,Z1928⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4643,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,(R Z5637 u96 96),Z1129,Z1129⟩,⟨(R Z2160 u58 58),(R Z7745 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4877,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5821,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,(R Z2344 u125 125),Z3443⟩,⟨⟨Z561,(R Z5166 u84 84),Z561,Z561⟩,⟨(R u107 (R u99 Z1796 99) 107),Z6350,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,(R u121 Z2541 121),Z3710⟩,⟨⟨(R (R u80 Z809 80) u96 96),(R Z5436 u96 96),(R (R u80 Z809 80) u96 96),(R (R u80 Z809 80) u96 96)⟩,⟨Z1963,Z6892,Z1963,Z1963⟩,(R u117 Z2862 117),(R Z3983 u22 22)⟩⟩,⟨⟨⟨Z157,(R Z4757 u84 84),Z157,Z157⟩,⟨(R u71 Z1169 71),Z5671,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u107 (R u99 Z2224 99) 107),(R Z3261 u125 125)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5061 u22 22) u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1601 u93 93) u96 96),Z5862,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,(R u126 (R u78 Z2390 78) 126),Z3525⟩,⟨⟨(R u80 Z590 80),(R Z5221 u22 22),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z6478,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,(R u116 Z2589 116),Z3758⟩,⟨⟨Z868,Z5462,Z868,Z868⟩,⟨(R u71 Z2013 71),Z7003,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2945 57),(R Z4208 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4782 u22 22),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5715,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,Z2261,Z3341⟩,⟨⟨Z436,(R Z5101 u84 84),Z436,Z436⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6046,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,Z2437,Z3591⟩,⟨⟨(R u78 Z686 78),(R Z5256 u22 22),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u116 Z1864 116),Z6586,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u116 Z2694 116),Z3823⟩,⟨⟨Z942,Z5498,Z942,Z942⟩,⟨Z2057,Z7337,Z2057,Z2057⟩,Z3018,Z4367⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4444 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5588 u96 96),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u120 Z2068 120),(R Z7512 u28 28),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u57 Z3031 57)⟩,⟨⟨Z247,(R Z4826 u96 96),Z247,Z247⟩,⟨Z1358,Z5730,Z1358,Z1358⟩,(R u107 Z2271 107),Z3357⟩,⟨⟨(R Z462 u14 14),(R (R Z5120 u84 84) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1712,Z6086,Z1712,Z1712⟩,(R u107 Z2446 107),Z3614⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R Z5266 u22 22),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨(R Z1897 u53 53),Z6658,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u120 (R u116 Z2704 116) 120),Z3835⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4567,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1070 u93 93),(R Z5611 u96 96),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7607,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u116 Z3105 116)⟩,⟨⟨(R u7 Z317 7),Z4853,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1391,Z5769,Z1391,Z1391⟩,Z2310,Z3417⟩,⟨⟨Z522,(R Z5142 u84 84),Z522,Z522⟩,⟨Z1753,Z6190,Z1753,Z1753⟩,(R u80 Z2499 80),Z3668⟩,⟨⟨(R u71 Z742 71),(R Z5297 u22 22),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1937,(R Z6840 u28 28),Z1937,Z1937⟩,(R (R Z2848 u53 53) u56 56),Z3876⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4675,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R Z5646 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,Z7772,Z2177,Z2177⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4884,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1553,Z5830,Z1553,Z1553⟩,(R u62 Z2354 62),Z3498⟩,⟨⟨Z575,(R Z5178 u84 84),Z575,Z575⟩,⟨Z1818,Z6382,Z1818,Z1818⟩,(R u121 (R u117 Z2550 117) 121),Z3733⟩,⟨⟨(R u65 Z840 65),Z5443,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1976 u118 118),Z6898,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u120 (R u116 Z2910 116) 120),Z4031⟩⟩,⟨⟨⟨Z164,(R Z4763 u84 84),Z164,Z164⟩,⟨Z1177,Z5691,Z1177,Z1177⟩,(R u107 (R u99 Z2235 99) 107),(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u1 Z396 1),(R (R Z5067 u22 22) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5974,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2404,Z3563⟩,⟨⟨(R Z621 u14 14),(R (R Z5240 u22 22) u96 96),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z6514,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,(R Z2635 u52 52),Z3775⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5471,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z7129 u28 28),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u121 Z2953 121),(R Z4232 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4469,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z969 u67 67),(R Z5593 u96 96),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u120 Z2073 120),(R Z7526 u28 28),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u78 Z287 78),(R Z4832 u96 96),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1368,Z5737,Z1368,Z1368⟩,(R u107 Z2275 107),Z3375⟩,⟨⟨(R u78 Z477 78),(R (R Z5126 u84 84) u96 96),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1726,Z6106,Z1726,Z1726⟩,Z2459,Z3619⟩,⟨⟨(R u78 Z703 78),(R Z5271 u22 22),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u117 Z1905 117),Z6698,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2757 117),Z3858⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4583,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1107,(R Z5625 u96 96),Z1107,Z1107⟩,⟨Z2136,(R Z7733 u28 28),Z2136,Z2136⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z322 71),Z4860,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5777,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,Z2323,Z3425⟩,⟨⟨(R u107 Z535 107),(R Z5149 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1759,Z6214,Z1759,Z1759⟩,(R u57 Z2509 57),Z3689⟩,⟨⟨(R u71 Z749 71),(R Z5305 u22 22),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1946,Z6884,Z1946,Z1946⟩,(R u120 (R u117 Z2853 117) 120),Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4703,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),Z5656,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2186,Z3254⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4892,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1562,Z5841,Z1562,Z1562⟩,(R u62 Z2365 62),Z3505⟩,⟨⟨(R u80 Z579 80),(R Z5210 u22 22),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1836,(R Z6410 u28 28),Z1836,Z1836⟩,Z2567,Z3739⟩,⟨⟨(R u65 Z849 65),Z5452,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1987 7),(R Z6961 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u120 (R u116 Z2921 116) 120),(R Z4169 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4772 u22 22),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1207 u56 56),Z5700,(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2254,Z3322⟩,⟨⟨(R u65 Z421 65),(R (R Z5089 u84 84) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1659,Z5994,Z1659,Z1659⟩,(R Z2426 u43 43),Z3569⟩,⟨⟨(R Z651 u93 93),(R (R Z5246 u22 22) u96 96),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1857,(R Z6538 u28 28),Z1857,Z1857⟩,(R u116 (R u99 Z2645 99) 116),Z3782⟩,⟨⟨(R Z915 u90 90),Z5486,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2041,(R Z7205 u28 28),Z2041,Z2041⟩,(R u121 Z2961 121),(R Z4249 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4511,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z982,(R Z5600 u96 96),Z982,Z982⟩,⟨Z2083,(R Z7588 u28 28),Z2083,Z2083⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u78 Z291 78),Z4839,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1373,Z5746,Z1373,Z1373⟩,Z2279,Z3384⟩,⟨⟨(R Z490 u90 90),(R Z5131 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1738,Z6126,Z1738,Z1738⟩,(R (R Z2480 u16 16) u64 64),Z3635⟩,⟨⟨(R u7 Z720 7),(R Z5285 u22 22),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1924,(R Z6754 u28 28),Z1924,Z1924⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z3862⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4628,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1126 u118 118),(R Z5632 u96 96),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2151,(R Z7738 u28 28),Z2151,Z2151⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z330 71),Z4866,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5788,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,Z2336,Z3433⟩,⟨⟨Z548,(R Z5155 u84 84),Z548,Z548⟩,⟨Z1763,(R Z6254 u28 28),Z1763,Z1763⟩,(R u57 Z2522 57),Z3696⟩,⟨⟨(R u80 (R u78 Z795 78) 80),(R Z5432 u96 96),(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1955,Z6889,Z1955,Z1955⟩,(R u120 Z2858 120),Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4751 u22 22) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1163 71),Z5665,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u107 (R u99 Z2220 99) 107),(R Z3258 u125 125)⟩,⟨⟨(R u71 Z366 71),Z4903,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1597,Z5852,Z1597,Z1597⟩,(R u126 (R u78 Z2384 78) 126),Z3519⟩,⟨⟨(R u80 Z585 80),(R Z5216 u22 22),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R Z1844 u52 52),Z6434,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R (R Z2584 u52 52) u58 58),Z3754⟩,⟨⟨(R u65 Z856 65),Z5457,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2007 71),(R Z6993 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u120 (R Z2928 u118 118) 120),(R (R Z4203 u22 22) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4777 u22 22),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1276 121),Z5710,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2258,Z3333⟩,⟨⟨(R u65 Z428 65),(R Z5096 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1692 65),Z6026,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u107 Z2432 107),Z3575⟩,⟨⟨(R u80 (R u78 Z682 78) 80),(R Z5251 u22 22),(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨(R u116 Z1861 116),(R Z6558 u28 28),(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u99 Z2651 99),Z3789⟩,⟨⟨Z938,Z5492,Z938,Z938⟩,⟨(R Z2054 u56 56),(R Z7252 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u126 (R u121 Z2992 121) 126),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4547,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5606 u96 96),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u121 Z2115 121),(R Z7593 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z306 7),Z4848,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1379,Z5763,Z1379,Z1379⟩,Z2287,Z3390⟩,⟨⟨(R Z515 u43 43),(R Z5137 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1749,Z6150,Z1749,Z1749⟩,(R u80 Z2490 80),Z3658⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5291 u22 22),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1931,(R Z6808 u28 28),Z1931,Z1931⟩,(R (R u117 Z2771 117) u125 125),Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4647,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),(R Z5638 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2161 u58 58),(R Z7754 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨Z334,Z4878,Z334,Z334⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z5822,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,(R Z2345 u125 125),Z3445⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5170 u84 84),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u107 (R u99 Z1799 99) 107),Z6358,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,(R u121 Z2542 121),Z3712⟩,⟨⟨Z811,(R Z5437 u96 96),Z811,Z811⟩,⟨(R Z1971 u118 118),Z6893,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u117 Z2863 117),(R Z3984 u22 22)⟩⟩,⟨⟨⟨Z160,(R Z4758 u84 84),Z160,Z160⟩,⟨(R u71 Z1171 71),Z5681,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u107 (R u99 Z2226 99) 107),(R Z3263 u125 125)⟩,⟨⟨(R u71 Z370 71),(R (R Z5062 u22 22) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1602 u93 93) u96 96),Z5868,(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,(R u126 Z2391 126),Z3545⟩,⟨⟨(R u80 Z591 80),(R (R Z5235 u22 22) u96 96),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R u99 Z1848 99),(R Z6494 u28 28),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u116 Z2602 116),Z3759⟩,⟨⟨(R u26 Z879 26),Z5463,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z7012,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z4215 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4783 u22 22),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5716,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,Z2262,Z3351⟩,⟨⟨Z440,(R (R Z5115 u84 84) u96 96),Z440,Z440⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6050,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u107 Z2438 107),Z3593⟩,⟨⟨(R u78 Z687 78),(R Z5257 u22 22),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1871,Z6606,Z1871,Z1871⟩,(R u120 (R u116 Z2697 116) 120),Z3824⟩,⟨⟨Z943,Z5501,Z943,Z943⟩,⟨(R u120 Z2059 120),(R Z7357 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z3019 57),(R Z4428 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26632 ok26632)
