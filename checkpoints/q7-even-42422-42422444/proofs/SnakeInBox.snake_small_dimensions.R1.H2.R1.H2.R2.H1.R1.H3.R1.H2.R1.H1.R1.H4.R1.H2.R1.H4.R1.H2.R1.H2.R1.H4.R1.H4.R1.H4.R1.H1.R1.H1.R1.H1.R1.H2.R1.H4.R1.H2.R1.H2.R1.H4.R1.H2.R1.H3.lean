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
private def s25497 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 900803493190172696) (lf 155653) (lf 155653)) (node (lf 3288686605) (lf 9371927890719907987540) (lf 3288686605) (lf 3288686605)) (node (lf 12544182333624451366932) (lf 7453250294686092181516) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 25233924184)) (node (node (lf 1663115) (lf 1026930672914726952) (lf 1663115) (lf 1663115)) (node (lf 16644513944) (lf 138001058430984) (lf 16644513944) (lf 16644513944)) (node (lf 120410684874907) (lf 7969876242132420296752) (lf 120410684874907) (lf 120410684874907)) (lf 3293455)) (node (node (lf 10256632912558071889926) (lf 8412670160794827784246) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8412670172896167501956) (lf 1130496975293464602) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 15772475619) (lf 3178833)) (node (node (lf 14966579355) (lf 1117021358502264896) (lf 14966579355) (lf 14966579355)) (node (lf 112713566560397) (lf 1103503966308384816) (lf 112713566560397) (lf 112713566560397)) (lf 17114718443) (lf 83572212367384))) (node (node (node (lf 1597587) (lf 8412634115505134338072) (lf 1597587) (lf 1597587)) (node (lf 7449468971) (lf 8412724223781565628506) (lf 7449468971) (lf 7449468971)) (node (lf 1777815) (lf 7969759134248457289750) (lf 1777815) (lf 1777815)) (lf 2007261)) (node (node (lf 1433739) (lf 1117009263874179112) (lf 1433739) (lf 1433739)) (node (lf 139650796011694) (lf 1130496974353940492) (lf 139650796011694) (lf 139650796011694)) (lf 15101305045) (lf 3162407)) (node (node (lf 10268893321) (lf 8634103147273783115830) (lf 10268893321) (lf 10268893321)) (node (lf 13490495625) (lf 134702523777060) (lf 13490495625) (lf 13490495625)) (lf 1892455) (lf 3318163)) (node (node (lf 15235063971) (lf 8265123239698251857992) (lf 15235063971) (lf 15235063971)) (node (lf 1712335) (lf 1130511271360757822) (lf 1712335) (lf 1712335)) (lf 2105553) (lf 125353654517824))) (node (node (node (lf 13221568645) (lf 9150593950447406153752) (lf 13221568645) (lf 13221568645)) (node (lf 3288719401) (lf 8634103170363527299168) (lf 3288719401) (lf 3288719401)) (node (lf 12691792317210304249880) (lf 7674638258362913259556) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 9445881521099197104318)) (node (node (lf 14026940557) (lf 1144039658134208552) (lf 14026940557) (lf 14026940557)) (node (lf 15235326147) (lf 134702523645972) (lf 15235326147) (lf 15235326147)) (lf 140202833862875) (lf 3506485)) (node (node (lf 10404368998033136959498) (lf 981896874993221696) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1663051) (lf 1130507971215212582) (lf 1663051) (lf 1663051)) (lf 16711999689) (lf 3162479)) (node (node (lf 125355399856260) (lf 9150639012831959007304) (lf 125355399856260) (lf 125355399856260)) (node (lf 12396644407632368042000) (lf 1130525565817438282) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2023635) (lf 1117015862219309152))) (node (node (node (lf 79791760533807327459983364) (lf 1116992771199516712) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105015777091751) (lf 9372063010803357253738) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930329) (lf 972878685722574886) (lf 136904298930329) (lf 136904298930329)) (lf 3383707)) (node (node (lf 12013756563) (lf 1144014369366474806) (lf 12013756563) (lf 12013756563)) (node (lf 117111478853827) (lf 1130500273559961622) (lf 117111478853827) (lf 117111478853827)) (lf 15101321425) (lf 3440961)) (node (node (lf 12684796045) (lf 1035947767908483136) (lf 12684796045) (lf 12684796045)) (node (lf 44535388921925) (lf 1130517867088445482) (lf 44535388921925) (lf 44535388921925)) (lf 1126030764498763946) (lf 3187075)) (node (node (lf 26940786663461) (lf 8412724216084984234060) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698586323) (lf 828755799051681800) (lf 14698586323) (lf 14698586323)) (lf 8523800679) (lf 1008889885857480728)))) (node (node (node (node (lf 286731) (lf 1026904284635594776) (lf 286731) (lf 286731)) (node (lf 3288637453) (lf 9150593983432754987092) (lf 3288637453) (lf 3288637453)) (node (lf 119311307415701) (lf 828752501322055700) (lf 119311307415701) (lf 119311307415701)) (lf 9445854497302812229816)) (node (node (lf 13758472325) (lf 1144024264971190312) (lf 13758472325) (lf 13758472325)) (node (lf 172627486654490) (lf 1130514566271811592) (lf 172627486654490) (lf 172627486654490)) (node (lf 9224362949183415074970) (lf 972885284000301124) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277077)) (node (node (lf 12282159251) (lf 9371900852629469298742) (lf 12282159251) (lf 12282159251)) (node (lf 1892547) (lf 1130511268944838682) (lf 1892547) (lf 1892547)) (lf 15772442787) (lf 3391829)) (node (node (lf 1843359) (lf 8043699260418551283784) (lf 1843359) (lf 1843359)) (node (lf 936861435992506508) (lf 134702926594110) (lf 936861435992506508) (lf 936861435992506508)) (lf 17114718415) (lf 109960491499560))) (node (node (node (lf 872488965) (lf 8486457120597125791768) (lf 872488965) (lf 872488965)) (node (lf 11879702699) (lf 9371954915616207143002) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568621060246) (lf 882806692101259286) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 2089087)) (node (node (lf 1695919) (lf 1035947767908483112) (lf 1695919) (lf 1695919)) (node (lf 1144019320927797406) (lf 1130514566540247052) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1810645) (lf 3309863)) (node (node (lf 10268876937) (lf 9371981917422762115126) (lf 10268876937) (lf 10268876937)) (node (lf 1777865) (lf 1103492970386636836) (lf 1777865) (lf 1777865)) (lf 1892579) (lf 3514795)) (node (node (lf 12013887651) (lf 9371927884122838220872) (lf 12013887651) (lf 12013887651)) (node (lf 14966972619) (lf 1103500668712976446) (lf 14966972619) (lf 14966972619)) (lf 140753461969072) (lf 981896878281670732))) (node (node (node (lf 11074183301) (lf 9150638986443679940632) (lf 11074183301) (lf 11074183301)) (node (lf 12282388643) (lf 9150621011627589025888) (lf 12282388643) (lf 12282388643)) (node (lf 16711885013) (lf 936849888569327652) (lf 16711885013) (lf 16711885013)) (lf 17249067233)) (node (node (lf 1450129) (lf 1117021358502264872) (lf 1450129) (lf 1450129)) (node (lf 14161633475) (lf 1130514567077117972) (lf 14161633475) (lf 14161633475)) (lf 14967070927) (lf 3522871)) (node (node (lf 1269909) (lf 1053954470104891456) (lf 1269909) (lf 1269909)) (node (lf 99740291233317385855918090) (lf 1103496269055787046) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 136354878750920) (lf 3359091)) (node (node (lf 56628540137507) (lf 8265096220299510841420) (lf 56628540137507) (lf 56628540137507)) (node (lf 123709085556937) (lf 1103512764549021776) (lf 123709085556937) (lf 123709085556937)) (lf 2056371) (lf 1144039658134208523))) (node (node (node (lf 900803498022609028) (lf 116553870213160) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7010591510958326464662) (lf 1130484879457419272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398212635) (lf 828759099868315690) (lf 51133398212635) (lf 51133398212635)) (lf 3260681)) (node (node (lf 5704458261) (lf 8633977046484216512566) (lf 5704458261) (lf 5704458261)) (node (lf 117111747322053) (lf 1103489670912180246) (lf 117111747322053) (lf 117111747322053)) (lf 17248821465) (lf 3178821)) (node (node (lf 2080595991) (lf 1026943867054456896) (lf 2080595991) (lf 2080595991)) (node (lf 42336231399437) (lf 1130534359763107882) (lf 42336231399437) (lf 42336231399437)) (lf 7315742797) (lf 3416479)) (node (node (lf 1333091880732508196) (lf 9371954907919625748556) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1728707) (lf 882806691161735176) (lf 1728707) (lf 1728707)) (lf 2040055) (lf 1116976278524985368)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527172385566955733016) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351139265060569100) (lf 9150611997831264501844) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 9002984002601856041108) (lf 882806691967041556) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 893021)) (node (node (lf 253963) (lf 1053954470104891432) (lf 253963) (lf 253963)) (node (lf 4362592287) (lf 1130525561388253192) (lf 4362592287) (lf 4362592287)) (node (lf 6241869901) (lf 972891881070067792) (lf 6241869901) (lf 6241869901)) (lf 3227927)) (node (node (lf 13745439023113) (lf 9150566945342316298294) (lf 13745439023113) (lf 13745439023113)) (node (lf 48933703852101) (lf 1130522264061280282) (lf 48933703852101) (lf 48933703852101)) (lf 1603340847750594628) (lf 3359067)) (node (node (lf 123155906756752) (lf 9150503904843137646664) (lf 123155906756752) (lf 123155906756752)) (node (lf 1695823) (lf 138002266783818) (lf 1695823) (lf 1695823)) (lf 140203773485231) (lf 136348770959400))) (node (node (node (lf 1409392645) (lf 8265123213309972791320) (lf 1409392645) (lf 1409392645)) (node (lf 11745452199) (lf 9371972930014716657754) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332377) (lf 7453232287984164061210) (lf 53332287332377) (lf 53332287332377)) (lf 1720444884563640382)) (node (node (lf 3288473613) (lf 1026943867054456872) (lf 3288473613) (lf 3288473613)) (node (lf 21475369008) (lf 1130525561656688652) (lf 21475369008) (lf 21475369008)) (lf 69825498701915) (lf 3457325)) (node (node (lf 119309428007061) (lf 954873077803057216) (lf 119309428007061) (lf 119309428007061)) (node (lf 114912455598217) (lf 1103503965503078436) (lf 114912455598217) (lf 114912455598217)) (lf 1892519) (lf 3457381)) (node (node (lf 2751766563) (lf 9150593976835685220424) (lf 2751766563) (lf 2751766563)) (node (lf 16040845519) (lf 1130514570298343492) (lf 16040845519) (lf 16040845519)) (lf 203417570787410) (lf 981901276328181844))) (node (node (node (lf 188423) (lf 900819985864507432) (lf 188423) (lf 188423)) (node (lf 2523156) (lf 9372063005305799114848) (lf 2523156) (lf 2523156)) (node (lf 15101272217) (lf 7969849213937586257956) (lf 15101272217) (lf 15101272217)) (lf 3195139)) (node (node (lf 1543675923) (lf 918834384642506806) (lf 1543675923) (lf 1543675923)) (node (lf 46734412161093) (lf 1130534358286712852) (lf 46734412161093) (lf 46734412161093)) (lf 17114587343) (lf 3473723)) (node (node (lf 12684845205) (lf 1008922871206674496) (lf 12684845205) (lf 12684845205)) (node (lf 129206375243971) (lf 1130525563401519142) (lf 129206375243971) (lf 129206375243971)) (lf 13355938164705535475754) (lf 3252619)) (node (node (lf 88859811120685952419553286) (lf 9150539935839179931724) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027432081) (lf 1103512765085892696) (lf 14027432081) (lf 14027432081)) (lf 9224480056518695862450) (lf 1144040757645852683))) (node (node (node (lf 1138699) (lf 126450682822696) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651826838) (lf 1103472077786349576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287955625000986) (lf 7969903260431649685546) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3195149)) (node (node (lf 14295408787) (lf 8043699250522946633782) (lf 14295408787) (lf 14295408787)) (node (lf 125908377247941) (lf 1130517865746268182) (lf 125908377247941) (lf 125908377247941)) (lf 6913040483) (lf 3490121)) (node (node (lf 6375596055) (lf 1144037459110920256) (lf 6375596055) (lf 6375596055)) (node (lf 51132727140365) (lf 1130507971886301232) (lf 51132727140365) (lf 51132727140365)) (lf 893005) (lf 3539325)) (node (node (lf 876587) (lf 9150621000632472748108) (lf 876587) (lf 876587)) (node (lf 1744981) (lf 1071957875511640072) (lf 1744981) (lf 1744981)) (lf 17114783927) (lf 7527091320773662916632)))) (node (node (node (node (lf 1597573) (lf 8633977029991542095896) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 9371981933915436531796) (lf 4228259887) (lf 4228259887)) (node (lf 1777875) (lf 828752501456273430) (lf 1777875) (lf 1777875)) (lf 2056381)) (node (node (lf 1302673) (lf 1008922871206674472) (lf 1302673) (lf 1302673)) (node (lf 96114251527134608588390430) (lf 1130485979237498892) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 15101305051) (lf 3162395)) (node (node (lf 10268893333) (lf 8634085132875273601078) (lf 10268893333) (lf 10268893333)) (node (lf 12101460473106039078920) (lf 1130494776941264932) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1603340847750348836) (lf 3211615)) (node (node (lf 2886000675) (lf 8486457146985404858440) (lf 2886000675) (lf 2886000675)) (node (lf 6375989323) (lf 134705074077790) (lf 6375989323) (lf 6375989323)) (lf 2105583) (lf 954863185889493046))) (node (node (node (lf 4630814725) (lf 9371927857734559154200) (lf 4630814725) (lf 4630814725)) (node (lf 16040452263) (lf 9150639022727563657306) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769417) (lf 828753601907441700) (lf 66526963769417) (lf 66526963769417)) (lf 140203773386943)) (node (node (lf 5436219409) (lf 1144037459110920232) (lf 5436219409) (lf 5436219409)) (node (lf 5570650179) (lf 1103472078591655956) (lf 5570650179) (lf 5570650179)) (lf 105785658228184424664121374) (lf 3375413)) (node (node (lf 7969822186296669536392) (lf 1035937872303685696) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 14564335817) (lf 1103478676869480486) (lf 14564335817) (lf 14564335817)) (lf 16711999717) (lf 3359083)) (node (node (lf 303109) (lf 9150611991234194735176) (lf 303109) (lf 303109)) (node (lf 101553310987325458780586000) (lf 1130534361507938372) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2007251) (lf 1035947770391609434))) (node (node (node (lf 40133852274697) (lf 1008906378532012072) (lf 40133852274697) (lf 40133852274697)) (node (lf 34638307581975) (lf 9371999957110039068772) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930389) (lf 855785095410728998) (lf 136904298930389) (lf 136904298930389)) (lf 3318163)) (node (node (lf 10403094675) (lf 1026920777310011446) (lf 10403094675) (lf 10403094675)) (node (lf 97926090784102505085681668) (lf 1103473178237517846) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 53332690018385) (lf 3309887)) (node (node (lf 1548437) (lf 1117009263874179136) (lf 1548437) (lf 1548437)) (node (lf 8634058124478226456714) (lf 1130507971483648042) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 131407411962059) (lf 3449251)) (node (node (lf 100067236438178) (lf 8486484170782192386124) (lf 100067236438178) (lf 100067236438178)) (node (lf 1728595) (lf 828743704423596040) (lf 1728595) (lf 1728595)) (lf 2023543) (lf 900803493189976088))) (node (node (node (lf 614411) (lf 918844280247222312) (lf 614411) (lf 614411)) (node (lf 16644513974) (lf 1130496974085505032) (lf 16644513974) (lf 16644513974)) (node (lf 121510733373595) (lf 972878686393663536) (lf 121510733373595) (lf 121510733373595)) (lf 3162383)) (node (node (lf 954846693886673028) (lf 9150503894947532996662) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7822338331541218279556) (lf 1130534358420930582) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15504023779) (lf 3293515)) (node (node (lf 1564831) (lf 1144039658134208576) (lf 1564831) (lf 1564831)) (node (lf 100344827939109294114897932) (lf 1103496269726875696) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13503516619794991923246) (lf 3441023)) (node (node (lf 128654538793098) (lf 8265123246295321624660) (lf 128654538793098) (lf 128654538793098)) (node (lf 48933972254741) (lf 828752500785184780) (lf 48933972254741) (lf 48933972254741)) (lf 2039929) (lf 8412535036313332006936))))) (node (node (node (node (node (lf 286725) (lf 954846689523925016) (lf 286725) (lf 286725)) (node (lf 2885984269) (lf 8412724220483030745172) (lf 2885984269) (lf 2885984269)) (node (lf 12544200348022960848916) (lf 828759097855049740) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16712130777)) (node (node (lf 1155085) (lf 1035937872303685672) (lf 1155085) (lf 1155085)) (node (lf 4228210715) (lf 1103486371437723656) (lf 4228210715) (lf 4228210715)) (node (lf 9224371956933029675210) (lf 972881985465417790) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178773)) (node (node (lf 10256632915856673923078) (lf 8486457137089800208438) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1646787) (lf 1130500273828397082) (lf 1646787) (lf 1646787)) (lf 15504007363) (lf 3211601)) (node (node (lf 12819095703) (lf 1144042956669141056) (lf 12819095703) (lf 12819095703)) (node (lf 121510062301381) (lf 1130525564072607792) (lf 121510062301381) (lf 121510062301381)) (lf 16040943823) (lf 981868287690473479))) (node (node (node (lf 1597603) (lf 8043735262827291246616) (lf 1597603) (lf 1597603)) (node (lf 4228243495) (lf 8486511200076538052698) (lf 4228243495) (lf 4228243495)) (node (lf 1827027) (lf 828759098526138390) (lf 1827027) (lf 1827027)) (lf 2007229)) (node (node (lf 1695883) (lf 1144030862041055272) (lf 1695883) (lf 1695883)) (node (lf 139650796011678) (lf 1130500272888872972) (lf 139650796011678) (lf 139650796011678)) (lf 15101305037) (lf 3211559)) (node (node (lf 12416393367) (lf 9371972910223507357750) (lf 12416393367) (lf 12416393367)) (node (lf 14564335817) (lf 138001058660388) (lf 14564335817) (lf 14564335817)) (lf 61029808365607) (lf 3342687)) (node (node (lf 11476983971) (lf 8412697192288196706376) (lf 11476983971) (lf 11476983971)) (node (lf 14966989007) (lf 1103492972131467326) (lf 14966989007) (lf 14966989007)) (lf 2105521) (lf 126453166161984))) (node (node (node (lf 10000375941) (lf 9150611964845915668504) (lf 10000375941) (lf 10000375941)) (node (lf 4362477609) (lf 9150612004428334268512) (lf 4362477609) (lf 4362477609)) (node (lf 12691900403601361141784) (lf 7969786163542802956324) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 9408965512754617893054)) (node (node (lf 1187977) (lf 1053968763756265512) (lf 1187977) (lf 1187977)) (node (lf 1663171) (lf 138001058529300) (lf 1663171) (lf 1663171)) (lf 17114603743) (lf 3522869)) (node (node (lf 14698143899) (lf 1008918473160097856) (lf 14698143899) (lf 14698143899)) (node (lf 58829979623499) (lf 1103489671985922086) (lf 58829979623499) (lf 58829979623499)) (lf 2040037) (lf 3285391)) (node (node (lf 125355399856260) (lf 9371999941716876279880) (lf 125355399856260) (lf 125355399856260)) (node (lf 123709085573325) (lf 1130534361910591562) (lf 123709085573325) (lf 123709085573325)) (lf 2023603) (lf 1035953265466703883))) (node (node (node (lf 79791760605864921497911300) (lf 1144014369366392872) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105015777091735) (lf 1103458883646619656) (lf 105015777091735) (lf 105015777091735)) (node (lf 9150593986187708924056) (lf 999900283486847014) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3178761)) (node (node (lf 14161240211) (lf 7822320307239519846454) (lf 14161240211) (lf 14161240211)) (node (lf 117111747289283) (lf 134702523662358) (lf 117111747289283) (lf 117111747289283)) (lf 17248821471) (lf 3506497)) (node (node (lf 14832279693) (lf 1053962166686400576) (lf 14832279693) (lf 14832279693)) (node (lf 51132727140427) (lf 1103500667370799146) (lf 51132727140427) (lf 51132727140427)) (lf 1126030764498567338) (lf 3219847)) (node (node (lf 22542605918217) (lf 8486511192379956658252) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916739) (lf 7969759126551875895304) (lf 14295916739) (lf 14295916739)) (lf 8523800631) (lf 1026904284635398168)))) (node (node (node (node (lf 286739) (lf 1053925882802470936) (lf 286739) (lf 286739)) (node (lf 7315267621) (lf 9371954912317672259668) (lf 7315267621) (lf 7315267621)) (node (lf 121510330671253) (lf 828753600833699860) (lf 121510330671253) (lf 121510330671253)) (lf 2089211)) (node (node (lf 918813498284261508) (lf 954875276826345512) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 21072527386) (lf 1103496267042521096) (lf 21072527386) (lf 21072527386)) (node (lf 1810525) (lf 999906881764573252) (lf 1810525) (lf 1810525)) (lf 3326229)) (node (node (lf 12282224791) (lf 8265123229802647207990) (lf 12282224791) (lf 12282224791)) (node (lf 1892559) (lf 1103492969715548186) (lf 1892559) (lf 1892559)) (lf 1876069) (lf 3490133)) (node (node (lf 1253521) (lf 8265060189303468556360) (lf 1253521) (lf 1253521)) (node (lf 990906280989769868) (lf 138001461477438) (lf 990906280989769868) (lf 990906280989769868)) (lf 17114718383) (lf 125353654517800))) (node (node (node (lf 1409359877) (lf 8634031073187070640152) (lf 1409359877) (lf 1409359877)) (node (lf 11879702695) (lf 8486529214475047567450) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 936849887629803542) (lf 1777753) (lf 1777753)) (lf 69826975227999)) (node (node (lf 927837191354318986) (lf 1053962166686400552) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 175926223028272) (lf 1130517865075179532) (lf 175926223028272) (lf 175926223028272)) (lf 1810637) (lf 3408169)) (node (node (lf 12416393365) (lf 9150639002936354357302) (lf 12416393365) (lf 12416393365)) (node (lf 14564270217) (lf 1130514568150859812) (lf 14564270217) (lf 14564270217)) (lf 1958119) (lf 3375461)) (node (node (lf 15235113123) (lf 8412724213885960978504) (lf 15235113123) (lf 15235113123)) (node (lf 16040714443) (lf 1130522266477199422) (lf 16040714443) (lf 16040714443)) (lf 974947) (lf 1026932874555457612))) (node (node (node (lf 13221666949) (lf 9371999915328597213208) (lf 13221666949) (lf 13221666949)) (node (lf 12282388627) (lf 9371981940512506298464) (lf 12282388627) (lf 12282388627)) (node (lf 14564368537) (lf 972878685588357156) (lf 14564368537) (lf 14564368537)) (lf 2105593)) (node (node (lf 1712273) (lf 1144042956669141032) (lf 1712273) (lf 1712273)) (node (lf 15235375299) (lf 1103496267847827476) (lf 15235375299) (lf 15235375299)) (lf 17114587355) (lf 3359035)) (node (node (lf 1269901) (lf 1117004865827602496) (lf 1269901) (lf 1269901)) (node (lf 99740291233317385788735498) (lf 1130517866820010022) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1925227) (lf 3391859)) (node (node (lf 88858040197222780681601030) (lf 8412670172889455689804) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027432137) (lf 1130534362313244752) (lf 14027432137) (lf 14027432137)) (lf 1859795) (lf 1144039659006836836))) (node (node (node (lf 109960827576452) (lf 119852807749672) (lf 109960827576452) (lf 109960827576452)) (node (lf 9076653869361651925158) (lf 1103464381204840456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 855785095679164458) (lf 52232909840411) (lf 52232909840411)) (lf 3293449)) (node (node (lf 5704425477) (lf 9150485880549023481910) (lf 5704425477) (lf 5704425477)) (node (lf 125907840344261) (lf 1103492969447112726) (lf 125907840344261) (lf 125907840344261)) (lf 17248821457) (lf 3195205)) (node (node (lf 4228112411) (lf 1035951066443415616) (lf 4228112411) (lf 4228112411)) (node (lf 51132727140421) (lf 134702523875376) (lf 51132727140421) (lf 51132727140421)) (lf 893035) (lf 3441021)) (node (node (lf 1333088032240467976) (lf 8634103159368411021388) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1728659) (lf 936849886690279432) (lf 1728659) (lf 1728659)) (lf 16712130743) (lf 1143997876691861528)))) (node (node (node (node (lf 1138821) (lf 7822320290746845429784) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 9371972926716181774420) (lf 1433647) (lf 1433647)) (node (lf 9003002017000365523092) (lf 936849887495585812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 25502253148)) (node (node (lf 385035) (lf 1117004865827602472) (lf 385035) (lf 385035)) (node (lf 8523358271) (lf 1103512759717183496) (lf 8523358271) (lf 8523358271)) (node (lf 6510321749) (lf 999913478834339920) (lf 6510321749) (lf 6510321749)) (lf 3277079)) (node (node (lf 48929945346069) (lf 9371927874227233570870) (lf 48929945346069) (lf 48929945346069)) (node (lf 44535120437257) (lf 1130525562596212762) (lf 44535120437257) (lf 44535120437257)) (lf 1603340847750594596) (lf 3391835)) (node (node (lf 1335331) (lf 8043735289215570313288) (lf 1335331) (lf 1335331)) (node (lf 5436465227) (lf 134704134553680) (lf 5436465227) (lf 5436465227)) (lf 140203773452495) (lf 139646432772107))) (node (node (node (lf 4630618117) (lf 8412697165899917639704) (lf 4630618117) (lf 4630618117)) (node (lf 12819226795) (lf 8634112174264247173210) (lf 12819226795) (lf 12819226795)) (node (lf 66526426865737) (lf 7453250302382673575962) (lf 66526426865737) (lf 66526426865737)) (lf 1720444884563509310)) (node (node (lf 5435957261) (lf 1035951066443415592) (lf 5435957261) (lf 5435957261)) (node (lf 1597507) (lf 1130534357749841932) (lf 1597507) (lf 1597507)) (lf 69825498701855) (lf 3522861)) (node (node (lf 12416393353) (lf 981894675969933376) (lf 12416393353) (lf 12416393353)) (node (lf 14564270277) (lf 1130525563267301412) (lf 14564270277) (lf 14564270277)) (lf 16040911075) (lf 3506533)) (node (node (lf 335909) (lf 9371954905720602493000) (lf 335909) (lf 335909)) (node (lf 1712209) (lf 1103496271069052996) (lf 1712209) (lf 1712209)) (lf 2023669) (lf 1035944469373550603))) (node (node (node (lf 319495) (lf 918834384642424872) (lf 319495) (lf 319495)) (node (lf 20669825044) (lf 9150621013826612281444) (lf 20669825044) (lf 20669825044)) (node (lf 16711885001) (lf 828755801064947750) (lf 16711885001) (lf 16711885001)) (lf 3219847)) (node (node (lf 1812111379) (lf 954863182198341686) (lf 1812111379) (lf 1812111379)) (node (lf 55530505183301) (lf 1130488178931875862) (lf 55530505183301) (lf 55530505183301)) (lf 17114587295) (lf 3506491)) (node (node (lf 12684845197) (lf 1026937269984591936) (lf 12684845197) (lf 12684845197)) (node (lf 129207314784459) (lf 1130534359494672422) (lf 129207314784459) (lf 129207314784459)) (lf 13355938164705535279146) (lf 3375481)) (node (node (lf 88859811120685952352403462) (lf 9371900864724097204300) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15101206729) (lf 1130534362850115672) (lf 15101206729) (lf 15101206729)) (lf 2040053) (lf 1117021359777448042))) (node (node (node (lf 106507) (lf 128649974513704) (lf 106507) (lf 106507)) (node (lf 9076653868811560468630) (lf 1130493675550572552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287955624935450) (lf 7969930282029413957674) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3244301)) (node (node (lf 14295441557) (lf 8265060179407863906358) (lf 14295441557) (lf 14295441557)) (node (lf 117111747289221) (lf 1103500666028621846) (lf 117111747289221) (lf 117111747289221)) (lf 7181475939) (lf 3162443)) (node (node (lf 6375858207) (lf 1035953265466703936) (lf 6375858207) (lf 6375858207)) (node (lf 59928820162573) (lf 1103489672657010736) (lf 59928820162573) (lf 59928820162573)) (lf 1957999) (lf 3359103)) (node (node (lf 129204361715875) (lf 9150639015030982262860) (lf 129204361715875) (lf 129204361715875)) (node (lf 51132995625029) (lf 6272586616372495335436) (lf 51132995625029) (lf 51132995625029)) (lf 2023655) (lf 7822239225953552613400)))) (node (node (node (node (lf 1335435) (lf 9150485864056349065240) (lf 1335435) (lf 1335435)) (node (lf 7449485359) (lf 9150639019429028773972) (lf 7449485359) (lf 7449485359)) (node (lf 1827033) (lf 7969732112650693017622) (lf 1827033) (lf 1827033)) (lf 2105589)) (node (node (lf 1433745) (lf 1026937269984591912) (lf 1433745) (lf 1433745)) (node (lf 140200551833775) (lf 1130488178260787212) (lf 140200551833775) (lf 140200551833775)) (lf 14832853205) (lf 3195163)) (node (node (lf 84122774184073) (lf 9150593966940080570422) (lf 84122774184073) (lf 84122774184073)) (node (lf 14027399365) (lf 1130496975964553252) (lf 14027399365) (lf 14027399365)) (lf 15369789637) (lf 3244383)) (node (node (lf 11208532131) (lf 8634031099575349706824) (lf 11208532131) (lf 11208532131)) (node (lf 7449731147) (lf 138003608961118) (lf 7449731147) (lf 7449731147)) (lf 1958097) (lf 1144014369366392843))) (node (node (node (lf 9463472261) (lf 8412724187497681911832) (lf 9463472261) (lf 9463472261)) (node (lf 16040583343) (lf 9371999951612480929882) (lf 16040583343) (lf 16040583343)) (node (lf 53332287234073) (lf 828755800930730020) (lf 53332287234073) (lf 53332287234073)) (lf 9445881521099734106334)) (node (node (lf 9731940489) (lf 1035953265466703912) (lf 9731940489) (lf 9731940489)) (node (lf 6644392003) (lf 1130493676355878932) (lf 6644392003) (lf 6644392003)) (lf 12913288357932668928030) (lf 3391797)) (node (node (lf 1269787) (lf 1117002666804314176) (lf 1269787) (lf 1269787)) (node (lf 119311039013001) (lf 1130500274633703462) (lf 119311039013001) (lf 119311039013001)) (lf 15504023753) (lf 3391851)) (node (node (lf 827429) (lf 8634112164368642523208) (lf 827429) (lf 827429)) (node (lf 12396576851988690042896) (lf 1130517869235929162) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2007219) (lf 1053962168901124186))) (node (node (node (lf 40134926016521) (lf 1026920777309929512) (lf 40134926016521) (lf 40134926016521)) (node (lf 1396180759832092710) (lf 9372063007504822370404) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 123709622493337) (lf 882806693175001126) (lf 123709622493337) (lf 123709622493337)) (lf 3449251)) (node (node (lf 12013707411) (lf 1035927976698970166) (lf 12013707411) (lf 12013707411)) (node (lf 97926681079912863791333380) (lf 1130494776001740822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 12986944728738600517712) (lf 3350935)) (node (node (lf 1810581) (lf 1144030862041055296) (lf 1810581) (lf 1810581)) (node (lf 8634058123378647646346) (lf 1130511270018580522) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 131407411962027) (lf 3473785)) (node (node (lf 126455515504802) (lf 8634058123372137234508) (lf 126455515504802) (lf 126455515504802)) (node (lf 6107603027) (lf 828744803935240200) (lf 6107603027) (lf 6107603027)) (lf 8523817079) (lf 918817891967893528))) (node (node (node (lf 1155211) (lf 954873077803057192) (lf 1155211) (lf 1155211)) (node (lf 136351858475160) (lf 1103478674856214536) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610245066955) (lf 999900284157935664) (lf 122610245066955) (lf 122610245066955)) (lf 3211535)) (node (node (lf 1237015) (lf 9371864823832450269238) (lf 1237015) (lf 1237015)) (node (lf 8412634141899923931268) (lf 1103472078994309146) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15772459235) (lf 3391821)) (node (node (lf 1826975) (lf 1053968763756265536) (lf 1826975) (lf 1826975)) (node (lf 114912724082885) (lf 1130517867491098672) (lf 114912724082885) (lf 114912724082885)) (lf 13503584176538449985582) (lf 3539327)) (node (node (lf 128654337392778) (lf 8412697198885266473044) (lf 128654337392778) (lf 128654337392778)) (node (lf 51132995510293) (lf 7010501415318493364236) (lf 51132995510293) (lf 51132995510293)) (lf 206716307161176) (lf 8633895965198249279512))))) (node (node (node (node (node (lf 548871) (lf 981868287690801176) (lf 548871) (lf 548871)) (node (lf 7315218469) (lf 8486511196778003169364) (lf 7315218469) (lf 7315218469)) (node (lf 12544200349672429617172) (lf 855785093665898508) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 17249018073)) (node (node (lf 9887797105876965343236) (lf 1053952271081603112) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 21072691242) (lf 1130507969201946632) (lf 21072691242) (lf 21072691242)) (node (lf 9224371956933029675162) (lf 999903583229689918) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195157)) (node (node (lf 10256632915856606773254) (lf 8634031089679745056822) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1695945) (lf 138001058578458) (lf 1695945) (lf 1695945)) (lf 15504007331) (lf 3244369)) (node (node (lf 14966841503) (lf 1144050653250650176) (lf 14966841503) (lf 14966841503)) (node (lf 114912724033677) (lf 1103512762401538096) (lf 114912724033677) (lf 114912724033677)) (lf 16040943791) (lf 981868290979348504))) (node (node (node (lf 873787397950750852) (lf 8265096191712208519192) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 7449468967) (lf 8634085152666482901082) (lf 7449468967) (lf 7449468967)) (node (lf 1728663) (lf 7969786155846221561878) (lf 1728663) (lf 1728663)) (lf 1810621)) (node (node (lf 1433759) (lf 1008926169741606952) (lf 1433759) (lf 1433759)) (node (lf 139650795946142) (lf 134702523580428) (lf 139650795946142) (lf 139650795946142)) (lf 1843421) (lf 3227943)) (node (node (lf 14563877015) (lf 8634112154473037873206) (lf 14563877015) (lf 14563877015)) (node (lf 1712329) (lf 1130507971080994852) (lf 1712329) (lf 1712329)) (lf 65428391780391) (lf 3408225)) (node (node (lf 12013854883) (lf 8634058121173113978952) (lf 12013854883) (lf 12013854883)) (node (lf 16040730831) (lf 1130514569895690302) (lf 16040730831) (lf 16040730831)) (lf 1712305) (lf 136348770959424))) (node (node (node (lf 11074117765) (lf 9371972893730832941080) (lf 11074117765) (lf 11074117765)) (node (lf 11215908654132681310224) (lf 9371972933313251541088) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15101272277) (lf 855785095276511268) (lf 15101272277) (lf 15101272277)) (lf 17249067257)) (node (node (lf 11879456905) (lf 1117019159478976552) (lf 11879456905) (lf 11879456905)) (node (lf 1728707) (lf 1130507970007253012) (lf 1728707) (lf 1728707)) (lf 140202833862863) (lf 3359031)) (node (node (lf 14698111123) (lf 1026932871938015296) (lf 14698111123) (lf 14698111123)) (node (lf 99739700883462732043010058) (lf 1103492970520854566) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1876169) (lf 3309935)) (node (node (lf 15302172804) (lf 9372062992111659581512) (lf 15302172804) (lf 15302172804)) (node (lf 14027448525) (lf 1103500669920936016) (lf 14027448525) (lf 14027448525)) (lf 2056419) (lf 1053967664244621323))) (node (node (node (lf 79791760605869320014209030) (lf 109955995140136) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 101717107859607) (lf 1130480481410842632) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 1071957877524906022) (lf 1794139) (lf 1794139)) (lf 3211529)) (node (node (lf 1220629) (lf 8265042165009354391606) (lf 1220629) (lf 1220629)) (node (lf 125907840311491) (lf 138001058545686) (lf 125907840311491) (lf 125907840311491)) (lf 15101305041) (lf 3522881)) (node (node (lf 990895282450497676) (lf 1117012562409111616) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 44535388921869) (lf 1130522265135022122) (lf 44535388921869) (lf 44535388921869)) (lf 1126029114627145898) (lf 3375485)) (node (node (lf 26940786663433) (lf 8634085144969901506636) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916691) (lf 828759097586614280) (lf 14295916691) (lf 14295916691)) (lf 7986798647) (lf 1035911484024356888)))) (node (node (node (node (lf 548883) (lf 1116976278525181976) (lf 548883) (lf 548883)) (node (lf 1351139265060618276) (lf 8486529211176512684116) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 9003002018649834406084) (lf 828759098391920660) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2056427)) (node (node (lf 253969) (lf 1008918473160097832) (lf 253969) (lf 253969)) (node (lf 1564735) (lf 1103500665089097736) (lf 1564735) (lf 1564735)) (node (lf 6510321755) (lf 936859785516154954) (lf 6510321755) (lf 6510321755)) (lf 3162391)) (node (node (lf 819742003801809042) (lf 8412697182392592056374) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 126457663258818) (lf 1130514567479771162) (lf 126457663258818) (lf 126457663258818)) (lf 59930162520101) (lf 3539285)) (node (node (lf 1843353) (lf 8412634141893413404744) (lf 1843353) (lf 1843353)) (node (lf 990904631520952460) (lf 134703329247300) (lf 990904631520952460) (lf 990904631520952460)) (lf 140203773485287) (lf 126450682626059))) (node (node (node (lf 2483101701) (lf 9150539907251877609496) (lf 2483101701) (lf 2483101701)) (node (lf 12819243183) (lf 8634103167064992415834) (lf 12819243183) (lf 12819243183)) (node (lf 53332287332425) (lf 999900282413105174) (lf 53332287332425) (lf 53332287332425)) (lf 69826438225983)) (node (node (lf 1187857) (lf 1117012562409111592) (lf 1187857) (lf 1187857)) (node (lf 21475369022) (lf 1103500665357533196) (lf 21475369022) (lf 21475369022)) (lf 1826911) (lf 3457321)) (node (node (lf 14563877013) (lf 9371999931821271629878) (lf 14563877013) (lf 14563877013)) (node (lf 1646729) (lf 1103496268921569316) (lf 1646729) (lf 1646729)) (lf 16040911015) (lf 3391845)) (node (node (lf 8338730055520019054755) (lf 8486511190180933402696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1827023) (lf 1130525565012131902) (lf 1827023) (lf 1827023)) (lf 974931) (lf 1035940071326973963))) (node (node (node (lf 13221798021) (lf 9372062965723380514840) (lf 13221798021) (lf 13221798021)) (node (lf 100067571941522) (lf 9150639026026098540640) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101272265) (lf 999900283352629284) (lf 15101272265) (lf 15101272265)) (lf 17249018081)) (node (node (lf 14027202705) (lf 1144050653250650152) (lf 14027202705) (lf 14027202705)) (node (lf 1613893) (lf 1130517865612050452) (lf 1613893) (lf 1613893)) (lf 14967070879) (lf 3391803)) (node (node (lf 1548443) (lf 1144026463994478656) (lf 1548443) (lf 1548443)) (node (lf 113813212455107) (lf 1103500667102363686) (lf 113813212455107) (lf 113813212455107)) (lf 61030076604459) (lf 3424627)) (node (node (lf 88859811084653856798556166) (lf 8486457149184428113996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15101206733) (lf 1103503968992739416) (lf 15101206733) (lf 15101206733)) (lf 1859763) (lf 1053968763756265483))) (node (node (node (lf 109961364447364) (lf 123151745286184) (lf 109961364447364) (lf 109961364447364)) (node (lf 9076653869361651925142) (lf 1130485978969063432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 972878685991010346) (lf 50033349713947) (lf 50033349713947)) (lf 3326217)) (node (node (lf 10182981044251920580612) (lf 9371846809433940754486) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 112713432342661) (lf 1130514567211335702) (lf 112713432342661) (lf 112713432342661)) (lf 9445746397716005191888) (lf 3227973)) (node (node (lf 6375596059) (lf 1053965465221333056) (lf 6375596059) (lf 6375596059)) (node (lf 59928820162629) (lf 138001058758704) (lf 59928820162629) (lf 59928820162629)) (lf 7315693645) (lf 3473789)) (node (node (lf 1333091880732491784) (lf 9150611993433217990732) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14698569923) (lf 972878683709308936) (lf 14698569923) (lf 14698569923)) (lf 17114783975) (lf 819738699360550936)))) (node (node (node (node (lf 1204357) (lf 8265042148516679974936) (lf 1204357) (lf 1204357)) (node (lf 3288719403) (lf 8634112170965712289876) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834291348) (lf 999900282278887444) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2105595)) (node (node (lf 81605370723245044590002182) (lf 1144026463994478632) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 69823350956087) (lf 1130534357481406472) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321741) (lf 1071978769453793374) (lf 6510321741) (lf 6510321741)) (lf 3293463)) (node (node (lf 48929945346057) (lf 8412724203990356328502) (lf 48929945346057) (lf 48929945346057)) (node (lf 48933166948361) (lf 1130534358689366042) (lf 48933166948361) (lf 48933166948361)) (lf 1603336999258325028) (lf 3440987)) (node (node (lf 2617548835) (lf 8265096218100487585864) (lf 2617548835) (lf 2617548835)) (node (lf 6376005711) (lf 138002669437008) (lf 6376005711) (lf 6376005711)) (lf 140203773452463) (lf 100059853537291))) (node (node (node (lf 2483200005) (lf 8486484142194890063896) (lf 2483200005) (lf 2483200005)) (node (lf 16040452267) (lf 9150621008329054142554) (lf 16040452267) (lf 16040452267)) (node (lf 48933972287513) (lf 936849887898239002) (lf 48933972287513) (lf 48933972287513)) (lf 1720444884026638398)) (node (node (lf 3288473609) (lf 1053965465221333032) (lf 3288473609) (lf 3288473609)) (node (lf 5033730115) (lf 1103464382010146836) (lf 5033730115) (lf 5033730115)) (lf 69825364451359) (lf 3178801)) (node (node (lf 14563877001) (lf 1008916274136809536) (lf 14563877001) (lf 14563877001)) (node (lf 119310502109321) (lf 1130534359360454692) (lf 119310502109321) (lf 119310502109321)) (lf 16040911015) (lf 3539301)) (node (node (lf 6778331173) (lf 8486529204579442917448) (lf 6778331173) (lf 6778331173)) (node (lf 53331750395977) (lf 1103500669115629636) (lf 53331750395977) (lf 53331750395977)) (lf 2056437) (lf 1026940571136852058))) (node (node (node (lf 1122313) (lf 954863182198259752) (lf 1122313) (lf 1122313)) (node (lf 20669825044) (lf 9371981942711529554020) (lf 20669825044) (lf 20669825044)) (node (lf 14564270233) (lf 7453250308979743342630) (lf 14564270233) (lf 14564270233)) (lf 3252619)) (node (node (lf 1812127763) (lf 981884780365217846) (lf 1812127763) (lf 1812127763)) (node (lf 55531042054213) (lf 1103472078725873686) (lf 55531042054213) (lf 55531042054213)) (lf 9371954918371161129118) (lf 3522875)) (node (node (lf 14832328845) (lf 1035944469373550656) (lf 14832328845) (lf 14832328845)) (node (lf 8043708269824413548682) (lf 1130500274902138922) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 13355929156955920744490) (lf 3408249)) (node (node (lf 127005875298467) (lf 8265123241897275113548) (lf 127005875298467) (lf 127005875298467)) (node (lf 15101206673) (lf 1130534363252768862) (lf 15101206673) (lf 15101206673)) (lf 2007269) (lf 819738698689347608))) (node (node (node (lf 221195) (lf 136347495432232) (lf 221195) (lf 221195)) (node (lf 136901614297241) (lf 1103473177297993736) (lf 136901614297241) (lf 136901614297241)) (node (lf 12765561280206010400794) (lf 855785096081817648) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3260685)) (node (node (lf 117108257235077) (lf 8412634131997808754742) (lf 117108257235077) (lf 117108257235077)) (node (lf 125908377182341) (lf 1103503964563554326) (lf 125908377182341) (lf 125908377182341)) (lf 7181492323) (lf 3195211)) (node (node (lf 1302683) (lf 1053967664244621376) (lf 1302683) (lf 1302683)) (node (lf 100344827939109294114947140) (lf 1103492971191943216) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 69826438324327) (lf 3383707)) (node (node (lf 95668988559498) (lf 9371999943915899535436) (lf 95668988559498) (lf 95668988559498)) (node (lf 51133264076869) (lf 7453178237092054122508) (lf 51133264076869) (lf 51133264076869)) (lf 16577781943) (lf 8043600154838469885976)))) (node (node (node (node (lf 1597579) (lf 9371846792941266337816) (lf 1597579) (lf 1597579)) (node (lf 3154468903) (lf 9371999948313946046548) (lf 3154468903) (lf 3154468903)) (node (lf 16577716441) (lf 828753600967917590) (lf 16577716441) (lf 16577716441)) (lf 2105565)) (node (node (lf 1695889) (lf 1035944469373550632) (lf 1695889) (lf 1695889)) (node (lf 140200551833759) (lf 1130493675819008012) (lf 140200551833759) (lf 140200551833759)) (lf 14832853197) (lf 3244315)) (node (node (lf 101715094462613) (lf 9371954895824997842998) (lf 101715094462613) (lf 101715094462613)) (node (lf 14564270277) (lf 1103478676735262756) (lf 14564270277) (lf 14564270277)) (lf 15369543845) (lf 3277151)) (node (node (lf 11476967587) (lf 9150539933640156676168) (lf 11476967587) (lf 11476967587)) (node (lf 7449862223) (lf 134706147819630) (lf 7449862223) (lf 7449862223)) (lf 1958065) (lf 119856096297024))) (node (node (node (lf 10000343173) (lf 8486511163792654336024) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959783715651750) (lf 9372063002007264231514) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769369) (lf 828759099465662500) (lf 66526963769369) (lf 66526963769369)) (lf 9445881521099734106302)) (node (node (lf 1187981) (lf 1053967664244621352) (lf 1187981) (lf 1187981)) (node (lf 1614019) (lf 1130494775867523092) (lf 1614019) (lf 1614019)) (lf 12913288357382577569822) (lf 3424565)) (node (node (lf 6107160603) (lf 1144024264971190336) (lf 6107160603) (lf 6107160603)) (node (lf 14027399305) (lf 134702523793446) (lf 14027399305) (lf 14027399305)) (lf 2040039) (lf 3441003)) (node (node (lf 11074289796) (lf 9150620998433449492552) (lf 11074289796) (lf 11074289796)) (node (lf 12396644407632502292496) (lf 1103500669518282826) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2056439) (lf 1144034160575987719))) (node (node (node (lf 40134926082057) (lf 1035927976698888232) (lf 40134926082057) (lf 40134926082057)) (node (lf 1396180759832092694) (lf 9150639029324633423974) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 119311307448473) (lf 909828290939273254) (lf 119311307448473) (lf 119311307448473)) (lf 3514795)) (node (node (lf 14161191059) (lf 1053942375476887606) (lf 14161191059) (lf 14161191059)) (node (lf 97926681115941660810297348) (lf 1130496975025029142) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1585320401457348696) (lf 3375425)) (node (node (lf 1548429) (lf 1008926169741606976) (lf 1548429) (lf 1548429)) (node (lf 8634058124478159274122) (lf 1103492970789290026) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 131407411765419) (lf 3506553)) (node (node (lf 126456052375714) (lf 9150566957436944203852) (lf 126456052375714) (lf 126456052375714)) (node (lf 5704933443) (lf 828752500516749320) (lf 5704933443) (lf 5704933443)) (lf 8121147495) (lf 954846689523728408))) (node (node (node (lf 1269899) (lf 981894675969933352) (lf 1269899) (lf 1269899)) (node (lf 136351858475160) (lf 1130500272620437512) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610245066907) (lf 1071957878195994672) (lf 122610245066907) (lf 122610245066907)) (lf 3244303)) (node (node (lf 84022336846697872777953286) (lf 8043735279319965663286) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8412670170696942895236) (lf 1130493676758532122) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15369789635) (lf 3457357)) (node (node (lf 10671579287) (lf 1117019159478976576) (lf 10671579287) (lf 10671579287)) (node (lf 114912724082829) (lf 1103500667773452336) (lf 114912724082829) (lf 114912724082829)) (lf 13503584176538181550126) (lf 83572212170776)) (node (node (lf 1053937981793255562) (lf 8486484175180238897236) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12544200349672429731908) (lf 828753600296828940) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 25233924214) (lf 9150404799263056248856))))) (node (node (node (node (node (lf 155659) (lf 1008889885857677336) (lf 155659) (lf 155659)) (node (lf 7315218445) (lf 8634085149367948017748) (lf 7315218445) (lf 7315218445)) (node (lf 117112149942421) (lf 972878683977744396) (lf 117112149942421) (lf 117112149942421)) (lf 16711884985)) (node (node (lf 13758505101) (lf 1117002666804314152) (lf 13758505101) (lf 13758505101)) (node (lf 21072691226) (lf 1103489669972656136) (lf 21072691226) (lf 21072691226)) (node (lf 9224371956933029609626) (lf 936856486981271620) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227925)) (node (node (lf 12282175639) (lf 9150539923744552026166) (lf 12282175639) (lf 12282175639)) (node (lf 1892553) (lf 1130507970409906202) (lf 1892553) (lf 1892553)) (lf 15772442819) (lf 3342673)) (node (node (lf 1302681) (lf 7822338331533634011208) (lf 1302681) (lf 1302681)) (node (lf 990906280989769924) (lf 1130534360165761072) (lf 990906280989769924) (lf 990906280989769924)) (lf 17114718439) (lf 4295294987))) (node (node (node (lf 1089541) (lf 8412670144302153367576) (lf 1089541) (lf 1089541)) (node (lf 7449600047) (lf 9150593986731289870426) (lf 7449600047) (lf 7449600047)) (node (lf 1826967) (lf 855785094336987158) (lf 1826967) (lf 1826967)) (lf 1153058959936684220)) (node (node (lf 1695903) (lf 1026940568519524392) (lf 1695903) (lf 1695903)) (node (lf 1144019320927797406) (lf 1130507969470382092) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 14832804045) (lf 3260711)) (node (node (lf 119309428007063) (lf 9150620988537844842550) (lf 119309428007063) (lf 119309428007063)) (node (lf 14027399305) (lf 1103489671851704356) (lf 14027399305) (lf 14027399305)) (lf 1612353544697692198) (lf 3490145)) (node (node (lf 15235080355) (lf 9150566955237920948296) (lf 15235080355) (lf 15235080355)) (node (lf 1695947) (lf 1130517868430622782) (lf 1695947) (lf 1695947)) (lf 17248690353) (lf 954875280517398604))) (node (node (node (lf 13221601413) (lf 9150620972045170425880) (lf 13221601413) (lf 13221601413)) (node (lf 11879694480) (lf 8634112177562782056544) (lf 11879694480) (lf 11879694480)) (node (lf 14564368585) (lf 882806693040783396) (lf 14564368585) (lf 14564368585)) (lf 2105599)) (node (node (lf 14026940553) (lf 1144040757645852712) (lf 14026940553) (lf 14026940553)) (node (lf 1859779) (lf 1103489670777962516) (lf 1859779) (lf 1859779)) (lf 140202833862815) (lf 3424567)) (node (node (lf 981871590588432522) (lf 1035940071326974016) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 99740291179273090748661770) (lf 1130514568285077542) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2040009) (lf 3482023)) (node (node (lf 56628540153895) (lf 8043735291414593568844) (lf 56628540153895) (lf 56628540153895)) (node (lf 15101206735) (lf 1130525566220091472) (lf 15101206735) (lf 15101206735)) (lf 2056403) (lf 1117018061242564708))) (node (node (node (lf 83572548509828) (lf 112155286831144) (lf 83572548509828) (lf 83572548509828)) (node (lf 105015642841239) (lf 1103463281693196296) (lf 105015642841239) (lf 105015642841239)) (node (lf 52233044189259) (lf 7969849215037097885734) (lf 52233044189259) (lf 52233044189259)) (lf 3227913)) (node (node (lf 5704425491) (lf 8412616117599299239990) (lf 5704425491) (lf 5704425491)) (node (lf 125908377182403) (lf 1130507970141470742) (lf 125908377182403) (lf 125908377182403)) (lf 15101272273) (lf 3547567)) (node (node (lf 1302559) (lf 1144034160575987776) (lf 1302559) (lf 1302559)) (node (lf 59928551710789) (lf 1130525563669954602) (lf 59928551710789) (lf 59928551710789)) (lf 7315742821) (lf 3391869)) (node (node (lf 26940786647049) (lf 9150593979034708475980) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794259) (lf 855785093397463048) (lf 1794259) (lf 1794259)) (lf 17114800375) (lf 1053925882802274328)))) (node (node (node (node (lf 548899) (lf 1143997876692058136) (lf 548899) (lf 548899)) (node (lf 1351139264657915916) (lf 8634103163766457532500) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 9003002018649834406036) (lf 855785094202769428) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2056411)) (node (node (lf 647185) (lf 1026932871938015272) (lf 647185) (lf 647185)) (node (lf 4362592311) (lf 1130522262853320712) (lf 4362592311) (lf 4362592311)) (node (lf 6241869909) (lf 999910180299456586) (lf 6241869909) (lf 6241869909)) (lf 3211543)) (node (node (lf 1253401) (lf 8634058111277509328950) (lf 1253401) (lf 1253401)) (node (lf 1646665) (lf 1130517866014703642) (lf 1646665) (lf 1646665)) (lf 59930162274341) (lf 3277145)) (node (node (lf 1843345) (lf 8633995070778330677320) (lf 1843345) (lf 1843345)) (node (lf 990906280989720716) (lf 134703731900490) (lf 990906280989720716) (lf 990906280989720716)) (lf 140203773485263) (lf 136347495235595))) (node (node (node (lf 4630585349) (lf 9371900836136794882072) (lf 4630585349) (lf 4630585349)) (node (lf 16040468655) (lf 9150612001129799385178) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769429) (lf 828753601236353050) (lf 66526963769429) (lf 66526963769429)) (lf 1720444884563640414)) (node (node (lf 1140957193) (lf 1144034160575987752) (lf 1140957193) (lf 1140957193)) (node (lf 175926223028272) (lf 1103503963892465676) (lf 175926223028272) (lf 175926223028272)) (lf 53332690034767) (lf 3391789)) (node (node (lf 119307280490633) (lf 9372062982216054931510) (lf 119307280490633) (lf 119307280490633)) (node (lf 14027399365) (lf 1103500666968145956) (lf 14027399365) (lf 14027399365)) (lf 2023655) (lf 3424613)) (node (node (lf 1351717) (lf 8634085142770878251080) (lf 1351717) (lf 1351717)) (node (lf 1958095) (lf 1130534361105285182) (lf 1958095) (lf 1958095)) (lf 811091) (lf 1053954472319729740))) (node (node (node (lf 73735) (lf 100059853537320) (lf 73735) (lf 73735)) (node (lf 2523172) (lf 9371999954911015813216) (lf 2523172) (lf 2523172)) (node (lf 16711950553) (lf 1071957877390688292) (lf 16711950553) (lf 16711950553)) (lf 2105569)) (node (node (lf 1204243) (lf 900819985864589366) (lf 1204243) (lf 1204243)) (node (lf 46734143692867) (lf 1103500665894404116) (lf 46734143692867) (lf 46734143692867)) (lf 140202699612319) (lf 3440955)) (node (node (lf 10403094669) (lf 981901273039798336) (lf 10403094669) (lf 10403094669)) (node (lf 129206509478091) (lf 1130522264866586662) (lf 129206509478091) (lf 129206509478091)) (lf 13355938164705535475786) (lf 3473779)) (node (node (lf 88859811120682653817520134) (lf 8634031101774372962380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 123709085556881) (lf 1130525566756962392) (lf 123709085556881) (lf 123709085556881)) (lf 1728691) (lf 1117019159478976523))) (node (node (node (lf 109961364504713) (lf 125351036977192) (lf 109961364504713) (lf 109961364504713)) (node (lf 9076626847213796245654) (lf 1130488177992351752) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287955625001034) (lf 7969849217236121141290) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3178765)) (node (node (lf 117108257235091) (lf 7822338321638029361206) (lf 117108257235091) (lf 117108257235091)) (node (lf 125908377215173) (lf 1103496267982045206) (lf 125908377215173) (lf 125908377215173)) (lf 1859683) (lf 3342661)) (node (node (lf 4228112407) (lf 1117015860944044096) (lf 4228112407) (lf 4228112407)) (node (lf 44535388872717) (lf 1103486374122078256) (lf 44535388872717) (lf 44535388872717)) (lf 893029) (lf 3506557)) (node (node (lf 1400875) (lf 8634112166567665778764) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 999900281473581064) (lf 14698569875) (lf 14698569875)) (lf 2089207) (lf 7379517368183718068248)))) (node (node (node (node (lf 1335429) (lf 8412616101106624823320) (lf 1335429) (lf 1335429)) (node (lf 3288719399) (lf 9150621005030519259220) (lf 3288719399) (lf 3288719399)) (node (lf 14967054547) (lf 7453178242589612261398) (lf 14967054547) (lf 14967054547)) (lf 2056413)) (node (node (lf 1187979) (lf 981901273039798312) (lf 1187979) (lf 1187979)) (node (lf 8523341879) (lf 1103464381473275916) (lf 8523341879) (lf 8523341879)) (lf 6241820749) (lf 3326231)) (node (node (lf 48929945329673) (lf 8486511180285328752694) (lf 48929945329673) (lf 48929945329673)) (node (lf 48933703852041) (lf 1103473179177041956) (lf 48933703852041) (lf 48933703852041)) (lf 13134568224772871192612) (lf 3490139)) (node (node (lf 2885984291) (lf 8412670170690432434248) (lf 2885984291) (lf 2885984291)) (node (lf 7449747535) (lf 134704671424600) (lf 7449747535) (lf 7449747535)) (lf 9372022478413690945710) (lf 100064886784054))) (node (node (node (lf 4630683653) (lf 8634058094784834912280) (lf 4630683653) (lf 4630683653)) (node (lf 12819226791) (lf 9371981937213971415130) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865689) (lf 999900282681540634) (lf 66526426865689) (lf 66526426865689)) (lf 140204310388959)) (node (node (lf 5435957257) (lf 1117015860944044072) (lf 5435957257) (lf 5435957257)) (node (lf 5570601027) (lf 1130488178797658132) (lf 5570601027) (lf 5570601027)) (lf 12913153249393756454942) (lf 3244337)) (node (node (lf 14564139161) (lf 1026930672914726976) (lf 14564139161) (lf 14564139161)) (node (lf 13490495625) (lf 1130496976098770982) (lf 13490495625) (lf 13490495625)) (lf 1892581) (lf 3359079)) (node (node (lf 6778331173) (lf 8634103157169387765832) (lf 6778331173) (lf 6778331173)) (node (lf 53331750363153) (lf 1103503967650562116) (lf 53331750363153) (lf 53331750363153)) (lf 2007267) (lf 1035947767908483083))) (node (node (node (lf 40134925950981) (lf 981884780365135912) (lf 40134925950981) (lf 40134925950981)) (node (lf 1499191) (lf 9150639028225121796196) (lf 1499191) (lf 1499191)) (node (lf 16711884953) (lf 828759099599880230) (lf 16711884953) (lf 16711884953)) (lf 3260675)) (node (node (lf 10134659219) (lf 1008906378532094006) (lf 10134659219) (lf 10134659219)) (node (lf 55531042086981) (lf 1130493676490096662) (lf 55531042086981) (lf 55531042086981)) (lf 1843297) (lf 3244351)) (node (node (lf 1220749) (lf 1053958868151468096) (lf 1220749) (lf 1220749)) (node (lf 8634004080183119200394) (lf 138001058709546) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13355938164155175485482) (lf 3424633)) (node (node (lf 127005875364007) (lf 8412697194487219961932) (lf 127005875364007) (lf 127005875364007)) (node (lf 8265082710607389065360) (lf 828739306377019400) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2007253) (lf 83567179005976))) (node (node (node (lf 352267) (lf 139646432968744) (lf 352267) (lf 352267)) (node (lf 12416630936) (lf 1130494775062216712) (lf 12416630936) (lf 12416630936)) (node (lf 122610379350219) (lf 882806693846089776) (lf 122610379350219) (lf 122610379350219)) (lf 3326221)) (node (node (lf 14295408773) (lf 8633995060882726027318) (lf 14295408773) (lf 14295408773)) (node (lf 8412670172896167502018) (lf 1130525562327777302) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 6913024067) (lf 3244363)) (node (node (lf 1302679) (lf 1117018059967332416) (lf 1302679) (lf 1302679)) (node (lf 100344827939107644646129676) (lf 1130514568956166192) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 69826438324303) (lf 3408255)) (node (node (lf 1053937981793255562) (lf 9372062994310682837068) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51133264076821) (lf 6493992581253686394892) (lf 51133264076821) (lf 51133264076821)) (lf 2023607) (lf 8264961083723387158552)))) (node (node (node (node (lf 1335443) (lf 7822338305145354944536) (lf 1335443) (lf 1335443)) (node (lf 4228243499) (lf 9372062998708729348180) (lf 4228243499) (lf 4228243499)) (node (lf 2023641) (lf 7453250300183650320406) (lf 2023641) (lf 2023641)) (lf 2105533)) (node (node (lf 1302667) (lf 1053958868151468072) (lf 1302667) (lf 1302667)) (node (lf 105015575691422) (lf 1130494775330652172) (lf 105015575691422) (lf 105015575691422)) (lf 1810651) (lf 3326235)) (node (node (lf 119307280507029) (lf 8486529194683838267446) (lf 119307280507029) (lf 119307280507029)) (node (lf 1646789) (lf 1130500274499485732) (lf 1646789) (lf 1646789)) (lf 1099004218327990436) (lf 3293535)) (node (node (lf 12013838499) (lf 9371900862525073948744) (lf 12013838499) (lf 12013838499)) (node (lf 14027448523) (lf 138004682702958) (lf 14027448523) (lf 14027448523)) (lf 16040730801) (lf 125351036977159))) (node (node (node (lf 11074084997) (lf 8634085116382599184408) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 8486529217773582450784) (lf 1450033) (lf 1450033)) (node (lf 66526426767385) (lf 7231916400593078714404) (lf 66526426767385) (lf 66526426767385)) (lf 9445881521099733975230)) (node (node (lf 11879456909) (lf 1117018059967332392) (lf 11879456909) (lf 11879456909)) (node (lf 13624713411) (lf 1130496974890811412) (lf 13624713411) (lf 13624713411)) (lf 15101321435) (lf 3473717)) (node (node (lf 6107127827) (lf 954875276826345536) (lf 6107127827) (lf 6107127827)) (node (lf 14564270217) (lf 138001058676774) (lf 14564270217) (lf 14564270217)) (lf 1892553) (lf 3457387)) (node (node (lf 15302172834) (lf 9371981927318366765128) (lf 15302172834) (lf 15302172834)) (node (lf 12396644407632502259728) (lf 1130522267282505802) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2023651) (lf 1144034161448697946))) (node (node (node (lf 79790579942186610048679940) (lf 1053942375476805672) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 105015777091763) (lf 9372063008604333998182) (lf 105015777091763) (lf 105015777091763)) (node (lf 136903762026649) (lf 936849888703545382) (lf 136903762026649) (lf 136903762026649)) (lf 3547567)) (node (node (lf 10403111059) (lf 1116992771199598646) (lf 10403111059) (lf 10403111059)) (node (lf 97926681115943860034904068) (lf 1103478675795738646) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1585320401323098192) (lf 3408193)) (node (node (lf 1810573) (lf 1026940568519524416) (lf 1810573) (lf 1810573)) (node (lf 1679437) (lf 1130514568553513002) (lf 1679437) (lf 1679437)) (lf 1126030764498763978) (lf 3539321)) (node (node (lf 126456052433063) (lf 9371927886321861476428) (lf 126456052433063) (lf 126456052433063)) (node (lf 1745107) (lf 828753600028393480) (lf 1745107) (lf 1745107)) (lf 8121147447) (lf 981868287690604568))) (node (node (node (lf 1400971) (lf 1008916274136809512) (lf 1400971) (lf 1400971)) (node (lf 136351858475160) (lf 134702523547656) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610245001371) (lf 7969849220534656024624) (lf 122610245001371) (lf 122610245001371)) (lf 3260687)) (node (node (lf 10256524826167014998022) (lf 8265096208204882935862) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8412670172895966150788) (lf 1130494776270176282) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15369789603) (lf 3490125)) (node (node (lf 12819095707) (lf 1144040757645852736) (lf 12819095707) (lf 12819095707)) (node (lf 121509793849541) (lf 1130522265537675312) (lf 121509793849541) (lf 121509793849541)) (lf 16040943847) (lf 819738704393715736)) (node (node (lf 3288686629) (lf 9150566961834990714964) (lf 3288686629) (lf 3288686629)) (node (lf 12544200349672429731860) (lf 828755799320117260) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 206716307161176) (lf 9371765728147973521432))))))
set_option maxRecDepth 524288 in
private def p25497 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x351c57347098ed21c226d7c7690d9a0a1a6a4c0530c1a35240e58daf160137d658385c90b7a09cc6f9c60b0c1a37cc1478297130537ce305860d125a0a4c46e4df19bd6341e1558d070d9537be5d2839b175d34a603e860d03f607e400f80a51a51351e0be8d469bdb00a40158aa7029e2b126f5c297050d1dce3ba87731a291a1634287630cc937a6580854d1619379e061812100cd32ee65d8a6e9bcb182c6f1c23b054912d609e84b5162537861d280aa9bbf14b42cb4ddd847635d26edc60b04ea0a826ecc52b0b2d375e6d98cc89bab03f406a80d1156d2c6e2ef8dbe953b2c6c54e8aa09ba702ec0334d838c1e18346708b5e8cab014c10d80950cfa19543528d829b0b01fc119860d03fa064c6c24d838c16360c6a44dd1977632d45e04dc58ea21a926decadd157e29e46d5c11101f902c605a80b114c92c6e10482011635199e3a886669a9b014c0f28dbc953f35346c48dab153e1854307860b15b637140b88d9516a136ae306807100ea01dc57f8b3702fe36aa54fc0ad153d37166c48adb1b8a358c6e6821b0c160a8412b8d569b9f014407f4dcd8c1e18341cd8d9799c22d1a6abc0511b2d2a7e05a80b114ee355c54f4dc5819e03546e24dcb849e33e41434dc98eea1b2a6e3c0cb09ce06426e2cd6915fd370e05382a89b83183c3068ce09b7f093c689cd130bf92a760ff8a9c99bb00f466e4dbd8056017a6ddc7630ce132ae2d8861319561d226dccd2d0c65198633087730c6536de2138bc69b6b060c2138b6708d605b403c80531a8e194c04a80ad017202d45b08a79064e36d2329c07900a619ec33e86530caa1a6c35281cd001605026dacdb3024201a26d9c6190c2e00ec01e81649ab30e7c6ac4db18cfa02526d7c19303f936b60cc81cc9ab301ec307860d1ab136ae69482331b53007c0fe4da7846607f26d2c60f0c1a0e6c6d1cce116ed351e03e8d469b43017c00080fc9b3f366c04a4d999b3202526cec7510d21366e34887510cf9366633f8cdb01f9365e04a867d0caa1a440824d95996a16a26c9c07500ee2c026c8cb0102d22b726c7c7610d19363629f806a9ae301446b84d8b821e019a6a2c0951a8a198a6c4c179046e182c1524d878c1609841504d85842e014c30580950cfa195415086a504ae072a6c1c2570541357e6af86a09b031d843504d7f8ec61a6a6bec19d03f935ee0bc8d798c1608b41524d639ac62e7a32cc6590d01358e6b18d749aef02641234d758c1635ce0bc82a49ae303546b7c0951adb19f432a8d6b8d2203fa6b4c17f1a51358e3058d630541359e06b810c9ac7356c5b4822d170e07fc59a8201156608dc5a980a504ae098c57c8045037a007c69481571ac5359634987430d4d358e58a80d502d2014c5688cc9152a044401581e5016a358607e805f0d1a357e3b086629abb1d8c3424d5b8c1a353e03f8d4e9ab30df41ac4cd38102334a32cc1cb0cb21aa26abc1331aab00ec0334d538eee1cee3b4873a9aa31aa404a86590d01351e3078d469a9f08cc0fc41c5996a2f520dfc1bf002e07126a6c60b04c60a826a5c07d1a8d35260cc81ca9a8f037c0a34d458ec219e26a1c60f0c1a0e646a0cce1178534fe22884289a7b182c04c809b055134ee0cd81da9a7304d40364d378b8a16d401f80410a3d34d62ed8d0f0c6134ce00c8d31804606f2198c041066134be2f086311a5b1dcc33087658eca184a695c0c300cd34a63078d2780fa051a64ec5db193934962e385bd1a470c341d684289a430af430b861519720c341d684ec8547176c2fe42a1854602941504d1f8c1a182c11d85971a3b029c15246c98c8e161c31e42e98bae0ba4253840c8cbf197c3644cf999f21b2a68dc5d7089218220d2c1a5034e174232ec3ff0e1617fc32e875c9a1f1dcc3308d0e9a33021c1c74d178bba17ea68ac5db0c6533be67786ca9a271d54688c7690d75196e3ab865b0dc20aaa687c7530bf5343611f82aa9a17176c2ff4d09833e0092683c6610db934162f186329a07198436e82ac9a031b74362c7750d8933fe26d87090ed21c9267ec5d707be112c25480f3081d1af635e82ad0cb61b8267dc77319f31dd435c41a184a2184c0d086bc99ef12743134cf5838e096a3a6c74d0b6133ce30585e70c7933c638b87290da51c463ba871099df1dd43a94ced8192091a675c7590d7933a60d5823503ed339e11981f499cb178c14a825a99c706740fa44eb858613aa670c081074e0b0c1ae4cdf8be60c3266ec0c3025201a266dc7430d2514be18685290a5e174266cc51919af184c39781a18eb21daa0cfc19f0342174266ac5f3074e0c32669c3a906b9334609b8462999f032c09a833b00d13336251838a999716fc2e584289993030c663c13300cd33160618135066a01a2661c12d08c53306251838e997f174c2f38608997b0cdc03544eb81020e9c1aa44e589d613943134cbb951211ac5484cb381020afc6594cb987420c6c65bc2bd06190cc6063833100d532d60bd84e107461352659c37b073e0d52658c61305561d9c3b486de995f12441a18569195b11bc309871119571dd43b24ca9846a07e2653c1a303e932962fe851319471d54396c7690e5932862488571041a184c35887470ed9327e248834308e911c62468470993b17f4318875319371dd43b94c998bbe17fa1f2c3e307ca009264bc28f0509) (q (ReplayFast.packedGroup 6 0x153451d862d0daf35d457346a1869612be00681408533029404f860d032606640fe8adc84f717242de80fb1b2e09ec257828d04e6096436c829902f623847114299844605d40b380a5013e1e6c6a486a10d4a1d843a886b50dae0a643168b150b3a2c0c05a82448db30964111817502ce029c02781e503c637cc3cd8b0315fa34f470587950db22c026f9c25902f637cc470c60b1c4a2384258818911ad38a65ab8d3d164512be6cb8e291c5607942574e2b9c5202940bd8e1904f605d47158b069c5b15345ac4e2b8c1e18346708ba508d621aa13dc17b04f512be04c80a5048e2dc213dc0fb095e17242de8e2904e609ea54fc30d061e018a13dcb8b01f616f42e38429153e181c13d474b8ed21d2c2d84e29814a35d270ccd75175912be6cb80fb02ea17242de828d04b209cc257879b02f637cc70c4e23814a027c306828303f22d9a70cc60b0526218a6f9c1e3166634f46eac28316cd1e6e0bd8b12895f37cc12c8e19044605d405380a50c161834257879b0c5a376458a479b8c161e6c0ba8167009e185c307860d19c22c341cc834311f6388c04a8d570cfa002c3a886a50396074c6ea8521071a32e41c54e238c1a183c6708175014a02d405780b716062a6c5878e0d1bd2167c58a44af81f612b470c81670c1e16f4305860d0b8e01d406a846b0526061c0c487ff123a12bc6ab8429016e016467088ed06462eea6cbc0fb02ea029430785c90b7a183457f8d7502f609cc5a08b511c46365c713c28f1c31388e0bd8b51014a03ec6ba8b410b9216f4139817515fe029c04f860f0c1a388c59b81fd00460d745a3846b1c4b183c30588d5052e259a711c0a51aea2d040ba828315fd365e2358d969c43013c0f1802d00bd1ade33386b69a8b35140324e1f96d234f459a4dd582ea02940f28dd51605387610f821516e1386e05380a50c1618341cd8ddf17a936861138b689ac333845d246958c1618346ef466b809e19ac39086a90396002c0018d608cd7013c33586951b41350e1ce8d429c33183c30582931225385e7068a989c2b183c306839919c22bb2709cb7104b22b82708cd9d0d3935f603f8d7c8db3066436c8299050618b42ce8b148db3182c30686d70db21d4439086a50d02074c04a8521073a350c11785969c1f383c58a4d3d833a34f2707c28316d11bb63a886ec9c1b01ec704c60d03f1381e0228dff833a06f26f8cb5505062dc26b4c07f0d9934f63068b1f80fe07ea095c12b05012c6633386729577047c6a38d3d1ad22b5c6948dff0bfe17242de814b02922aec0888b231c0e062c58c8273153a382458f4b199af6098458f81e5163135a608f85ff1be206f46a385c90b7a007c0cd8d6904e5380e12182b09be301f4307801502ea051a69ec1b31bfd2ade11481fc8d9b18346f846cb8eee18663b486cc830714dc0e1411f8306186455b86cb0306047c58185ff1bfe07945828aff1a7a09945838ad31c1a2c4408a8e029c1b2c140c18e0e9beb1d5435dc7690d7609420c1c619156e04ac582411f8c322adc08f803d018a04a4033411f94de17fc0c18d7b023e043c6fa8e0d0b9216f41358e0f8c0e0a02706c5ff04ca2c126facd7b1bea08ac67641318e0e1b6c33b411f8c322adc2ff85c90b7a2c1c7018131023e09b2701c60b0c1a380a0c1ce0d0b7a182c2e3822d054a060c0c284289c1b186455b85ff1bfe185c2da85c90b7a171c0648e0904d62bfc6fa81e301ae047457e804901f2103428e81be9c1308ac1234dd5817e091a30cc5ff04ae37fc0728619021e2c140918133026e2b4c5378b1100a200ac69e8b071bea05bc6ea868d0ec2198c7048b031c1a0184705c0b71c15383618b8e0b8b4a2c3a704c0b500c20c5c18a8b0f161214c465c4d3d84c235ec69e4d879bf61b8230ccb051b0e18645374d879b0e0a0470381170c0e2c42703c60b0c1a212c4058e058526372a6c3c5ff1bfe182c3068b050c3229bc0f18aff1b0e09945838ad30222380e42582931015186607286190c2e0594700cdb31ba537c60d1823103f934fe3aa82a29a7b2bfc0f28b029a6f17f4695c6130eaa1da43b34ce58d7e1ab63a386ac953f16f42e38123026e10a22ffcdf30bfd28ce12889838d861b9c3af82a2925b344c12846cb94de00f4695465d87b610dc247865c8bff18342ff86cb11b91d5e54f8b3a8e271da438946cb925a178c6ff860d13060a1c36586cf0daa1dd43ac86e70d721b1c3bd824f04ba096c0db81e301f6071c3ab8a570c6634fc13e8b8b150234f469b80668eaf34146728539095a183c2de860d0b8e28cc2588757148d3396256860f0b7a18342e38a2d09621d5c52049838bc617f43aa87690d9a37aa496c60d0bfe182c4c145ff9bfe182c30682a11bee03ec2ff82870d961b543ba86e70d721d4c3bd892d1c02380c672824f036e150c52c4ce5850e1b3c3ac86c70d961dd435c8dff1be233940f0824e9c07182c3068a611a0a34fe305860d14c2183c51c85bd0b8e12b42588d3f149938062ef85fc925b182c150827717151d5e22784288bff182c306892d054237dc07d85bd0b8e380449585db055a1b8437287590dce1d5c3bd85ff1a2a10ac25684289c0318346ff82870d961dd435c824f036e150c4904d039a061b2a6ffc60d10e6182c46582931bfb0ab46d7cdaf0dbd37ee3ac87569bf31a0404a4df7960e) (ReplayFast.packedGroup 6 0x12d45b04e0d8c1618341cb8e0d1a8138f63058e1a9c630204307860d06ba0afc1ac822b055202ac05f8cc08d9b0a0c3664db78c1618347064baf809e2ebc20d80d501fe04545e94d259b6e2bc25d7c42715f111b60b5807508d92b5e1d183b117951b36307860d19c204fc307860b0d9a2b5c1cb839b196a2eea56bc6cd044e05ac09f8075009e025433e87510d222b5c6b48b7f884e2b7406a841b01fe04545b24ad78d9a04fc4658e31027e05ac1138075009e025433e87510d222b5c5a7c04f084e2b6c06a841b01fe04545a74ad780fe089c02780950cfa1d44348828d0c1a109c20d810303ca07ec33e87510d4a19e43b08663009e008c0c9819d039a072c29082591a4a2b5c1878bae8207013c7098b7f15c204540814e3b817a02aa718c07f027e01641148e2b875a387e06480aa9197089c03a816b166e109c46546cd827e382c307860b17861b341c98e1b996a2f2a366cb6900fe1b345a9828d0db205ac03a842708da2be270cc67d0ea21a9433c87610cc62da403f86cd16a60a3436c8059009e183470f822903c6065471081fd0396043c00f825704b2043457c4e0b8c1618341d88e0b1c1b08e46ef4e0b876205ac2ce8d93084e106c25e8b3716ca2d5456e811503ca09643354d938432088c59d4d79876205ac03a8427097a2cdc465c46d15b912f6305860d046a3762236c0d504b2355a09fc60f0c1a338409f846d016a2e0c05b85a5178d12d61148e0c88db12f409f8bd517820e6c2368bad0a4a2d9c2a684b51b122d4225ac4bd027e2f542928b6700ea04ec305860d16662e0c0f288cb096a1952599c0591af1149602c860b0a4708cc152446d827e11b46b48dd488db04fc6ea813f16a212f45ea839b00ea05ac027846908da32a45c181e500fe089c30681fb032606743ca8b330a4a148c1058caa995301fc306822903f12ebe01680628eaf1d5c59f42a981020aa2340c2bf017e0e3a154c39f019a02aa09fc60d0c1e338409f41c99ac62eba09fc46b097a350c0b6807517860aa409f8b5f03922e9411b822d165638620e4c46b0d4204fe25e8d4300ea05b41548213009e11ac1148b77016a025433d87630ca219e43b0866301421b345a381e5178608cc5d2862d0152364c09f857d0a4232e45d88325005e0c3403182b3062a00445df81c90842355c71d457d812a1a0439087450af92cae05a8ca88d430a0c5af42a988d62cac25e846b1786350c0b680751c160aa43504e0b815e38345544d93897a11ac5e18d4302da01d45dd80b71b26382c5af8283174a08dc1168e19968e2ddc0f286549c17185411485a89b2711ac5dd80b7097a2f0c6a1816d00ea364c3508b2b96be01643058283054a2e92350c04f0c1a01fc36681fd168e008c0c9819d044a2cac04a81e3005a19e43ca87610a421a826c9c46b177602dc02c860b05522d7c14182a51c610aa605184bd08d62f0c6a1816d00ea0164027860b0c1a1b340fe8b47003e064c0ce8225165602540f1802d0cf219f43b087510cc61a9402f81cb021e095c08682a91c7609645d24167809e183436681fd16a20674111816716652a8e05a80af1545023e04780949ad71d8438083ba995335ec5bb4a9b8c1a1c6e03f81f8897b12f438d823b15362eb238dca9b1c3112f62cd84bd0e3608ec718471b8c1a32a4040860f07560d6430b835d057e1c6c1c74ca9897a11ac6ee8ba495371834141827b16cd1c6e02c80870155196632c8094897b18341418e2f04f701fc6544167812a078c016808f8cfa199c031405982ea364c05a80af016e01645818a9b161e35642cf8e0a80b305e413d8d93016a02dc02c8283174e35a42d28df080b30294053827b1b2602dc34a8d6916d205e45ac817b16ce18b40bb8add01aa2d8471e808f02ce013c30785bd0c16171c21484bd06461c6c4d4875100b235aa6c9c27b014e0294307860d1b26338434a8e0a9b2705d413d8d691b26059c05380a5009e38f40bb817902f638d470d80950cf61d8c34d81411c56050406a8e3f85062b9a71ec27b1ad205e40bd8e31050638ba71dcaf708d62bb271ccaf907362bb271bcd690d2a38ca71ace35043e088434a8bae9c6b35a45ac86951b4138ce6c1839b16d1388e6d08e229c37029c052860f0c1a1a546a18e1b0dad3506307860d1a8138c6307860d175a33842358ba49c5f360c2358b669c57035456e4e2396b208845d74e178c5a12f270ac11101fd382e13d8d6902ea37ce55d8dc19bd22c521a5c54d0695368610f8da09b2f095c0ec4d758cce1c126a8c1ff16b1352633c80949a7b387410c8b5884f705dc13d4a9f8b3a2c0a36cc6d9044a089c5a046d996a6088c5d746d799c22f02350c663153d0a662a686a084f705ec13d817502ce029404f804f0c1a2b4c56d8af700ea0a6470a86d915ba07f4011819d15ae078c36b8af9044a34f43ca80af1c2d34f605385bd0b8e1484470c30d0f370ca421446d784f605d4569817b15ee027c053860d014a1b6456e81fd15b6067456b81e31c2a0a6403a8167009e182c2cb85210f361e5411186d68f2b35440e646d984f605ec57b8e1515b60a640ba8ad300ea059c05380a5009e182c306821d0db22be42cb85210f2a073435487210d0202543cdc0b5016e2b842cf8af08f2b07942ce8ae08db309ec0bd8af702ea2b4c052860f0c1618346e08aed08d6))) (q (ReplayFast.packedGroup 6 0x59c306827b16c1040e0b3800f027e183c305860d16f6040c15d8b871b122cec34a8d5b16aa153451d88ab03c62db419289a500ba20dc6ed8a390f7f260c1274103801e01d40278b7102d60aec5c38227012a19f433f87510e861a4438e81031ad21d5e1418b5482072dc45c3816b027e2cec0818e1717050aee00781670b362dea0b3c60f0c1a0aec1cb839302ce35046f28ce1174a0a0c70546958c1e18346d142bb8766003c30a82bb0b5115de0f287568207109c20d81028577379415d8363875e36da15dc36302d605a415d43638aee0ebc09f8075009e183c305860d06c62d0467084bd042e2e945ac80950cf614ac3b185970dea028404d820103fe2a9c592804501160d7c0f8834886c70a0c2bb8219075e12f41b1852b061e0c4c18682bd16b515de00784af875e12f46f8436380ea013c04a867d0ea21a9433c87610d6a198c59b8b5903ca018c00181cb051e091215cc6d91c86358a007c13f00b2183c305860d001e08ac15c839106c638dc34a8d43050607241cd84af019a02ac3df85770f7512be307860b178e2eec71884d486c70e441cb83931b6e350215cc2b906c605ac6bd8e4f11950d8e6bd82b9001e08ac6b4813f00ea01640278ae70d2a38d404a867d0ea21a44257836305062d92257cba70392033415484af01552d96307860b16d22d645b0862d019a1efc0554ae7896a0a0c487c3a1174d1b361d783a1179512d61d08b6085730ae40b581691af60aee465842715cd0ae66bd82bb001e08ac09f807500b2013c307860d1c6a025433e87510d220ae46db836303922eb46708e2b095f12bc5d243639ad23754141804f16fd0ae603a804f0576003c1158e35012a19ec3b186f51ad204fc307860b0c1a16741b18b590392338415c8ba486c70aec007822b1ad204fc09d80590c1e182c06480ab0f7e18b470742bb9af60aec1d688ca8577003c6b483af1c4604fc03a804f0c1e182c30680950cf61d8c37a86cd16b2072467083ad174a2eb415cc54d096a28ec1a482b905760d8a366c00f1ad20ebc7118075009e025433f87430e3a04fc3668e1705060eb45b348cb82d605b45d6400f9af6003a257c60f0c1a01fc71687ba801f003c25785a5174d12be007813f0c1e17242de860b0c1a12bc465859d19c2109c1398e3916ca373412c89130aee243a5b2c60f1c79232e307860d0b3a350c5ea839b0dad12be0b58075009e12bc2ce86d9012a19f43a88691169e12bc007859d0db2183c30584ad08da32d469244af82d601d4027800f1196167436c80950cfe1d0c38e84af050601645b28bc716ce033432a4b6582d604fc70b48cb801e183405180a907420a0c0fc8b60895f05ac03a804f0d9a0252007c8cb095e003c03a804f0b3a1b647294ab18ec61bd2257c4af11970e5c1c9859d1a8112be0b5800f00ea016402784af0b3a1b6404a867d0ea21a445d78b4f084e11b471f88cb0192195603f8229015518ae0408358895f0eb4007c13f00ea013c307860d02ce003c5d6816d19c22e942ce86d90392025433d87630d361bd425784b482cf183c306839507261b5a007c167027e0164307860b0b3a1b640078b5116a618b43df8283166e08a470f400f8c1a183c670807502d6013c04a862b062e003c141867f0e861c7433d87630dea05ac09f807517823862007c30f00ea05ac02780950cfe1d0c38e867d0ea21a9409f860f0c160acc007830d0a420a0c0e9879508da386414b805d03c6385c41c8e29179e049c57b462b8caa0a0c306860f19c219fc3a1871d0cf61d8c37a816b027e01d43058e19156218b425c89a909b232a46c18b65068a0c741b08b5a82cf04fc03a804f0c1e182c30680a301520e440b38bad02da33841d78ba50db2072404a867b0ec61bd425a82b9057638245ac854d14760d241b1c62b0ae20d8c65544b586960d145ac8365096a2a9a5e0c3b30c2e183c3058ab10c5a12e41da834513be360c25a838a95632f045b38345096a0d945584167809e04fc1d7839100ea05ac36c80950d9a19fc3a1871d1a8a059c18b816b072211b470b8af708422f3a6a2c16b07222d4470b8b5282cf1954306860f19c219fc3a1871d0cf61d8c37a81670d9b0a0c70c416782d60e4405480a3027e01d470b816717820d2c5b346558cf61d8c34d816b095f04fc03a84ae827f04fc3668655016a02dc7288d7b1c89195632a8d891c9119566a2860f027e182c2568e591cae396c65a80750c1e18345a58b7b1a4a0794670816917760e6c32a8d8516c1396e6a2813f0d9a393a72bce590ae61b34307860d1cae37be6708dee9cb31b340e48de51c9139562cd81c89c9304fc3668e511a8b39243668d451b6e07241cb8e591b122dc410d8e549cb335141158d7b0d9a39246a28db703920e5c71a8e549a8b0ecc36686151a8a07241cb8e571af616a272bc6d91cab04fc3668075009e394e213841b15ce2eac06a8169022a35ba6a2ce490c1618346a282131bb13516366859d0c1e18346f28d4519c20e4c5d24de580b237926a2c13f0d9a01d40278b4116e20794213841b15ce2eac0b48115062e3512728c60f0c1632d45d34e4f8c1e182c65a8d7b174d3936307860d1c9702041ae4e49875a04fa721c21b044a2cea366c13f0d9a02d405780b71c8a0a0c7214e47845602aa722c60f0c1632d45bd4e438c1e182c65a8e419556) (q (ReplayFast.packedGroup 6 0x2d403f800f009e183404a86790cfa19fc3b087510e86198c352871d00062b4c12c81930395000e0f280b500fe003c3068427162618b4001801f03f5000e03f800f009e000c710805f15fa009c017819d004a0af45844003801e01642138b13009e043c08682570842072c25d8b11000610ec031466b9c2a2b422bbce15157d12f62bb8af8896b2ddc5aa854d170d071630680a903fa07121aecd95027d0aa61d78db7075e059c1ae8d47096a08d4154816f15c22b740a5820115310aa60b383af06ba01f46a380590576183c0a380d9096a08d40678d93009e12f43358b3715b62af45a38077022203fc34686930ec21d0c331867f05520252335c3af0c1e182c02c84bd09aa059c1ae807d1a8e0aec0a384b5046a033c0108015003e364c295866b061a15140a581c1153919ae5bb8e1315c201e41868d5707a60e4c5bd42a982ce183c3058393196a0aa225ec3af06ba01f46a380590c1e051c010852b0b7a171c47044b58c1618346ec435d801e12f458081f115750d665a38aed1592079412c81110cd50aee0a58aa28573387469e8b5485530ae45a58af1159a2dec0888d4c82cf003c55d860f0c1a167415481c902ce15346b041678552059c1148b588553167402c86170c1e183425a867b1ad208ac15d82a90a4a0ecc040835906ba1a04723467b8c1e1834670859d0db212d40078abb00b2013c307867b00fa351c0a382bb0042033c06c82290dea1a6c41b854d168e2bb45648199083609640158111177e040434686930ec21d0c34186a701da074c1fc85210f2a2ec241bcd4716be2b740b786cc8d37013c57c8ad116d22d4c0b78259005604440cc841b0d362f4c34686930ec21d0c34186a701da074c1fc852117721e5618f830c8deb08a40078abb027e12bc36681f11b051b36307807d00b2051c06c80cf1a8e003c55d804f00f20e6c2a68b37157e2b74088825901fa1a4c3a1867f012a02bc0a58aa0895f003c09f860f00fa01640a380d9019e351c0278b6917aa1a6c03b8d430d261d0c33f84af012919ee6548524895f02bc2574525801e37ca25ac00f1576183c30685250cf635a436684b50a9a33841d08bba8553003c55d8059161e2c541548de88cf7003c292867b027e02a4051859d00b2183c30686d90dea351c0a3801f019e03640fe8ce1038a0e8415c46f587422c3a33dc0a90146003c55d80590c1e18341d18ad707522c3c5dd81470a9a007c0fe8b608a4b02a4051859d00b2183c292867b0daf051c00f86b58a62076a292c00f075a04fc2ce86d9016e02a405180590c1e183433d8d47028e007c06780d903fa33840e2c391001e2aec02781c500ee025433e87510d221a6c2a68b4715da1494564469b809e2be4568852516a507161c880a90146013c02a81c5166e2b7403c8259012a366c6de467b8152028c0078abb0c1e183458a8ce103f237a2329c16f15f22bb42bbc54d15b9149612c8daa895f052c559434b84462cda15dc07d1c3d0ae600780af016e2aac0a58b0e82cf003c02c860f0c1a2c1c5ac807d02cd071600780590c1e18345868b5f02cf36a40a3413f82de05cc57b8d471625040e04a8d6b0cf1003e307860d027e003c05a80b7020607145518b7b1ab22cac6ee8d631ab62d542a68167115507166bd810282cf016c19289a4820704fc00780b5015e02dc0b381030c1e182c0e28e4516e22e1c5c1862d115e003c09f860f0c16016c19289a8838b003c05a80af016e16940814167801e02d40b3859f095d059e00780b7015e02d4081cb7b174e0a0c720400f827e003c08181c502ce358c6c482b91b9a356c71981e50cf5059e2cd800f02ce040c0e282bb0c1a0e4409f860f16f636dc5a581e50ca50aee2b9828d1caa14920e2c1c50506040c15d860f0c1a37ba14cce271c490716081860f0c160a646a1834b038a0e6c65a860f0c1a1b5a0e2c60f0c1607121a5c10302ce183c3068bcb073633845dd42b99b4a2e1a14cc10305322d646c183991c162d9a14cc3910979040e007813f02060a641a58d89057215dc33dc60f0c1a194e0f888aa8573003c14c834b1b120ae46b18103027e01d409d804f0c1e182c3068d5b166e079445788ab0aea360c6da8d910ca60252292c52516c10d2e6f282998206059c007813f00ea013c307860d106e0d2c6b48d3d012a19ec3b1869b0dea1ad43ca82830392338414c8ba48f2b0d2c6b4816716c22d6435a8b69106e01d40278103001e34f404a867f0e861c7409f860f0c1632d470b8dd48d6b059c1a5860b0c1a08e43ca82830d6a2e9a3cac2391ad2182c3068b610d6b0e946ef434b82ce20dc081813f00ea013c307860d05761b6404a867b0cfa1d8c3a886f50d4a1ad41418ba71682072467081e5174a36b41a58521056a32e45d046b582ce20dc03a804f05761b6404a867f0e861c7433d87630dea19e43b08663020604fc307860d0d6a2e9c4878b4116b2338454d81e5174a026c3ca8cb9174200bc15a8063068a0c3c18a835f17560f5c20d84d7096e2eb23cac07f0c1a14843ca46b582ce20dc03a804f05761b6404a867f0e861c7433e87510d2204fc35a8b53169e232a35ac167106e01d402782bb0db2025433c87610d6a040c09f860f0c160794457829304891e563ca8193832607ea465ce1716a120de0b58e5111950aee15d859b02ce0a0c5d342bb8b36) (ReplayFast.packedGroup 6 0x141c01241c98d7e07163a386b082cf02d46a6414782ee04840b3413f807602ec6c5411f89aa0f9c24440fd8b02191c3204027807a009a067cd7b001d01663b08698801f03f45c8800f01fa2e2a007c0591a8e03f40ba813b0b9216f413685ff001e35a4307807d028e007c0ec82390971003e02c813b0b9216f46a380fd04da17fc00780cf0c1e01f40ba8147002a052c30b860b0b8e072414c838b196a07f207ec00f00b201f43078175028e005466480cf8296000c53e8a65000608046948a78801f003c115805900fa183c0ba86d6801f016403e860f02ea051c00f800f0c1a2ada007c60f00b201f40ba8147002a03246a385c90b7a09cc001800f019e11b454240cf8c1e01f40ba8147019e0054064814b027617fc6a381c5097a01ac033810f039204fc19e811f0c2e0e2c2578b5f17862bb45dd8aa900ee05bc07e83970166367a09fc60f00fa051c067813b0bfe351c30b822f0b3e02ac1c58391076204fc14c8b5f15da2eec554807705510a661b182988393072457244bd80062a020e2c0c9198e0a64001861714ee2a245368a7904b20d0c2a681c5152a167c1c544b996ae15345cf44af853212f41a181c504b22cdc2a68b5286c70d0c0e241c984b22cfa0e2c1c911a1047e028805315b5016602c8d69038a0d8c08f41c5838a2e2c0e280031bae2a12236c06702662e2a1a5c17704ca04320e2c283038907ee0cd81f9847214b40ed41c580b235a42368b5681ff05dc05540b18336070a04ac0950cfe1d0c38e84b680b3016407f8b051606000c537834b01622bf40ff8b0080b303fc02c8b8b00062a141a580b116e235445924059838a03fc30a860f0c16365402c41c98c160a4c47d40598006016454486a101622e4202cc1c501fe000c29184af039201645488b9b0163030c03f860d026607ec03340598736364c0b585c90b7a11ac31681f9053209cc0bb812300b201d400180b1017a06440ab84d714d212e4069872302821b6c34f40b18c1e182c3de8a9b0162026c04a81910cfe135c3a1871d097107266ea85c90b7a11ac14c81c902ee09ca257cb830eae11ac25781f88a47364c0b580030b9216f454a8b8716a62f5406180531a8611ac0fc829902660d2c12b8273166a05dc0ca81e10322072c26b86a90e421c7c25b44af80fe000c3068a7d018604cc25781fb802e07ea257c00300ce29f20e4c4af017a01ec0e280ff047a02ac141800314f20e840e444b5874616a20e2c60d04f60712257c0ff0506000c53c8b5516ce11ac0fc834b1539071635081c50506183c3058cb516ce11ac0fc846d8006375c53c435d884e09ca1acc67f0129071607f81c503920a0c6c98b5516c202e41c98d7883930724141803b16ce11ac0fc81331ba5072630b838b050607221a5c03f199107e62e485bd04d60a620e4c60f0b9216f43058b5515422d9c5b0846b06ca277c54e8297007e332413588f0838b000c1418a7881ff183407f809f014a07140e481f9023d07f66678428839308fc54f41c581fe07140bb85c90b7a09cc0018a85171604cc13b41c581fe05ec2e485bd06b209cc2ce80ff014a027c30681c903fa0d2c001860f0c1629dc5368a9519762a4412c81c483930a0c5b48b3715ba09640e4435982ee03fe65480fe8697031400b832d00d50aee1d080aa85730e8c05542a98166355a07fc0030b3a047c07f8283150a2e2c06281331b66019a07fc59d023e17242de80ff04e6003c307860b16b22d7c59b8add16d209641cd81c908da32d4307860b075a13540018a7916c202cc550818d1c010726307860b16ce38bc0e2c62d122503fe07f859d023e01640e2411f9b82047a0e2c00305062a120b3c10d002a379a07fc00314f201666d98de6804f046c033400f801e087c10e8b40801f0d2c5ac40038c1a183c670800300b2183c306816700fa051c00f8da70c1e059c03e8059028e005400f8027001e2aec07f84b5029606f454e41938e861a220b3c00300b2182c291800300b2182c6f1852481ff377400140279666000e307860d0006358400780031bee2c1c307807d00b2051c06c8ac50222033c00f816705762aec03c8027168235a45ac82b90a9a072411c819301fe05c45d683b11b6d03fe02780ff0129064e1c88db681ff013c33e87510d22365c07e402780f2003c0018df7160e183c03e8059028e0364562811102ce0aec6f68b711a9a19943b18671004e05c45d68e5102962a9c1b28084804f059c0018b71001e37dc583860f00fa01640a380d9158a044415d8d4d0cc61d8434680cf009e03fa001c60f0c1a33840078abb0552000c6b485251a8e194c15480031ad21494307807d00b2051c06c80cf02ce0aec6a38da1009e182c0138aed15922d7c0888077032602541c88e0d1a8637420c9c04f1ad9009e15480031ad21494307807d00b2051c06c80cf02ce0aec6a38da1009e182c03c8027012a0e641cd83931c362f52013c00f157635a425e804f0cfa1d4434880270a9a15da013c67d0ea21a44027866a80070aa40b3800f0c1e182c30a835d02ce0aa436c80030c1e01f402c814701b20aec6a3802706b21a52013c2a90db2059c001807d1a8e0aec3078059028e007c06780d9038a34a4307807d00b2051c06c80cf0042351c366869b095d000e0078b150a4a2c0c5868aff00f20e6c001816f027e109c569400383ca)))) (q (q (ReplayFast.packedGroup 6 0x2e6e0bc80aa972303240bd80aa971732241898c90970f08a430b40678186019a5c1c2ad16ff1b7c5bdcd11049d1dce3b9875296ef328c2fe4b7189e6145a562cac504fd2db66958c98958b17a40bc8191089e19341a4c2770a490d160148365010908862358344827b012407c40058736153411080b306ca021433786d7068e0d24002813d15892da66dd808496cf1b2433c4b65816e0e4c5aa4749806e1d225b0c07f046602aa5afc68701d92d6e0af8aa08d0b0c541fc868500c12d66116829e8d0b1a140764b5781c2349a5aac0511add2d4e324857696830e9c5a04b5182fe08cc14f4b4f888a113417c4b4b99d61b8259ac4f10a251f3e250840c8f870f84206447588ea1f3c03a807300ee0a2c36881c5166a083c0dd87c2968f08d430b4b3b8ba62cea5a0c2c306190c06373873c85ef0bdc00c83009677192c3134b37808e0e0415f82f8966b11d43e7856f0f852cce35486788f87150c3e147d189360f84207447595ba1d5423a82a30fa12cae384872d0a2216bc1fe4b2587be11142074b1987c2104a144c29305112c563068b048aa715ac3b286950aa52c4e2fb826c96230f7c2084b0f852a0972586c66b0d3e1552584c3df081d2b7630c8adc960f0bc428f4b058c9e189a38ac715160737ec2fe4b0189f614b257fc49d06a6120a57ec5f7020e112c2144af98952103257bc2eb071d2bc63aa85fa88eb191c23a4aed81ee104a573c4ff09fa0092572c3e109052b861f3848495bb01d403b828a95b715dc2c585890f651f362c580aa8f6f361c15647b3831e062405547ad8bde15923c6c69f0cd511d63c684750ade1f0a23acadb0f661e34308807500f201dc2b8856b05161eb43e686d309f61604358852d08ea0d4c3db4adb8f1a17bc2b8856f0ad61eb43e187cd05e213ec2c0851f0b3e158411986168f1b01d4039807705161b440e2820f03661e3256bc4cb0ac92b4e2c0859e95a334ac2fd4acd8e2a37ec2fd4ac989e6155223ac3db08e917fe2f785fe958b01e41cd86da957f01ec71d4abd893a122255dc62b1c960afc66042b982f6032c15c4ab79b1e19ba559c5010a5913262648aab87ce120a554c04119792a9e1f38499097e120a551c15b02b213a2550c15d0c4d196603a8053044605ac32c4a9f82ee064219dc33b00dd07f628481fc953b19343134a9b898613b2162c2c7058a174233fc4a3070d12ee33f84ba8b4f057c0ae85a695330e841864a9587be1032548c5890aed2a3e1ed846e95130cac0344a8583920832540c4e1032129f62f786490986159253cc02906260dbc53bc06114e72c640424a6f862e0184336868d077d29b60ae85a30c4d29a668082aa94cb163c2bb49838b02157a487c48d0cad232e06488ca91e3061414f48e1894e189a465c22d048d169e2d38626915714042b142e9888e0f7c1744837892e184a3dec4fb0ac51dd66ae80ec8ee301640a0476f849e1db667c82848ed70dbc0424335866a01b23b4cd8f0e711d9e01181c28ec7093c68886df05551d866b281d28023373c66d80108eb30e841eb475782c605842d047518a8606fa3a7c2bd05f11d3601182fa8e930fe407647479b9e38440a047418e820a7a3a2c639054116862d086268e87199c03144e989d2189a38ec0b5062e1c72033c03f00cd1d0611d85768e7f17bc2bb473982d203546e747378daa184a398c2bd063e0bf2397c71108dd0306060838501151ca628e8727857a0bf2391c6130e431b54156471f82da1b6a38ec39707751c5e3228cbe8e1f19242f784c30aed1c2e6c78dce8253030c094803d00cd1c1e33c86c909b51bfe06583d68dfb1a9433c46fb8cae33ac12746f58d4e336c08246f38d72093a378c5f704e509c62fb826a84d309a42e182708ddf33542144063809e018a02fc04f00bd0186027806080cb013c03241cb80a6072a0a0c07502810d1e03c8346839f014c0e741d380a6074a0e6c0530399074602981d0820b0144082410180a204021a2c07906890d2603c8348810b01cc04240fd8c1603f21a5c12306951bae3ac874c8d8f1d6436346e78eb21cba338c7690ce11b963b486fa8d5f1da435746878ea21a1a36dc7611a911b663b087408daf1d8437946d58dce1b92366c6e70da91b0e37386c28d671b9c35946c98e521c9a358c7290e2d1aa6394870a8d4b1ca437f46a18e521bc234fc7470e7d1a6e3a386fc8d331d1c39846538eea194a34ac7750e711a4e3ba87368d231b6c391468d8db61c1a344c6db0ddd1a0639087448cff1d0c38e467d8e861c3a328c7630ca119ee3b186ea8c271dc430946798ede184a338c7670c2519ae3b686128caf1dac30945b18e9e16c2329c7490b61004632b80108ca31944008464381763552320c5e91a3518fe30586c88c7b01fc674463b80fe339a30bc07f19c50d560408354811701ec045435781020d5a1adc08106b51586306856083eb01fc0fa41f780fe07da304c07f194d17fe30586428b3f182c31e45778c1618ea2b2c60b0c7d103e2eb840e890b183c24245638c1a1592243c60f090d122630784888907183c241451f8baa147a20ac5d7082910462eb8410881b175c20644138bae104a2afc60d0ac514b6306855e8a4b174c30440cf8682033a291c041198912e60018a8e895f000c544446d800629ca1b1c00314d10aa601d8de6853305dc08c8d6683fb) (q (ReplayFast.packedGroup 6 0x15d42a740cd819a091a4f5c56f0ae227aa74ac2471d190b2e16582bf1c313a4e28f854505f13a46671825287ff0ffc6744e8f8ad2159c4f64e8d873e0eac2d44e8b8ada360a586c56916191dee16183a706ad1c86390877a9d1323f414a8a009d0f335c2894e85894e0dec1cf840d07c60f847254e7b8c1639ea741c08107ca103420782bf01e20092740ce7f135610fc41d4e7f887210f440b4e7d9c960f141c74e7b8bde1742576c0211c950bce25382f315d91eb632387ac9cf30a3c72d4e778c8a392273ac2951cb539ce0bf82a48dc71b8c1584e718042006407c4e6f81d2094254ec5d315392b262b38ac89cdb178c14a86309cd7061c0554de589ea17746f2455789ea17842ab4e6985260a8c67782849cb315cc71d47799cb21de2733c42f086626ba732ccfb0c61398e66486009607176c581873c961b13d45864d559bba1d5238ac3db1aaa176c38a4e6187d6174272fcb4b0561040e05c810297172e2c5f64e5d8032070a72bc0a5032133e61458cf9049d155e72b85568ee71dcc2fd455789ea15d42ab4df59bea326272dc7b7193139666fd82a29caf1bac39e4e5582ea02aa69fc6711a7d394e216842f13713946216842f138135a66b484049c9f068c11881f69c93179c2b24e458bb62b42721cd2b0c01390613c8b969b4b02dc6d246f987361be2697c43d1a5d34961f38d248d3b034c34e469b893a1a6a6bcc5d71af11dae059876a973f08b45cf4a79816629e20e0c04d0381369e09a8da69a37128c68d4b718ace2dc2133c5ef04cd362e14a8d0488fb060423e4d3d8c9a34f26bdc6471af518f601d8d8a8ab7156c31e4cf38c8a33ca304c2310c1138fe2238a94841f06ec1074e3d897e11342764e3b851a365a71cc1b50ade2cd271bc22b03bd38d600f80150385357e0cd81dc843b357c02f419983320872719c4cb15c138c616b82d510f111f6071847c8397065411181ca838314740ce81c09c5f213402e88cc9c5b1264715c3e1090938a628280249a1f176c6874e278a56368a240c0e30902349a6d3c0c31b4d389628383510a59388e0208e21866e01a2288c56d0a21360e2ee84f11b0617f26f2cde50bf9387e22882809c3b12a42094e1b891e0f6c1fe4e138eaa123c1ed8e129a1f343c3174b6781ca2c9226fcb6709bd38560688b691c2938660de851e9c2f191c2bb4e158d1e373a709c70907f91dd63ba868e9c23191c31346e38d921b8a707c15d0b4138360688dce855f0abc6c386009c171f4417c4e09826e0a02700c49d071537e61498de68d3b00c407646878d0e1a723adc5cb08251a5e3ad86008d2312dc34886969bef1b541554df3832a072a6f8c1f1192d000605a81e5042e1b6c5aa86630002017a6f7c56f037609546f6cce30a3137a60f78c969bcf1dcc15144af87be1f3a067c0cf095d379632987529bc713cc2b385129bbf13c42884ddd9a2209526edc4a7161137662ed862e9baf0d4c2964d15852634526b8c1691ae137560db824e9ba737d43004dd1837615bc28c4dcd892613726e0c295190935062b78d409b7b124c1fe4db799c6093a616c67b05b11bd637a81d2982b2fbc6168111182936d614a8d051b670aac6d6c6d50ef536ae24f86269b5307940f18c3c9b4f0cfc03741cd832a08940e64af995f203e26d2c3b90e871d0c382433580820cd26d1c3af061936863238a909b3f0afc1aa4d9b81a605026cbc5f10b3d11f623e8d268df30d1c2bc86810df1365602881711bf1364e1f482cb0ba1364623f84ea843b08740e94d8b817601aa697c7b70c0114ce1d5855905960d5a133c4c30e1e29f4324860b088a2c9469784ed0532099c1ef85d7081a32e429985d099e314042d68ab30ac20d040f7846f19e20a126c4c66b0d3e153a6c2c6950d71006e0ed801b0155360e3aa872d0a2135ee2c385ed0aed0dd62b883749af30f7c6b7c5f70ba135862b68d609adb00f4036440185aa35a420085af0a2e35ae67182509ad31c3436182529acb13cc2884d25820e17dc6928d6287ff16b41ff4d6387ce2d042414d6185a614426acc17916c12d1e27d87bd168e14b234dc35307190de6335869b06f1355624684b108dd354614a82ac88b7116c3e848ab810201fc4554d4d98a631742a68c64995713d46554d49851a18fe2f6863e9a8f0a342cf4d4589260a5c5d74d4384122ffa6a0c1b50a3134f62278bc2998b128c6624d2f87be130c2f784289a37020403f87bd00f600740098d1a8f5715c43d54d298ae618c2692c455085132f624c8cbc9a370e341c583c905f933a612886c30ebe17ea673c51319c71a6435f4b2589422c9266ac2971939333e0d986fa99932dec3aa4cc7836606ec3c54cc5810201ec1e6838a997f13cc2894cbd810201f426084868f57020403f856b0ade1eaa654c08100fa126c65443ff87fe32ee1288cb58d861c32654c3e10911329e22b8ca38c962f0a368c69f0da12f5633586990a211ebe009801b03851e363c685508f571ebc3de87aa97a7020403f898284bb097432fc65f0ebd2f3e040807d17970f9c2444bc7813e028414f4bc38bd21492599cb3307f92f062c085a8977f08c40d181da9777011c0454bb99136222c169887a976315ac2ba8d2e975f15ac0f88bad8eca2eae6e48284974f06a40d585d08f2b0af43ca4ba586ae392c24e8ae0974317843184b9f8192) (ReplayFast.packedGroup 6 0x3eb44c0896f12fa252c75b84950ad234b27d6cfad05450de61da83789f5f124c24a89d29f5b1d5430c828a9f57079c0f08bde9a5f0a4c6974fa98156050c0bd84848cbb233445188c7115e1fac07485dd0cb93e8642b84b110b13e5625483e5004a03c42074c4d989a21da6e0c9c71b8225ba793cfa11f2a3c9a7d3cea307d20c327d2c635174228d42588a489f4727141688a1e9e4b398c4fb4f17820e09a2483cf25120d24d649a893b12b210b44b749359e2e10cc21789349f43271450f842d14a13e56219842f136524f64c2893d0866256a709c2931a69244e30c87091226386c64b89089227325c4894dc199fe3e5266acfa11a161d543848e1b19aa23524bfc98512fe256c4b38e131a2d3216149828498f7315c6d48be48cb3370432c4c4d992e218a61bc04b01f119665f78c8518c630dc63d8c4d016a36a40ca86589f4333544694cff92ca12c44b7491b922223e448388eb19fe246a7cfc0db01ba17427cec09d014e064257bc4ab15ed3e6e035818b00d939ae0c58e6a9f33127c2414f97849e0a4c3b64f95929625944ac8cff12753e4e2178e629f23093c361875f0bfa0a8c2ee897e960b12945824ecf851e1d8a6eccf8313be1de63bc8dd893bf277c76743f58bb62ddc1fa8d3e99cf06ec673434d999a2aec1a68cd29f1f0a5464e4f8d929e10cc4994f8b92b6380c4514ded9bda093a7c4c4ed098a1eca2a7c4f30a9d3e1e49485fa9bef090c6fb42a7845a0a9a6c1c2cd1b053e162618d7a996b32d470d4a9b8c922a6a59dc4a516753d467a882109cdb0a543908e6c9f073e0c247849113a13e0e4ff849713b93e0616a8d4095b70b5c16a8988879f192456d43c3879e0f0c0554661895a19827bfc4a9081d3df627a85509217123c4854f7b892227927bcc0e503413dde6db85129c5317cc2e885038a0638a27bac56f0d413296279856719491dce2ed87728d2f1a5c2894f738926225a5b8c2cd1b6e2dc27b8c44716111bae2f186ea8d5f1abc36f4f6f81720eea7b6c6470ac93dae323859e8d2f1a6434b4f698c8e365a1fdc3fb07ea0fdc748472f8e5e1caa7b3c0e51ec53ace7598a0a9ecb124c2468a008633017418c8d409ec711245844ca18366090c6504f6199fa21127afc4a91dc60b346e84f5d8376090c1064f5b81e6117c2074f5989e615427abc1b71e913d5613a85249ea717846dc4f518d661cd27a7c493091a27ea7a6c493091a264a65fcce3197d3d2e0dd8f499b6e32fa5a5c2ad0e672d2c12846a183761bea18cc7330d420c627a3c0c300dd3bf62f38efc9e8b123475a49eb8ad627aa7a1c429075a1352021c04301f1101607484049e8310ec4ce4f3f8ae612b474f4f3d87d239ea79dcea90c2518ae1d4862a9e730d0416683869e6f14dc50b4cff85a20ed42168cff1c35327e023816489bf0ed426f44738686327c23985af095a153c2b98e9e9a63013469882f89e6b0ea41ab4f338366398a4edc9db1c890ffe21b83fe9e6312b42b249d59e5a34fa4e3c9d5138d27e62b8856b139d272605e808a8de3041c37849c79392125424689c69393272424889f89e5f16b459949db8ad6276a796c56b0ae22792794cf291e1d3cae2178433086e2052794c431086a26c2793ca0b0872267a792c91b085a23aa791c5df04b53c865268bb114913c7e249848f144d3c5e78b89509e3b06cc44c4f1b84860aaa78cca2707b6282278bc43912613c5647f843311c93c4e2498f11891e2572787c841103610b44164f0d891a2ec2785c48d13fd24a62ed85df0bba24a270cc023003213f470c4f09895203cc0c58bbb02c93c1e1d483ab1d3d3c1604b809f03213c0e03e807b02c93c0603c8b649dff059405e81909cfb39f41c64efd8c8a0d2277dc5d51c213be63618ef7892a184a37ec2f1057e0d5a1bac6fd06e927d62b5857113e93bd61da83749de710f421c8cfd1039137e21d84de9de315ac2b889f293b715c44ed4db39b6618c2777c4a91dc70f7c7714eed8366093a74fc6451d3d35566aa86009dd7125424689da9dd310ac0728b089dcf338c59a4ee5892a12344eb4ee388921032770cee1092212344f34ee1944e12544ee4edf8bea14142e84edd9dba250c248895c9dbb123424a89409daf27842488a2084a733ac37382531dae145a76dc1b311713b660d988b09d233a445b84ed7859a03942094ce799ce095222ec45d081d3b5624d83e1009a01242094ed393fa12444e64ed1940638e444c4d538aea3a5c6a98ba09d9f280424889d291fb23f424688fe9d9b06cc1064ecb837632ea32dc65b0bf93b1e2b58ec69d93177469b4b778ace2ddc6b24ec79d2e354c75b4ec58ade19c2761c3d11a3312ac68c4ec1891e125c4eb4cd799ae359275fc7771d6d3ac61cf8eb093bf123c24b89de9d7b013417e4ebb894a13b2581cb031d2d3ae62ee8ad09d6f15d42f0862e9d6b0f6c5994ca5836a32924eac48f092e124c4ea4eb3891e124c51443ff81d20ffa758c3cd0c553abe21789149d43128c7504ead9b6e2cd265dc1b31135101665d84049d5717943294d0d851a3432754c6d51c053a9e6648c9887f717ec3aa872d1a222dc41fd82549d4b0f9c751c5f7020e10a2750c3cd09d93a7e2f385769b1315cc6c44e9b85963a6a74ec5dd0bf93a6e74a83569d3306ec12742cb804600641654e958152027474a4e9789ea))) (q (q (ReplayFast.packedGroup 6 0xd526a2cfa313ed155e1a185569a5b3bc42588db90bc22ebc52e4d1f836622da65accb5049d01161648354801f003c02284a907be055c20949958b3216744ca86271d1a3932638cf15087231c2022c0450baa18f40c6815d1dfd33fe151875f0daa332e15581ff1cd1325611b81da808b01141f3849f0c1e14dc5a08483099213347db4c7b8476165a628c3ad061930966968fad03e22602536c27304f1105e20b8e62808b29b40224b0f9f2233fa4e4c4ab1a8924be2f18b0e8cb30a3c49740458cb201144e44c1b9e4e306a32ccda90cb22d94536c4ab14d92d9649a89c71b8231ec2ed81b315a215c44334aa183662cda32cc15f0cb229b60078d1f0a6e35ca32cc00f0a3e057c2e285d514da003c29b8d1f1542147c27f8da902be17142ea8da31c1e16a430f865902f23144152465986b62c7c2df85cd0b9618f40ab814b16ca10ac62881db184a332c1868f9d0de2048c32c4c2582f632547a181230526309232cc659026e3e8414a8c2496cb2c7c1498c251c122d926d4c00f1542347c29b8f27183612ac6b9ca991a8b2d041c34c1b9d6627d47218c1a9543347c00785d509f6147c0228b471a8a12ac5504d5f8ebe1b546504aa18c1a381c2b0859915412dfe5bf8f1a9a8b022c04e83549a3f003c70c4b038ad62c0a67fccff13023b1c4be423d8542357c11e8fa88287050c2424cd58dbe328614982ac98ff0a4c5c14c7b8f7e3702639c5d5132a2c02638c8e311ca10bc475425d8bb609746854b3790da12c4435400f8a6e003a4e1c959143626ce0f88f968beb17d47da85d092270a4c7d9487780560182067c99f138626fc4d984930ad63ae44e2400f808e18f42ea800f017e168c04584ab0702033c55044df9e4e3acc7a285ad09be287c1ed8a3c89bf180456887550ad61c2450e8e1b1475003e7e380c1001e193c2d484a50baa05744ca437990c60a3c43b400f8a3a146c166863d0106003c59b82bf07022eec04d809d1f1639347e2827903be04dc1bc891306f207bc67e8c710fd222dc44388930ae2125426f4c7185461d5430c8e69109e31b614b828498d706cc67c4c4d8daa30861498f1a9227309446dc2970526213a007c00f05e23eaa1bcc8b9111222542b88378801f003c13c82a10a3a0b3461087bd1226309446d82931b7a237c4b78d451301236e63788db095a18b47dc8c4c984b31ac62281ff18e9244e3de8913125e287c4c28a5114c20a3c2498bae922709e402382cd184a0be42558c71125217f43aa8f271d6625fc5688913040a398a612c9290bfa1d5428e863d05ca347c4fa8137114622e424986709843003c13c82a10a3a146c02382cd0c7a07bc5df81371842309401182f9095631b443088a1116e21d414b84931f2e0a1463a86cd0416184a636cc25004609e431e8bbf026e07bc6108c6f18da31c60a58bca98df11c449a4c6d989a15cc580871b18a302a41864c4d9c263352612cb1f1f922c02610cf27189a23343678dfb1f0d04de63d8bdd1b5230e2007c13700f6011c1788bbb0a360b9c7c5800f1f85306e20e89f7130a23346508a3c97630f847cc4379892a0de24ffceed10d90ff60d98f24826f04dc1fe82371ae50ff60078047026e347c03d8fb50a3a146c06082cd0c7a3f2c1fe46099dda21a20f4c1b303d10ff600786090f7a17542fb85d107b20f9c1fe89351e4e11c45f189ff1e3e3c842168e51176226f24ffcf371436282478689fe97c70a4c49a44718bb60a8c3aa8d11052639a412781ff0cb50ff63048c6d1e8a0a04132810f18362d9423883fd1b7911c63008f650eaa1c24389847096cb31fc62881ff18dd11c6113847102de01d406a828318e231cc5b28be29837306c61081ff18493f2e03d80471a3e3ed428d85d50bee1c3620c85d087fb3c7c59983fd0ad61c3446486c31dd936f6149895888e318b4238829312d511c62388dbc9ecb18043aa87091a2232746878f651e3a386c149895c9e3b3c741274f65896236f66de8293129d3d167598f6514c23d1450f4f658c023f2c3aa4eb39eca3aca7e5c70907fa19c42b58a1c9a3f008c17281db01362eea09bc13700f6011c28d851d1f16022c17280c11a3e17547e68d4f1f95347e30a8d1f0b513f366d18b009f7b228c70d88ae9f17026c04c82a4826f011c09b8fab09560b9403d85f71f160a047da826a9f171bc40a585cf17963ef27a2c56b16653c5e70182b11f1622e4457820b1e8931b663c8c4b03fe31b209bc463026e3c5a7d6c2a30ef237e43aa896b1f5a344412782050366391424a8866883b07c453044178c021d743648edb03663ebc26d83b51129067e20b841d033d3f2e7da81ad004a17dc7304fc98ac616140fa4fc787023eaa7e2c04700f63f0e7da8d7891b737e446d4fb584923ed24cac599132a189a060c04701813f06151875f0daa3efc31682ac9f7f0a4c64e4fbd8bee041c7a180a706193eee04d809d0b2d3ee61f38f989f6f052c08f4fab817a2eea63dcfab18f53ed6125802487470e8c1eb49959a3e003a317c62f102610f44ca462f886e10bc40a40538c5e18d42f0829312f9000602980009dff2c1414084bc992b05ec77f4659991e32541cd86589f670a5c46f4f4188762132794cf291e1e3d045044db5828a122248dcdf91b6a246a4b5c96d0aea25aa7d8c5691285236e6878de7052e23742ba88da9a5b) (ReplayFast.packedGroup 6 0x3552612c4d500a605944a4877b07c22ec424484ad0276309268fc51f035e398a0cfc16500a61354007819f132a1cdc37e89b39a3e26ca37ec29307c21bf4244813b1b5e301e1498f1b1a86125444946fd8a36147465482f505ce175437e8ec7180d1cde7788ee10e6e350e1498f1b1795067e029816509aa067c4a483e117621224256813b1f5925267c889489a5b093c687c1ff050933fe1498cff049d252676e8e450dcb15c42b58948833f342c3af86d5059a0d0465086e50ea9059602984d5001e13ec0cf84fb02ca0dd628f8b41168d05960b284fb00a6135400785d505ce0bd44ca83750f7a2c045a381ef00fe15cc2ce8c07154326545508d1f1f2d2a861498f971f4a36b45504375932a0b3427d83410b460f841ba8d1f0c690dd631a81b3110e224c1da83748c6b0a4c7cb8e05049e07bc09d86b90ac2121464d8573095a18d21bac571092a0dd2603c29313fd2a8678d82ab050a224c10586cd1ded27fe67e8b0305020a8479045a385ea2a8430f85a2932b25bc4a58b87037b093c2b88ef882cb13ec02984d5001e05940cfc2f1160e0e3c2cd85611bfe0f7c179416589f6183402984d50baa059428f8b47059617cc1f08ed5081a37fc0de8561132a05340cf8ae08be72d1c6d48d73033a36e20b2c9ff02ca2c042b98fbe82cb135402989ff05ea059430f85a307c213ec2f985610ae6343c256814d0909168e786855682cb003c26a805313fe1754306862705ce342c27d851d132a168c2b081ef1a5a059420480f30502301a696cd2d081203cc1408c4a9a5b07bc0b28d0a954334b46d449ff859a014c68587551a221b941a08b010ae6343c2568bb11542093a372cd1113fe1b94688824f0366219c43284951de934b66b980a9014e07d400f8d271e123e72505c1ef050917ce0f78e688aaf3bfc69641658eaa18640b2813b0511033e2f98e6080a7033c029855714c2287c52888cd0ad6124c66745578aae1354007853714162d041c64bfb85262dfa505c0cf00a6003c28e8a0b1a3e2fec2498b8b83662282505c9c3171626044b7856b14152fee5c381b317972f2c4644b8b9366124c5c5824e97970a4c5d74b8b8d86344430986df0ad62e2c464828d1e3526ce4d98a4c97173e5c149820717f52e1e0d988748aaf033c0298ef116ca184c3598557130a233420e82431d99155e06780530a6e2e1c2ab84d51de22d943b28dc91f722f2c256813b0e2a30925b2cb65141212544e84b658926125c4f34a0b89261bea029c0cf00a6261446689db8366090c72f824e80a714dc26a800f00a6105e5a08f1680cf31a46a18c3a80a714dc27d80cf09aa175403380e5082e06bc5a3804905963c346ff85610ae626540a68ae1095a014c6ee8776882f13ec20b8dc080cf1354390853709f6033c00785d5141606bc6988b4701020b2c6fc861f0b0632245b2859b0b0a05344ed8e6b0502019c5c54df982ca265409d856103de33e2505c53713d32d046e049db88c6062c57084cd0155105e28f804b082d137e7d78a0b092e27a220bc9db1d25033e7c784d5001e175429b86010eaa1d7c68886d5019e105c26f860f1eca0e2c2d0814d17952c3e24988a29607183c6b7497f851e0a1a26fc4d5001e25fc1c682cd09bd25fe26a800f059639f4166897e8e2b0a4c143441788e2033c300875d0d9214dc7c784d5001e105c7b2838b07663ee425687151cc525ae4398b0310e1105e29b841706820e2c1d98e630c021d743648aa10e2b343c4b581b309b6124c4344417961e06cc43688690e2a21aa067c5371f1e155c5c38df9019e3c6420b4df9970e3e3c2ab8df90a6e2e1c26a8f8f0aae2f2c09d8f1918492e1e7c7855705963cd45c34f919abe18027c7c4d5001e3e3c7b28f179602166c1c5497f92fe3c5c1274f8f9eca2d1c6e04f87835e093a76dcedb049d2d965b2819d0ac13d9629b8b409e8b124c24a893e9e87025c05082469e5b09ac37882809bf337e478cc4ad1f7135be7da83e71add3c5608f84869d8f02a47634b8787ce1dec7cc4557938e155a4fcc229045e1582390c4fb170e3704165859d1d26158400b822903e9135625484a51e5a3c9c49a84ab093e122c30e84d50e42246c7a149d583e20a1248dcf2713f22752390c9350b0614dc37f85a90ae6246c5f18720923710ac15187791e321d7c25686d51f4e3cac7018899087221ea26acf27126a10ac11f80c91aee33b40c880a909aa14dc7d38f1512363f047a1cbe31de21c8a390c7211f493cb62528f2d095612a424f848b0aaf14dc2ab4f37838e2582796c4ab0952127c30e8f259e2a32266448f24983701047cd4b658b5215841eb809b03e9155e60d8b650526155a792c5831ae63702603cc07041231e2790cc75180a08246224f199f1e31c26bbc0a51aed3c565c38efe9e1b37fc6d44eff89f6147c2ce8b010ac20afc11483551d8f02741234e518596392a3b5c0330ed5384e0ce8b1e99132d1c6b985838b063a345804b8b980e32446448b8b06de2642704c17d01be04325c3cb8709f616742b04e0782fe349a696c2bf1d1a0d524edc2bf0a3d155e4ed8f2d1c8a155c52649db93b634b26e0cdc11601155e78c89e71492289c0f8855693f310bc4fc8d3e93b7379c25889da9b8313ec7e48dbd802e008c7494d2d9a5a2ebc51c4db9815207d26d4c4fb0ac2158c2c18d738596)) (q (ReplayFast.packedGroup 6 0x1b226ac07b01020e32264c1091a45116e0838ea3083b173c58944178176022a1fec48f092e1ea2125c49f04950dd62478eb485630614152424b9f32122426481810155081e6388906837b026c72b417582ea349a0c7c24b1a4d0626149876282cb19644c2412b98b2078c5f3400f8a6e003a029c2931cca093a007c00f02ca06241ba85d509aa014c2158165031204ac0c7864f040e3bc474d841d0562154a0c4c1650c9e014c21584d5001e06240c7816509aa0ff44fb81bd0ae210721fec5d502ca135420b818f02ca193c7928720831f05943278053085613540078189031d0ac61f087d102a212220c7c053031e17540b284d5085604ac0ac8b08840f155c103418f831e0594327805309aa24f40de8e9b154e27d44ef86710dbe063415882430cb906f62ea864f0c1a0ff4792418f82ca193c029842b09aa003c0de8189879a33146608ccd09da3a540c781890156146c22d84bf1ca1116e2c289f90b5106f60b28053085613542ea81bd0256116c2abc1590fa1116e0b2820708e2116a27fc1f1041904ae582812b0b8e1f3a22dc45b03661efa0dec16509aa06f42ea84178c1e0ff658282e5829a0b2e25f8ae0837b059432780531e4a11c47c686e51a7e123c248893e82cb014c21584d502ca06f479382f10596105452889c501e63d020dec16500a610ac26a800f037a0bc41c6838f082a10340408e8501ee172c1f28b07033a166c2b041bd89aa014c0b281bd126a2f8c17283fd136610b45c589c287fb059400784d5082d0b961bb8886837b10ac63782f11529059602981651e4e06f4165cef314963b6c2ee8d1282cb014c21584d502ca0b943e1893518de0f9c16584fb0a3e06bc31a42e582ca135400782e507fa26544d986fd05950ff60b280530856135463783e10fa22d040a4848885cb0594029842b05ca1f440ac84d5168231ca172cd3113d10596029842b09aa05941fe8a9505c90ff627d85f30a3d059602984d502ca0ff4172861f05ce0c347638cb91c4e16a21fec61f085636a42f981ef177e3bfc2ab8c8916020bd42b98aa116121de4079828100da04dc7df8b3682cb014c26a816505ca0b9c1fe8f091f3a0c321fec2f505ce01f42158f95003e349c05387948257171c2078c1b025612f2172c935138e246c39b41658baa183427d8da90be6189c2cc8b010b4635cc6de8db880a714dc2ea80530c9e003c0b283fd079a330466682e51d2a2aec7268b05097e05345d243fd80a6059435289f50c9e3a6c20e8aa707f910764c288cd083a090c0d98a851dd90ff61fe84ff09223ccc45744ff9d7213fa390cef10aa51a96029864f02ca3a6c3528ef1154e154a36ec1f11dda36142a845538aa60a4c1bb8893118a232445683431aa5154e4c0897d129625940f88575068612442a946a580a6193c0b28e9b154e342c3aa8d1119fe342c3aa8d111dda116e4b5886710d60d0c43942cb85260ddc4508893092e2f2a0b2c053001e0b2c0b28375879a0bc466041658596059402984d5040e116c140837505ea1a9403688cd138a38bc0d9851d17b90dd61f085d50c1a0dd4582445b81e6116a352c2cb00a618043aa8d110b072d9c12842cb82ca014c00782cb079a330466682cd06a6160c50f88cd147a06cc65a45838c021d546888709049e06cc7de42cb82ca014c27d872105960b3468f8d448597160c69882cb130a23341218c771c3e32022c1c2cb130a233412181b3187a387c62142cb8c021d5468883fd0ae2390c24b8eed1145059602984d5001e059416583cd05e20e3a1bac15908250b2e0b2800f09aa014c10383750b062d1c1658ed5035e0f8427d860d0baa18d4352458389f6175428f82e705ea0f8430686a50c6a0a4c0d988c50bc2225415586df0dba186464d85830e292256654823f13fd1a96654897d170e178435282971ade237a352c24f0d72326c6e585838c6604ec2568e2c86eb05940298b671465081e27d864f1b5217cc03f851f1dfe155c2c186a51601059627d8053001e059428f8207069f0f346604207835e13ec26a85f30f7e0dd41f3863482cb014c0078165079a33341a78d1b0c9e1a9410385a88d4b16143d94207879a33341a78d1b09f627e43d94165859a003c3908d311b820d040b283750526081c1bb88a1092e224a1bbc1b316fd081e14983771126090c0d98cb117ee081c7cb43778ae2195c309867919d61b34352824f050a080c1bb437592b2252c5c38571092e1bea0b2cd0b0eaa1d7c68886d502ca0a4c665824e847b07fc15541659a161d54688823d0c12125c0b2423d9a161d546888e450ae20596776886680a714dc0b2805309aa003c1ba8bb1047a27d44a48894976305941ba805305e227d45d8889594a223344fb81b311292ec6178894993ea0ff43008e430eaa12546888eda89ff333c463437589f60dd40b2805305e213fc0deca51119a27dc0d981bc912b125437d44ff8c021d5468883fd1db615c424a8e4287fb0ff444a41658a6e05920cfc57f0ac1059602984d5001e05940cf82f1047b0e341c7808105960e7c1e88e7d07c2104c17980f10baa009427f851f160616942cd8e130479067e0b2805309aa067c4a4899513661cdc1f0841301ca1ccc6034949833e059402984d51a161d4c64d894919520f8420980e501e203dc6128d43176212b468a4d438596009427f851f035e) (ReplayFast.packedGroup 6 0x27446f389d28203087421581cd0b7216cc183861b064a16a418f84291996059c2da810f0056089403086631b1e040415d82570316098411d8abf078218841c785d715de2b645748a9703ca0fe41b7888a831716d42d985bb04e608e40c5801a8577174c13c41018b6a043c56f80d11a8a04045b782570e89089605b80b516f108760b381cd191216d421580e50b6616e46658429075a12b416e81cf0ba6175430d85490a6214ac2d4842b0196175c2e98bcf0576341c2dd893504f21bc4146829b1e4e379c156899d0ade1b7c1fb8670839f188431180c91e0616cc2dd85d3173e391c53641678b6a073418785d31912175c16e85d50a9214c417f816716861cc40268b17176610b454e4167839a0c3c2da85d31912175c16e82ff06160c5c2ea85490a5614c4290810f0b7624d413c82570de20a3410e81cf0d4e360466d866302ce08941e0c0d10201089657785a515bd07460ca824e839f073c0e881e50ec50876112821d0b4a2f221c8cb2d0b4a2c720e7c19503c6073a185c5d70ba617542a4852b0a6214842da8133021e29ac53a8a93150e0344112873104f2013412b8a71020206543b042ff8ba60c3c2ea85490a6204cc1fc8315062229d454585a514f60bfc0df8a7085ff174c2eb884703c210e445042dd8856039409c80c3108601ac5908041171a0fe454e41cd8b6a048c0908a7f0056322408780e5072207341858b93016e0b7464f82fe861716d40878123024229fc01581cd07220c2c16e80b518e50b762da8123024229fc015810f0d0a018400686650cd219ec33e82d905ba110c2b68b2a861717542eb8b8d065e265c5c7887a839b29fc2ea85d30bae0c3c18b83150a922e4c5c681cd0b4a0c2c3988995009a04da1c8c5b50246048453f802b1912043c07285d50ba60fe469882ff0866290c5c788b685ff2e346aa8b93016e0184336868d077e0e441df83c1072a0e4c1af82ff173135565c6832f10fe2e3c6834d3182462e342ea85d3085a10bc64f8b93065e394c4438b8f836e2e3a64fc12309b2109c5cc4c89831a16d2639c5a516d51d9e026876705f92ece0dd8ed8953b17542eb8eca8883110403048438baa06fa2dac8430b69211e2ea85d7140606dc44c4843818620b6196806e8b6b16d408b85f38ba60a0453f45b58be6174c2eb882d07f216d478785d510861fa40db853f108e13c46db85148b6b174c2ea88430fd206dc31086230b6a2a745c7c5d5037e2c822f9cbb3171e175c3ee81b70be620a4417c5dd1b7d17ce2158c890bae1f7429f8813087220942f98c73105d2e3e2198bb31912327c5c78c730fb1327e1fc85d3050234c25d9cc89085617542eb8827086610bc40b883b0be621145d984ad1bce0a4c4044bb38c42186c19284ec971f10ac2eb862f0be620725c2c56f165517ce3108a7d0e1e2a6c11d8ccb0be52a9618a8317176508761128217170907362908ccf0a5614c4023804d173a2cf45528b21039a02bc10e42ff971e18842ea86230bae0afc6cf82ff08fe327a6a3c31f150d35160b78e0c9a8713c45ea4d31863e2e32372c0b70dc9335e2b38cd69a47168c3874d1f8bbe171a68dc4d11b410aee66582ba9a2b174c2eb85d50376344e5088e53148533ee2198cfa9a0f17542e985d719ff26ac7298996979f18842ea85b70bae01fc009801d00f6020404b80a3179e158c17e8e7d07ad33ee21c8a02999f17542eb8726999716cc2dc817b02ee10a265ac1bb1085322607286210c463c0a640c2f7150d31de0f8828a98e706dc3df4c7199ca07a2637c5010b1a1582164c2c908f6392a5d3cba703ed306e2b98d46965706ec4f44af196562bc23a6c0170e992f2e5e58b08908314dc41d87e10a7a210460d8c25836e27a260dc5370ade20ea603c4a705e21032117c3b1045d2fde2f784d30ac92fce14b85df19ea197c1514a9d953a0a0220bc03b082d2bf61ef8afc8e5f123c1ed84f305ae14441a1872e97c72c9425084451797012c206419f8a02067a33fc3cd0cfd2ec62bf8ab2971702bc03148678bca071c4334b87992e0a3c6834415894e10523e3c1bb0f8d2aee0168aba96ff00b40304b47803a0bea59bc0d502812c165d381f495c30ea46cf4abd974e18ea55dc1e700bd1106334867d08812a860148060953f01dc03a8bf286771a2433b4231818e0cea0ecc0c3153d068e0d1823103b12a560618190950b28fc506842f14a529de15f8f3494a30d4c55e49ff8932130424249f98472077a4fac49b1c6527a66df85ab1eed277e1c983ba8e330ea41aa44b7896e05046bf87189387132c7dc49b38ada27ca047c04f011d26562988794930b05c4706496b862a0da453b41ab8e3607d40d5852c8d0b00ac342494989f6158249ec5810ac1246e24d8e2a920f0a3479848df816a018a466ccfb04a122566c58dad19410d5e2ae835688bb12a4079845c86670ccc2094867851e096a3e8cd111ba91f367588aba8a9f159c2a747c389523d6a3d4c5671eb11cde3058efa8e67159c6b246598c8a1962165c49905951c8624d87c288c317ac326827508c11bf60288d988dcb0c4c01780608d4b01d46b8465d8922195a133c4a104cd19662f385770476392231ac03d00d1118623085248be7032c6f045c78f6e17f22d1c5890f9916662628da0845f08bc5c845858e6632822abce67133610e450345538082))))) (q (q (q (ReplayFast.packedGroup 6 0x5be0b7821e874b19241d2430b86162f9a1abc3ab06ad1c7e03a871e8a2b13c40db8514999333242fd48e18bae23826bcc3e7085133962cf822f0ac9218642c8861085e21525cdcce503d92e3e2b78243036a2e6a4f6c56f0ae227b25a3c56f0ad6295a57ec1b71dce375255dc4ad195d29a609d8dfc8c671784258863284b7096c1564867851e29a443349078c4a2e3a392c3df08961c9207ac5ef057a03d41864725881a2bf415e8c5081df0f7c55d844b01de0af420645099f6a00942848d7889bb004c5a3445b8e4a1b7c156890709b90a96152845a9b0f361c1514731809a14743984ba780ea11ac1cc8094874b15941d28a9a93a3326c5d0426d8b9a09b2489c91313a12a4619e85a88b9f16040c545c38b8616ec2e485cf174d03d62688a9081df03bc07a8024874b032c1d244ff8ad613fa540c17b150136f61cb8f6e85cb12941724d9b8646366a6dcc361001515fe26b857e95a7191c5694743825e1d0a111c17704452a860578aa0971700a45c541d9824207626a5c1131309346e2f78d1a953f01cc54f4be387be2f8a0bec17d1a950fd62b383f488e71244239424b87ce092a6d8c5671e910d2632583489b5f15ac7a5420f8ade083a6d6c4a91d0536ae1248ede9b370e846ab46918d22383218dc31b0eb11a1e6cd86870d3934260248d089b5308d42ae8d7c8afb05cc316857c8a0703dc07885029b43193c7504af1846e077a383c49505ae10bc5784375885e0f6c33c83750d621c1c2374d9f89263cbc5e44ae58996126c3bd8ae49a8b11246a24d638996358a6ccc45f1ea936161948e26950712a471f445d87c211720eac4311b9906b60ea81ac874b0e945414d2394fa05e46914d758bde0f3a6b0c4f11ac135ce3278eba9ae304cc0374d6f8b1a2aca6b5c545001d3596253840c9aaf139c37f4d55819206426a9c24d0589351e3078daa8a4b17ac13a84570c961492081c397020509b6136826f046e06926a2c3df1612103402582bd05f534061668eee8cfb12b433e425b9a02096a698c5df1a6d34a62658ea483d71aac0f54d07836e1bea505c28d141533be26583e715fd333e36f82ac867700cc16c833b01092dee0dd8b7a998313bc2d58d290ac12a4e54985cb14a1327e2ba8f7c978709d422b8bc2991307f42b145938b2615da5dccc891772223a64cc0830402019a5dccbb919120b444404c899c622ee23a0c7410ac931ce19287588e0f0d841b387068d0b034c342422187320882368c5510da20a12607c64b0c81301e2c08bcf8bde3daa58fc02303ea2c7c11a8e248f9f06dc3e78254979310bc5684b9b9ea2144a51dc1850c7d1ee630686268a230b5c288457f8f7215fc38747b98bba176c2d58a29146e28ec51888af036e093c35f86990a2a1ee429f89a88f9f338c28a47b985aa1ee43e74a3b8bb6177429b8a368f730f7c500457f8f72176c2ee8a370afe28ec29b85db1462176c15d88ae8f9f0b3416a8a01088a1f3a3dcc5870f712e3e1c7838b057e392a3dcc5dd1446177426187b90bb20f3a5b7c3c919812c4e6158c1302222faa244c13b050612241a08d5295b30f7c6034abb88962c2254ec57312911d1e06a8746952f07c46364a9386a6158a544cf1f1e162822541c23b17351d0e01e8a888deb00bc1898a8283b700bc1898742834b06940ed42c7864a2d0454c82c70a5913ee27d851e8b470af42d143479aea29ba0c3c4d9030d09660f288de844704946e34009844600220e5c25903950b2605a8aba83a7158416440ff819203fa005c393056a0d1a004c16f00a209640038db11aae371400581d2800f001c00486f4950702dc0314a6f81720efa412c47f19c1168e18f8e26896b191c05585a3096a3682317cf290c5e3cac21f84391049042e0bc810a94db15c44104a25886e10f450149df92d210bc4a949d3852625da4e8c923051e25e2489c293052e2362386c41f0e1914d629a89f882cb244c0b244cd9932248a1d7c29711ad07e62668142830f0e543ad410b875e14d411c81df1682027c161810b03f2005c4e88547030e0a024e8cfb5162526562fb84288287127c0a1496b8c8e2fda1d7c53504720ebc4b586470b2e158c0d381f88e8702dc3a1877492d708e429a83af03f22fdc0d385630b2d1d163a28b9681631754058484782022e5a3dec01906191eee59781011571087e03b821e8f630a045c947a796521dd61b089de8ec700bc4b547618ba639023adc0b714dd1d160808ac08e7f2a340808a668777174c13c8a7e826304c41dd46fd89ce118a378c047199d1b8e0dd89148d4f06ec437467d8dc6137223bc04100d50316062806e86ff0dfc23b8ae0839b07343dd45b5993233bc64b42f1894e0bc426a43fd87fa1ec424887a688870bbc71f43f78c1e028c04f808100fa3c5210fc21f0df90f062528166861704446074305810201fc2b142ff96822a641c5424d8046008412642dd894e0bc43ad8b068577159c7ab42619ad61cca10ec6111849073e7758f7b1449073603f80810f79062e265873e82cf113454d41018b6a10ac07281cd043a04041968138820308740e6842b01ca04046658305039d040610e83050b6a04cc10e81cd021e10ac2d9861b0b72332c214831f064a16a40808d4714d60fe401b80d102ce2a0c3ba8d4482cf2a2c25686210ba6175c146823b0c722afc531838f06de) (q (ReplayFast.packedGroup 6 0x17e400748eb87a20f1405548e78be20a74263856491c7123424989fc911b124c24a89cc910315cc7b4487d8ada159c4f7441d8932189a1e0c3d30781069620e81a490f3125c50141f987ce07e20d5c1ab0abd206e2498497111900f601e84128beb175c1f285f48f530a6c05544af97c60bec25745098c1a14221d2c4c307491d9624a849313951c461f48e288cf315bc37d466b888a12ba2d6cb7b199d11ce21b8ce8858b238c21b87ee83ab0b1429740fd81fa0754239849b0a7a358a239c0fd03aa1c4433586b10bce175c607853d07be16b42b7876508e624e40dd8eac88e715bc23986791e7516b668d860b15a6097c2d6852e8cf3123433c471183aa03f460783df0f8609da239c9ad08e626ba022c6470b02011456946b1926e276c440467d9a223bb233cc87d0576269207ec679137203f440d81d50cd615bc4d881bb01e61bec2468495134e26441f08cef1c3a2dc44e046798cf203f45c2881688d317bc56b40fd8cd603f423486470cfa24ec0dd89b1049e123424a86bf1706269c4c8869f051a21e46778d97138215cc350c1f10f5119f63088b2a88d3043c0ea866b01fa191c49b89ab11d612344d186a111ce17c426589f50d621592105c469159103f6335810f01fa19f4105856f0d4324dc73c89b88cfb03f4087867d1eea23aa33ec6a116da26e207ec10f0e2203f4105c56f11d503f62b78647126e26e447389ab0be2116c2b58d11136e093c07e820b0cf91c460ea84a90e2210ac7bc8b088e233dd4323893711ce26ac2f887108d2b1cac34a87a891d726e473f89aa910b07c4564487992760a3c47544d189a202aa3b2c8811b5e2212397cc231832079c5ed45938bde13442c947239c0e2fdc69347118ce2116a379c2cd1bdd1b4e1a98d6e8d6304ec1468dfc8cf333f40ea466b84ce0752260c4a5098117061468bce8947128c2d8c5e70986113c1d245ad8a0e3cf228cc2d7102113063248f8883ab075426589c31af62d0207ec5810c8e03f42bb828d0be2396c47343cf8be20f3a237ccbd098235d21edcb330b5a2b421b3c1b709e23aac37941d587b607544cb853d13320fec43d434d851a2b4a0eac3db03aa0d3428c846f06cd14662f389a3126e123c44081b306ee1bec146856b15a626da1a6c44f079a06342f38599198a182c32385d3069236845ad87b3069a0a6c56943fb9baa338c71c43db87b6265c5c2899c87b70f6c1fd89a306cf26842b7836687f70f6c24783fb1eea394c4d543fb87f611be2b7848f0d410fee24789b9126e390c2b589b7180e0a341bb888087b7075428885190ade0f6c4d3857f134a06ec1fd86fa87b7128c1e6846f0ade123c1ed8cc5079a2ccc1668d191a4514664d189b9091e0ffc0c688168a231604387446f88562a6a1b3c1bb1e9a1bea0e1c1c31bc507561b381d51312261c4c6846f131e21e42b3848f1a0d11ce71c81b50486070e0e1873488df179c2e986470b022b4c74f804586ea08cc30581ab008a2af20eac36703aa264c4cb84910ada11bc4cd851112620d0c2b684910cd61d9458687230d3e1c4414184728a2314f44cc446f8b023a7c1ba81ef0bce2b4c1468bac83ab0d9c0ea846f0a2217044d2451185ae15b424b8a651a8614f44dd446f8bce16043838ad31d3e0a341ba81ef08de0b5c2b68ddf0a3206dc441446f97561caa0eac9a307b607546bd8707095a32bc4db41d593460f6c24b89b503aa26dc27a846f15763a7a237c3430ad236220eac5e70c8e16045698e9f051a0614256837503de08cc14f82850da62f0c38786c9102e07544d543759306373449e436786ce261c4c4848f0a9218fc1468707175e263a1b3c3671346264c4d38adb0ada125c1ba8cd713490dd656d85810e1e26842178d9e86cf12441b3856d0a220dd44cd899d068619e43588ec9133235ec256846f0b5a34da1bac5b11af612b42b6872f1af612b424889c106ea3e144d745b18c8e0f6c16b856d0922282c279872f0e6626f425686990ae615dc2ec85b09417350c4dd49bd86862fe2288c3670ada1244288899d0c261b3476489990c7e282c0cf45118a221c1e2758bb08a230d9c2c082d70ada124432b86e70a22377c2d589bd0e0e1c3c4d643678922265c4dc893707b60d9c4db8569195e12b46bd89b50bba32aa1b3c9b907b612442c08d1706ce26d46bd8bb10c7e12b41a0828d08de33c45664367892217741b38de09a2f394c6ee43678b020f6c24886471a2e1d5430c87090e26386c1b3846f095a15dc2df85f1127a37a44734de18b022f246eec70f1355299616b83430e5e3cfc5fc45c185ae125c66b40458b8201141f68a64874b0e9438745cf8c8e173a5a9c5e7093611642608cbd074a13045a94dcd8a0e1c6254ec1ef15393596146828485c70b8c6b2492d81ca24b2674c0e919d129d60f08a749b97126458a4b1989362c626e3cd810cc609626e2c20b0e4508f6147823d192d1c1e2b687069b8303942c24c37881230da6dfcdd70b962bfa6ccc52d0ac608d45824d698466170a621cc3d0c0e310a69dc6111ad133d62f58d9892d70a744b5465f851e33d432f8e9c97f31ccc180c3010a9d2fd601e806a8d6701f472a41c38d6613fa0cdc1ff17f1060e01f81c300d6026c69d819b030511ee039807917e90fb623d83a90089070e01f819b0a8a070a1d5c3ef07da009210fc397077d) (ReplayFast.packedGroup 6 0x10bc3ea40f3818a0634148820b018a17e40798cfd0a8a081a079c6010eaa344412782c50416100c14880f3018a23f423286010eaa1864688810f0372124c0d988588373234c4ad81b904a207c414280d303f103ce30087551a2203140798f8705b9070e0da824303850a4616286110416031467e884113c61b8c4f441f981da0a440fc42c5881a0b1410585f90ad6390c69b82070bba14ec4d5440d858a082c2fc8443081a159c68388608887082c3008755134619c2201c20b018a1134201820b058a119c2218569041634dc2ee85371355119e2b58e428807082c0628403089b33f44d7444391de10bc479440d9d5e2402201c20b080617e416286571bf617f472185dd040e14fc4d544038ace15a447a420b8416177c2fe87551a221d7c36a86190d2e12fa1f9c991092e124c4f243c98b5e100a105c801018a0f24105898d0bf215140c6840d001e24d430f83f30bbe110c2b584d2888725444a7856b091a34c21f9c5ef0e81082e42e85df018a33f40c685fd1a6e1d543a988ff07e6082a206c4ab0ddd0f261e483f5831a03121e4c5df0fda10340628cfd0bbe17f41e48755085e3ec41fa440d9cf2031467e856b0bbe17ec1e4875507eb19c44e6849712850f264a8893f0ad2125469b42c599fa0312130c9b91e9e123c51041f98ee21a0a062c0c503f209843fd843f086e10f4474890512320ba4250866b060e23dc22182cd124a3a2c490426183f203142ef8609101617f43af86d50b6a20ac217883f04c23544425426194fa0a3468f41f9818a1e0413081f9058a1fe43f984330fde21e43bf844d0ffe0f242b58d3e8793123c24b87f50fe20b2c1e4814b15ed0b161308781018a07e43f984330fde21e43bf844d07ea1ffa0fcc78104c2031421582c515b21fc42b4842b15b21fc41ef84a91612110c20680e50fde0b9c0d0843909221fdc0fc87f4858b1e0413080c508561fe41ef84a91612203c2064261818a10f421b843f0f021e5c1308879058a201c2b58799089a242469f84670a76240a233c2a30ea6326c3aa873b0aea3a5c75b8c9d0682119c5538e88900f1e0406288790f32113448489010ace34fc480821d10a90986062842b0f0210fc21e84a904c2201c2218b0904ce23b40728a32900f110c4724261818a10ac2548781087e10f44038b0901ca19ac166826704c228cc491480f81ca0b341304807922a23942b383071c7e360c48b47978f2e233c46988d7089a0c1c5418929059a0bbc5bb88d88f031e04400c5df0fdb17f43aa86191be11e0630485b5018a20044018781089a203c15187550c321fb2304c84f018a10dc2da85df0bfa1d5468886089007200c2178806909f0a3c68f45b5818a12a42ef842b125a2c22062c0c50b6a1f5642f884f11b916d673c85b48d2f08f412745b58bbe17ec3aa8d11018a12fe7768872818b031425f8f330fa912fe062856b0d2e12fc2da884f8c021cde754875e8b6b273c42a44bf897e1a5c7998e430c021d5430c8d111bf609441278f9118ee03940d7886302760b7429b88530b6a197424a8de510ae21641ec89fe8d2f3ccc427467d8cfa1d5225fc4bf0c021d7c36a8e03170a216a25fc84f11b213cc2b381b70d2d03162fc84bf018a15140078d1b0e1e29f42c58bc70f65170671b89f90b51031673c80c485e308fc2ce85c1055503162ef85fb0eaa34447c385df0bf61d5468884bf0bf209fc29b82f10a8a003c2318c4b0e6e0314630823783be27e411b8bce8e6f21a473787d685e312fc2fc8545001e1cdc16e8b0701ee03c41788ae68e6f15ac72188c31db903160f181e117da031463c46ef8a8a1cda184c3090a9112fe73c85df0bf61d543968d11097e3bb443744bf8376378a0fcc1f9154e12fc6b386ee939f03a46e946e389261b8a4c8c9cf092a281a461c77b1385134e56889cd1e21082e39d8619118607c47628ac90916082c1a08990889b129422644d189a613421edc571092e0b441ed49e3970a24024cfc0fd133d1d8e0578762889b17bc22643a58bde0e9232fc60f19ed087e05c821e8127177432f40078126001a0e9c3a903a527860658a8091cf1924473447b80ea11ea4e6c4931791040e10d8102896f05b425b4685847e3262048c1170d09001e0488006937b356c55e49318ade3d72400c931086e10cc4004931900610fc49841cf839e1ccc40fcee51dad194e16a82d3103d0fce2798b7707e6194a4ddca4f09262872485ca1309262912420c90109262452145c439087e2102105cdf103e20a2c105894e91fb23f4249890a93733d3c501495b98ee2412445c4931161206e40d8899092a222a226c44d0749230e461895a90f321e4217843d0fe526de42287f9052a202248fc5df0bba247a4dacec1139612444fd48ff92d2124c4a9474183f2132c3a048798fee10dc47f47658eca21e44f049ab922e10bc481494d851e25323f6c9ab0fd926be4d788f3092e23fa4d8c919092624124d7c495092623ba4d6c9710926256a2bec39d0af926ae54b880a934715ac2b7892091872a5c4ab485d8ade15ac4ba45b5918621742da88708e6f1cdc00745b583e216d24cdc5df08e5266621f8433104d063e0c78272932f12a422149938536162c7b445f585ce17d24c8c4cb1555223644689e3092e28124c7c8b3092622722fac4f905ea17d2264c5f7099126362258ad8926f))) (q (q (ReplayFast.packedGroup 6 0xd3410686d318de0bf43cb81ef1261083629e80a283d30d3447f82610ffa1b4c0dcc78103921fea079c0f30f2e06e44c784cb1af506e62ee85fd0eaa186468880f30f2e1e3412787ed051a132c0dc4199854a0a12079c5f9069a0d7c3088c250366066417e88ff049e1b0c3af8601126a03cc29d82f4833306cc30882430e6e3a7477686bf0d5a07140f481ed041a08440cc80290cd50d3640d834d16ca06cc3b28715135d0d3640d81b309de206c1a681c907e50d36277881b04861d944d785eb03120ddc1a684de8ecb13bc40d82431d9d1c562fc8b850e2a1d94400c755099234447c347ff83762ecc2498cba8ffb28fc2498a0c8ff7222c44d47819482124c507476f83e21dba3a5c8b50926227a399ca470926285238ac9c716ca17f415186010bba137c44686d1885634a4183862e875728442498a42804b0eac6da8024891314ec00743ef8526122c30885e10aea13d45d086d10eee18643a5871507b212220a2c14507de2942354c8d30926235a2a7c85509262162289c90909262472277cf450e66250a176c5e3052e18c43bb861918da153c6f542dd9b0e3082138cfb504e10a1e0628981051e24aa102c8c5040a297c1438a530376093c35f81c50d3215bc4be81c9126229740f7893d09de144a143c20514be25f446281c91dda297435c85810dc637240f78285192e0a347b48926840b08141278d11050d08164be8293040a0a1430c82878dbe1aa2102c1ff12fa0a4c15586d512fa0a4c15581890dbe344430c8251050a0a1c072813b05ba081430942dd83de06bc3c081bb03e2294c52e82dd15260bb450b478193e21e0424b87fa8d5332844be43c98d520f223fdcb25142d04261ef8109132910060748d3b08011fde0618d708fe7150c07e471988fe1c6225bc0d308d612da3f8c1bb036622fa3f7c18516c11fb6687865a8edb1db412846dd852a2d2a35dc1c71dda090c6384431892603a421886bb08b516c625285b08b9715d42b385ca89ff15ac36e41c9848606cc27f81c91dd91f562a18d6a8f5b2c0c086462b980e1eb4265862a83c3085c0f08df28d4f06cc35347bd8f7a01b219bc3370aa50e2e03d808107151ea60df85450ea3067431d8e130ea206fc603800e8a5b14b466042eb85d6003a3ccc799087a10dc44c47998fba10bc3f0437991b60de234ac2430d291c966c983548d472bc44fc8cf28cd702bc5b486a286670ccc20740698aba165a01ec0691c4600f231ec63d07111186222866b1a420922152c551051a2202077c0ef0e49047e475838e8147286c2498a4c814322dc24988a0813f118405180a1013e020403e845717861c5c30a861d023e0a923cbc7971132123c4524797891a3dca3c6c869092621b2077c3df1b5603ba0d2c5eb0ba6069413442ed891e28d2044c2ed01121a6a3c0ca49092a27c2084c1090a111dfe4ac849312dd1c4658788b885fb3c4c388401d92ae124c4b640138026007417e84d48e83191c2c08bc115a615dc0c288ea8e67125c4a84711929e12344a842f38bae0f841a982f314a22bfc0a281fd1bae18dc307470d95da349a366cd090ca7008c72e41a78ade069a2e5cb3513a21caa2c7c6471781131632488e70be2163c2bb8d97098a1ea2296c1ef190914661698dec85a3208441382d1102d141632985188933142c29643e38c9e12620d6c5050359074e2e581d285c70f8c171460f8c1a36622bec16d174d089e113857c8b1b163438745f5951a2df40f38b2e8b9b2d9c12a45c599c6374228fc56f0d9909361268d9289330f4c24c8e3c89fb17543078ca907c21c846d585f4899314dc26442f5893e0bd2264c545126e1754264851f09fa17342e5860b1a3614ba264c9370c8e03d217ac4cb1a490b9e0548d1c831f05f40c7426d8b9617141364207961203c4103424987be0b9c264820785ea0b9c10341ad849206b2377c1a11dd2390a371c58112911076327841c8d9b15c4447412b82563112348c1710d211abe3058e108d2b08343578f1a8b231a546f1458f8b22163c05543c3975e306c3c641a7836a3a1a0d1c1dd0346069c49e426b878633320c1c18304d601a2158c23b05611ade4e98a5a890b191c2c0848515a51aae5088431148509ee13d8d4f0b3d15960bc8564899f0a3c3fe4143899e050a242c8f10aed09ae7c5826a88a3130c228416787a6059a228c4511f4d0ac673982b109091a5e769848f092e2762304c97f0a9e325a2fdc1ef1525011632385810bde173c02245b58c8e1604022c0450aed14a64718a23091e28121d7c52905260eba2d7c4f10ce2184c36f86cd047a3a1a2a7c1ef02762a4a296ce8f136512be2b889d688cf2d04257802308cd14664098519102d141e14b829311a10d462838b1f06a114a64b8828f1239119e28384668a0333fc67d8d1289a715bc2b889ca897f15bc536441d8c1e1072257c30d1b462d0405481aa88cf3f24296435186a2158a185c30b184d1136222866b057a12ba221c5290e19033e3068501019e1c44012440d881a1fa421c87e0881b10fc21d88b68807318408a8c1c87eb067c4a48548879f15842af808103f9091602582fc80bf091435b805e86030c046f142c58152370a148c6ab03d9082e26183ce840f2b9c7e141f98e5a1cec3998f390a9d06e62f88f6c81e7200c21e843712a103161fa820b01e624640628cfd120a) (ReplayFast.packedGroup 6 0x388c5ef811701bd001604b800b18b62ff408780251c460af4050807d00fe02046178c5318ba2f7c01480050129028602588cb04e1025e0058c5b057a0094087800b18b6388c5ef809718c2045c6058403053217dc06b831717fa02cc18f804b17fa2f7c0148b3d167e02ec12282fb080e0d7c04286730cce2e2c09b87af0d99025e04b8025021e002c62d8e2317be0444605840917fa315c39880a08177315c5fe851d0143082461c4089816604c4042400b821e0094005830f062601bc5ef400b97fa002c05088cb0111028605d836f016604c43b5408998b201f403f8c2f0506314a005cbfd18ae002c37680bd18ae2ff4005808900fe03ca005c36f0dee1c141048dbd040230e46328c53033a36a411a81f718ba152c005408998ae2f7c1b78033059a01cc0878667171604dc0508c0b0092030c044842508422be2044c04f167a2cfc60e84030112040c6328d8505660fa420f82db0a161b32044c1710111030e605804f0042035c06c8c1d080630bc0b481031b0a319205ec10f004a20b205dc397072a31941178c62815b0dbc19d40a38c862ff204cc06f004b009404e809901362afc0648bfd18ae080462981a903e90286088811701be307204bc421183902562d18c64804b02f40618bdf0176025405680a318b6028404b809d012a026c5c88c5701862f7c05d8c61004a032c62f8aa10cc619b410482010dae1a3461c8c530e3a35f4632854b0aba36e462e40a3812e027404a809b1722028c62b40ad884e100a050c097013a025404d8b9118ae030c5ef8073009e12b401280cb18be02b41af836506e20dcc1b78c5d18b60afc53b8ae10e32152c61780a118ca0e5c10d80ff1542198c36c86db0af615e40b58f5281ff030c5ef80bb18c2025c59e810f0806045c605804b028a035c0fe40a186be02540658c5f06ca31741b78c5b057e1c646178ae107da0dfc59e8b3f014214cc62985d10c6e03fa0a2c099012e012c06b87ac81ff0a0c1588c588177106c04ac0cb18be027459e8b3f18c6025426c8c610652107c20c81d4814708241008c390382314a050c35f06de0d5c15f8c5a812b032c62f8c63072a025407f8c5d058602845fe80bb017e2f7c62b821b042a028c6328c530e0a0d5c33383811b52316c09b86f48143318c04a80a10196317c1ca81b5004a028c382866704822e2a07fc0cb18be0e5407f87050e06199c3768ab11b7606d40658c5f0436085463281b917fa1dac0a241b981762f7c63280250196317c2d18c5b005e0d8437a82b51b720b6c0f3859081ff00940658c5f015a0ee41b28bfd017e29bc62b4095812a02f206fc42118c1028e01280cb18be02b41df40958196317c6318395004a02b403980a3183a01440b880948147032c62f8c63072a0094056809d0136025c06180ff17be315c02780290146317416181c30e3e30bc06f834700c5037e5ef802918ae00940658c5f015a025c09b80df154219943368dbb0d1a06e404240df81be2cf459f810f1c1217dc210842518c2342408b8c0a838700940658c5f015a1c041dc81b9843e0dbc63281458b46316a051cbdf0052315c0658c5f072a009404d83651b4a080409b861718a5025636d80950e0211941dc835f06ca028a012c0cb18be009463083170141028e2758c5c804b032c04e80a30a56030c01240a3813a2cf459f841b0146316c3ca85210886108460e8145036b032462b4145828a02f605e8bfc828b032c62f8c650436318c0288397015a01cc6ca82270d0231642bc854b1ad203ce1008c528147032c62f83130143030c5ef40898836318a012cbdf18be0c4c3ca8c5a803b009404480a30142022400e8daf11fd028e14783770e9602840128df10d9e33ac3ff824e8143009412b8089018a150c0f4877e81130d340508cef0111028601282fd051e028a044c34d004a022407980a10faa242a079c089004a0bf47598261051e178c3cb8243170e2a746d940a386ee1e5a044c02501120bf414785ac811300941a68353176202844d680890c121b3c3738e390e2102861a9829705da15cc6df855f095a07bc68286cb18d900960508025069a23f40518cef136207242a740a3804a144c050829306ee153a050c0250d51022652584931431009607980250371021e0dd8f76804b08346b580a1004a06d44dd80a303860a8c249875f189a255a012c20d1ad6122c1fb834d06a20d4c0a28bb10a920f2c0448e011912009404381f30495070e4dd80a305ba25b20dac1b5135a070c48541b5836a08442ed82a3194a1d7c62688fe84230a4c3bf41b5842207c40da42118bb60a8c652875f1bee23fa0dac6110efe0eac0da869481431c4405084710f1908362e9864b0a7a151c2a187ff041a1fec4c787110bc20d343c682930c222cd42e583e70e561d2c3308afe841b0d34308820d11fe3bb46f686bf1b5e0b3434c81c51c72083c399420d8c222fec4858afd1bda286416a89be837303cc75982fd0f2e06660d98bfa81e703cc0dc8543069a1dfc5448199040a1b4c0f4c0a3039202820ccc199036602820ccc24f0d72372435f869f15120d343088cef014613d40f88198837307a430887ff1d5a0d3447f826119de06e20f4c34d0c2207a40dd820d0a5208142e98645049e37b435f82cd038a083c6d78732841f197c34d808302a617ec107420d8376093c35f81c51b5e)) (q (ReplayFast.packedGroup 6 0x106c04a8c62801b317c059800b181600c400280d918c2009c62d831107f21dac0568673001a2d7a013c0d918c2317c059800b181600c401282bd004e31741b28393010a022433b830f062e1a345ef83bd0082363426c8c5118c5009e15e80d918c2317c0058c0b00620014035802718c613641ca80890eb60d7c5ef84eb00820c84705402780d60af401280290102002c6058031000a2a8401e835f09d61c642328027185d036662f80d90166002c6058031000a0cac20d842118c6307404a80d10d1e36ec6ae876b010a03b462d835f07e201043a740d998be002c6058031000a2f7c53c8c5b01b200f41b280a718b9036662f800517be29e462d80b300d6106c62e8c63068a03563398d9d012b002c60580050842025205dc02507022eea053c00b18160014035841b0842318c60e81711c1a336c3348aa10a462f7a035c30f004a029c06a806a814f0c3c0128c63017611dc05340bb861e0afc1d38b410016009406d84eb08ca11e405d8c5f07ae14dc59282f68177002c605800507660e5405d8c1d0d220edc06c80dd82962ff205dc30f0016108405d8b0900820be206dc30f074e00941bd838118be2ff4059839501b2307423b80ba81b301cc0058c0b000a0094068817116aa084c35940a797be0354187800b181600ac0028c2f01b20d7c1bd838118be02ec5fe80b3183a029c04240d9968213ac48d853705ed035618780250836318418b8c5f19660dec23f82cb0745009e0058c0b01a6198c02c8141004a05b40b58c6318b20ea46ac8b9f004d030e3b48682812b261460e404786be0d9417c804717f901fe195813500dd01ae23b8bde8017002c03f402995522f7a013cc530402315a005c12917be00a40138c5b0096002c002818d029230bc0358c1d01ae0a64165809518be0af405d803d06be0d945a78c5d01020d6c570810901f102ee62f8bdf062e037a04ac18d015e013c26b800509c232cc6318c5d0afa11ac109878507421eca035c00502d201ac2708c630e721a3c6bf8b3708ca11ac6598c5c80d703540b480050e16317c5ef8029015e00143378663068a02145508c5d06be0c5c15f8b4f18c100ce632821b18ad009e01380af00d5009e0058025004e31843a1800517be29e42738c5e804f009404a8c1d0292009c019800b000a0c5401e876306be317416584ea804f009c5ef40958066001404a8675010a0d7c1b48c5d09d6119405d8c2f02d21d1a05dc77b09d6002c59e81511b95025600280f2807b2a840578a728017002c01e8bfd0b4a025462b403d80162cf459f8756801700f462d831f001500f60618c5f007a307400580050e72336c33486e5065a2f7a01ec025004e00f45ef40a7956e1ce2035c12917bd00f6002815701b9002e0028025007a316c03580db17be002c62f86e50cc6363c21080d91839002e005806b025a0094053800501b61f6429e85430b4a04dc3298a988017002c035812d014e00f462d80bb18be14f47388a9881bb29e45fe40db825e18d2053c06b0016330a035c00b1946318449a803d18b6040c5ef831500d603f46e08f2680d70394005803d1946040c62d8c6117be0c54035856b001e029c27d85810f520fd2053c557138101ae00e81a0807b01ac01e40979a9a2062035c00b00961c9c28d80dd01b6012c39382bd05f22cf459f8f9f1cf617a4175403d8016012c15e82f9029230bc01280f9025a01ac39885a318ca318401e8025048e08a41168c530506316201ecbdf18720d7c0028c57059208243368bfd0d1a0e1438e8c5e8017002c62f810d17be029c63080bd007a307407f8005029230bc39c8cdb0cd2025a086c0bd020700945fa40ff804a0c4418b8c5b17be012c035403d817a029c630800b18be009407f8311062e316c5ef84070816046c01e40ff814e31840058c5f017a00142138c6309b2046440a40f399b6036639c80c3829230ba05ec31f1505029e223800b18be029c225800b18be102462d80bb07e2001401288150c6a2f7c01786e50cc619946c7867b05b20b7c006850b01fa106c40e842118c612cc6e78c1c81770094189874317bd029e2048c5b01ca0dac1b681a081431b941b082b5185a1992005c02500161d6405080a718ba0c3c62d82b507e2001471f816317fa00cc1b482d90d1219b4550832717bd029e0058025073e0f5c053844718c1029e005839f014210ac3908355004600646d640a18016009418d407d987216941048c568017002c59f807c812f2a8403fc15717f901f60ac88e08017129c30f807c800b009408780bd17be002c201817703222cfc0028c5f001602f45ef8c61022e302c0ac8b3d09c9002e005807f17fa001462f85a518ae08041048c530ea230e204ac2010412314c3d48c3880ff05740af800518be01f659e8b3f0b41002e002833918bd0016002810f004a055c605800b17be044460e8177032200140ab8c0b00162f7c08b8c6102ba057c59e8b3f09d1002e09f8005821e2cf459f800b18b6001460e807d014e01fc5ef84030222302c20482bd063a091466f830d09f23e7c61b407f8016316c08780251c4501f6002800b18b6043c012807d0806388c5ef407d8016316c04b8005183a043c59e8b3f066a2f7c0888c0b15463552002c1770016316c0878025000a04346b380151816108463081171c422f7a002c00b18b60014605810f004a) (ReplayFast.packedGroup 6 0x742a1853d0d62220c2b785ae815f028405685250fb102b605080af10f612a422483df081e039405640af81d202b65a58864814f2194053818d0fb1029e05380a10f1216c44448159164a21ec0748584814f02843c485b111123704050810f1e8e2c9443d80e906c62cea051c61d0c2a03ba050c887013214dc44185dd100217f204ccb850d61025e0168dc703c102565698d0d0e8102462a287510dc502362c086e3160207bc6b2862a81171a8460d89d4811306cc5cd8eec810b06dc1218b7b0521020e24a8f74810313d427f405980b2166c2a1870f1ad5016602c864f010216a42a28d331c4d020602c864f0a8a167476388cb0faa167c6998cde80b3150c02c407f8bc236ca03ecbe118d2079c61d406b98fa313c0f38bf080b3151402c870f001d01662648d6b0b12162c02c87b30fa61e940e4879080b3150c2888d6a808f14f42e04041836606ec42d403d837606cc460403b8fe22c82006c1bb001900ce4c9896b11d500c60e3800480571514314800e804f009c44c8eed0d7e1a6429e85431da22812013ca09170a280c29b8a050bba17f43aa8d111e39009629e86a2802b0c5418b8c3f19723102006c1b30fc5002e6048c0d03ce2f62002c00518b60c7c0064005804a3184006830f0016302c01d8bdf0056005462e800507f202841928c5e804b0034187803b17be005462e800506460c7462f8c5b016e1b94336868d0ee9003601d8bdf002a317403c800b181600140068c5b0062318c1cc8025062a0c4c6308c5f084230740688171004e16945aa80b518ad00960188c63001a316c0058c0b00762f7c0028b3d167e009404a8cdb0cd21b9443b8aa118be02d40358bfc804b003462d801518ba002c6058005004a318458883f9102600cc1af818d06c21d6462f4033800a002c0068c0b18b631841fc803b002a31740188c63056a2f7c01582d90dd21a2436b866d04422a8406e8c2e8063003462d803b17be002c6058005084e106c211813918c210441fc8315102500360058c0b00762f7c00a8c5d000a00942d18c650062317c019803d001a00c462f801518ba0af401d8bdf000a318418b804118c613644c5881519fa011a020c03118be00ec5ef8c61062e00f415e801518ba002c0028427084604e44088f7f008d00f601d8bdf0062317c05b801518ba168c632839b057a002c605802b000a00941af803d18c20c5c030866d0d1a36f41dc8c5709b2318c0bd8427075a314409c86551566025a01ec03b17be317c00a8c5d0016302c00280250067106c2108c63183a03440b88f010426086c1238c56801b00c4019800d17f900ce00584d7002a31742d18c650736302c59e8b3f16b6052c2718c2f096e318a018c025006600c43ac403381822ff41d0800b06be00cc60e8421007a1cc403e403381822ff400a8c5d0b4631941cd803b17be01040198c62808300ec5ef80af0016302c015800502e2385201dc083065a002c6058c5b002a317401d8c5f06c2010463083f90622016431e898680b301040058b108083009403f403b866200ea01ecddb164a1bfa01dc015064e009459e8b3f007606343ac84ab1c1e0e3201dc327013100de1d8863918f500ce0028025167a2cfc0148385070616840138bfd015e1a940a68c2e805313841d140278b4a166c0194015802a00dc5fe8027073e0df419c8d56804f317c0148c5b002a001401386630dca2f7c09a803a804f00546c780268077028c01bc015006e00ec006403797be02bc006800b181600a462d8037002a366c20d835f18c60354042403b826a08c2014c0150176029c5fe4015801600545fe803d0076010462d8381064200a2020c03d008230bc02c8c630016302c069801517fa318400287490d06363c6a582a9183900f602c8c63002a2ff41a08b3d167e2f7c01e8081016a317c035c5a718ad01660058c0b18c200545fe80890702316c1fc803706fa317c188835f008230bc06980050e921a2c34482df0a1606fc005801517fa02241c0841518b6302c0208c2f01a60d7c1be8c5f167a2cfc5ad84e3003a00146308749032619a43728bdf006e0c441fc868b0d120b6415b82df0d06016425683411872143c656832d028201ac0b48c1c81130ea40058c0b008230bc069801517fa318400280250112316c045841700322f7c3a4809106aa1a0c04684650ee1022600a80bb17f902065ef80b70079010606e8015868200540568c6300160034213813913c10056630800b1816001459e808318b60fe40068327008201ac60e8015185e030c34e401582ea0b0c1d38cdf1682020400f801501c6038421480cf1049020e0128aa880d7048404c40418016302c6308b3d004a01041bd8c5b07f20b0c1d38cdf1682020c03580891af102b65ef80af007902260058c0b18c2316c1fc8ddb069e14f429b862f0a022e144ce831502422f7a035c4650016302c002842708fe307461781690d0d01061d384eb07ae0b9420e403d98c231740058c0b17be00ac002803d030e317a01ecc6117be010401e802518e500f60058c0b005600141af837d06f62ff462d8315007901065ef803109ae31840058c0b0056001462d831507f21102018c031187200942d283cd18ae08245dd8bfc80630cbc0058025009a14741e383cd00620bdc26e874d07ca355c207403187060f5c25082f680530afc70584ea804f)))) (q (q (ReplayFast.packedGroup 6 0x34da04dca2d0ad234dc2ee809a8237093c361875f170a17f42ee854501370c1c515409392be25042648059035e3b7412786b90df637242b4808d12c5024604880fd05d2024c4af853f12c220bc0db886a812714fc04d8b85121a28ac04988a681370f2c29f85f1013600740a4811b029a10bc7218b850ad628b20a6cb8513f5046e569858f051a08fc32d82af0bba046a04dc9930be20f2c255838b11ce166404d80aa82932e1451040918a8a24cc2fc84c9012226940e480a0828b111c26040e18ebe3a7206dc0db01c228f206dcb851462036c2a289a881b7036c45780e1147a18043aa8d11028a3754518414581c20506187800e81c314f4070412d838e1f440db81ea81c3150c51888af07f628da06dc0e101b628f4219812c81b703842a18a3101b604b667e8a0081c322bc41c805d087628a40708059146103864b38085115d036e45780db036e28f410e83ff107206347c98a2881b7151c4d482d5115e375435f86990a7a145451b40a580ce1a141018c3c80f3099429a4077959e299c08a8ab480eb007437d4073901a01cc03a854500ee003a03ac075109a01de2c0807706ee1fa203bc28d1ed2133a03ac293196a2e0a039c84903921fa2038cc211275007e2b58c9e800f04b456e87550bfa177423a8537025a2b743aa81410bfa16ac1518073000e1f245c78792800f04b456e87550bfa177423a80070b1a007c29f80fc803f04b456e87550c0210e421985fd0bba11d41458cfd004d001e0968b85003e001c3ea87c4803f001c096801f0e7a37ec15185fd0f9217740a6401f825a001c00f847500e205243e44071825a00862fc8488803f01e403b84f50ad61552003c145025a03142fe86010bba11d40388007085617e41838d290da213f47404007825a03142fe85dd08ea008400f81ad014a1ad409680c50bfa177412b807900ee01d40be8ce1183e001c62a407580ea01e403b80da814b04b406285fd0bba11d42f8807500f201dc052829b03ae063c06dcce11865007e09680c50be2393c06d801f014a0a6c0c7401f82fa393c0fb85c3003e381c13940db9c9e1c6c09680c50bfa177423a825700ea01e414d85950bfe33846188007084e305a010ce130c8e04b42fe85dd08ea01d403c80770b2600846198d331c95008609685fd0bba11d42c9860b00f201dc39180e100420fac670830716ba14ba038c12d0c0210ac03880da829b14dc23a41498546051656e8754825b04b403a807719f206cc3c7413f81d21b72096c141025a01d403b813f0512186466a413f80ea01dc09f414180ea01dc67c81b30f0d04fe6358792825b174c30585e70c8a04b4783813f028239dc74f86590292051412685811749051614e81448293157413d4145957e2a7a0a0c12d027e050454f86450c16174c5ad41418c8a179c2e9827b0aba33cc21189bc827f04b432285e70ba604fc13d855d1d3e33cc23e89bc827f04b40a08f070c8a179c30585d3027e11fc0c08b570e1a1c94255814d0f7104fe78386450bce182c2e9807300ee39dc74f865902fe0a7c2408bff04be17442ac870d029a351a096c6450c16174c096813f028a19142f3807500f201dc619827b046606ac03c807500ee30cc32285e70b0209ea0a2c6450bce01d403c8077028a30cc569827a828b04b40a0c6450c16174c09fc15302aa189a096c6450bce174c03c807300ee300423d827b025a39dc679847d0ab6183a096c07300f201dc600847b0c76007c09641398bae118c3178b968263354c186403f8c1600fc25e412f84a21afc0d08699039d04b64e18e06824314dc68d86470a8a03d470c830c823710bc4fe411789e2069a086cac11586189a084c5c51d31040e2f286930a4d03fe71a813c81f32e7c672409b813616643d940f38c92131c2b240ef8c0e130c387859b1ae503b616a840081c7098c56240df81ca37ba06dc4a5074903660db82550f9e0f2436040d38ada125468340cf81b6037406787eb0186034c3ed849509221f845a987de81a7033c3f580dd0efa128c06787eb018603742f3864501b6122c30880d90fc61df43f0848d0fbe0f8400682f30fce13cc12986cf0e7a022a067c0dd01b6122c06c87e301be033c3ed80d30a7a1f9c3f280e30fc212343ef83ef0fad038e2ba8459079a36840fc84ad1d7d033e06e80cf01bf036406e80db003a19343ee84970fb6174c24787df001a1f8c308824f0d7e1ae434c81c51936372406f87e7041e1f5c16682930a5a145a06fc0d90fc600346d840c381b61f7400e848f018503763f480d9170a1f8a06dc0d90fc6003433c40d980b2150c06c80db081a265c05340db8fd2200430040d98fd213240d787990a6e1f942ee8cc881ab08cc04a40d38efa303c22483df019e1f6c25382e31bb62f2c078850904ed033e2a187e30a7a1f942a380a706be15b46b08d450dce126c32e87de818711bc3ef40c18ade3ab204fc275013d02be2df80ae8053032c01440bb891e2a3a01fc03f030502de1778248816710cc1ed40af8b6e09b2056ca250d5501360268728814f029c05787d8814f219405680a70142115c13a8717016502be43280a701421e2405785b1016502be43280a710fe02bc059c293111102be43280ad014217a43c4860b0c8a03f4218887b09523b8c2248206815b2194428828f014f02bc42880a7014202b43ec886519fa) (q (ReplayFast.packedGroup 6 0x1c402f8139079a139c17b8043172d017e31086230c36046409288470219012605a805e800316cc2dc8429005e0c8c01d8b990132174c2eb8ae316d605c42cd8b9d04360e74000810f0df90006027809916d602d4069866301f2336c31086230c360b24706800116420434024800480870c545c6403b8b6616e401d8429005e29fc19180fc807700bc2e985d70076010c54684e70672118a021c09914f6175c0808a6701ae010c09e8a63041229c201dca7f024e047439f402f805e02b4535803b08422a32017c0ad0076026430d85a9044a0364083814901c202642e9807106520c7c5be8bcd172e2ed41ca827d00f200bc1318b4d175205cc10c81e5011d041e04c861b0b5202b406c803b020e05262108bc4820f026430d85a9015a0364083803b029201c422a87608293026430d85a9015a036401d80e18626168c2108bb481b316cc2dc8aef0f3601c42d1831315d102e604c8b7914f6076c5ba40ad81f6026430d85a90baa16cc2e985b90f3614ac2a44065813217d201dc5b30b7210ac01d80fb085100ee04c80650076089405c8a7a80cb2bbc032810115950196032811d172501962e987b08077174c01d8af51732048c140403b8c36188421584ed0baa174c2eb84d9004e053438286670076052418b80710a7e019408780ad086e15b466589e703220c7c7614065862e175c013801d0baa174c0328b7f0dca21dc12a80d90d86290c0708a84829b13641ca85d50bae0efc1de830f062e0c441af8c80807700ec0a4ca6b14fe048c2f9403b8bae186c310842b09da136401385d3072a0c5c1df87050cce05240878437050200ea0a4c5d7003a21dc0d0412f825e052453881e5162d05260f38a74825f026453d8b1d03c62ce208bc1e711bd03f62e985d709ce3342058c099163a02d42e9825900c22c5c0878115164209f41328ad4814f026453d831516e5028603885d7007e3452016c02d150e00e4538402d805e00b45934049809202c201dc5d50ba606fc01d4099813235dc2e982790baa175c0df8b210fe21a9c02080a5054e00f414a8b88813316cc2dd85d319da08b41158f2c80e3026403880a1127101c604c80710a8603f435880a71baa344436f8ca10a7a26fa050c53d00e1026604c80a10d62045c05340a18a8601c204cc0710a861ac4053861115f901c6038800f013101c600786b10376093c68886df01fa271403880a0817705144ed889a814b02940978b85018a00742f786470b022b4c2bb8185095a04842428b590466163c0cf89830766247c1a085fd0eaa1d7438986c902aa0dd41e5814d09b6009c05d814882ab04bc2e780c4825f029400e812f014a055409085ef0c8e16042bb8bd3132600843af86d50eba1b243aa87130e5a00740ab8145012a134a0abc58103560d0409084ad0176173c25686290292023421784db0766163c178886b1f02257a01fc433007d0556052801d00421d54090867100421d546888b850ad63bb445e40a5814a00843aa846f041633141fe87ab0ce1054e662846f0a222afc3e6826a814b1444062406780ce02940cd8c0282a32ecc127414d8bf21c3c280400f8242003a034c2351d1a01a20a2c14d12b205144aa88691d3a1d54688824f035e13240db8952829b150c4a9814512aa0fec43441458a6e254c5c2853d12b1050600e8405004d02ae4c985f101563b1c25a412f9a56008201fc439004d00860978b85007e008402c860105461ac421f818d108904be29f803f004201642fe85dd0546051201fc02100b2180421585fd0bba17642d5859908de3e141e085110986099c22880fd1b42266421f86970a0a21f45ea40218bf200fc0978141007e04bc2fe85dd0546053401f8021025d05362a289be825f18042fe85dd054604bc21c80990a7e05165c28a54825f2e14522403f8c0217f42ee8121007e04bc013843301fa14fc5c28a3e825f048430085fd0bba0a8c2178439133e14fc2fc8b85150900fe09086010856175c1ef803f087210f407e82e919fa2a0c7bf84bf008a0b340728ae5025d00fe09085fd007e17745c28a3f0c7e0a341bb88b0807f0484300803f028a2e144b44145887a33f45c28808807f04843008b8513bd00462e4803f1645001e00380108263001c113408f800e023a000c0070001046e003865081f3001c1ac40d3800e1b6a060c1f113e5005600a86450bce3d0c76380f8802b06ec060853d0c5202342858961037606fc45480850486005462140c9947635ea061cd1b0c1604c2012c0db0bce0d2400e842b0c8a0094013894f08b6344404dcdd5112d0096046802505aa007406d85e7069210ac202402581b6179c1a487f50a7a181c01288350062030a049c43501d9024613b8640811b036c046809b012603f45e9853f0a8e28bc06983d30b1e0324262809081a7151c5138bd30a7e22b40db8965012217c44c9824f01a634444ee86df012902460d180908137036c046809301fa151c29f8a39145e0814456856715f9024e2a287f3134d024610288ad04f200c4488408d8122024c07e8989099201640d789a1049e125435c86fb1b9215a404689a481272e14049809b0afe01641e987b513ae046c0628a2d132615a469b81451369046e1e980590afe191c38385810b1e28ac11f88a710ce196c71d890c81372e1408d81af0992275c5108ee501361c1c51585dd0ae2) (ReplayFast.packedGroup 6 0x6ec00480971b6e0264049803a813327f471c8896812f06ec04b87350d86173204bcf5f00110256012829306ee2292048c2951705023e21d807080f314f400440698036012400440258012150c012800901b6005400d890d051e340c6f840258012036c00a801b0c8a01a4048800901b600543da801b004901a600480db002a006c77e81cd00d200962d8802480d31124004402f801200bc1498377019d00be06d8015005d00d600e829500d201e44118ccf1a2219c412880e7049e00d43c182950bc6002444a825b055a12cc0e886e10d8e24bc00383dd0dd6143427b88330a7220d203cc29500121b7415680e90dbe34442a1809b13f501a614a802710621af47374025801200940168009004a00bc00480db0c8a179c21889db112d01962a180088057151c004401b8012150c45381b30486006c0c480da803700242a188a70bd6006c569828d06ed006e0048543114e07245164009801200ac06d80a5024201a4032890d004237ec03c801b0cae099c40f4079801201a401580db0242019448680210ebe1b543aa873b0c3217c44c9895f0f6a01e43238095145a07c42b584f5050a39642a8408d932617c404a407980122e14034802b01b60024090895f121a28ac010863f0eaa1d7c1468d110c321b5469682aa80d301a400481bb163501de290846680d300ac06d80090bbe04844af828f0b8d00ae00480650c5235ac0154065970a0022031c0611d3100ae238895e801300ac51781bb001202341278d110dbe22b46108964801300ac51781bb001227742b68518805700ac09080da801300244b2829300c5002606d86470242019451786110376259412786bf0d72344434c869f1b921b7c59a82050bda00240458a3880cb036c0908f75145d018e1bb88ac80c30a5435e405f85aa01c2027c54312bd01262a1890c80870174042403b8a8e01c201bc1b701d900be2a18832805b150c510401b8ade12ba004cc6f0bda22ac06a863e80030004004802f005a006c215800119ba1d12017c0990c362a4200dc001005e031c19e800100de04cc00d8000805f002404c861b0b51002600480010266174c140402d8fee000200dc135172d00262cd800100120cfc6c280191a7100265c98b970002168c1968b8d062201c2000c009000212b404c85d50c36174c2eb801b064a16a42b9802d03f629c43f880a5009100b604c861b00120c942d4853f00020eb42db802d047600dc1828e6b003617ca016c0010b6616ec1ae83bb0037002419280090002026430d85a90a7e0ca418f830300362ed45be8bc510862cbc03281db177a017c0ff803719a62d8c23480688037002418f85d5003606fc016401b8202002404c8329044a00bc2ea803b0cc6363c0df801b00120c0c04c861b0b5215cc29f8001095a17542e9804300be00dc6698469009d017e04c861b0b5215cc00084ad0baa174c2c0804f8fe201263bc803c8087006c0808009063e00bc000862115722b5408a873915f636440a7838e8077002418780990baa175c030810f022a01dc56f80ff022e02c200dc0990c3616a42b98009063e14fc112802f00020eb418786210baa16dc2e985d7070e010c01d81fb177e08e400d802d0ac61c142cb8667014a1fc405840438012000425686210ba6175c00e83e302ce376200dc00901320c7c29f861b0b5200041d6830f0baa16dc2e985d703f62efc11c85630216006c7dd80a50fe22cb43d38b26807717540df8099044a00b40978043017200ec004830f025e018c3318d811b1e2bac5948b45022a1ce404b81ff03962c2c12b8b5d16a22e8a021c009061e0264112802d025e018c3318d8116e62d0c5938ae9042e072c08a8dc5009100ee004830f0132089409780630cda1a343318d810baa174c05c877516922cb457782170396025c08a80491a3e1fc2017c427000100260048071005e00ec02184e10001010e04c861b0b52168c552402f805e0004270803b801217542e985d7003a3dd4280402f801201c404c861b0b522a2c18885a3150d0026004802f1519002604c85d50bae00240178b7d176a1bc415e8aad1d7a0824597402f88360002004c0010132002420d8b7c801301c4189803b00021754017841b00120df45568209037e2cba004c00100e20c4c01d802f0836109c579859b17a2086c1e8835f016a17542e98bbd056a15241cd8001075a148429886f9169a15340048b630fde2ea201dc00108362f12017c0290003023c03c805f008601c4000803b005e17542eb80a109ae0f341ea82f7009e0c542d985bb0ba616e42148ccb0202048c56380e301ae359c1a58f2c809f166c05a804f0b6616e45e8821b073a10a409180e3175205cc31684bb01f10286047802f0076010c03c80a10b36000402f83a1014e17542e98308814f01c42d985d30bae16e418684290a42029c18a862f0202047456340a7816a013c2e98bd102622ea413182788143023c03c8043005e17542eb82f7070a0af41228ebd0f7602841048aac811f01e40218071005e0ecc04c85d50bae2df405382f70e620e441e680a080f3010c00080fd005d017e0218001005e017c57a807908422f3203cc0991702010c038803b005e17542eb8315176e0bdc1c28731155e0824598405f8b6616e407d80fd0851010e192802e800300bc01d800100860f2c1e980cb18e5010e2ea85d30bae))) (q (q (ReplayFast.packedGroup 6 0x161c2d4401b803614fc0148d7a804314fc2c38647031614dc29e80150036025405b863f00e208fc14680c701aa33641698020803718fc033822d00f617b46bd85870c8e182c00d8ec7019a062c483819f0846013a033c63f0192161c04a86470c1616a41e283d10a7a14dc5b08015033e005c2b384f300ce238400e80d51d0d019e32385870a7a14dc00a80c90b520f1431f83d116c2067c00b84f30a7e0254312806711d602d4009808d1952002424681a680cf191c2c3853d132618fc13c80c90b520f141e88b610a6e01ec0df806680f7161c32385370a7a005403d85a906fa2ec46d7801680f701ec31f8d7b045a02fc2684095812e099c04a846f017217bc02c80150142144400b84f30ace191c06083c28143144404a846f0012005c1a18095002e016400a870f037615cc18040978e1e162c2f78d1b01e6054a01bc3b500e1008665880b0802f028400b8037052602841bb8020802b005404b40c1802a0302039c01500e5035e00a820481ab00543f840d3802a1262065c015168d031e00a89ec818b00540b240c3802a1f1a05cc0151f0502de00a8ee0816b00543e040b3802a23e2058c0151295029600a89e6814300544c0409b802a22da046c0150f2101a600a89f680cb005450f4045802a224a01bc01514c100ae00a8874804b00544504021802a232200bc015002e04847ba8096802f00544c08017050e0ddc464401b895601a200bc0150036293400b848d0135006e00a87d30415005e00a8a4d002e006c00a8121168d006e00a86fb02421fc200bc48b091a00245348e32802b02c40108017170a0054058801b004a2e140158037052e0ddc4b9403780562fcc012402b8162008402087be802f006c04685f9014a00ac00b85f1095218340908581132600b42a481ab05d201941f6845d0666013c01b4017805617c405284a9003602342fc801701ee04842c08993005a152419981f503a606aa015c0a500560114046401b804214dc5c2853f003500ae174802a80430084012408d804a0314010c67d004100960588b85004a029446080a1113610bc6858d5f10dd00965c280b1014212a4012888f092a147c377402581622e1405988c110de1e2c05082e9004a00843aa875f1bf6186436a808d117a15ac63b890f027627d400440b3970a02c405085f919fa0374697886e816317e4057c1211ad502860508b85016202bc4378b850f1600846af820b118102c65c288b1015f0284400802081430284056c1210fa902860628b850bf2006c458885b031a03744cd80a11135029e2418008814712a403483e11632050c0b0811e81431294327860d008e05647b8409984ae141c4a6409792ee025c35b809881370024146864708d1025e04b89770bde2b4c1468098812f295c04b897681330ddc45f4097839222fa04ac44f01de1c5a01dc2d30075000600080c2812700046a940798002028a034c0010d5d019600085b4808b000402240638002183a030c0011629013e0008b04809300045ad40478002189a01fc0010ba100de1e7856101ae0a040574035893a0022015c0250bf2003a012cb85003701c400d88d9004a25a421c86a71d4d009600d802500e2099c2fc82a1122633f4222827f101210fc641401b804a006c13380710056245421c80411cc500ae012802b051e33f47408e5a805b160470b402b8036099c012401b804a01c4015802d003610fc7b0401b80363a9c3aa875f0c321b5411e402d805600b401a8e811ce900d667e8024805b00ac038818d052a0ddc067843f1ce900ae038802512463e4421f8cfd0ff100960388025021e0294062802b028a1e7c46c89790866006c6fa87550ea6039c0758d110e121b144898f230ee634d412e81d1095a05c42b9802d1c360b3c003402d801236fc0598944805700ac0c6803e8057029448987b7003500960388999014a009401587f9136e396c404402b8bb6029400d875f0daa11cc0a28d51120100960528923108a266c509401b9a16133200ac923007a2c6a004c0090a86006c4af8037002a051401a886a802b002400d895f002a036c01288d5005601c401683b3006e06344ae864b052e0a8421684570a7a011c4358f3718cd00de00d895f003621ac00d8805005601c402e802511aa0024096853d12c100b600d895f10d600dc402802d005601c400d814505aa10d418c4037805601c400d886b0012009446a8035028a0b5429e896109e2071c28a81030e5500d6012801b11aa00243e1853d07b20d9c4b0402d801212a47778f63059a037a012c01b005601c4004886b004a201401a895d087600dc0168144806f00ac038801b004a201401a895d087601e43ce800909523bbc7b18449059a154c07284b91bde02dc4af4035801200d400d807900561e747778b25059a03946f7846112bd00d6004801b10d600ac0388025100a051421a802d806e013a012c5250011006e00d8009004a005403180da8037002400d85250012009400a80db0332215a012c06500d2009414a8377114d009606d80090a86229c03486bb06ee3524515401b8012009401684d700c2006c04980350091024e030801b00120124254802500123d9c36e4061804a00be0dd8c7e805b0024049801b009200bc0498025005a01842c1402d805a0022017c093003600242a1804913f600bc09f802481270254004853d005e) (ReplayFast.packedGroup 6 0x15400b800d009e007c210841b00422a6473880ad019e00fc3298c1500362ecc0184021802e013c004805b0042106c645800d003e033c01f801b004d008600b804f001a3e7465b401d8026012c727826f1ad209a2007c01301520b9c0074013802e108401a8017009e0184016805d000202b4010803f006e147c009801f003a2ee43388c470eee2ecc02086a71b16006e00d8028802702b4000801705ee004c20480cf05420de41854037815a06fa010c02d015a00843298017061a00347ce4021805a018402e8063026e16940048017009a000425e8021058a00dc095406383be07740548023061900de01b83ae80bb12ac0308001008a02b40df80650b82018c763805c80cb01940ee80231531019600080ad037e011403085a500c70a8425e813706f231d4622820900923012030cda7002d01765a08cb7070d00de01b80990a0e23ea013c027028100ce000803e804f00cc013400f834a003a02cc275001d013e229800e809b180c007404b8bd6003a022c64b001d004e22f800e8013003c2a38008801b115c0074009801e329c0078ca3001e150c0068c87003e0114009803509562d0420d80090711003600f800c8013052c004400d801e01140268c490a860032023c30d003e39c2004c07100110116007804b009e2c4c0ac802b008a056c5ca8605008d013e007802b003e34f42108c910066023c013404b972a043c025802d001e3d1c0de8a9503b205e42a081a48097043c09481471e8e304c6158113067e324201fc00f0a8623042b7800f0376093c35f8699003e228c6f68b3500be150446340358a7a003a016cd3d001d006e258801a805312b425880291682029a015c547001d00965f38c4503ce31d200bcca3001d005601d81ec801f007c007801d006a012a007c001001e01940128016801f003c01586bf0d3201646e8801480570944074818d00e5005e0078035002e01640348014802f00d400e86130d8600aa007c03f028a0b3401a800f00561afc361869f106e184c058848f003a0f2c33f8059005a0d0400a8885002d00ae776802a807f000401f8065004b0a4c1bb8024801f017c0078014807f0b3401a8063007e02b400a81bf00be0b5c027818d00e60a040748c0900ba095465f801680bb0174030853f02c2035c5b7807a809f00d400e804e80c7124c025c6fb007f02b406a4035815e15bc00a403197ba30640888c08805b00d40168386803f00fc0df8cfd003e00c413f803f0002031415080d5188901166158c91022a33745f5403f817a003c018c449003e17a4018401f803e150c00f800f0a8a007e25480451dc601d403c801f0f423c1413387cb0f16331c5fd401f81120114771807500c601e4072803f0c1606fc19b801f08d900fe022803f0a8e192c4708d44807f0f7c04480451dc6012c0b0803f0a060b042a3804505fe351200fc083003e00f201fc5f7007d007e12881f10d7e1db434f8293003e14f4045408394b225d40cc88bc80eb027c03a403f807e0af47da4079808a3b8c16680df0111018e078804b0bee0f7c28481fd0586018a03accf5063e01e2022c0150112039407880f7008a01d400b84f30196339a03ac3510a121bcc26a4045811203dc07880e5018e011454182e1059a02342848017002a0354748404599fa0224140844d00e6005406a81bf1ada01d402280830135023600a80c31bd902267b183df08260b34084801480d306ec6f6405d815e12942558029002a0004044856d01a6011405280b100d201746ea8f9705261ae40f78c9b033e18cc06b40898916035437d407180e23232009c01305a101d601d8bdc80e3324c2358c3480bb06dc00a405b862601c202bc05700e1010e02d8070807701740384033886a01c2004c487001100b61a980088053127c004401b87ce0022008c5bd0021001e02880068027142c28240018002264c009801b19da163a00dc0130002264c04685e7005a2f4c15c4013800200a404685470a86025432389eb0956006c019801319ea3c1200dc08d0a8600a44f585470036191c07a89c880530004046854700e2150c01d801b012a191c03a8029004e33d45d981510d7e1a64021883b1162090c02e808880872cd44598043107900a604686470a8e00a400d80f48053023403a854300523bbc05d4029811a025401481b71a0e37b4680801c805300ec4c9808d0bce025432380291eea2dec0dd801d092a123436f8ded00120ab41668ca9051a028c569889080eb00ec04a83f1003a02342f385430c8e013c03a84311786003203ac09507e201d201dc03b011b006c06b8121002a021e278856f010d00ee2a38543003600ec0498467051a1a9c04b86a70119025e3b789748127000401d85e70a86191c6cb8ad30ae6024c437808112e9024e2a186a70076179c569808d90ba3ab201dc0010bce150c00d86a70f4625cc045856f1bda2b4c166803b053a251c05580331a31022e4388973057625ea03dcafd0089019e42e887315fa25ea027cbb30df50086049830c800300842a385e700360002018c3df0f860d22014c1bb049e1afc35c869f1b92022a010c0290bde0484010801b005a2b4c0c2854907962d642c740298036035c00b84f50242005406a80cb1eed008600d80d700420114059802904f200c2014c01b046d008605780d5002a15b400d8ead01ad006e32380210036)) (q (ReplayFast.packedGroup 4 0x6dc0a2824f0d7e1a64015805f1a81003601a800510e1001e002803512e5001600f8087000a00cc0038003000202b442280bb12f200f4074824304aa1afc356802b0029001e0028033010e02b400089790d76248a002c0870bc200140068007015a21bc0078e6d10b5003e00180cf01d2003c4668630801f02b4149886e800f001c1498005048601fa003c0ad010e00142908081000e25d2006c00d003e021c0568cba801b007c0a280050bc2014a005c05f021100260db8090800f00ac2334005805601dc31485750a4202b4041802f00cd000e02c8001005a00d40018017001a013c05680070842106c004800b000a0274007806f097900160098257008e0c3400c82b300da2fa45ed8bef17b200e4028817101a20414347811b032a065c0028bbf17c1002e009801117ba003c3de4009802606bc3298011001e0c32003c0ad008a000c00b800d009e007c19a8767097a2f740de804919da2f5c1048be48007005c0278003003600ec02b800b0012016c0568017001a013c210841b001e32dc023830d1852322c60882b30ca605c40688c470362001a005c01b002e088c00b804f008600ec02a80130b4a166c0568017001a013c00f825708362d0454c82c7004639c4329801d001601ac09b872f00fa3254068802502de0e741cd8c8e8037) (ReplayFast.packedGroup 2 0x2b015a00d4003800500160044000800d002e0054001800f0012004a00bc007000a002c008800f00760212005c0010016001445d8a550332001a00ac01f1051004e00f89028023007c506400f803e2272006c01f1431001e00f8007001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25497 : (runProg 6 (evenMask 217) (s25497,get4 s25497 0) p25497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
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
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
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
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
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
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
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
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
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
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  intro h22 h26 h28 h29 h30 h64 h78 h80 h84 h90 h93 h96 h99 h107 h116 h118 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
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
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u86 := (R u22 Z1076 22)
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
  have good : Claims4 f s25497 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4826 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 Z1079 22),Z5767,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z2160 u58 58),Z6976,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5132 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5992 u28 28),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2339,Z7708,Z2339,Z2339⟩,Z3388⟩,⟨⟨(R Z517 u43 43),Z5467,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1764,Z6248,Z1764,Z1764⟩,(R u121 Z2544 121),Z3689⟩,⟨⟨(R u71 Z746 71),(R Z5648 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1957,Z6522,Z1957,Z1957⟩,(R u120 Z2853 120),(R Z4000 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4853,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),Z5817,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 (R u99 Z2224 99) 107),Z7234,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z325 71),(R Z5155 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1601 u93 93) u96 96),Z6056,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,(R u126 Z2386 126),Z3498⟩,⟨⟨(R u80 Z577 80),Z5495,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u99 Z1848 99),(R Z6362 u28 28),(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2613,Z3756⟩,⟨⟨(R u65 Z847 65),Z5680,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6572,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u120 (R u116 Z2921 116) 120),(R Z4448 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4887,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1183 22),Z5839,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R Z2264 u43 43),Z7517,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3261⟩,⟨⟨(R u71 Z364 71),(R Z5182 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1695 65),(R Z6130 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2430,Z3569⟩,⟨⟨(R Z621 u14 14),(R Z5600 u96 96),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1871,Z6416,Z1871,Z1871⟩,(R u116 Z2700 116),Z3818⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z5703,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z2056 u56 56),Z6664,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u121 Z2956 121),Z4668⟩⟩,⟨⟨⟨Z163,(R Z5100 u84 84),Z163,Z163⟩,⟨Z1372,Z5871,Z1372,Z1372⟩,⟨Z2287,(R Z7593 u28 28),Z2287,Z2287⟩,Z3341⟩,⟨⟨(R u65 Z430 65),(R Z5442 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1740,Z6192,Z1740,Z1740⟩,(R u80 Z2489 80),Z3616⟩,⟨⟨(R u78 Z695 78),(R Z5627 u96 96),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1925,Z6476,Z1925,Z1925⟩,(R Z2767 u118 118),Z3866⟩,⟨⟨Z971,Z5732,Z971,Z971⟩,⟨(R u121 Z2115 121),(R Z6819 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3029 57),(R Z4761 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4832 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u22 Z1088 22),Z5772,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2177,(R Z7085 u28 28),Z2177,Z2177⟩,Z3120⟩,⟨⟨(R u78 Z291 78),(R Z5137 u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z6008,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2346,(R Z7744 u28 28),Z2346,Z2346⟩,Z3417⟩,⟨⟨(R u107 Z535 107),Z5472,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u107 (R u99 Z1805 99) 107),Z6264,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,(R u121 Z2551 121),Z3708⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z5655,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R Z1973 u118 118),(R Z6534 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u120 Z2859 120),(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4863,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1158 71),Z5822,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2238 107),(R Z7249 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3211⟩,⟨⟨(R u71 Z332 71),(R Z5167 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1605 u93 93),Z6080,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u126 (R u78 Z2393 78) 126),Z3505⟩,⟨⟨(R u80 Z583 80),Z5502,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z6378,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,(R u116 (R u99 Z2642 99) 116),Z3763⟩,⟨⟨(R u65 Z854 65),Z5686,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2018 71),Z6586,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u120 (R Z2928 u118 118) 120),Z4524⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4899,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1276 121),Z5845,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2271 107),(R Z7526 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5188 u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u65 Z1703 65),Z6148,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u107 Z2438 107),Z3579⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z5604 u96 96),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1895,Z6430,Z1895,Z1895⟩,(R u116 (R Z2716 u84 84) 116),Z3833⟩,⟨⟨Z932,Z5710,Z932,Z932⟩,⟨Z2067,Z6686,Z2067,Z2067⟩,(R u121 Z2960 121),Z4691⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z5117 u84 84) u96 96),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1388,Z5960,Z1388,Z1388⟩,⟨Z2304,(R Z7633 u28 28),Z2304,Z2304⟩,Z3355⟩,⟨⟨(R u26 Z456 26),Z5450,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1749,Z6202,Z1749,Z1749⟩,(R u80 Z2499 80),Z3632⟩,⟨⟨(R u7 Z716 7),(R Z5632 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1931,Z6492,Z1931,Z1931⟩,(R u62 Z2780 62),Z3875⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5737,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6840 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u121 (R u107 Z3047 107) 121),(R Z4766 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4838,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u22 Z1102 22) u30 30),Z5777,(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨Z2186,(R Z7129 u28 28),Z2186,Z2186⟩,(R u62 Z3191 62)⟩,⟨⟨(R u7 Z308 7),(R Z5144 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u29 Z1556 29),Z6020,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u62 Z2356 62),(R Z7759 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3425⟩,⟨⟨Z548,Z5486,Z548,Z548⟩,⟨Z1829,Z6280,Z1829,Z1829⟩,(R (R Z2581 u52 52) u58 58),Z3733⟩,⟨⟨(R (R u80 Z809 80) u96 96),Z5661,(R (R u80 Z809 80) u96 96),(R (R u80 Z809 80) u96 96)⟩,⟨Z1977,(R Z6548 u28 28),Z1977,Z1977⟩,Z2866,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4876,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1167 71),Z5827,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2255,Z7326,Z2255,Z2255⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z337 7),(R Z5172 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6092,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,Z2404,Z3531⟩,⟨⟨Z588,(R Z5588 u96 96),Z588,Z588⟩,⟨Z1857,Z6390,Z1857,Z1857⟩,(R u116 (R u99 Z2649 99) 116),Z3780⟩,⟨⟨(R u26 Z866 26),Z5691,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u71 Z2023 71),Z6608,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z4560⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5090 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5852,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2275 107),Z7535,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3319⟩,⟨⟨(R u1 Z389 1),(R Z5432 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1723,Z6168,Z1723,Z1723⟩,(R u107 Z2444 107),Z3594⟩,⟨⟨(R u78 Z684 78),(R Z5610 u96 96),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1903,Z6440,Z1903,Z1903⟩,(R Z2741 u61 61),Z3854⟩,⟨⟨Z942,Z5715,Z942,Z942⟩,⟨(R u120 Z2072 120),Z6698,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z2964 121),Z4707⟩⟩,⟨⟨⟨Z194,(R (R Z5122 u84 84) u96 96),Z194,Z194⟩,⟨Z1392,Z5974,Z1392,Z1392⟩,⟨(R Z2318 u61 61),Z7674,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3373⟩,⟨⟨(R u78 Z473 78),Z5456,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1755,Z6216,Z1755,Z1755⟩,(R u57 Z2509 57),Z3658⟩,⟨⟨(R u7 Z723 7),(R Z5637 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1939,Z6500,Z1939,Z1939⟩,(R u62 (R u22 Z2792 22) 62),Z3879⟩,⟨⟨(R u29 (R u22 Z1032 22) 29),Z5745,(R u29 (R u22 Z1032 22) 29),(R u29 (R u22 Z1032 22) 29)⟩,⟨Z2136,(R Z6847 u28 28),Z2136,Z2136⟩,(R u121 Z3057 121),Z4802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4845,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1137 7),Z5782,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 (R u99 Z2217 99) 107),(R Z7205 u28 28),(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u71 Z320 71),(R Z5150 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1578,Z6036,Z1578,Z1578⟩,(R u126 Z2377 126),Z3441⟩,⟨⟨(R u80 Z573 80),Z5490,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R Z1844 u52 52),Z6352,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R (R Z2586 u52 52) u58 58),Z3752⟩,⟨⟨(R u1 Z823 1),Z5667,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1992 7),(R Z6558 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u120 (R u116 Z2909 116) 120),Z4332⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1174 71),Z5833,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2259,(R Z7491 u28 28),Z2259,Z2259⟩,Z3257⟩,⟨⟨(R u7 Z344 7),(R Z5177 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1677 1),Z6114,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2425,Z3563⟩,⟨⟨Z596,(R Z5593 u96 96),Z596,Z596⟩,⟨(R u116 Z1861 116),Z6406,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u116 Z2694 116),Z3801⟩,⟨⟨(R u26 (R u22 Z881 22) 26),Z5696,(R u26 (R u22 Z881 22) 26),(R u26 (R u22 Z881 22) 26)⟩,⟨Z2052,Z6628,Z2052,Z2052⟩,(R u121 Z2952 121),Z4632⟩⟩,⟨⟨⟨Z159,(R Z5095 u84 84),Z159,Z159⟩,⟨Z1358,Z5859,Z1358,Z1358⟩,⟨Z2280,(R Z7588 u28 28),Z2280,Z2280⟩,Z3326⟩,⟨⟨(R u65 Z418 65),(R Z5437 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1734,Z6182,Z1734,Z1734⟩,Z2459,Z3611⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R Z5615 u96 96),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨Z1921,Z6460,Z1921,Z1921⟩,Z2757,Z3861⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5727,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z2083,(R Z6738 u28 28),Z2083,Z2083⟩,Z3018,(R Z4756 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5127 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5984,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2330,(R Z7693 u28 28),Z2330,Z2330⟩,Z3382⟩,⟨⟨(R Z490 u90 90),Z5462,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1760,Z6232,Z1760,Z1760⟩,(R u121 Z2535 121),Z3668⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5642 u96 96),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1950,Z6514,Z1950,Z1950⟩,(R Z2848 u56 56),Z3883⟩,⟨⟨(R (R Z1073 u86 86) u93 93),Z5761,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2151,(R Z6949 u28 28),Z2151,Z2151⟩,Z3071,Z4807⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4828 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u22 Z1082 22),Z5768,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2161 u58 58),(R Z6982 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R u116 Z3105 116)⟩,⟨⟨Z247,(R Z5133 u84 84),Z247,Z247⟩,⟨(R u29 Z1461 29),Z5994,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2342,(R Z7737 u28 28),Z2342,Z2342⟩,Z3412⟩,⟨⟨(R Z518 u43 43),Z5468,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u107 (R u99 Z1793 99) 107),Z6252,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,(R u121 Z2547 121),Z3690⟩,⟨⟨(R u71 Z748 71),(R Z5649 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1961,Z6524,Z1961,Z1961⟩,(R u120 Z2854 120),Z4017⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4860,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),Z5818,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z7238 u28 28),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z326 71),(R Z5156 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1602 u93 93) u96 96),Z6060,(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,(R u126 Z2388 126),Z3500⟩,⟨⟨(R u80 Z578 80),Z5498,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u99 Z1849 99),(R Z6364 u28 28),(R u99 Z1849 99),(R u99 Z1849 99)⟩,Z2626,Z3757⟩,⟨⟨(R u65 Z849 65),Z5681,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2012 71),Z6578,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u120 (R u116 Z2922 116) 120),(R Z4452 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4892,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1193 22),Z5841,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R Z2266 u43 43),Z7518,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3263⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5183 u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z6132 u28 28),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u107 Z2433 107),Z3570⟩,⟨⟨(R u78 Z629 78),(R Z5601 u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1879,Z6418,Z1879,Z1879⟩,(R u120 (R u116 Z2703 116) 120),Z3823⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5704,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2058,Z6672,Z2058,Z2058⟩,(R u121 Z2957 121),Z4675⟩⟩,⟨⟨⟨Z164,(R Z5101 u84 84),Z164,Z164⟩,⟨Z1373,Z5954,Z1373,Z1373⟩,⟨Z2294,(R Z7594 u28 28),Z2294,Z2294⟩,Z3351⟩,⟨⟨(R u65 Z431 65),Z5444,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1743,(R Z6194 u28 28),Z1743,Z1743⟩,(R u80 Z2490 80),Z3618⟩,⟨⟨(R u78 Z696 78),(R Z5628 u96 96),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1926,Z6478,Z1926,Z1926⟩,(R Z2769 u118 118),Z3868⟩,⟨⟨Z973,Z5733,Z973,Z973⟩,⟨(R u121 Z2117 121),Z6825,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3031 57),(R Z4762 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4834 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u22 Z1089 22),Z5773,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2180,(R Z7097 u28 28),Z2180,Z2180⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨(R Z296 u86 86),(R Z5138 u84 84),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z6010,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2348,(R Z7745 u28 28),Z2348,Z2348⟩,Z3420⟩,⟨⟨(R u107 Z538 107),Z5481,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u107 (R u99 Z1808 99) 107),Z6270,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,Z2560,Z3713⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z5656,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨(R Z1974 u118 118),(R Z6536 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u120 Z2860 120),(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4864,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1161 71),Z5823,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,(R Z7252 u28 28),Z2242,Z2242⟩,Z3228⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5168 u84 84),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6084,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u126 (R u78 Z2394 78) 126),Z3509⟩,⟨⟨(R u80 Z584 80),Z5504,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u99 Z1853 99),Z6380,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u116 (R u99 Z2645 99) 116),Z3775⟩,⟨⟨(R u65 Z856 65),Z5687,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2019 71),Z6588,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2939 57),Z4532⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4900,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1277 121),Z5846,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2272 107),(R Z7527 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5189 u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u65 Z1704 65),Z6150,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u107 Z2439 107),Z3589⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z5606 u96 96),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1897,Z6432,Z1897,Z1897⟩,Z2719,Z3835⟩,⟨⟨Z938,Z5711,Z938,Z938⟩,⟨(R u120 Z2068 120),Z6688,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u121 Z2961 121),Z4692⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5119 u84 84) u96 96),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1389,Z5962,Z1389,Z1389⟩,⟨Z2310,(R Z7643 u28 28),Z2310,Z2310⟩,Z3357⟩,⟨⟨(R u26 Z460 26),Z5452,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1750,Z6210,Z1750,Z1750⟩,(R u80 Z2500 80),Z3633⟩,⟨⟨(R u7 Z719 7),(R Z5633 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1935,(R Z6494 u28 28),Z1935,Z1935⟩,(R u62 (R u22 Z2781 22) 62),Z3876⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5739,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6843 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u121 Z3048 121),(R Z4767 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4839,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,Z5778,Z1129,Z1129⟩,⟨Z2187,(R Z7132 u28 28),Z2187,Z2187⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u7 Z309 7),(R Z5146 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u29 Z1557 29),Z6026,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u62 Z2360 62),(R Z7760 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3427⟩,⟨⟨Z550,Z5487,Z550,Z550⟩,⟨Z1831,Z6284,Z1831,Z1831⟩,(R (R Z2582 u52 52) u58 58),Z3735⟩,⟨⟨Z811,Z5664,Z811,Z811⟩,⟨(R u7 Z1981 7),(R Z6550 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2868,(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4877,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1169 71),Z5828,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2256,Z7337,Z2256,Z2256⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z338 7),(R Z5173 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1659,Z6100,Z1659,Z1659⟩,Z2411,Z3534⟩,⟨⟨(R u80 Z589 80),(R Z5590 u96 96),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u116 Z1858 116),Z6392,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u99 Z2651 99),Z3782⟩,⟨⟨(R u26 (R u22 Z875 22) 26),Z5692,(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,⟨Z2030,Z6610,Z2030,Z2030⟩,(R u121 Z2949 121),Z4571⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5091 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5855,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u107 Z2276 107),(R Z7568 u28 28),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3320⟩,⟨⟨(R u1 Z392 1),(R Z5433 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1724,Z6172,Z1724,Z1724⟩,(R u107 Z2446 107),Z3595⟩,⟨⟨(R u78 Z686 78),(R Z5611 u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1905,Z6448,Z1905,Z1905⟩,(R Z2743 u61 61),Z3858⟩,⟨⟨Z943,Z5716,Z943,Z943⟩,⟨(R u120 Z2073 120),Z6700,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u126 (R u121 Z2992 121) 126),Z4716⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5123 u84 84) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1393,Z5976,Z1393,Z1393⟩,⟨(R Z2319 u61 61),Z7678,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3375⟩,⟨⟨(R u78 Z479 78),Z5457,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1756,Z6218,Z1756,Z1756⟩,(R u57 Z2512 57),Z3661⟩,⟨⟨(R u7 Z725 7),(R Z5638 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1940,Z6502,Z1940,Z1940⟩,Z2825,Z3880⟩,⟨⟨Z1062,Z5748,Z1062,Z1062⟩,⟨Z2141,Z6920,Z2141,Z2141⟩,(R u121 (R u107 Z3058 107) 121),Z4803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4847,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1139 7),Z5784,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 (R u99 Z2220 99) 107),Z7211,(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z321 71),(R Z5151 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1597,Z6040,Z1597,Z1597⟩,(R u126 Z2380 126),Z3443⟩,⟨⟨Z574,Z5492,Z574,Z574⟩,⟨(R u99 Z1845 99),Z6356,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u116 Z2589 116),Z3753⟩,⟨⟨(R u65 Z840 65),Z5668,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1993 7),(R Z6560 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u120 (R u116 Z2910 116) 120),Z4367⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1175 71),Z5834,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2260,(R Z7502 u28 28),Z2260,Z2260⟩,Z3258⟩,⟨⟨(R u71 Z361 71),(R Z5178 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u1 Z1678 1),Z6116,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R Z2426 u43 43),Z3564⟩,⟨⟨Z599,(R Z5596 u96 96),Z599,Z599⟩,⟨Z1862,Z6408,Z1862,Z1862⟩,(R u116 Z2695 116),Z3803⟩,⟨⟨(R u26 (R u22 Z882 22) 26),Z5698,(R u26 (R u22 Z882 22) 26),(R u26 (R u22 Z882 22) 26)⟩,⟨(R Z2053 u56 56),Z6656,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 Z2953 121),Z4636⟩⟩,⟨⟨⟨Z160,(R Z5096 u84 84),Z160,Z160⟩,⟨(R (R Z1363 u25 25) u28 28),Z5862,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨Z2281,(R Z7589 u28 28),Z2281,Z2281⟩,Z3333⟩,⟨⟨(R u65 Z421 65),(R Z5438 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1735,Z6184,Z1735,Z1735⟩,(R Z2475 u64 64),Z3613⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R Z5616 u96 96),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨Z1922,Z6464,Z1922,Z1922⟩,Z2758,Z3862⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5728,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u57 Z2089 57),(R Z6754 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3019 57),(R Z4757 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5128 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5986,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2332,(R Z7694 u28 28),Z2332,Z2332⟩,Z3384⟩,⟨⟨Z493,Z5463,Z493,Z493⟩,⟨Z1761,Z6238,Z1761,Z1761⟩,(R u121 Z2538 121),Z3672⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5643 u96 96),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1951,Z6516,Z1951,Z1951⟩,(R Z2849 u56 56),Z3886⟩,⟨⟨(R (R Z1074 u86 86) u93 93),Z5762,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2154,Z6950,Z2154,Z2154⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4830 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u22 Z1083 22),Z5769,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2162 u58 58),(R Z6992 u28 28),(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u116 Z3114 116)⟩,⟨⟨(R Z269 u14 14),(R Z5134 u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5996,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨Z2344,(R Z7738 u28 28),Z2344,Z2344⟩,Z3413⟩,⟨⟨(R Z519 u43 43),Z5469,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u107 (R u99 Z1796 99) 107),(R Z6256 u28 28),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,(R u121 Z2548 121),Z3691⟩,⟨⟨(R u71 Z751 71),(R Z5652 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1963,Z6530,Z1963,Z1963⟩,(R u120 Z2855 120),Z4020⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4861,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1148 7),Z5819,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 (R u99 Z2230 99) 107),Z7244,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z330 71),(R Z5165 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z6062 u28 28),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,(R u126 (R u78 Z2390 78) 126),Z3501⟩,⟨⟨(R u80 Z579 80),Z5499,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u116 (R u99 Z1850 99) 116),Z6368,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,Z2631,Z3759⟩,⟨⟨(R u65 Z851 65),Z5683,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2013 71),Z6580,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u120 (R u116 Z2923 116) 120),(R Z4464 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4893,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1207 u56 56),Z5842,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 Z2269 107),(R Z7522 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u71 Z366 71),(R Z5185 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6136,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,Z2435,Z3572⟩,⟨⟨(R u78 Z632 78),(R Z5602 u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1893,Z6426,Z1893,Z1893⟩,(R u120 (R u116 Z2704 116) 120),Z3824⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),Z5707,(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R u120 Z2059 120),Z6674,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u121 Z2958 121),Z4679⟩⟩,⟨⟨⟨Z166,(R (R Z5115 u84 84) u96 96),Z166,Z166⟩,⟨Z1375,Z5956,Z1375,Z1375⟩,⟨Z2295,(R Z7596 u28 28),Z2295,Z2295⟩,Z3352⟩,⟨⟨Z440,Z5447,Z440,Z440⟩,⟨Z1744,(R Z6196 u28 28),Z1744,Z1744⟩,(R u80 Z2495 80),Z3619⟩,⟨⟨(R u78 Z703 78),(R Z5630 u96 96),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1928,Z6480,Z1928,Z1928⟩,(R Z2770 u118 118),Z3873⟩,⟨⟨Z976,Z5734,Z976,Z976⟩,⟨(R u121 Z2119 121),(R Z6829 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3033 57),(R Z4763 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4836 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u22 Z1098 22) u30 30),Z5774,(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨Z2183,(R Z7118 u28 28),Z2183,Z2183⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u7 Z304 7),(R Z5141 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1553,Z6014,Z1553,Z1553⟩,⟨(R u62 Z2351 62),(R Z7754 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3422⟩,⟨⟨(R Z540 u67 67),Z5482,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6272,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,Z2567,Z3715⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z5657,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨(R Z1975 u118 118),(R Z6538 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z2862,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1163 71),Z5824,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2253,(R Z7254 u28 28),Z2253,Z2253⟩,Z3231⟩,⟨⟨Z334,(R Z5170 u84 84),Z334,Z334⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6086,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,Z2401,Z3512⟩,⟨⟨(R u80 Z585 80),Z5505,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6382,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,(R u116 Z2646 116),Z3776⟩,⟨⟨Z859,Z5688,Z859,Z859⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6592,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u57 Z2940 57),Z4535⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4903,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5848,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2273 107),(R Z7528 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z370 71),(R Z5192 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1712,Z6152,Z1712,Z1712⟩,(R u107 Z2440 107),Z3591⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R Z5607 u96 96),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1898,Z6434,Z1898,Z1898⟩,Z2735,Z3837⟩,⟨⟨Z940,Z5712,Z940,Z940⟩,⟨(R u120 Z2070 120),Z6690,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u121 Z2962 121),Z4695⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z5120 u84 84) u96 96),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1390,Z5964,Z1390,Z1390⟩,⟨Z2313,(R Z7648 u28 28),Z2313,Z2313⟩,Z3359⟩,⟨⟨(R Z462 u14 14),Z5453,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1751,Z6212,Z1751,Z1751⟩,Z2501,Z3635⟩,⟨⟨(R u7 Z720 7),(R Z5634 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1936,(R Z6496 u28 28),Z1936,Z1936⟩,(R u62 Z2789 62),Z3877⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5741,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2126 121),(R Z6844 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3055 121),(R Z4800 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4842,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1132 7),Z5779,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2188,(R Z7134 u28 28),Z2188,Z2188⟩,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z317 7),(R Z5147 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1560,Z6028,Z1560,Z1560⟩,⟨(R u62 Z2362 62),(R Z7767 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3428⟩,⟨⟨Z555,Z5488,Z555,Z555⟩,⟨Z1833,Z6292,Z1833,Z1833⟩,(R (R Z2584 u52 52) u58 58),Z3737⟩,⟨⟨(R u1 Z814 1),Z5665,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1986 7),(R Z6552 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2869,(R Z4319 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4878,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1171 71),Z5830,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2257,(R Z7357 u28 28),Z2257,Z2257⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u7 Z340 7),(R Z5174 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1666 1),Z6102,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2417,Z3545⟩,⟨⟨(R u80 Z590 80),(R Z5591 u96 96),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1859,Z6400,Z1859,Z1859⟩,(R u99 Z2658 99),Z3783⟩,⟨⟨(R u22 Z877 22),Z5693,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z2041,Z6614,Z2041,Z2041⟩,(R u121 Z2950 121),Z4628⟩⟩,⟨⟨⟨Z141,(R Z5092 u84 84),Z141,Z141⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5856,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2277 107),Z7572,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3322⟩,⟨⟨(R u1 Z398 1),(R Z5435 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1726,Z6178,Z1726,Z1726⟩,Z2451,Z3596⟩,⟨⟨(R u78 Z687 78),(R Z5612 u96 96),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1919,Z6452,Z1919,Z1919⟩,(R Z2744 u61 61),Z3859⟩,⟨⟨Z958,Z5725,Z958,Z958⟩,⟨(R u120 Z2076 120),Z6708,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4753 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5125 u84 84) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1430,Z5978,Z1430,Z1430⟩,⟨(R Z2320 u61 61),(R Z7688 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3376⟩,⟨⟨Z481,Z5458,Z481,Z481⟩,⟨Z1758,Z6222,Z1758,Z1758⟩,(R u57 Z2518 57),Z3663⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5639 u96 96),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1945,Z6510,Z1945,Z1945⟩,Z2836,Z3881⟩,⟨⟨(R (R Z1070 u86 86) u93 93),Z5749,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2147,Z6926,Z2147,Z2147⟩,(R u121 Z3059 121),Z4805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4848,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1141 7),Z5785,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2221 107),(R Z7217 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z322 71),(R Z5152 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1598,Z6048,Z1598,Z1598⟩,(R u126 Z2382 126),Z3445⟩,⟨⟨Z575,Z5493,Z575,Z575⟩,⟨(R u99 Z1846 99),Z6358,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u116 Z2602 116),Z3754⟩,⟨⟨(R u65 Z843 65),Z5670,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1997 7),(R Z6566 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u120 (R u116 Z2911 116) 120),(R Z4440 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4884,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1177,Z5837,Z1177,Z1177⟩,⟨Z2261,(R Z7512 u28 28),Z2261,Z2261⟩,Z3259⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5179 u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6120,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R Z2427 u43 43),Z3566⟩,⟨⟨(R u29 Z615 29),(R Z5597 u96 96),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u116 Z1863 116),(R Z6410 u28 28),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u120 (R u116 Z2697 116) 120),Z3805⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z5700,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R Z2054 u56 56),Z6658,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u121 Z2954 121),Z4645⟩⟩,⟨⟨⟨Z161,(R Z5097 u84 84),Z161,Z161⟩,⟨(R (R Z1364 u25 25) u28 28),Z5864,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨Z2283,(R Z7591 u28 28),Z2283,Z2283⟩,Z3337⟩,⟨⟨(R u65 Z422 65),(R Z5439 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1736,Z6188,Z1736,Z1736⟩,(R (R Z2477 u16 16) u64 64),Z3614⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R Z5625 u96 96),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1923,Z6470,Z1923,Z1923⟩,Z2761,Z3863⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5730,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u57 Z2091 57),(R Z6796 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z3020 57),(R Z4758 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5130 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5988,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2334,(R Z7696 u28 28),Z2334,Z2334⟩,Z3385⟩,⟨⟨Z514,Z5465,Z514,Z514⟩,⟨Z1762,Z6240,Z1762,Z1762⟩,(R u121 Z2541 121),Z3675⟩,⟨⟨(R u71 Z742 71),(R Z5645 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1954,Z6518,Z1954,Z1954⟩,(R Z2850 u56 56),(R Z3980 u84 84)⟩,⟨⟨(R Z1075 u93 93),Z5763,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2157 u58 58),(R Z6961 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4831 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u22 Z1086 22),Z5770,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2171,(R Z6997 u28 28),Z2171,Z2171⟩,(R u116 Z3117 116)⟩,⟨⟨(R u78 Z288 78),(R Z5136 u84 84),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z5998,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨Z2345,(R Z7743 u28 28),Z2345,Z2345⟩,Z3415⟩,⟨⟨(R u107 Z529 107),Z5471,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u107 (R u99 Z1799 99) 107),Z6260,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,(R u121 Z2550 121),Z3696⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z5653,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R Z1971 u118 118),Z6532,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u120 Z2856 120),(R (R Z4139 u84 84) u96 96)⟩⟩,⟨⟨⟨Z35,Z4862,Z35,Z35⟩,⟨(R u7 Z1149 7),Z5821,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z7248 u28 28),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,(R u126 (R Z3210 u118 118) 126)⟩,⟨⟨(R u71 Z331 71),(R Z5166 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1604 u96 96),Z6068,(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u126 Z2391 126),Z3503⟩,⟨⟨Z582,Z5501,Z582,Z582⟩,⟨(R u99 Z1851 99),Z6370,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R (R Z2637 u35 35) u52 52),Z3762⟩,⟨⟨(R u65 Z853 65),Z5685,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6584,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u120 Z2924 120),Z4516⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4896,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z5843,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R u107 Z2270 107),(R Z7523 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u71 Z367 71),(R Z5186 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6138,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,Z2437,Z3575⟩,⟨⟨(R Z651 u93 93),(R Z5603 u96 96),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1894,Z6428,Z1894,Z1894⟩,(R u120 (R u116 Z2709 116) 120),Z3830⟩,⟨⟨Z926,Z5709,Z926,Z926⟩,⟨(R u120 Z2064 120),Z6680,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u121 Z2959 121),Z4688⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z5116 u84 84) u96 96),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1379,Z5958,Z1379,Z1379⟩,⟨Z2297,Z7601,Z2297,Z2297⟩,Z3353⟩,⟨⟨(R u26 Z450 26),Z5448,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1746,Z6200,Z1746,Z1746⟩,(R u80 Z2498 80),Z3620⟩,⟨⟨Z705,(R Z5631 u96 96),Z705,Z705⟩,⟨Z1930,Z6484,Z1930,Z1930⟩,(R u62 Z2777 62),Z3874⟩,⟨⟨Z982,Z5736,Z982,Z982⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6839 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u121 Z3045 121),(R Z4764 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4837 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u22 Z1101 22) u30 30),Z5775,(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨Z2185,(R Z7128 u28 28),Z2185,Z2185⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u7 Z306 7),(R Z5142 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u29 Z1554 29),Z6016,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u62 Z2354 62),(R Z7756 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3424⟩,⟨⟨Z546,Z5484,Z546,Z546⟩,⟨Z1818,Z6276,Z1818,Z1818⟩,Z2579,Z3729⟩,⟨⟨(R u80 (R u78 Z799 78) 80),Z5659,(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨(R Z1976 u118 118),(R Z6546 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z2865,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4867,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1165 71),Z5826,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2254,(R Z7322 u28 28),Z2254,Z2254⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z335 7),(R Z5171 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6090,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,Z2403,Z3528⟩,⟨⟨Z587,Z5508,Z587,Z587⟩,⟨(R u116 Z1856 116),Z6386,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u116 (R u99 Z2647 99) 116),Z3778⟩,⟨⟨Z864,Z5689,Z864,Z864⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6600,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u57 Z2945 57),Z4540⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5089 u84 84) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5849,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2274 107),(R Z7530 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨Z387,(R Z5431 u96 96),Z387,Z387⟩,⟨Z1714,Z6154,Z1714,Z1714⟩,Z2443,Z3593⟩,⟨⟨(R u78 Z683 78),(R Z5609 u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1900,Z6436,Z1900,Z1900⟩,(R Z2740 u61 61),Z3839⟩,⟨⟨Z941,Z5713,Z941,Z941⟩,⟨Z2071,Z6692,Z2071,Z2071⟩,(R u121 Z2963 121),Z4703⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R Z5121 u84 84) u96 96),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z1391,Z5968,Z1391,Z1391⟩,⟨(R Z2316 u61 61),Z7656,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3372⟩,⟨⟨Z470,Z5454,Z470,Z470⟩,⟨Z1752,Z6214,Z1752,Z1752⟩,Z2507,Z3641⟩,⟨⟨(R u7 Z722 7),(R Z5636 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1937,Z6498,Z1937,Z1937⟩,(R u62 (R u22 Z2790 22) 62),Z3878⟩,⟨⟨Z1023,Z5743,Z1023,Z1023⟩,⟨(R u121 Z2128 121),(R Z6845 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R u107 Z3056 107) 121),Z4801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4843,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1135 7),Z5781,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2216 107),Z7182,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u71 Z318 71),(R Z5149 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u29 Z1566 29),Z6034,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u62 Z2365 62),Z3430⟩,⟨⟨Z561,Z5489,Z561,Z561⟩,⟨Z1836,Z6350,Z1836,Z1836⟩,(R Z2585 u58 58),Z3739⟩,⟨⟨(R u1 Z817 1),Z5666,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1987 7),(R Z6554 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2877,(R Z4320 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1172 71),Z5831,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2258,(R Z7359 u28 28),Z2258,Z2258⟩,Z3254⟩,⟨⟨(R u7 Z341 7),(R Z5176 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1668 1),Z6108,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R Z2423 u43 43),Z3547⟩,⟨⟨(R u80 Z591 80),(R Z5592 u96 96),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R u116 Z1860 116),Z6404,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u120 (R u116 Z2693 116) 120),Z3784⟩,⟨⟨(R u26 Z879 26),Z5694,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z2048,Z6618,Z2048,Z2048⟩,(R u121 Z2951 121),Z4631⟩⟩,⟨⟨⟨Z157,(R Z5094 u84 84),Z157,Z157⟩,⟨Z1341,Z5858,Z1341,Z1341⟩,⟨(R u107 Z2278 107),(R Z7578 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3323⟩,⟨⟨(R u65 Z415 65),(R Z5436 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1729,Z6180,Z1729,Z1729⟩,Z2454,Z3609⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z5613 u96 96),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1920,(R Z6456 u28 28),Z1920,Z1920⟩,(R Z2745 u61 61),Z3860⟩,⟨⟨Z961,Z5726,Z961,Z961⟩,⟨Z2078,(R Z6721 u28 28),Z2078,Z2078⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4755 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5126 u84 84) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5980,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2323,(R Z7689 u28 28),Z2323,Z2323⟩,Z3380⟩,⟨⟨(R u78 Z484 78),Z5460,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1759,Z6224,Z1759,Z1759⟩,(R u57 Z2521 57),Z3665⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5641 u96 96),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1949,Z6512,Z1949,Z1949⟩,Z2839,Z3882⟩,⟨⟨(R Z1072 u86 86),Z5752,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2149,Z6948,Z2149,Z2149⟩,(R u121 (R u107 Z3060 107) 121),Z4806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4849,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),Z5788,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 (R u99 Z2223 99) 107),Z7232,(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z324 71),(R Z5153 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1600 u93 93) u96 96),Z6052,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,(R u126 (R u78 Z2384 78) 126),Z3449⟩,⟨⟨Z576,Z5494,Z576,Z576⟩,⟨(R u116 (R u99 Z1847 99) 116),Z6360,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,(R Z2611 u118 118),Z3755⟩,⟨⟨(R u65 Z845 65),Z5671,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2007 71),(R Z6568 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u120 Z2914 120),(R Z4445 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1182,Z5838,Z1182,Z1182⟩,⟨Z2262,Z7514,Z2262,Z2262⟩,Z3260⟩,⟨⟨(R u71 Z363 71),(R Z5181 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1692 65),Z6124,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u107 Z2428 107),Z3568⟩,⟨⟨(R u29 Z618 29),(R Z5598 u96 96),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u116 Z1864 116),(R Z6412 u28 28),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u120 (R u116 Z2698 116) 120),Z3806⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z5701,(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R Z2055 u56 56),Z6660,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z2955 121),Z4648⟩⟩,⟨⟨⟨Z162,(R Z5098 u84 84),Z162,Z162⟩,⟨Z1368,Z5868,Z1368,Z1368⟩,⟨Z2284,(R Z7592 u28 28),Z2284,Z2284⟩,Z3339⟩,⟨⟨(R u65 Z424 65),(R Z5441 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1738,Z6190,Z1738,Z1738⟩,(R (R Z2480 u16 16) u64 64),Z3615⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R Z5626 u96 96),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨Z1924,Z6472,Z1924,Z1924⟩,(R Z2766 u118 118),Z3864⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5731,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6808 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u57 Z3022 57),(R Z4760 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5131 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5990 u28 28),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2336,Z7701,Z2336,Z2336⟩,Z3386⟩,⟨⟨(R Z515 u43 43),Z5466,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1763,Z6244,Z1763,Z1763⟩,(R u121 Z2542 121),Z3677⟩,⟨⟨(R u71 Z745 71),(R Z5646 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1955,Z6520,Z1955,Z1955⟩,(R u120 Z2852 120),Z3992⟩,⟨⟨(R u22 Z1077 22),Z5766,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R Z2159 u58 58),(R Z6972 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4812⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25497 ok25497)
