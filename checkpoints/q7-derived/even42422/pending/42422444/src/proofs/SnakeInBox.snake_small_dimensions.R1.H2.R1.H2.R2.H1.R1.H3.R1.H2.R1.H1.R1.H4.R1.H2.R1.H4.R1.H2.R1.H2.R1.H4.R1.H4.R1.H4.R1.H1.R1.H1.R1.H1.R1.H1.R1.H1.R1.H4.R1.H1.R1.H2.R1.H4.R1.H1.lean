import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s36503 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3514795) (lf 7305658338692754096160) (lf 155653)) (node (lf 123708011454621) (lf 1035930175722176552) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933166964745) (lf 126458870415456) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693645) (lf 1103509466953613406) (lf 7315693645) (lf 7315693645))) (node (node (lf 614411) (lf 10470121500) (lf 972878685722574886) (lf 614411)) (node (lf 90068884532267569981440010) (lf 9150539918246993887276) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101190345) (lf 1103478675124649996) (lf 15101190345) (lf 15101190345)) (node (lf 17114800375) (lf 7305658325498614562824) (lf 17114800375) (lf 17114800375))) (node (node (lf 1812111379) (lf 109960223211592) (lf 1044946176573243466) (lf 1812111379)) (node (lf 106114751783085) (lf 139646433312820) (lf 106114751783085) (lf 106114751783085)) (node (lf 104576584825607806998102042) (lf 1103509462390210586) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195139) (lf 828752500785184780) (lf 3195139) (lf 3195139))) (node (node (lf 837756402579759242) (lf 85765396955164) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 2089147) (lf 1117002666804592712) (lf 2089147) (lf 2089147)) (node (lf 130307766132901) (lf 1103490771766001706) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326251) (lf 8560199058696801173524) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1204363) (lf 3285391) (lf 7453376406470775062560) (lf 1204363)) (node (lf 12013854883) (lf 1117004865827602472) (lf 12013854883) (lf 12013854883)) (node (lf 15638012041) (lf 136354877866086) (lf 15638012041) (lf 15638012041)) (node (lf 139654017630382) (lf 7453115184498247565320) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 112711552966797) (lf 139647037456424) (lf 8781650069469870669862) (lf 112711552966797)) (node (lf 59926403915789) (lf 11543593004) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916691) (lf 1103473178103300116) (lf 14295916691) (lf 14295916691)) (node (lf 9445854497302812360920) (lf 8560081958509419560968) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10182981046450943836164) (lf 13690830859) (lf 8191327255104513048646) (lf 10182981046450943836164)) (node (lf 1387172460461703204) (lf 1144016568389943354) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 140202833862863) (lf 1130531060557086752) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293449) (lf 891813890684928012) (lf 3293449) (lf 3293449))) (node (node (lf 103914386186381) (lf 10469408796) (lf 103914386186381) (lf 103914386186381)) (node (lf 17248559265) (lf 125358016593996) (lf 17248559265) (lf 17248559265)) (node (lf 131407277777095) (lf 134701986119728) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440955) (lf 7305658333195195957270) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 828755800930730020) (lf 4630683653)) (node (lf 125355399856260) (lf 1117018059967332392) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 1130488177992351752) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 6272568599774962565128) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 116553870114827) (lf 972878686393663536) (lf 1302673)) (node (lf 6936768500368374268044) (lf 13422362676) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6376022087) (lf 1103472078725873686) (lf 6376022087) (lf 6376022087)) (node (lf 2056413) (lf 8560181037701221892104) (lf 2056413) (lf 2056413))) (node (node (lf 10805764233) (lf 1138778) (lf 10805764233) (lf 10805764233)) (node (lf 16711688377) (lf 125357211287616) (lf 16711688377) (lf 16711688377)) (node (lf 123710025179297) (lf 1130514568150859812) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277077) (lf 675621312529612820) (lf 3277077) (lf 3277077))) (node (node (lf 6375612447) (lf 9150503880653881835548) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 123159530176596) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755045) (lf 134703463465030) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227975) (lf 7969885235038023893014) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1368199) (lf 112159246352395) (lf 7969885242734605287460) (lf 1368199)) (node (lf 57727112241189) (lf 9150422824656682041388) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731147) (lf 1130514566271811592) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 7453205256490795139080) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 1026922976333217803) (lf 8781560002974881234992) (lf 3288473613)) (node (lf 16040468655) (lf 737332) (lf 16040468655) (lf 16040468655)) (node (lf 123709622493385) (lf 1103503964563554326) (lf 123709622493385) (lf 123709622493385)) (node (lf 1720444884832141422) (lf 7305577262904345001996) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 828750302433935496) (lf 15436177510) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12685107357) (lf 9371900862525073948744) (lf 12685107357) (lf 12685107357)) (node (lf 15504023779) (lf 1103490771497566246) (lf 15504023779) (lf 15504023779)) (node (lf 3178785) (lf 7305703368091958116372) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293661) (lf 94564040146984) (lf 53330676293661) (lf 53330676293661)) (node (lf 6912860231) (lf 125351439925338) (lf 6912860231) (lf 6912860231)) (node (lf 128108541542600) (lf 138004682096708) (lf 128108541542600) (lf 128108541542600)) (node (lf 3490133) (lf 7453250302382673575962) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286731) (lf 3424613) (lf 7305703374689027883040) (lf 286731)) (node (lf 8265006124671624773776) (lf 1144016568389681192) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57729259970569) (lf 1144037459111002208) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676909) (lf 1103512766159634536) (lf 15906676909) (lf 15906676909))) (node (node (lf 1663115) (lf 94567060045864) (lf 891803990382641190) (lf 1663115)) (node (lf 783720904639398026) (lf 94565114265644) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15101141137) (lf 891789700288266252) (lf 15101141137) (lf 15101141137)) (node (lf 2089207) (lf 8560036922513145774088) (lf 2089207) (lf 2089207))) (node (node (lf 12013707411) (lf 109960491778120) (lf 1044957171689521246) (lf 12013707411)) (node (lf 97318457409680) (lf 109963645616186) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832804045) (lf 1130493677161185312) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 828753600296828940) (lf 3260675) (lf 3260675))) (node (node (lf 18143888236565) (lf 1116978477548240924) (lf 18143888236565) (lf 18143888236565)) (node (lf 2089119) (lf 9372062992111659581512) (lf 2089119) (lf 2089119)) (node (lf 1099008066820260004) (lf 909820591472197674) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211569) (lf 8781695095570539806740) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597587) (lf 3359091) (lf 7969903254934091546656) (lf 1597587)) (node (lf 8338730055520019054755) (lf 14227767336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 50033081294923) (lf 17046683754) (lf 50033081294923) (lf 50033081294923)) (node (lf 1144045712428351662) (lf 5903624711100845686792) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7527046286980775231620) (lf 94567328858156) (lf 891813892698193962) (lf 7527046286980775231620)) (node (lf 97318390292645) (lf 139649520484396) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308436063486623812) (lf 138001058529300) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9445854496202495295672) (lf 972878683709308936) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10537312389) (lf 116554273030155) (lf 8781695123058330501190) (lf 10537312389)) (node (lf 12416606359) (lf 12483117114) (lf 12416606359) (lf 12416606359)) (node (lf 139653010940062) (lf 1103475378200330276) (lf 139653010940062) (lf 139653010940062)) (node (lf 3244301) (lf 1044936278015803404) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682637) (lf 102265050841116) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197695665) (lf 1117004865827848268) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526599) (lf 909823889604427824) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375425) (lf 792716002353086486) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 7305703376888051138596) (lf 11074084997)) (node (lf 10846892702916925472774) (lf 139646433312808) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1495254455082893324) (lf 1103473177297993736) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2007267) (lf 7305586267904576503816) (lf 2007267) (lf 2007267))) (node (node (lf 1433739) (lf 126453166161972) (lf 891809487940780080) (lf 1433739)) (node (lf 8707709974640019669132) (lf 1008918473160097844) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12618104419557378146326) (lf 1130496975025029142) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 2105565) (lf 8191327221019652587528) (lf 2105565) (lf 2105565))) (node (node (lf 14563860617) (lf 139647305891930) (lf 14563860617) (lf 14563860617)) (node (lf 1414197357163462682) (lf 1116998268758081600) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 15101305049) (lf 1103509463061299236) (lf 15101305049) (lf 15101305049)) (node (lf 3277079) (lf 828747003763834900) (lf 3277079) (lf 3277079))) (node (node (lf 10805829787) (lf 85769021243420) (lf 10805829787) (lf 10805829787)) (node (lf 46734412161093) (lf 9150611997831264501844) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500754985) (lf 134704671424600) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457353) (lf 8781559988681230073878) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9740061023700435124228) (lf 85765396856843) (lf 8781650068370359042084) (lf 9740061023700435124228)) (node (lf 26940786647049) (lf 109962706092076) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695947) (lf 1103509461182251016) (lf 1695947) (lf 1695947)) (node (lf 958549) (lf 6272631650169745866760) (lf 958549) (lf 958549))) (node (node (lf 9731940489) (lf 12482723851) (lf 108863999754308) (lf 9731940489)) (node (lf 1433767) (lf 123152416636980) (lf 1433767) (lf 1433767)) (node (lf 14564368585) (lf 1130491477735243802) (lf 14564368585) (lf 14564368585)) (node (lf 17249067247) (lf 8559955859918876213260) (lf 17249067247) (lf 17249067247))) (node (node (lf 972878685320429704) (lf 868363) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 864795044787617948) (lf 13422510152) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15504007331) (lf 909818392448942118) (lf 15504007331) (lf 15504007331)) (node (lf 3227941) (lf 909828289731313684) (lf 3227941) (lf 3227941))) (node (node (lf 87046201075363972919820304) (lf 94565113888808) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127007486189767) (lf 15435874394) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030211084387) (lf 1130525565549002822) (lf 61030211084387) (lf 61030211084387)) (node (lf 3490135) (lf 891813891624452122) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 909828290536620064) (lf 1106053)) (node (lf 2886000675) (lf 12885426216) (lf 2886000675) (lf 2886000675)) (node (lf 12101532535098123517960) (lf 126459138850916) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 69826438324327) (lf 5682227753418909384712) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81000833945388945089052676) (lf 125353654517800) (lf 7453376409769309945894) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 1008900881645305900) (lf 1417261) (lf 1417261)) (node (lf 123159128408208) (lf 1130525561656688652) (lf 123159128408208) (lf 123159128408208)) (node (lf 13872496543863466164312) (lf 7305676339897124077576) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013756563) (lf 13422911560) (lf 999907975236206660) (lf 12013756563)) (node (lf 1466419) (lf 9150503897146556252218) (lf 1466419) (lf 1466419)) (node (lf 6510338139) (lf 1130500274231050272) (lf 6510338139) (lf 6510338139)) (node (lf 3416479) (lf 7453250294686092181516) (lf 3416479) (lf 3416479))) (node (node (lf 1279039888305635348) (lf 774704903854850076) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 21475368992) (lf 112157300310092) (lf 21475368992) (lf 21475368992)) (node (lf 61029942616103) (lf 1130525563669954602) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375413) (lf 720658408315027478) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3375481) (lf 8191327234213792120864) (lf 872488965)) (node (lf 55528894308389) (lf 7114276904) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291179273090748661770) (lf 137999716098084) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 7305577260705321746440) (lf 974947) (lf 974947))) (node (node (lf 647185) (lf 94567328989228) (lf 7969885246033140170794) (lf 647185)) (node (lf 103915460059277) (lf 12482723892) (lf 103915460059277) (lf 103915460059277)) (node (lf 1098999269854716114) (lf 1103500665894404116) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1007707) (lf 891787497708224520) (lf 1007707) (lf 1007707))) (node (node (lf 954848892909928580) (lf 14228217940) (lf 8781695125257353756746) (lf 954848892909928580)) (node (lf 1466535) (lf 139650460008506) (lf 1466535) (lf 1466535)) (node (lf 1843297) (lf 1130500274499485732) (lf 1843297) (lf 1843297)) (node (lf 3211535) (lf 7969885229540465754124) (lf 3211535) (lf 3211535))) (node (node (lf 8117288054694580748428) (lf 7822320292945868685340) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4765294659) (lf 9372062994310682837068) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 1103500667773452336) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522881) (lf 909828289865531414) (lf 3522881) (lf 3522881)))) (node (node (node (lf 738671712145571973) (lf 3359103) (lf 8781442902787499622436) (lf 738671712145571973)) (node (lf 10847144907794593103878) (lf 918828887084269612) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980237) (lf 1130500272620437512) (lf 13758980237) (lf 13758980237)) (node (lf 2023651) (lf 8559964864919107715080) (lf 2023651) (lf 2023651))) (node (node (lf 1695879) (lf 136348502523956) (lf 1044931877553078320) (lf 1695879)) (node (lf 3288719399) (lf 1144026463994478644) (lf 3288719399) (lf 3288719399)) (node (lf 8120901717) (lf 138001058545686) (lf 8120901717) (lf 8120901717)) (node (lf 2007229) (lf 5682263784414951669772) (lf 2007229) (lf 2007229))) (node (node (lf 14563942549) (lf 1117015861950873696) (lf 14563942549) (lf 14563942549)) (node (lf 12685107355) (lf 8412634141893413404744) (lf 12685107355) (lf 12685107355)) (node (lf 17248821409) (lf 1103475378334548006) (lf 17248821409) (lf 17248821409)) (node (lf 3244315) (lf 828750302298767380) (lf 3244315) (lf 3244315))) (node (node (lf 10671579287) (lf 126454307012636) (lf 10671579287) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 1117009263874359380) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139051561) (lf 134705745166440) (lf 57731139051561) (lf 57731139051561)) (node (lf 3260747) (lf 7453205266386399789082) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9740205152083120300038) (lf 954848891969896476) (lf 828759099599880230) (lf 9740205152083120300038)) (node (lf 1400875) (lf 8412634126500250615852) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 1130485979237498892) (lf 13893198023) (lf 13893198023)) (node (lf 2007253) (lf 7305649318299359805448) (lf 2007253) (lf 2007253))) (node (node (lf 10805715081) (lf 1035933476740448320) (lf 127555697705028) (lf 10805715081)) (node (lf 35737416622121) (lf 125351439925300) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711950553) (lf 1130500273828397082) (lf 16711950553) (lf 16711950553)) (node (lf 17249067233) (lf 6272586616372495335436) (lf 17249067233) (lf 17249067233))) (node (node (lf 50031738740763) (lf 16644104312) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114341563) (lf 123158724870216) (lf 17114341563) (lf 17114341563)) (node (lf 57731139018789) (lf 1130525563401519142) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260711) (lf 909808493555908628) (lf 3260711) (lf 3260711))) (node (node (lf 106113677910173) (lf 105557411659816) (lf 106113677910173) (lf 106113677910173)) (node (lf 1035937878814244998) (lf 139646433312858) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030076604459) (lf 1130525565817438282) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473755) (lf 891797393312874522) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 891800691847757856) (lf 1597573)) (node (lf 11476967587) (lf 13422362664) (lf 11476967587) (lf 11476967587)) (node (lf 119310502125705) (lf 136354743648356) (lf 119310502125705) (lf 119310502125705)) (node (lf 13503516619794991923246) (lf 6272523563778688778248) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112711552868493) (lf 327691) (lf 7969903258232626429990) (lf 112711552868493)) (node (lf 24741897609229) (lf 125355869110316) (lf 24741897609229) (lf 24741897609229)) (node (lf 696403) (lf 1130488178797658132) (lf 696403) (lf 696403)) (node (lf 141303956300009) (lf 792708305771692040) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 46732801122323) (lf 112156226453515) (lf 1044953867785797700) (lf 46732801122323)) (node (lf 1466531) (lf 1026922976333479994) (lf 1466531) (lf 1466531)) (node (lf 6510338079) (lf 1130514567882424352) (lf 6510338079) (lf 6510338079)) (node (lf 3178761) (lf 7453277316283856453644) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397525) (lf 94568469331996) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526449) (lf 123158993305676) (lf 12953526449) (lf 12953526449)) (node (lf 108203214782563847118798886) (lf 101166881873968) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506485) (lf 828752501456273430) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409392645) (lf 3473785) (lf 7305658340891777351716) (lf 1409392645)) (node (lf 125905692565637) (lf 123152416636968) (lf 125905692565637) (lf 125905692565637)) (node (lf 927853687049044106) (lf 1103463281693196296) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007699) (lf 5682272789415183171592) (lf 1007699) (lf 1007699))) (node (node (lf 647215) (lf 1116987274916986924) (lf 8781695107665167712298) (lf 647215)) (node (lf 103915728511117) (lf 105560230330420) (lf 103915728511117) (lf 103915728511117)) (node (lf 1098999269854716052) (lf 1103512760522489876) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1007725) (lf 1044909887320522760) (lf 1007725) (lf 1007725))) (node (node (lf 10805764245) (lf 125351037190155) (lf 10805764245) (lf 10805764245)) (node (lf 1107986675349635222) (lf 116561118134336) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 193520556818464) (lf 137999715696676) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326223) (lf 8781559983183671934988) (lf 3326223) (lf 3326223))) (node (node (lf 8117414157133615890572) (lf 9371846795140289593372) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 6644392003) (lf 14227816532) (lf 6644392003) (lf 6644392003)) (node (lf 9076843046387410583718) (lf 1130531061630828592) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227973) (lf 891795194289618966) (lf 3227973) (lf 3227973)))) (node (node (node (lf 319495) (lf 3506559) (lf 999900283352629284) (lf 319495)) (node (lf 15503581351) (lf 1116987273641361452) (lf 15503581351) (lf 15503581351)) (node (lf 1062970472097464460) (lf 137997836648456) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056403) (lf 7453178234893030866952) (lf 2056403) (lf 2056403))) (node (node (lf 7600842271574581133446) (lf 918836587893719098) (lf 8560181059691454447664) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 1117009263874179124) (lf 7449468967) (lf 7449468967)) (node (lf 53332287332425) (lf 1130512368188047382) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445858999802391134396) (lf 6272559594774731063308) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 12416458889) (lf 15301959780) (lf 12416458889) (lf 12416458889)) (node (lf 102816351084699) (lf 8265096218100487585864) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181475939) (lf 134702523793446) (lf 7181475939) (lf 7181475939)) (node (lf 3391773) (lf 828753600833699860) (lf 3391773) (lf 3391773))) (node (node (lf 14966579351) (lf 136349911810076) (lf 14966579351) (lf 14966579351)) (node (lf 43435608825923) (lf 1035951066443415642) (lf 43435608825923) (lf 43435608825923)) (node (lf 136904835915977) (lf 134703462531140) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375445) (lf 7305658335394219212826) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1138699) (lf 1026906483658555403) (lf 8560081975002093977638) (lf 1138699)) (node (lf 58827831861283) (lf 954857685043019820) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040714439) (lf 1130493675819008012) (lf 16040714439) (lf 16040714439)) (node (lf 991351) (lf 6272640657369000624136) (lf 991351) (lf 991351))) (node (node (lf 1319057) (lf 1116998269764829248) (lf 1044943977549987910) (lf 1319057)) (node (lf 91880723694654925561987088) (lf 15435874356) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12765696389844703002698) (lf 1130512368456482842) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17248821441) (lf 6272613637970259607564) (lf 17248821441) (lf 17248821441))) (node (node (lf 102815008792731) (lf 17046683659) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114341551) (lf 125357748158536) (lf 17114341551) (lf 17114341551)) (node (lf 107598678058756990325784612) (lf 1103478677137915946) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195179) (lf 7969885233938512265236) (lf 3195179) (lf 3195179))) (node (node (lf 12953329821) (lf 426024) (lf 12953329821) (lf 12953329821)) (node (lf 48933166964805) (lf 1026943867457142880) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 1103509466550960216) (lf 1941613) (lf 1941613)) (node (lf 3375457) (lf 8560262112390119358490) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 7453232291282698944544) (lf 286725)) (node (lf 12953329809) (lf 102261695397928) (lf 12953329809) (lf 12953329809)) (node (lf 57729259986953) (lf 9371981940512506298464) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693613) (lf 1071978764957499486) (lf 7315693613) (lf 7315693613))) (node (node (lf 1155211) (lf 1116978478555529244) (lf 999900283486847014) (lf 1155211)) (node (lf 102816082665643) (lf 9371900847131911159852) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101173961) (lf 1130500272888872972) (lf 15101173961) (lf 15101173961)) (node (lf 16712130791) (lf 7453232278088559411208) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 109957203165195) (lf 999917876880851032) (lf 1812127763)) (node (lf 106114751766673) (lf 16643981364) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101305045) (lf 1130531060154433562) (lf 15101305045) (lf 15101305045)) (node (lf 3219847) (lf 7453223273088327909388) (lf 3219847) (lf 3219847))) (node (node (lf 837755303000948874) (lf 1026906483658653724) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 17114292399) (lf 1144024264971468872) (lf 17114292399) (lf 17114292399)) (node (lf 1099008067021611234) (lf 1130512369530224682) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3457325) (lf 8781559987581718446100) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3309935) (lf 7969885240535582031904) (lf 1335435)) (node (lf 15235080355) (lf 1008922871206674472) (lf 15235080355) (lf 15235080355)) (node (lf 128107668906121) (lf 139653412798566) (lf 128107668906121) (lf 128107668906121)) (node (lf 131407076245678) (lf 7969624018563054534664) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 6346382602072256233604) (lf 94567328546860) (lf 828759099868315690) (lf 6346382602072256233604)) (node (lf 11068532859376786292772) (lf 1116987273641803820) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 116562394103954) (lf 1130496974890811412) (lf 116562394103954) (lf 116562394103954)) (node (lf 9445854497302812360888) (lf 101164197117960) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537312403) (lf 13691347020) (lf 8560262136579375169606) (lf 10537312403)) (node (lf 1387172460461703188) (lf 123157785346106) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 140202833862815) (lf 1130534359092019232) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326217) (lf 909828289194442764) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230797) (lf 1116978477548339228) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557171377) (lf 9150611993433217990732) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777063) (lf 138000521003056) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506491) (lf 7453232285785140805654) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 7453250307880231714852) (lf 4630814725)) (node (lf 1026915284114751620) (lf 1144039658134208552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551710789) (lf 1130491476527284232) (lf 59928551710789) (lf 59928551710789)) (node (lf 111830139851395718072385586) (lf 6493929528659879837704) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1433745) (lf 6040223755) (lf 999900284157935664) (lf 1433745)) (node (lf 8707709976289488486564) (lf 1117002666804314164) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375923735) (lf 1130493676490096662) (lf 6375923735) (lf 6375923735)) (node (lf 2056381) (lf 7969903241739952013320) (lf 2056381) (lf 2056381))) (node (node (lf 12416458903) (lf 136348502523994) (lf 12416458903) (lf 12416458903)) (node (lf 1531963) (lf 126456722931776) (lf 1531963) (lf 1531963)) (node (lf 17248821471) (lf 1103500666968145956) (lf 17248821471) (lf 17248821471)) (node (lf 3162391) (lf 7305586274501646270484) (lf 3162391) (lf 3162391))) (node (node (lf 2080595991) (lf 116558702215196) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 9150593983432754987092) (lf 15235375299) (lf 15235375299)) (node (lf 57731273498697) (lf 138001998348358) (lf 57731273498697) (lf 57731273498697)) (node (lf 3293511) (lf 8191246163922941165590) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1630343) (lf 116557292929035) (lf 8781541981979301953572) (lf 1630343)) (node (lf 26940786663433) (lf 8412580083304722071596) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989319) (lf 1103500665089097736) (lf 6375989319) (lf 6375989319)) (node (lf 9224480056518695862450) (lf 7969714090555602108424) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214731785) (lf 1035930178205564986) (lf 8191327243009885143088) (lf 2214731785)) (node (lf 11745452199) (lf 136347495645236) (lf 11745452199) (lf 11745452199)) (node (lf 136904298930389) (lf 1130525562327777302) (lf 136904298930389) (lf 136904298930389)) (node (lf 1720444884832141406) (lf 7453151215494289850380) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 972865490509791368) (lf 1117019160485757030) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953559213) (lf 1008916274136957000) (lf 12953559213) (lf 12953559213)) (node (lf 15369789635) (lf 1130512369261789222) (lf 15369789635) (lf 15369789635)) (node (lf 3211553) (lf 7453277320681902964756) (lf 3211553) (lf 3211553))) (node (node (lf 10625612834976808796176) (lf 1008900880973791272) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217785703672605851654) (lf 15301640282) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020816129425608) (lf 1130514570432561222) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539285) (lf 828759098794573850) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286739) (lf 3457381) (lf 7453277327278972731424) (lf 286739)) (node (lf 1335331) (lf 954868679756480552) (lf 1335331) (lf 1335331)) (node (lf 57730333745161) (lf 136354475212896) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906480301) (lf 1130534363923857512) (lf 15906480301) (lf 15906480301))) (node (node (lf 1155085) (lf 94560953106443) (lf 909818389160558630) (lf 1155085)) (node (lf 837765199746654346) (lf 11543461932) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 123159128408264) (lf 1130512367516958732) (lf 123159128408264) (lf 123159128408264)) (node (lf 2023655) (lf 8781397851398063046664) (lf 2023655) (lf 2023655))) (node (node (lf 14161191059) (lf 13422362631) (lf 1071978769453793374) (lf 14161191059)) (node (lf 864788446912544912) (lf 918836584605384762) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832803997) (lf 1130494776672829472) (lf 14832803997) (lf 14832803997)) (node (lf 3285391) (lf 7305658327697637818380) (lf 3285391) (lf 3285391))) (node (node (lf 18143888236557) (lf 774704901304713244) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019870952046750) (lf 954875278302806092) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 1099008067021611172) (lf 1130514568553513002) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3244337) (lf 693636810550755350) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597603) (lf 3391859) (lf 8191264183819008819232) (lf 1597603)) (node (lf 1351717) (lf 1117009263874179112) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 1144050653250650218) (lf 58829979623499) (lf 58829979623499)) (node (lf 958563) (lf 6124985639985762959368) (lf 958563) (lf 958563))) (node (node (lf 139271) (lf 1026915282100977708) (lf 909828291207708714) (lf 139271)) (node (lf 97318390292621) (lf 9372062976718496792620) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308436063486623764) (lf 134700107071508) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056315) (lf 999900281473581064) (lf 2056315) (lf 2056315))) (node (node (lf 14295474325) (lf 1008922873824018516) (lf 8191327257303536304202) (lf 14295474325)) (node (lf 1515687) (lf 1116994970223198266) (lf 1515687) (lf 1515687)) (node (lf 1144037465621381278) (lf 1130496975964553252) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3260685) (lf 909804095509397516) (lf 3260685) (lf 3260685))) (node (node (lf 103914386137229) (lf 9150422815860589019164) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197630113) (lf 1144026463994724428) (lf 141300197630113) (lf 141300197630113)) (node (lf 127008828350631) (lf 1103492971191943216) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408193) (lf 7453277321781414592534) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3473789) (lf 7453277329477995986980) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 16643981352) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495254455082844172) (lf 1130494775062216712) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 2007251) (lf 7453160220494521352200) (lf 2007251) (lf 2007251))) (node (node (lf 1695883) (lf 1105972) (lf 909823886718697520) (lf 1695883)) (node (lf 8707709976289488437388) (lf 112157300195380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1777753) (lf 1103478675795738646) (lf 1777753) (lf 1777753)) (node (lf 2105533) (lf 8560262102494514708488) (lf 2105533) (lf 2105533))) (node (node (lf 14564139159) (lf 15033491552) (lf 14564139159) (lf 14564139159)) (node (lf 1414197357163397146) (lf 1144019866924957760) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 15101304993) (lf 1071946879120293924) (lf 15101304993) (lf 15101304993)) (node (lf 3293463) (lf 7453178241490100633620) (lf 3293463) (lf 3293463))) (node (node (lf 10805829783) (lf 10469720092) (lf 10805829783) (lf 10805829783)) (node (lf 55530505183301) (lf 126458065109076) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273269289) (lf 118759604838488) (lf 57731273269289) (lf 57731273269289)) (node (lf 3162443) (lf 6272613645666841002010) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205138888510980100) (lf 837755296490422283) (lf 8781695104366632828964) (lf 9740205138888510980100)) (node (lf 57727649128485) (lf 9150485875051465343020) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695943) (lf 1130534357481406472) (lf 1695943) (lf 1695943)) (node (lf 958517) (lf 6493992579054663139336) (lf 958517) (lf 958517))) (node (node (lf 10805715085) (lf 12483387450) (lf 111063023042628) (lf 10805715085)) (node (lf 16040452263) (lf 15033172020) (lf 16040452263) (lf 16040452263)) (node (lf 16711885013) (lf 1130493676758532122) (lf 16711885013) (lf 16711885013)) (node (lf 17114718431) (lf 8781316788803793485836) (lf 17114718431) (lf 17114718431))) (node (node (lf 972878685320413320) (lf 1138794) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1581243) (lf 1117002666804461640) (lf 1581243) (lf 1581243)) (node (lf 1876069) (lf 1130514568285077542) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 999900282278887444) (lf 3162407) (lf 3162407))) (node (node (lf 10625756967207516225552) (lf 11543085096) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 127007486173379) (lf 1144040757645852762) (lf 127007486173379) (lf 127007486173379)) (node (lf 61030211084363) (lf 1103509465343000646) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359067) (lf 909828290133966874) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 972878685319921696) (lf 1138821)) (node (lf 3422871587) (lf 918844280247222312) (lf 3422871587) (lf 3422871587)) (node (lf 14564270279) (lf 15301689444) (lf 14564270279) (lf 14564270279)) (node (lf 61030076833871) (lf 5903588682303826657288) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81000834017446539126980612) (lf 126450682626059) (lf 7969885243834116915238) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 123156845821996) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159128375440) (lf 1103509461450686476) (lf 123159128375440) (lf 123159128375440)) (node (lf 1693419988264583272) (lf 7453250292487068925960) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161240211) (lf 1144024265575612488) (lf 1044943972181000260) (lf 14161240211)) (node (lf 3959857203) (lf 954865381624414266) (lf 3959857203) (lf 3959857203)) (node (lf 53332690034767) (lf 134702523744288) (lf 53332690034767) (lf 53332690034767)) (node (lf 3449251) (lf 8560054939110678544396) (lf 3449251) (lf 3449251))) (node (node (lf 1279039888305635340) (lf 8412490002516081475612) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926222913568) (lf 13690945612) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731273252903) (lf 1103509463463952426) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391797) (lf 7305631311597431685142) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 8560262115688654241824) (lf 1409359877)) (node (lf 55528894341157) (lf 737320) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385855918090) (lf 138000521404464) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974931) (lf 7453151213295266594824) (lf 974931) (lf 974931))) (node (node (lf 253963) (lf 11543830572) (lf 7969903260431649685546) (lf 253963)) (node (lf 130303739125901) (lf 1116994970222805044) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002018649834406036) (lf 1130525562193559572) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007675) (lf 909801896486141960) (lf 1007675) (lf 1007675))) (node (node (lf 1237015) (lf 1117009264881107028) (lf 8781695136252470034526) (lf 1237015)) (node (lf 1466519) (lf 9372062984415078187066) (lf 1466519) (lf 1466519)) (node (lf 53332690018337) (lf 134702523777060) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244303) (lf 8781541968785162420236) (lf 3244303) (lf 3244303))) (node (node (lf 8117414157133615939732) (lf 900805693421453340) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5033730115) (lf 1008922871206723668) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394310) (lf 1103503966308384816) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3547567) (lf 972878684648833046) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3383707) (lf 101166076166180) (lf 1105927)) (node (lf 11745419427) (lf 1008900880973856812) (lf 11745419427) (lf 11745419427)) (node (lf 130305886871693) (lf 134702523547656) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023635) (lf 5903651732698609958920) (lf 2023635) (lf 2023635))) (node (node (lf 1433759) (lf 136348770959412) (lf 7453376415266868084784) (lf 1433759)) (node (lf 7449485359) (lf 116554273030196) (lf 7449485359) (lf 7449485359)) (node (lf 6510288969) (lf 134700241289238) (lf 6510288969) (lf 6510288969)) (node (lf 1941725) (lf 5903624713299868942348) (lf 1941725) (lf 1941725))) (node (node (lf 12416360585) (lf 1035953267949748324) (lf 12416360585) (lf 12416360585)) (node (lf 103916399583387) (lf 112163608428616) (lf 103916399583387) (lf 103916399583387)) (node (lf 9445746397716005191840) (lf 1130496976098770982) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3277083) (lf 7305631310497920057364) (lf 3277083) (lf 3277083))) (node (node (lf 1302683) (lf 9371981903129110954012) (lf 1302683) (lf 1302683)) (node (lf 97926681079912863791333380) (lf 1144030862041235540) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500509225) (lf 138004280049768) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293515) (lf 7305649328194964455450) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13490004101) (lf 85767946993675) (lf 7305703377987562766374) (lf 13490004101)) (node (lf 32438613270563) (lf 918828889097732140) (lf 32438613270563) (lf 32438613270563)) (node (lf 14966972619) (lf 1130488178260787212) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 7453223270889304653832) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 12886007872) (lf 909835988728627270) (lf 11879456905)) (node (lf 35737416605737) (lf 15301640244) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711885001) (lf 138001058578458) (lf 16711885001) (lf 16711885001)) (node (lf 17249067201) (lf 828747003226963980) (lf 17249067201) (lf 17249067201))) (node (node (lf 85231410240267290920763402) (lf 16643981323) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581231) (lf 9150593976835685220424) (lf 1581231) (lf 1581231)) (node (lf 59930162274341) (lf 1103509463195516966) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309863) (lf 972858889278619668) (lf 3309863) (lf 3309863))) (node (node (lf 123705863954589) (lf 116553870114856) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035941177416278150) (lf 16643981402) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 109412288176133265261609034) (lf 1103509465611436106) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3490139) (lf 7453376403172240179226) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3441003) (lf 972865486348386336) (lf 1204359)) (node (lf 12013838499) (lf 954875276826345512) (lf 12013838499) (lf 12013838499)) (node (lf 128106595147913) (lf 139653278580836) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203773452495) (lf 6493884492663606050824) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 95118293049477) (lf 1138728) (lf 8560199068592405823526) (lf 95118293049477)) (node (lf 59926403964941) (lf 9150611975841031946284) (lf 59926403964941) (lf 59926403964941)) (node (lf 6107603027) (lf 1130491477332590612) (lf 6107603027) (lf 6107603027)) (node (lf 141303956185305) (lf 7305703361494888349704) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 46732801187861) (lf 1026932874287022156) (lf 1071984262045827140) (lf 46732801187861)) (node (lf 1466515) (lf 1035930175722438714) (lf 1466515) (lf 1466515)) (node (lf 6376087631) (lf 1103500666699710496) (lf 6376087631) (lf 6376087631)) (node (lf 3211529) (lf 8560081960708442816524) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397517) (lf 9150359765465805717532) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526433) (lf 9150593979034708475980) (lf 12953526433) (lf 12953526433)) (node (lf 108203214755541699262988326) (lf 134702523875376) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3522869) (lf 7453223278585886048278) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 7453232293481722200100) (lf 2483134469)) (node (lf 94569074278532) (lf 15033172008) (lf 94569074278532) (lf 94569074278532)) (node (lf 113263389532298) (lf 1130484879457419272) (lf 113263389532298) (lf 113263389532298)) (node (lf 1007667) (lf 5903633718300100444168) (lf 1007667) (lf 1007667))) (node (node (lf 81605370723245044590002182) (lf 1144008872681259052) (lf 101166881472560) (lf 81605370723245044590002182)) (node (lf 130304007577741) (lf 12885426228) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376071239) (lf 1130534358286712852) (lf 6376071239) (lf 6376071239)) (node (lf 208915397509228) (lf 7453376393276635529224) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10134659209) (lf 126453166162010) (lf 10134659209) (lf 10134659209)) (node (lf 1581241) (lf 9371900858127027437632) (lf 1581241) (lf 1581241)) (node (lf 193520556769312) (lf 1103490771363348516) (lf 193520556769312) (lf 193520556769312)) (node (lf 3178773) (lf 8781623033578455236620) (lf 3178773) (lf 3178773))) (node (node (lf 1302559) (lf 7822338307344378200092) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 1117009263874228308) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266164902) (lf 1130534360165761072) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342661) (lf 972859988790247446) (lf 3342661) (lf 3342661)))) (node (node (node (lf 581639) (lf 3539327) (lf 1044936279626416164) (lf 581639)) (node (lf 1035923583015338118) (lf 1144008871808237612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 1103490769484300296) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 828750301493461000) (lf 2056371) (lf 2056371))) (node (node (lf 1187857) (lf 954865384644313146) (lf 7969903263730184568880) (lf 1187857)) (node (lf 11879702699) (lf 1144030862041055284) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769429) (lf 1130514567211335702) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089087) (lf 6493920523659648335884) (lf 2089087) (lf 2089087))) (node (node (lf 14563942537) (lf 1117018061242564708) (lf 14563942537) (lf 14563942537)) (node (lf 9224218816401005428890) (lf 8412670170690432434248) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7181492323) (lf 138001058676774) (lf 7181492323) (lf 7181492323)) (node (lf 3440925) (lf 7305658332095684329492) (lf 3440925) (lf 3440925))) (node (node (lf 1826975) (lf 139648446742556) (lf 1826975) (lf 1826975)) (node (lf 5302198343) (lf 123152416637018) (lf 5302198343) (lf 5302198343)) (node (lf 136904835899593) (lf 134704670638148) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391829) (lf 7453232287984164061210) (lf 3391829) (lf 3391829)))) (node (node (node (lf 106507) (lf 85771235967004) (lf 101166210383910) (lf 106507)) (node (lf 90067113590792198824411146) (lf 8486457131592242069548) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 1130494775330652172) (lf 16040845519) (lf 16040845519)) (node (lf 8523800679) (lf 6494001586253917896712) (lf 8523800679) (lf 8523800679))) (node (node (lf 1450129) (lf 1144019866924613643) (lf 1071965575314260038) (lf 1450129)) (node (lf 11215841098488869093392) (lf 1144040757645852724) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12765696389844703002650) (lf 1130514567479771162) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1157564758855778496) (lf 828750301761896460) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 102814874558611) (lf 1144050653854679160) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114341535) (lf 9150611991234194735176) (lf 17114341535) (lf 17114341535)) (node (lf 107598678076771388835266596) (lf 1130500274902138922) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244331) (lf 8191246162823429537812) (lf 3244331) (lf 3244331))) (node (node (lf 15100813469) (lf 136347495333928) (lf 15100813469) (lf 15100813469)) (node (lf 57729259987013) (lf 125359358771296) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742821) (lf 1044953869060997208) (lf 7315742821) (lf 7315742821)) (node (lf 3408225) (lf 7305649331493499338784) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 548869) (lf 3375461) (lf 7305676353091263610912) (lf 548869)) (node (lf 15101075617) (lf 12482723880) (lf 15101075617) (lf 15101075617)) (node (lf 57730333745221) (lf 15033253984) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315497005) (lf 1130534363252768862) (lf 7315497005) (lf 7315497005))) (node (node (lf 1269899) (lf 1116978478823964700) (lf 1044936279760633894) (lf 1269899)) (node (lf 102815948431523) (lf 1008900880974168108) (lf 102815948431523) (lf 102815948431523)) (node (lf 13758963857) (lf 134702523580428) (lf 13758963857) (lf 13758963857)) (node (lf 2040055) (lf 7969741112153366380552) (lf 2040055) (lf 2040055))) (node (node (lf 10134659219) (lf 109960491647048) (lf 1044953873154637912) (lf 10134659219)) (node (lf 864788446912544912) (lf 17046683700) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101305037) (lf 1130534358689366042) (lf 15101305037) (lf 15101305037)) (node (lf 3227907) (lf 8560027917512914272268) (lf 3227907) (lf 3227907))) (node (node (lf 837756402512576650) (lf 85769020833820) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17114292383) (lf 136352864600136) (lf 17114292383) (lf 17114292383)) (node (lf 9003074085041039229092) (lf 909820591069544490) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522861) (lf 8191327227616722354196) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597579) (lf 3342703) (lf 8191246169420499304480) (lf 1597579)) (node (lf 12013887651) (lf 1026937269984591912) (lf 12013887651) (lf 12013887651)) (node (lf 1044953874296258696) (lf 9372063008604333998182) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139654017433774) (lf 8190984947447971807240) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 7526974222789667537028) (lf 900814492802809900) (lf 7453277332776530870314) (lf 7526974222789667537028)) (node (lf 11068532859376786292748) (lf 1144008871808679980) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1744981) (lf 1103478675661520916) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812229816) (lf 891813890416492552) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14295408787) (lf 1117004866834595916) (lf 8560289158177139441734) (lf 14295408787)) (node (lf 11363716796102272647188) (lf 1026922976736215098) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 139653010940110) (lf 1103473179177041956) (lf 139653010940110) (lf 139653010940110)) (node (lf 3178765) (lf 972878683977744396) (lf 3178765) (lf 3178765))) (node (node (lf 88521223348365) (lf 837755298638151708) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557105825) (lf 126457528238156) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805324288199) (lf 1103490772168654896) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522875) (lf 7453250300183650320406) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 8560054952304818077732) (lf 9463472261)) (node (lf 125355869642884) (lf 15435874344) (lf 125355869642884) (lf 125355869642884)) (node (lf 42336231399437) (lf 1103472077786349576) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 828744803935240200) (lf 2023669) (lf 2023669))) (node (node (lf 1695889) (lf 125351036878859) (lf 1044936280431722544) (lf 1695889)) (node (lf 8707655931444491223180) (lf 954875276826345524) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12618104422856315781190) (lf 1130494776001740822) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 2105589) (lf 8191264170624869285896) (lf 2105589) (lf 2105589))) (node (node (lf 14563942551) (lf 136348770959450) (lf 14563942551) (lf 14563942551)) (node (lf 32439015923739) (lf 9371981922920320254016) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321377) (lf 1103503965503078436) (lf 15101321377) (lf 15101321377)) (node (lf 3211543) (lf 7453160227091591118868) (lf 3211543) (lf 3211543))) (node (node (lf 6375596059) (lf 9150539909450900865052) (lf 6375596059) (lf 6375596059)) (node (lf 1017928978064261315) (lf 9371954912317672259668) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 57731273498665) (lf 134703731900490) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342663) (lf 8191264178321450680342) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 1105931) (lf 8191264186018032074788) (lf 1122313)) (node (lf 57727649128487) (lf 864785693569187884) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449731143) (lf 1103503963624030216) (lf 7449731143) (lf 7449731143)) (node (lf 991349) (lf 8560009900915381501960) (lf 991349) (lf 991349))) (node (node (lf 3288473609) (lf 102263910383674) (lf 8781623053369664536624) (lf 3288473609)) (node (lf 1433771) (lf 139646433181748) (lf 1433771) (lf 1433771)) (node (lf 15101272277) (lf 1103509462121775126) (lf 15101272277) (lf 15101272277)) (node (lf 1720444884832075870) (lf 7969660049559096819724) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 972878685320429716) (lf 1117019160754192486) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12953559197) (lf 1026930672914874440) (lf 12953559197) (lf 12953559197)) (node (lf 15369789603) (lf 909818392046288934) (lf 15369789603) (lf 15369789603)) (node (lf 3244321) (lf 101165002424340) (lf 3244321) (lf 3244321))) (node (node (lf 10625756950164884652048) (lf 1026915279751708712) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 113812943986883) (lf 1144039658134208602) (lf 113812943986883) (lf 113812943986883)) (node (lf 136355080093896) (lf 1103500669249847366) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359063) (lf 7453277323980437848090) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548899) (lf 3506533) (lf 101165807730720) (lf 548899)) (node (lf 2617548835) (lf 1026926274868150312) (lf 2617548835) (lf 2617548835)) (node (lf 12101532535098123534404) (lf 139653010145376) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 130307430383788) (lf 5460866824533992112136) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 42334217805837) (lf 94567328481320) (lf 972868784883269670) (lf 42334217805837)) (node (lf 837764100167843978) (lf 1144008871808548908) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1008919579920498832) (lf 1130514566540247052) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2039929) (lf 6494019600652427411464) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 13422878792) (lf 909835981346619460) (lf 10403111059)) (node (lf 105564995960976) (lf 918836585679126586) (lf 105564995960976) (lf 105564995960976)) (node (lf 14832738461) (lf 1130496975696117792) (lf 14832738461) (lf 14832738461)) (node (lf 3293443) (lf 7453232280287582666764) (lf 3293443) (lf 3293443))) (node (node (lf 15944730714125) (lf 6862963500321660567580) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 116561923440716) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1103500667370799146) (lf 1892455) (lf 1892455)) (node (lf 3260721) (lf 7305604289999667413014) (lf 3260721) (lf 3260721)))) (node (node (node (lf 7158066364012550996100) (lf 3506547) (lf 8560199065293870940192) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 1144030862041055272) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979639883) (lf 139654620758136) (lf 58829979639883) (lf 58829979639883)) (node (lf 958547) (lf 828743704423596040) (lf 958547) (lf 958547))) (node (node (lf 253969) (lf 1026915282369413164) (lf 999900283755282474) (lf 253969)) (node (lf 103915460059301) (lf 918836583665713204) (lf 103915460059301) (lf 103915460059301)) (node (lf 12544308434414017740820) (lf 1103490770289606676) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1040507) (lf 1044936277747367944) (lf 1040507) (lf 1040507))) (node (node (lf 14295408773) (lf 1026937272333533268) (lf 8560262138778398425162) (lf 14295408773)) (node (lf 1515671) (lf 1144016568390074426) (lf 1515671) (lf 1515671)) (node (lf 1144037465621381278) (lf 1103478676735262756) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3293453) (lf 1044912086343778316) (lf 3293453) (lf 3293453))) (node (node (lf 121506572181645) (lf 864776897476165660) (lf 121506572181645) (lf 121506572181645)) (node (lf 9445602263833815416992) (lf 136353133035596) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805726941383) (lf 909823890007081008) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440961) (lf 101165136642070) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074117765) (lf 3506557) (lf 7969786163542802956324) (lf 11074117765)) (node (lf 10847144904496058220550) (lf 17046683688) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14832738507) (lf 1130496974085505032) (lf 14832738507) (lf 14832738507)) (node (lf 2007219) (lf 7969669054559328321544) (lf 2007219) (lf 2007219))) (node (node (lf 1302663) (lf 425995) (lf 972874282441408560) (lf 1302663)) (node (lf 1433647) (lf 13690830900) (lf 1433647) (lf 1433647)) (node (lf 6510288981) (lf 1130500273559961622) (lf 6510288981) (lf 6510288981)) (node (lf 2007277) (lf 8781650052977196253192) (lf 2007277) (lf 2007277))) (node (node (lf 10805747849) (lf 15033171979) (lf 10805747849) (lf 10805747849)) (node (lf 11585104749883086422042) (lf 136352327729216) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17248821465) (lf 1103512761596231716) (lf 17248821465) (lf 17248821465)) (node (lf 3162395) (lf 8781343814799604269076) (lf 3162395) (lf 3162395))) (node (node (lf 1319071) (lf 123155772080156) (lf 1319071) (lf 1319071)) (node (lf 55531042054213) (lf 9371981933915436531796) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738633) (lf 134705074077790) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195211) (lf 828750302701420570) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79791760605864921497911300) (lf 900805696709787676) (lf 828755801064947750) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 7822338316140471222316) (lf 57727112224777) (lf 57727112224777)) (node (lf 1827023) (lf 1103463281961631756) (lf 1827023) (lf 1827023)) (node (lf 2040053) (lf 828752500516749320) (lf 2040053) (lf 2040053))) (node (node (lf 11879456909) (lf 1116994971229945914) (lf 118759604551748) (lf 11879456909)) (node (lf 1958063) (lf 1117015860944044084) (lf 1958063) (lf 1958063)) (node (lf 136904298930377) (lf 1130494776270176282) (lf 136904298930377) (lf 136904298930377)) (node (lf 9445881521099734106334) (lf 675616914483101708) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1269787) (lf 136348502524010) (lf 1269787) (lf 1269787)) (node (lf 12953542831) (lf 1144024264971337800) (lf 12953542831) (lf 12953542831)) (node (lf 59930162520101) (lf 1103500667102363686) (lf 59930162520101) (lf 59930162520101)) (node (lf 3211559) (lf 1044936278552674324) (lf 3211559) (lf 3211559))) (node (node (lf 10625756967207516209168) (lf 1116987273641295912) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 927851487757353094) (lf 868442) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030211084331) (lf 1130534361642156102) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391835) (lf 999900282681540634) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 999900283084193824) (lf 1204357)) (node (lf 6644097059) (lf 954873077803057192) (lf 6644097059) (lf 6644097059)) (node (lf 15638012103) (lf 1117018059967381604) (lf 15638012103) (lf 15638012103)) (node (lf 69826438324303) (lf 6051162634893771505672) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 95118293082253) (lf 126453166161960) (lf 8191246172719034187814) (lf 95118293082253)) (node (lf 26941055131661) (lf 9371954890327439704108) (lf 26941055131661) (lf 26941055131661)) (node (lf 123158994157712) (lf 1130534357749841932) (lf 123158994157712) (lf 123158994157712)) (node (lf 1693419988264583256) (lf 8191120055436793167880) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7748434236364146507923) (lf 1144024264971190283) (lf 1044946171204288580) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 954865382698156090) (lf 3557187603) (lf 3557187603)) (node (lf 69825498701915) (lf 138001058627616) (lf 69825498701915) (lf 69825498701915)) (node (lf 3514795) (lf 828759097855049740) (lf 3514795) (lf 3514795))) (node (node (lf 1279038238836817932) (lf 8486276978811053899804) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559217) (lf 1117004865827717196) (lf 12953559217) (lf 12953559217)) (node (lf 61029808136231) (lf 1103512761998884906) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424565) (lf 7453205264187376533526) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 6494001601647080685604) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 139646433181736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385788735498) (lf 1103458883646619656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 7969660047360073564168) (lf 974899) (lf 974899))) (node (node (lf 385055) (lf 11543085067) (lf 8560199070791429079082) (lf 385055)) (node (lf 97318390243469) (lf 1144016568389681204) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098997070630109332) (lf 1103509461987557396) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2089211) (lf 972852292208853000) (lf 2089211) (lf 2089211))) (node (node (lf 1252017190627065862) (lf 1117009265149542484) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1368215) (lf 109964048269376) (lf 1368215) (lf 1368215)) (node (lf 193520556818520) (lf 138001058660388) (lf 193520556818520) (lf 193520556818520)) (node (lf 3260687) (lf 7969903243938975268876) (lf 3260687) (lf 3260687))) (node (node (lf 8117414157133615939724) (lf 109961632350236) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5033746499) (lf 1026937269984641108) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394278) (lf 1130525564072607792) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178821) (lf 999900282413105174) (lf 3178821) (lf 3178821)))) (node (node (node (lf 73735) (lf 3408255) (lf 891813892295540772) (lf 73735)) (node (lf 127005338427555) (lf 94565113954348) (lf 127005338427555) (lf 127005338427555)) (node (lf 14832738445) (lf 138001058430984) (lf 14832738445) (lf 14832738445)) (node (lf 2023603) (lf 828747002958528520) (lf 2023603) (lf 2023603))) (node (node (lf 1695903) (lf 900822184887795723) (lf 7969885249331675054128) (lf 1695903)) (node (lf 3154468903) (lf 1008922871206674484) (lf 3154468903) (lf 3154468903)) (node (lf 8120967257) (lf 137998776172566) (lf 8120967257) (lf 8120967257)) (node (lf 1941693) (lf 6051198665889813790732) (lf 1941693) (lf 1941693))) (node (node (lf 14563844233) (lf 15301927012) (lf 14563844233) (lf 14563844233)) (node (lf 12550824107) (lf 9150503904843137646664) (lf 12550824107) (lf 12550824107)) (node (lf 1859683) (lf 1103478676869480486) (lf 1859683) (lf 1859683)) (node (lf 3326235) (lf 7453205263087864905748) (lf 3326235) (lf 3326235))) (node (node (lf 14966579355) (lf 10469851164) (lf 14966579355) (lf 14966579355)) (node (lf 97926681115941660810297348) (lf 136353669906516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835916005) (lf 134706147819630) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342667) (lf 7453223280784909303834) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13490069641) (lf 85771235835932) (lf 7453277330577507614758) (lf 13490069641)) (node (lf 58827831877675) (lf 112161729380396) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 1130491476795719692) (lf 16040714443) (lf 16040714443)) (node (lf 8523817079) (lf 7969732104954111623176) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187977) (lf 12885426187) (lf 972886383511928902) (lf 1187977)) (node (lf 26941055115281) (lf 1117018059967332404) (lf 26941055115281) (lf 26941055115281)) (node (lf 1117015867454554312) (lf 137999044608026) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 17249018081) (lf 7305604284502109274124) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590831888008332066826) (lf 16644137080) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581215) (lf 9371954905720602493000) (lf 1581215) (lf 1581215)) (node (lf 107598678076773038304280644) (lf 1103512761730449446) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326247) (lf 999880487445495828) (lf 3326247) (lf 3326247))) (node (node (lf 15100813471) (lf 123151745187880) (lf 15100813471) (lf 15100813471)) (node (lf 1035941177349128326) (lf 17046683738) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 109412288176133265261609002) (lf 1130534361910591562) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539291) (lf 7969885237237047148570) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335431) (lf 3457387) (lf 999887084515262496) (lf 1335431)) (node (lf 15235063971) (lf 1026932871938015272) (lf 15235063971) (lf 15235063971)) (node (lf 15638143177) (lf 15435907174) (lf 15638143177) (lf 15638143177)) (node (lf 140203773452463) (lf 630578719186059272) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112710479093893) (lf 136348502523944) (lf 8560262118987189125158) (lf 112710479093893)) (node (lf 26941055082509) (lf 9371972904725949218860) (lf 26941055082509) (lf 26941055082509)) (node (lf 745555) (lf 1103472078591655956) (lf 745555) (lf 745555)) (node (lf 141303956185273) (lf 7453277314084833198088) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46732801122309) (lf 1026932871938015243) (lf 8191264204709729747014) (lf 46732801122309)) (node (lf 12550824099) (lf 102261695660090) (lf 12550824099) (lf 12550824099)) (node (lf 8523604059) (lf 1130525562998865952) (lf 8523604059) (lf 8523604059)) (node (lf 3227913) (lf 8781442889593360089100) (lf 3227913) (lf 3227913))) (node (node (lf 103914654638235) (lf 1026906483658752028) (lf 103914654638235) (lf 103914654638235)) (node (lf 17248559289) (lf 9371954907919625748556) (lf 17248559289) (lf 17248559289)) (node (lf 128108608643271) (lf 101166881923120) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359035) (lf 828753600967917590) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 7969741127546529169444) (lf 4630618117)) (node (lf 125355869642914) (lf 1117015860944044072) (lf 125355869642914) (lf 125355869642914)) (node (lf 112163810721930) (lf 1103464381204840456) (lf 112163810721930) (lf 112163810721930)) (node (lf 811091) (lf 6051207670890045292552) (lf 811091) (lf 811091))) (node (node (lf 1187979) (lf 109955995041803) (lf 891813893100847152) (lf 1187979)) (node (lf 103915460010125) (lf 918844280247222324) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376071191) (lf 1130488178931875862) (lf 6376071191) (lf 6376071191)) (node (lf 2105595) (lf 7969885227341442498568) (lf 2105595) (lf 2105595))) (node (node (lf 12416376981) (lf 9329000538) (lf 12416376981) (lf 12416376981)) (node (lf 16711688377) (lf 12885639232) (lf 16711688377) (lf 16711688377)) (node (lf 15101321437) (lf 1130512369127571492) (lf 15101321437) (lf 15101321437)) (node (lf 3195157) (lf 8781650055176219508748) (lf 3195157) (lf 3195157))) (node (node (lf 2214846491) (lf 918820093004709916) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 8412724220483030745172) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 16443179076) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162439) (lf 999881586957123606) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122439) (lf 85771235328007) (lf 891802890871013412) (lf 1122439)) (node (lf 26940786663461) (lf 837764095804915756) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 1130512367248523272) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 720650711733633032) (lf 1859795) (lf 1859795))) (node (node (lf 1140957193) (lf 954865381221548043) (lf 8191264192615101841456) (lf 1140957193)) (node (lf 11879702695) (lf 123151745499188) (lf 11879702695) (lf 11879702695)) (node (lf 66526426865737) (lf 1103500666028621846) (lf 66526426865737) (lf 66526426865737)) (node (lf 69826975227999) (lf 828743704692031500) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14564139169) (lf 15436144742) (lf 14564139169) (lf 14564139169)) (node (lf 12953559227) (lf 116561655005256) (lf 12953559227) (lf 12953559227)) (node (lf 6913024067) (lf 134701315031078) (lf 6913024067) (lf 6913024067)) (node (lf 3490077) (lf 7453232284685629177876) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 837764092583575592) (lf 1318945) (lf 1318945)) (node (lf 6912811079) (lf 15033172058) (lf 6912811079) (lf 6912811079)) (node (lf 1117020816129425608) (lf 134705744511044) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424597) (lf 828755800259641370) (lf 3424597) (lf 3424597)))) (node (node (node (lf 221195) (lf 10470088732) (lf 891813892429758502) (lf 221195)) (node (lf 90068884478223274941366282) (lf 954857686116761644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893214409) (lf 1103475376589717516) (lf 13893214409) (lf 13893214409)) (node (lf 1040503) (lf 828753600028393480) (lf 1040503) (lf 1040503))) (node (node (lf 1204243) (lf 918844284206678088) (lf 972888582535184458) (lf 1204243)) (node (lf 11215908654132681342992) (lf 868404) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12765696389844702937114) (lf 1130522264061280282) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162371) (lf 7305631306099873546252) (lf 3162371) (lf 3162371))) (node (node (lf 6862900449933387776138) (lf 1144050654123114616) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1532079) (lf 126457259802696) (lf 1532079) (lf 1532079)) (node (lf 107598678076773038304034852) (lf 138001058709546) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3260715) (lf 8560181044298291658772) (lf 3260715) (lf 3260715))) (node (node (lf 106113677893777) (lf 139646432870440) (lf 106113677893777) (lf 106113677893777)) (node (lf 40136939708425) (lf 9150612004428334268512) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742797) (lf 1103512765085892696) (lf 7315742797) (lf 7315742797)) (node (lf 3440993) (lf 7453223284083444187168) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 548871) (lf 3391845) (lf 7453250305681208459296) (lf 548871)) (node (lf 123708011454609) (lf 1116994970222805032) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933166948361) (lf 1117015860944126048) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676941) (lf 1071984262515638376) (lf 15906676941) (lf 15906676941))) (node (node (lf 1400971) (lf 94560953106439) (lf 1071957877524906022) (lf 1400971)) (node (lf 6862972516324592599178) (lf 1035922479141044268) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15101173905) (lf 138001058463756) (lf 15101173905) (lf 15101173905)) (node (lf 17114783975) (lf 8191102041038283653128) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403094675) (lf 1026930675263766600) (lf 1071975470918910040) (lf 10403094675)) (node (lf 105564995961004) (lf 105565599039546) (lf 105564995961004) (lf 105564995961004)) (node (lf 15101304989) (lf 1103472079396962336) (lf 15101304989) (lf 15101304989)) (node (lf 3252619) (lf 8781388846397831544844) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 10469310492) (lf 1286173) (lf 1286173)) (node (lf 2089135) (lf 139651399532616) (lf 2089135) (lf 2089135)) (node (lf 1099005867797004452) (lf 1103492970789290026) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3178801) (lf 8781650059574266019860) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3482023) (lf 8560181050895361425440) (lf 1335443)) (node (lf 15235113123) (lf 116555346772008) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 16643981418) (lf 1663051) (lf 1663051)) (node (lf 1144045712428351662) (lf 5534689829625983565832) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7527046280383705464964) (lf 954857688062918700) (lf 8560081977201117233194) (lf 7527046280383705464964)) (node (lf 11068532857727317475340) (lf 136350985551916) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933972254741) (lf 134702523645972) (lf 48933972254741) (lf 48933972254741)) (node (lf 9187586568371679461560) (lf 909828288926007304) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 117108525670547) (lf 1117004867103031372) (lf 8781650087062056714310) (lf 117108525670547)) (node (lf 1387172460461588500) (lf 125356808634426) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123160269275294) (lf 1130494776941264932) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195149) (lf 999900281742016524) (lf 3195149) (lf 3195149))) (node (node (lf 103914654638221) (lf 837755299711893532) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115288670369) (lf 13691076684) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608413863) (lf 1130512369932877872) (lf 128108608413863) (lf 128108608413863)) (node (lf 3350935) (lf 828759098526138390) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 828759099465662500) (lf 10000343173)) (node (lf 1368103) (lf 868392) (lf 1368103) (lf 1368103)) (node (lf 1495254455082893380) (lf 1130493675550572552) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 2056437) (lf 675614715459846152) (lf 2056437) (lf 2056437))) (node (node (lf 1302667) (lf 125353654517812) (lf 1071957878195994672) (lf 1302667)) (node (lf 8707709976289488486540) (lf 112156226453556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12618104422856315781142) (lf 1103475377260806166) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 2105581) (lf 8781559980984648679432) (lf 2105581) (lf 2105581))) (node (node (lf 12416376969) (lf 139646433181707) (lf 12416376969) (lf 12416376969)) (node (lf 1414197357163462698) (lf 12885770304) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 141302345490593) (lf 1130525563267301412) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227927) (lf 6272586620770541846548) (lf 3227927) (lf 3227927))) (node (node (lf 6375596055) (lf 1026906483659063324) (lf 6375596055) (lf 6375596055)) (node (lf 46734143692867) (lf 125358553464916) (lf 46734143692867) (lf 46734143692867)) (node (lf 66527500755017) (lf 138002266783818) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408201) (lf 8560199059796312801302) (lf 3408201) (lf 3408201)))) (node (node (node (lf 40134926016521) (lf 774704907143184412) (lf 8781623046772594769956) (lf 40134926016521)) (node (lf 57727112241161) (lf 105564659515436) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449862223) (lf 1130525561388253192) (lf 7449862223) (lf 7449862223)) (node (lf 958565) (lf 6125057697579801018376) (lf 958565) (lf 958565))) (node (node (lf 3288604689) (lf 12483354682) (lf 8781695110963702595632) (lf 3288604689)) (node (lf 16040452267) (lf 1026943867054456884) (lf 16040452267) (lf 16040452267)) (node (lf 136903762026697) (lf 1130534358420930582) (lf 136903762026697) (lf 136903762026697)) (node (lf 141304358887647) (lf 8191020978444014092300) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 972878684649324680) (lf 1106026) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12684992669) (lf 109958277054536) (lf 12684992669) (lf 12684992669)) (node (lf 15504007363) (lf 1103492970520854566) (lf 15504007363) (lf 15504007363)) (node (lf 3277089) (lf 891813891221798932) (lf 3277089) (lf 3277089))) (node (node (lf 10625756967207516225564) (lf 1035922479140667432) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 127007083520195) (lf 126450951569498) (lf 127007083520195) (lf 127007083520195)) (node (lf 136355080077512) (lf 1103503967784779846) (lf 136355080077512) (lf 136355080077512)) (node (lf 3424599) (lf 101165405077530) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 891813892027105312) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 105560230330408) (lf 2885984291) (lf 2885984291)) (node (lf 12101532535098123534344) (lf 9372063005305799114848) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1957999) (lf 5534653800828964536328) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 9328558120) (lf 999890383050145830) (lf 80999653353768227677749252)) (node (lf 837765199679471754) (lf 8412724198492798189612) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 113263389507728) (lf 1103500665357533196) (lf 113263389507728) (lf 113263389507728)) (node (lf 66528440295513) (lf 828755799051681800) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14161207443) (lf 13422362635) (lf 972886377069330500) (lf 14161207443)) (node (lf 105564995944592) (lf 112162668904506) (lf 105564995944592) (lf 105564995944592)) (node (lf 1826911) (lf 1103478676466827296) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 828755799320117260) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 7822194192156302082076) (lf 18143888187405) (lf 18143888187405)) (node (lf 21475369008) (lf 9150539935839179931724) (lf 21475369008) (lf 21475369008)) (node (lf 61029942616135) (lf 1103503965905731626) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309873) (lf 7453178242589612261398) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3252619) (lf 8781559994178788212768) (lf 1089541)) (node (lf 55528357437477) (lf 126450683035688) (lf 55528357437477) (lf 55528357437477)) (node (lf 99739700883462732043010058) (lf 137998776573974) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007735) (lf 666607516205088776) (lf 1007735) (lf 1007735))) (node (node (lf 385041) (lf 1035922481624170540) (lf 7453376411968333201450) (lf 385041)) (node (lf 95119232770189) (lf 102261695397940) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530389) (lf 1130514567077117972) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007723) (lf 1071957875511640072) (lf 1007723) (lf 1007723))) (node (node (lf 117108525670533) (lf 14228185172) (lf 8781650089261079969866) (lf 117108525670533)) (node (lf 12416508055) (lf 136351925076026) (lf 12416508055) (lf 12416508055)) (node (lf 139652943691934) (lf 792723702625468452) (lf 139652943691934) (lf 139652943691934)) (node (lf 3162383) (lf 7453376395475658784780) (lf 3162383) (lf 3162383))) (node (node (lf 6936696433977169445004) (lf 9371810766343270563868) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1597507) (lf 139651667968076) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 1130514568956166192) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506497) (lf 891813891356016662) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074183301) (lf 3539325) (lf 8560081973902582349860) (lf 11074183301)) (node (lf 10847144907794660253702) (lf 864785690750517292) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15906480331) (lf 1103478674856214536) (lf 15906480331) (lf 15906480331)) (node (lf 2056439) (lf 8191029983444245594120) (lf 2056439) (lf 2056439))) (node (node (lf 1433735) (lf 1138740) (lf 999895880608284720) (lf 1433735)) (node (lf 3288719403) (lf 1117004865827602484) (lf 3288719403) (lf 3288719403)) (node (lf 5973385289) (lf 134702523662358) (lf 5973385289) (lf 5973385289)) (node (lf 2007261) (lf 5534689831825006821388) (lf 2007261) (lf 2007261))) (node (node (lf 12416458901) (lf 15033524320) (lf 12416458901) (lf 12416458901)) (node (lf 12685107371) (lf 139650862661696) (lf 12685107371) (lf 12685107371)) (node (lf 15101272225) (lf 1130534359360454692) (lf 15101272225) (lf 15101272225)) (node (lf 3195163) (lf 6272613642368306118676) (lf 3195163) (lf 3195163))) (node (node (lf 14966595743) (lf 125354795368476) (lf 14966595743) (lf 14966595743)) (node (lf 55531042086981) (lf 14227947604) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500738601) (lf 138003608961118) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244363) (lf 7305631313796454940698) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740205152082650513412) (lf 918820094950866972) (lf 7453250308979743342630) (lf 9740205152082650513412)) (node (lf 57727649128457) (lf 8265060173910305767468) (lf 57727649128457) (lf 57727649128457)) (node (lf 1958095) (lf 1130484879725854732) (lf 1958095) (lf 1958095)) (node (lf 2007269) (lf 738665110243147784) (lf 2007269) (lf 2007269))) (node (node (lf 1187981) (lf 1116994971498381370) (lf 122058139484228) (lf 1187981)) (node (lf 1450033) (lf 1144037459110920244) (lf 1450033) (lf 1450033)) (node (lf 15101272265) (lf 1130496975293464602) (lf 15101272265) (lf 15101272265)) (node (lf 17249067257) (lf 7453160222693544607756) (lf 17249067257) (lf 17249067257))) (node (node (lf 50031738724379) (lf 136348770959466) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953542815) (lf 8486511190180933402696) (lf 12953542815) (lf 12953542815)) (node (lf 59930430971973) (lf 1103503965637296166) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227943) (lf 891794094777991188) (lf 3227943) (lf 3227943))) (node (node (lf 10805829789) (lf 1144008871808172072) (lf 10805829789) (lf 10805829789)) (node (lf 8486430125394151096454) (lf 136347495776346) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930564976683) (lf 1103503968053215306) (lf 59930564976683) (lf 59930564976683)) (node (lf 3440987) (lf 1044936278955327514) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 1044936279357980704) (lf 1335429)) (node (lf 11208532131) (lf 1026930672914726952) (lf 11208532131) (lf 11208532131)) (node (lf 13490512009) (lf 1144039658134257764) (lf 13490512009) (lf 13490512009)) (node (lf 69826438291535) (lf 6124949611188743929864) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112710479126669) (lf 1105960) (lf 8560181054193896308774) (lf 112710479126669)) (node (lf 59926672416811) (lf 1026915280154820652) (lf 59926672416811) (lf 59926672416811)) (node (lf 1728595) (lf 1130485979774369812) (lf 1728595) (lf 1728595)) (node (lf 1693419988130267224) (lf 828759097586614280) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1220629) (lf 954875280248963148) (lf 999917870841004100) (lf 1220629)) (node (lf 1532083) (lf 116560715481146) (lf 1532083) (lf 1532083)) (node (lf 8523620447) (lf 1130512368859136032) (lf 8523620447) (lf 8523620447)) (node (lf 3383707) (lf 7305703363693911605260) (lf 3383707) (lf 3383707))) (node (node (lf 1279039888305586188) (lf 774704904928591900) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953559201) (lf 1008918473831350348) (lf 12953559201) (lf 12953559201)) (node (lf 108203214782563847118798918) (lf 1130534359763107882) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473717) (lf 8191075027137100775446) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 828753601907441700) (lf 4630585349)) (node (lf 125905692565667) (lf 1026943867054456872) (lf 125905692565667) (lf 125905692565667)) (node (lf 927853687049044106) (lf 1130480481410842632) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007715) (lf 8191020976244990836744) (lf 1007715) (lf 1007715))) (node (node (lf 647199) (lf 11543863340) (lf 8560262121186212380714) (lf 647199)) (node (lf 130304007577765) (lf 1026926274868150324) (lf 130304007577765) (lf 130304007577765)) (node (lf 1098999269653364884) (lf 1130531059751780372) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056379) (lf 999873890375729160) (lf 2056379) (lf 2056379))) (node (node (lf 1237139) (lf 1144030862041055243) (lf 1237139) (lf 1237139)) (node (lf 2023575) (lf 112163071557696) (lf 2023575) (lf 2023575)) (node (lf 1585320401457315872) (lf 134701180813348) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293455) (lf 8560199054298754662412) (lf 3293455) (lf 3293455))) (node (node (lf 8117414155484147122316) (lf 9150485866255372320796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5570650179) (lf 116555346821204) (lf 5570650179) (lf 5570650179)) (node (lf 8781695141208057757862) (lf 1103509463866605616) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195205) (lf 1044936278686892054) (lf 3195205) (lf 3195205)))) (node (node (node (lf 188423) (lf 3441023) (lf 909828290805055524) (lf 188423)) (node (lf 15503515811) (lf 11543150636) (lf 15503515811) (lf 15503515811)) (node (lf 15906480269) (lf 134699301765128) (lf 15906480269) (lf 15906480269)) (node (lf 2056419) (lf 693629113969360904) (lf 2056419) (lf 2056419))) (node (node (lf 1695919) (lf 900822189384204346) (lf 8191246178216592326704) (lf 1695919)) (node (lf 7449468971) (lf 14227767348) (lf 7449468971) (lf 7449468971)) (node (lf 8120901705) (lf 1103490770423824406) (lf 8120901705) (lf 8120901705)) (node (lf 1810621) (lf 6124985642184786214924) (lf 1810621) (lf 1810621))) (node (node (lf 14564139157) (lf 15301640203) (lf 14564139157) (lf 14564139157)) (node (lf 12550758555) (lf 954873078205808712) (lf 12550758555) (lf 12550758555)) (node (lf 6913040483) (lf 1130500274633703462) (lf 6913040483) (lf 6913040483)) (node (lf 3375389) (lf 7453223277486374420500) (lf 3375389) (lf 3375389))) (node (node (lf 1302679) (lf 1144000075715657756) (lf 1302679) (lf 1302679)) (node (lf 1630279) (lf 139652204838996) (lf 1630279) (lf 1630279)) (node (lf 128108608659657) (lf 138004682702958) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457357) (lf 828753601236353050) (lf 3457357) (lf 3457357)))) (node (node (node (lf 900799099506311300) (lf 1008892084880637963) (lf 7969786164642314584102) (lf 900799099506311300)) (node (lf 58827831894059) (lf 9150503889449974857772) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972615) (lf 1103472078054785036) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 8560027915313891016712) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 12886040640) (lf 999907981276201030) (lf 11879587985)) (node (lf 35737416572945) (lf 1144039658134208564) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232909840411) (lf 1103490770692259866) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018049) (lf 7453178237092054122508) (lf 17249018049) (lf 17249018049))) (node (node (lf 87421711769747) (lf 17046757502) (lf 87421711769747) (lf 87421711769747)) (node (lf 2089153) (lf 8486529204579442917448) (lf 2089153) (lf 2089153)) (node (lf 107598678076773038304280612) (lf 1130534359494672422) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162411) (lf 7453376399873705295892) (lf 3162411) (lf 3162411))) (node (node (lf 10805813393) (lf 125351036878888) (lf 10805813393) (lf 10805813393)) (node (lf 1646665) (lf 1144050653250650202) (lf 1646665) (lf 1646665)) (node (lf 109412288167125515646877738) (lf 1103503968992739416) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3318163) (lf 7969903251635556663322) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3539307) (lf 1044923081460056096) (lf 1597575)) (node (lf 11476983971) (lf 13690830888) (lf 11476983971) (lf 11476983971)) (node (lf 14564270217) (lf 1144040757645885542) (lf 14564270217) (lf 14564270217)) (node (lf 139654017630414) (lf 7305541231908302716936) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 112711552835717) (lf 136348770959400) (lf 8560289140584953397286) (lf 112711552835717)) (node (lf 59926672416781) (lf 126455380754476) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916739) (lf 1130493676355878932) (lf 14295916739) (lf 14295916739)) (node (lf 136904835801273) (lf 7969786148149640167432) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10182836931262867980292) (lf 112159515033676) (lf 8560199086184591867974) (lf 10182836931262867980292)) (node (lf 12550824083) (lf 12482986042) (lf 12550824083) (lf 12550824083)) (node (lf 69825364451359) (lf 1103509462792863776) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260681) (lf 101164465553420) (lf 3260681) (lf 3260681))) (node (node (lf 86322065875085) (lf 85769020932124) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953460897) (lf 1026932872340865100) (lf 12953460897) (lf 12953460897)) (node (lf 128108608643239) (lf 138001058758704) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391803) (lf 747680006079299606) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 8560036937906308562980) (lf 2483200005)) (node (lf 1026915284114751620) (lf 15301640232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113263322349706) (lf 1130485978969063432) (lf 113263322349706) (lf 113263322349706)) (node (lf 811059) (lf 6124994647185017716744) (lf 811059) (lf 811059))) (node (node (lf 1187975) (lf 116557292929076) (lf 909828291610361904) (lf 1187975)) (node (lf 130303739076749) (lf 109957203165236) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973270551) (lf 1130491477466808342) (lf 5973270551) (lf 5973270551)) (node (lf 2056429) (lf 8191246156226359771144) (lf 2056429) (lf 2056429))) (node (node (lf 14563860629) (lf 737291) (lf 14563860629) (lf 14563860629)) (node (lf 2039993) (lf 1026926275271098432) (lf 2039993) (lf 2039993)) (node (lf 15101321433) (lf 1103492970386636836) (lf 15101321433) (lf 15101321433)) (node (lf 3227925) (lf 8781695091172493295628) (lf 3227925) (lf 3227925))) (node (node (lf 2214846487) (lf 112160655638556) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 8486511196778003169364) (lf 15235342531) (lf 15235342531)) (node (lf 1908841) (lf 16845832260) (lf 1908841) (lf 1908841)) (node (lf 3211591) (lf 1044917583901917206) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1237127) (lf 85770966892555) (lf 1044925280483311652) (lf 1237127)) (node (lf 22542605918217) (lf 102266124582956) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989323) (lf 1103492968507588616) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 7305631303900850290696) (lf 1859763) (lf 1859763))) (node (node (lf 2214731789) (lf 102260621656075) (lf 8560199074089963962416) (lf 2214731789)) (node (lf 1450159) (lf 7114276916) (lf 1450159) (lf 1450159)) (node (lf 66526963769417) (lf 1130522263792844822) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902529118) (lf 666609715228344332) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14564139145) (lf 15435874315) (lf 14564139145) (lf 14564139145)) (node (lf 12685107373) (lf 9150539933640156676168) (lf 12685107373) (lf 12685107373)) (node (lf 6913024035) (lf 137999849914406) (lf 6913024035) (lf 6913024035)) (node (lf 3522845) (lf 7453250299084138692628) (lf 3522845) (lf 3522845))) (node (node (lf 35736342749213) (lf 864785690750451752) (lf 35736342749213) (lf 35736342749213)) (node (lf 5302181955) (lf 1117015860944044122) (lf 5302181955) (lf 5302181955)) (node (lf 136355080093924) (lf 138004279394372) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473749) (lf 7305676349792728727578) (lf 3473749) (lf 3473749)))) (node (node (node (lf 352267) (lf 10469212171) (lf 909828290939273254) (lf 352267)) (node (lf 90068884532267570048622602) (lf 116559775957036) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15101190349) (lf 1130496974353940492) (lf 15101190349) (lf 15101190349)) (node (lf 974951) (lf 747672309497905160) (lf 974951) (lf 974951))) (node (node (lf 1543675923) (lf 918844284475113544) (lf 999910180299456586) (lf 1543675923)) (node (lf 11215908654132681310224) (lf 136347495776308) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12765696388194831515674) (lf 1130525562596212762) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3187075) (lf 7453205258689818394636) (lf 3187075) (lf 3187075))) (node (node (lf 711654513434574986) (lf 774704900767809564) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1532063) (lf 13422641224) (lf 1532063) (lf 1532063)) (node (lf 128108474425509) (lf 134701583466538) (lf 128108474425509) (lf 128108474425509)) (node (lf 3309867) (lf 7969903248337021779988) (lf 3309867) (lf 3309867))) (node (node (lf 123705863938193) (lf 102260621656104) (lf 123705863938193) (lf 123705863938193)) (node (lf 57730333745223) (lf 1035951066711900256) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742765) (lf 1130534362850115672) (lf 7315742765) (lf 7315742765)) (node (lf 3490145) (lf 828753601639006240) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p36503 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x74c7028ce71a0a484491ac103017648ce39787310dfe1c0c3b0874f03ca14440ba42ff859e1adc35a838b06560e3417f8d76a463013404186c30d8203a411d80a3004e054c0d9878d83a647e217fc26301ce489c0f187670e161e3417f51f5818603244f08d9703d20b7c6dd82931a9e0a5464a804d01460ba46bb8211059a034c19691f519cd48ae02c82490ed61bfc38c80e5244e48a40008068a3eb013411d802723f234140e1810323ea48a40a98c6aa45301641319201826a09243a488210ee147d668281030386016436186c1197606cc0ac8c6b0066098c07291f1826a01a44c8c743115320fc38c473d8ec60916420873c83d309146eb83991b7607a48fa823d1a9e09741958d76848b091435b86b511520e2a122d201048922a60f491f505d20b7c6bb8dbb04ba08f46a742459152091406081db03ae074c0e68e0519ce3414081899123e148060ed81d703a638146738d0509ee47c66fa91b5098637b28c9c3991bad278635b89dd810e48a2443c45108751b9607e8103240110b6044919284f31c3c3b941e98d6a27bc4f081e903b6147470241e9a3e227a435b89dd111a48ac6cb827704f247d454c85fb0ab2221c44589e10d6a27bc122865b0c9e07a41c582e905be35dc19c8dbb04921dbc3838733085a02ec07380e51a460564635442d8d56484421686e50be648be42a8819908e20620f4cdd7071a27a435b89dd111a48ac6cb8277110e222c4f082450d6a0e6c1cc8d231b76039c90b845b242210b40f48e051bea14ac243843aa45b1dcc05d870f0e6d486635b9218a4571adc914c2e50515486e8b68e04848b486c68281c3243908f611e80170489486e9138d23037602cc05691f515321adc0428181030a06640c3819b002a009c07e8cbb192a00e404787270e521c0c38387890e7e486c11f8d4f0462047a90dd2271a4606ec05a80ad0d6e1ad490d838b071a0e7c17c8dbaa44f06ec35b81bd037e34146739225810a4862911c211049148862958e04a43706ec35a80c901ae486c90fc52f1c0948768f88ce6a4371adc0e381c519ce341490cc10d0309485e17c921581761e1c6f0c83f0e5d07a635b86b501ce0be43c3878d0dfe1c2c397876701764844702852b0a6207a40c39215030234124c8cd051a464854908807d0d861b0427b899102ea06d40d987530096029c38584410fa210bc1d98de0a42b061c0c4818b19763254909c04b01454846231845f1bda46d46fa520980ba48428fad2090d7a193c32391f5067e1a8a8fad20923ea1a7c6eb5209a3fa482455352118d861af435b86b500ee057c0ad80c1241f030c079920d875a0e2a904c6ab23ea132c2df920924171ad455452098cea1b84903d1450d21481600c9203805608ea900d1f91a0947fe33d86e10e2f214438b884390861aea8fec6bf0cae191c2c151f5a3e247d28fdc6c10cb2191c25851f98d6e47de0428184a3eb37fc67386b5097a12fc7028ded03b611dc29751478cea451a8f9c32b1bad47c61968dd6a3af19c428484b08447475c3ce42218442088c33151c986ca14348e447158e2a20ea0c8c16f032147be33a91daa39b47343ce51ed906647ae42387928e2720d438987ad071d47a633f83dd0989479e342866d0dee0cf435251e5a33200b28f1c7170f51478629a87db108e1fea8efc1e1072147760ee812b0365476e35686e28f2b1e541c887130f59476642891d790a61e428eac32323371aec8cd87948d2b199434a47dd906e1f723f5c7eb10a61d5a8e9c7d923a3214c3f551cf8fd6473642988308fcb214c3f2475b8eb6472e41b8794a39307f404b81b4a38f0d9436c51c585c60a228e1c691238314d424ac835106e1ff2245c48b018a12528dfc66f0b061b4c25851bd8dde1a8a8ddc669099e126425451b9843608648d651b7a35a021c10c82e505110ab610c82ad050d10de1dd8436a36b022423883bb087d1aa637a86a8a3670bec8d8c76b235f20fc3c3435b8d6e0d7c1ad51ad8d6e0d6a8d5c0c1018a149a8d4c6b50de6469e1b186d8a34b018c1f651a390421d228d0c3ef0b3b16742d28662a33f032c068802c8afb199c2be919d8d7620248cdc8371091466610d821d0cc5465e031847107d946560448c67232711cc21f51918d0214928c7c0630d421a0c1fa518d954e0d7c597518b88f603628c4c46d230f073c29351858dee1aa28c1c6830d4d14e628a8538a30302fc0668208a2ff01748bec42100ed45ee30586d8a2f319b434086a4a2ef15148bac46d092545ce02e80f300ed45c607b83a7061910de0448471086d15462a8854b0db145be2a1853d0db114a62368493018214aa292c52901aa14928b2c46b22c945b60e7854522d711b4295516980ba11ac20b83eea2cf11ac20b83eca2cb105c24951398d760e3c42288470f551c4642487130f2a211438888332271458e28683670db1458628686d8a2bf1ac421585fd09f2457635d87eb22b7214c421515985ce0a2a8abc21f050d455633286930aee20cc403c847100d192e32c864b22a7182c8a8c5050db1453e358842b09fd453608581130365452e240848901b1452633286750d5a16e42de85bf0c1e451e34986e1228b20c48a1c85310a14506089817ea27f13542688bc0a27b127c250802ca277199489cc6950c6a0c8289bc5ff148d44d63588511093a13e2348c6650d21) (ReplayFast.packedGroup 6 0xb5c91580ab04b60cac90f804500ee029c05181b3024600b41f38451078948d61188a56a45734c46618ceb1a12351c07384672466020c0c381890146012c64f40ab8dca0ba40418cbb23e60b5c03f81cd03a6075c0ed81bb01821b0c35f82c3015634446788ccd1b6a119c9158c51008a029c2288daf0be213dc518523380ae48d2915c057006a038c90dc0691bc302ec6f0871881571b941748083197647cc10781cd03a6075c0ed81bb01aa1b0c35f82c305260cac90d80830156039c91588871a31486e16b807f24361e1c37f872f243b33446e7805708ce02ea90dc2d705f547ce1958d7ca2fb1b0c35f82e9010632ec16186e50d82005c013802b0f1a486c91380c101aa06ec0ed81cd014e028c21f81b30882061c8be81d723e545f6013878d04161b0c35f82e919760b0c03f82d7243a015c8be923319e236d46d7810308ce13dc2f88433247a05d2921c8210ea548ce13482932456371c0a98c60a4570b5c03f84610be22a2413e87790e061cc405d80e719d213dc68e517d9a6233ac6848d471a82040c073917ca44f1b0c35f82e9010632ec16186bd0d6e1ad41c5832b241a0eb40fc80a2a44334d490fcd9f04d2315290ec32b066a33428f9d1f31991486e36186bf05d2020c65d82c30dca0cac12b9201148e28046be520d8d861af435b86b5018203ac9064d399a72311c1fe8d3c94031adc35a82751412184450052018d6a27a44f7861113cd47ce6868d7b19de36446c580e705a601f4081917d88ce13dc0034cbb8d6e087c14746e5a3e607a213bc38d03c507a63728d4f04ee490c6bb81e904be09846358e0b00ba01148be41e98dca353c6bb820d00b207a414886c30d7e1adc35a8cbb015a02d40dd92271a4648fc6dd82c305ca0e2c6ebc38d192932ee3728d4f1aee083402c82770106490c0f486b70d6a32ec6dd82df0556365c03f82d51bae48041c5839904921dbc41791f50e66036422d80baa40307a413b82ab1b2e0b5403f805903b63814908919381761ccc6ffc7070ede488a6ebcd7703d209dc65d8dbb0556365c16a86e50cae196c114923f1a46353c10680832486038c63580451bae075c0e98ce71a0a040c02c92008e171c2c3a481349baf017416f86b70d6a196c32c86570c9e0e2c06c839908d211ac19c83c5026e467a65dc6e51a9e35dc1068277010607a436186bf0d6e0bbc16182e5051e009c3c68d0500fa32ec3a780e71a460bfc6eb4cbb8d6e0b9413b8083051e0074921845b242203640ed8e048e9f0b4402c80bb0e661c1c3b782488dcb09dc0f482af056a365c6dd807f059e1b940dd81db03ae074c0e68e0519ce3414691921100ae039c05d87330e0e1dbc8f98d772446039c1318c6b1bae1d3c91946e584ee07a415a8dbb055e365c167807f05221b0c35e86b70d6a1b940c392371a0a488465d82e907160cac19a838d075a339c90e8057038631ac072921a99771ad46eb8cbb1a460bfc19680d719ce05746ff84bd243d32ee65d919318d522a6454876aa4371ad490b9211243532ee3728187246e32ec68252218dca061c91b8d0504ee07a415a8dbb23e635dc1318c6b1977375c3a7c15902a6348c0c48cba8dcb09dc0f482b51b76488463586e504c647cc6bb46e584ee1d3c69192471a0a4884635805503d20ad46dd82af1b2e0b3c91586ff0e861dac9118d77066a339c372924b838604d2915c27703d20ad46dd922118d6039402a874f1a460abc6cb82cf05221adc35a865b0c9e1c643c3806924560be4019838d19760e2c0a782e90671491e0cd9236a457015409c8069006632ea910c74f1a4605646eb521d84ee013402e80832486195c32782e9042e036403b825b07d216cc8d8c5d704811d3e13b81e9056a36ec35a922701ce1d3c06b82e91aee01648d88c6b1bae0cb40af8ce71bfe1b9409a87430dfe1d840f285310a6648828d8c74f05d2464e6bb827703d20ad46dd8263055e365c10882cf2456487264ac2f9236209224ebc83f0ed51d3e0ee827703d20ad436186bd0d6e1ad41c5833b075909de13b80c7232509de64a81e9248a48fc69180df00f61b0c36092471b2e464c0ed81d703a638146738d05036a062c08180572422489c35a9233017604d43a187450dfe1c0c3b0874f03ca05d40b9851504ee275a8c9c1e9248a0b7c35b86b523260e2a924c8410e9d491e64a81e9248a48fc69180df244e0b7c03d82910d6e1ad4154828f1a9e009c015803b0f1a34140c5808f0e4a1bfc3a69247071603540ed81d7087e38146738df5020613dc0ba524783d2464c922c6c30d7e1adc16382cb010e0b94920524383d21b0c35f86b70d6a02f406080c307160c0c07782c70596490610c828e8f7b20fc3de47d190821cc2003c1750e9e1d4c381870b0e621f4405d8007085d48fe0e686b70d6a0b7c1cf838a83d307a46eb523d8ea620843e8523b8ec20792919c1032465483e36186bd0d6e1ad490752398d6e1ad41c580d9071a116c0f180bb1bc21d8291bc6b7030302140c051f58cb6193c02f8061067107a635b86b523ea0bfc0f48dbb07320e2c0608304a4531bfc38c806885ff1adc35a81cd07360e2a0f4c9e11b2e07a41498d4f052a32540268083059e47d435b8d23244e48c463582ff030e028c0608181065a0cac6828ce71aee040c108922885ff01540739227059e01fc17f81db03ae)) (q (ReplayFast.packedGroup 6 0x465461d882f18c21c1462c83b30082003a381c61703761b94168824700b2278432b864f0e061c9c2f8832d0f1247e4013801504764b043854789a54232f40de8cbe8e4f06ec68681bd037e33bc90c8cc88e07185c05980ad0dca278419682ff0192035c381924f189a098c393470385a2091c02c86570c9e17c438182630e1748042c687078b7a46d49404703837630fc63081c3087e310401491f88c2f1b94168805913c20cb4905878904c61c0c0ac814f187e313461d807f042203fc09a874910421df430b827d25564b0a381c78904ca098c12e86e513c2222c3858c4d0e0e1c0a385c78904ba0994445920b0dca0cb4168805913c2054c66f8d2b1986327c03f821101fe1c2c30b4cdf93c2337c03f807b246231fa66fc78904ba099444586e5065a0b4402c89e119be332490681350e92208439a80bb08c211949644cdf8092057c32386c10cb2054c2598d090f120974132888b24161b9419682d100b21b0c35b8211246208ec0dc8023004e060c30b88210e92348466f8c9719aa129c638818f131d348609a810301fe326230bc0590e6a1dc405d861704a134263c4825d04ca222c13182ef065a01644f086c30d821adc65f8d0d18864af4684807f02a6326c07f81350e8648c411d883f18ea06e401180270e4a00e40c1808f031a33a2445c0db254e039c69082fd1a111e2690586e505a2091c02c86570c9e48044f4888b0b7a18548da921525861e2407381590be23462965c27d01761f443bc52bf907e1dda63cd2bf18f231fa963c1db0a5d1c1e230846525611c0e02c86e505a601fc05d87330e0e1dbc39887030ef2084413e85f1258e4ac2103c5bd040d4b266c591b51b05464e02c82d323251d3e04382e50d6e0a3c105874ea58f165412852c5905e1dba961c0e50f1217c463052c184ba098c62352bf853a0a5469552bd8d861b0400a80450092011c3c6924518ea06d46848c9b19d2063414e825d12fd4aee3b292b9905e1c72958cc61236a317294ec05904c64a72932c32d015601e495886e5198a4ae40dd81bf0386342c67682ff010a47e492380d705ca00a49228c7b1aa610fc14a8d6b0be22a8203cc6b700f201f403f8ced1aa6074c93252b181ce4ac468552b98156331402b86e5256a0b4c05d87330e0e1d1c95492b780ae04d295ac46108ca4ace6b591b51ac54ac6072815918954aa607e810325514abe190822306914ab6429879ca55703940708887186d4aa63c68cec991702248da843b08a2322a953c0e701ca310a952c66b06424a8e8f686928f13278407380e51a1a0564626472793c2074c8fc8107194648dc0c382d3248e31fc01c808f0f121c9a950c1bf038633a294fc7790f131e2417d4c79852631e294ec03300d14a6e32d864f05fe0ce294ccd6b0b2a378a94bc8410e4d485690a82faa52b33b467d8595236a33e28adc6430d76456c41452938e2e1b8a948c04d01454a3e040928f00b2075c9418d91038a4a3694680baa51f039c0728d0d02823132946c7330e0e1dbc127528b80fe0164108926b04fa1db4944c8410ef14a1e10083aca50b0164935528388ee499a940cd6b18c249ac07291b2a4ff06f40c580bb012249f6397883f0e4949ee0418045014549e609d81b2a4571b0c3608045008e06da443c469110d1c3e23084651bc51bfe3b587730dfe1c3c38c87c3245549de38392758e6602ea939c0bb0e5e1ccc37f87070e321f04915d22b00d949c641787c0a4df082c147526d865a373a935c2110495221e0418886a4d3196c3278338a4cf1ad42975265a3f20b94931c027051d4986172828ea4bf491c688525d88c2119492ccdaf236a369a90cc0852431081e35a8a9f1542184455440ab815649144f0832b040e35f2906c0fd02061e3467742078dca0cac17486c30d7a1adc35a807f24b2081c1d6838b066a06ec0ed81d32419496e0819254840f496437280ab0656491417486b70d6a07341c58335040e321a000c069000204d217ec04922fd081e668806124b6070c02b80e1052a0e3416b807f24ba081c06c845b05f9081e35a80c5040e14ac6e78aa915161454549525d811222c42f88dc6a4b733cc0fc92368f1321043c452598656367a92bc089197711a406c40ab86560ba437280ab0376076c0eb81d3039a32ea92ad1b10175487641787469977020c65d92211b3e48361698cd11a2a33cc02b810301ce04d490e8747105e1cca8d8c70b0e6945f620b85b281570ba490680ab042e01340418cbb00c21b9436186bd0d6e1ad41c580d9071a0eb419a924722fa0a44910825b24aa367c32b864f236211ac2d951b185a6116c10b80610b4e46c4668805724ae039417e525798ba11b42618c6685fb02ec39b82fd0f1f1c3c3c7525599a2070c6795253a4a233fc0e38cbca4a3070c0e28ce2a45700141f151b1a36201da910c07d00fe33ba8bec217009a08ea055c2e9010632ec03086e50d861afc35e86b70d6a196c32c82c322fa02ac1c5838d06560cd490683ad01b2491c910924d022a48ac6be8cd11b3e33cc16b81c300fa116c32c865700ae485c0728c55008a11a423583c5233d493e67781c3199148ae6cf922b1a69493604181a5242548ae1498d7ca44f20fc3a152218656489c0229220815745f436186bf05d2020c65d82c300c21b9436086590cae03040dd81db03ae074c0e691f300fe) (q (ReplayFast.packedGroup 6 0x13dc983c1db1ae14c164438d8aa607035406986b508ba11846f48e05260316bc3144d778c4a35da937c055006e10240354d3d9a8246d42618d3ca3e3034c06386b7244609249378d0c8017015400087f70ee60924005800323e1000602a87210e960002908c46724214bfe1c68291060931c69788c70a5fb117c2318cdb236a336297dc27706091f4600780bb0fa21c023bfc7f70efd34c635b8d311af649060439240a5f3035c24947b9905e1ee297bc219058d1f163d387c4a5eb0b3407692f387320c32978c0830d6e0aac14552ef85c2189293ed27d01754bb602682af043208ea975c73101754ba60438b4aa5bf4b841c952d3830e062c9488c86a587061c0f14c3b809e30ea957c05501ba023c03591fda5721ca25a4c10302692cfe24e851109f52cae35a86b71573074c4cfc2df071520d60698c988f2701fc13d46e3933e2d243c686e3157247f412046e3933e1b8c41a8b3f243e2cac33286b70b7e483441988470f262bf49098b28a43f072492392aea41b19949694b49967e267c0428b49039247e49238027243d2d264cf8b3f00ca1c2c36186bf03a6091c17282df05852cfe371899f148e019459f8b490e160cac0e982471a4e0b7c1318d30a3c747e408381b896931b8c59f8a471a6a48fc1958d3104c6349a59fc99f157208ec3c6c0270f192cb617983929573021436186c10d6e0054027804d030606140e481b894cb0bcc5a34835933e2cb40e491f9004e491c35a86e3010a20d455292d1243d20d60e491f9002a009c9238291241e08ec63c923f1a611b8e4cf8085148e1ad411586e3165a07248fc9247004e487c580822d15491b8e3718665148e09b4134899f00ca4b4c41a88370f5a299459f870b06760e3c55c4a65948e09b4371866525a620d441b87ad04d208ac4cf808500ca07740e48b4923f2491c013921f241e29941168393157248341d38d7a94cb267c042822b0392491c8fc8027243e1adc0328a4716921aac52a8a5d23c60cec53246e3948e09a4115899f010a019435586b7165607740e491f9248e009c5a486e3045a487c52e8aa323c60cf4532521f8d861afc35b82cb05921e7e16d828e8dc71aac35a86b716022bfc55792c3067a2ae41c987ab0f62211c3d9879f10b60d2431a86e2969348fc90f4b2b933e0194595870b067e2bfa595c99f00ca1c2c19f833b148e1aac35b8b4923c62caa59fca4704da19ac4cf80650e162cb49698835106e1eb4118826904560cec1c78b3e96971adc96f4b3f8c8e195c35f8589167d2cb63558a47133e019438586b50d6e2cb419d8b4b1602478e1898703069209a48f1470ba4161c2c0b04d238c4a348a973c85525cb211c3cf52dd80aa038c0df81e3026a48743b24cfd90421df264cc0c10619267e4cf8c9919fa4b746204cfd948e33f4678826325ca33ca96ec15319e548c635a8525090214ba67ed24d19f9348607b830c99fb33f44cf8c9902ae33ca67eccfd0d6a1adc16f838b03ae076c65e84bd19fd340e3bf87f70e5933ae67589ad81da0ad4182499f948e33cc4cf815918820cac91f92dc933f33cc4cf832d0f11267e6818cf10d861b0408b81b319e60cec4cf8a89252233ac076832b065a0b7c6768cbd060a01641068d2105220aac3a48cef2442208416a877d04f9267e35586b7133e26b44d383132461340e36186c1022e06cc6798a470d561adc681899f134e1c0c12e92e49a07045c6798a4715124b9c195832d19da058c12e826501d233ac17e8d02a5cf33cc523815f1882098c972c32b19d94a4604180ed056a4a42971d23f19e14b8695e87aca5bf087c171828ea5bb33b41318cf0a5b70ad418452d98d264b5e35d8833108e211296ac62519cd1c5638a87e0892b125429b52d38cea1a4a968c1cd247e1e349238027002a491411d52cfa4ca355a966c8550fdb211c3f652c38a3a2b7a960c415091d4af641b8834a5671cdc05d52afa47e4912955ccd1254f482c67952a18fd2200442c47db908e1f6a935c66b06260c8a8d7c777235e0be2926c39919e548c61a491e3871e1e768f1879c8c3f49ac2c6861ea43319f428b86e2a4270c4c190520f810a1adc146828b004e034c8fc520d84e20e9c9238c7919060a6469847118e221aea905c1d12431374e075924c90a3214c42891ee816702cc4f5420799de17c467d40b385de480405586e5016647d46ad825d04c6099469a8c551ba6081c078c0c101e2483a103c0490cae193c03b841b040d480635a919585da11bc312451f82e2147c67f4d2b88de0362684c2cf05a2354a66fcd910986360a64fc46308be4aca64dc0e924f531d61768c738d6a1892385c1070f1902ce17780b30e16499261dc217047530c606080c724252a265448c3118de06246394c31831e062c64c4a89993633a40c68c74848f1ad435b82468e0719ac381488b818a1892059c0b30e170bb435a86b7048e185e17686b501aa1892123c33b071502ce05981590c2e02cc44581bb24321c2c372824713c2195c32787270be2482c30889e9236a16f454f49e99a3206fc66d470b8166185c0dd86b7151227a452e825d02e21c2c445c159028e1e22385c6b714ba1aac8fc8027002a08ec6188a550e070c4c95740b38c2e02cc0dd82d100b2278435a86b70e062a244f48a5d154a098c0b8851f189a310410891f904fa00a407e81070ef6) (ReplayFast.packedGroup 6 0x71403e80550d6e2d2c1478d6b04320b646a080bb04be00d4914872e99d74ae43bd4c7b81ca117463d4ce7a4da494266ac3991b9d20ae19a8b491055334602a846324ee1f02641c0e501ba320a3e0c0550f821dbc1f183fd1abe368c1088263049532ce91f8dae990f1adc043828f003a1b0c35f86b7010e0a2c14780d90432321a657c01f01b1327e14980b2992311d43124c8b85da1892643c0ef059530c635b8c2f810e0b9c147802b08ea10fa30bc2e70c4900160e6800487db153c249427b910e324203ccd9118fe13dc9824005800a038c03c832b1a29001603c81d301aa034c668800519f246d46438c9e800b076c03c92e9000a185c37282d723e5001630b807919a230bc19586e5191630c48da81d300f24ba491081bb00aa02ec39888410f9a1cbc41f871904f6001421a8dc6800b03540668055075e00141f683f700d5322e6688dc2986301e49748d7c8e731ce405d427b839a09ea415cce309ee336a13dc1db04f509fe96484611b2d09ee66881d300f24ba491081bb00aa335461781d719661b9416b80bb0e6620bc3a3827b1692338a13dc27b00f24ba46688cd503a6075c65986e505ae30bc91081bb09ee09fc8da8d192466336a13fccd103a601e497492210376345c9198cd884f7074c03c92e92442334461781bb00aa335465986e505ae02ec39888410ef2061c0b7827b04fe37a213dc16f030e074c03c92e9244220ac6688c2f0376015466a81d719661b9416b80bb0e6221043bc84f7191646d468c8cdb0312062c6578c8d252230c4148827a991713dc06a8d171bc6062c6454cb380f20cac66880d501a6321c6e14c2f81aa034c63992111bd24c0c617427f9a3a46d40c4818b1be232cc64885f118620a4413f4cd5a59213dc6c84cd183b6075c03c832b19a2130c6e7427b83a601e4974922104f609fc1078d4f1a8e17c469e4cc385220c2265ec0c101a60c2264fc07925d2074c103c6e3040e341221ac5f10869325e1958dce990f1ad49804c7b84de100c02a927298e300d41348068985f46d46f8482b80f2035435a80d30c4a02aa387c70f1bda11746fa47438e5e02ea36ed22119de08441dc407983ae01e21dbc7191055093603e8d5f18f600dc0c5809080f3076c03c81d30376034c06380550d6e32f46628ce300fa093497e83b719920a3c01582191986097c30b8ce705b21b741dc80e501ba31c466646dd81aa03342c6859507ea33621dcd22d04950ede03c80d501a61ad496a8079198a0b540ed8ce325fa09340e98cbd00fa30bc0dd80d300aa1aac35a86b70e86336c27b85f117e22c7436e8345253632fc07180bb0e6221043bc87cd04fa10cc21a8605076e0ee48ad4743849a074c65e807d037603540638055236a10fc66c83af0b2a335401b83fd07c61efc3e08841105e1c04399800f017604040718c97197e053c668424d81a6031c35b820b04220a3c664407981a604cc03c824d03a64a6c67487430182034c1318d1525e63442415c3ef07ee01b23a4c8471056190a3a1c24d00f204cc06a80d30d6a4a6c3a182d91a451d0e02a81bb23e21dcc3fb874b169118a62098492849b01e409980d32536342a03cc62919d609340ed8d71193e4aa403c81d319da038c0dd80d501a6015435a8b4925ba1d240c5882118f61cd497880bb1aa60b5c6bb462999d6093409980d501a61ad46ab92690c4a4992126c1d3037634e43148cf119e60e641264629837634e4071805500fa040c5a492dd0e861d240c3818b107e208412687190e6a1dc497a86290732321a97ac05504be00d40344c87990e4a4469a5203a5721e2a67fc4cd03c933ae1c680e303a606ec06080d300aa33fc1268ced00fa2d243a18749107e208439287190e6a480c05d93071a4e00d403482691aae356c18292f5052233ac63d530781c603040638055260e01a4017803118f64a440518d57055e3422983c1d319da01f41c680e30182034c1788d5725220c1463d8291006233aa901cc9f260d09360e981bb0182034c69c824d061a33c2126c1bb1a720934071805500fa2d243a18749107e208438c87350ee220d464186290062097c0344d3981c6098c168800a99d7062c047424d81c606ec06080d300aa33ac03e8b490e861d2441f88210e321cd43b8824d04c6097c18686298376035406986b51a62084416a80bb04a249742c686291b7533fe1c681dd03a61b0c36081b5261233ac03e86c30d8207740e981b500aa06ec6758b490e8620fc38c874910421dc4126825f04c61d1c41787510206061c67f817509ee34e40ed8db49a73034c4d681db1a8d093607181bb01aa034c02a86b5001601a416882d505b2000c01a8d31049a4bc42c686291b2d33ae07181d30376034c675800b05a20b5467892f119dd33ae0e980d304c6097c6754cff830e038c0e981bb00aa1ad469c88210e921d9c5a481e519f614c48da852519f2130c67f4d3983ba038c38f92031a7133ae6758cf0a4071dc436186c103ba074c0da8887006a000c0698d412616098c901530b81c606ec06a80d300aa1ad4005824d05b2163431481e89a731b0c36081d3036a06cc069805500ca01a4035826304be34e46a09203935a36ba69cc04b01aa031c8da843b087e34e40509202a6131b0c36081dd03a606d40c381bb00aa33b403e810316921d1c417875102ea4c244438d6aa613)))) (q (q (ReplayFast.packedGroup 6 0x24f600280e301ca497c64147878d6e02140028185020e35ec651929d1aa51c1e36186c10d6e1c1a103c067040d1cde66492dd1a191c1e0429237030a006c08380d901da03dc0dc44358f7a1c6217fc46f149101e6042807884ff019c00286b719f6362c03cd2630309019e002807904fe036c07180e50e0e320c6888083110e32cc17f86e5015624f46ab8da708d625246bd85f11462019c133843516cd0bfe176846f05fe3342383c27f01c6345221ac4151b7109fe03c8005086a1cdc22d80b913fe1b94055878708ca4ad44a4827f04c61c1a4ffc7371277116c63a4787a4ba36ea39bc43500f22a1c90086e5015621d439b893b0e0f015403286570c9e1ad435b89ff146a28c430882750be21c1c5174737886a480405588750dca2a1c03c807d02da001402a86570c9e1ad439b89491aa6098c51a8a310c2228bc2de83d725924a3c927928c8e6f10d490080ab10ea1b9403e805508da1e1c05d81c50e6d1e1e00286b50d6e035c1c5838d150e11ac2368435240202ac43a8cdf0f0e1c3e02a82630e1d1e1e06b8786963711042474a87886a01e400286b50d6e30cc9008dbb0156355c49e8da724b211ac4a48d7b0be22c745f88a31068a099c12f8d9f067e2b7c5f783210cea4a8a4a4c2e5190d24f60558d571b761b0c32b864f0d7e1adc1eb85950b7a2f9c58d8a2f04be24f413885f104ea36bc5438887058d24f66bd82e51a6124ee1318d5e90eb31c40f4470f81ae032c35b828f0516082c1488c948a3f342416a8d56886b01e400286b50e1e018416e843508b631cc37280fb01b2252430a893c886b1c3c21a923f1a4510d638782dd25d2018403c816d000a1b0c36086b50d6e10d491f838b071a0cd428f8c730dca24ec07d8caf01b2020c49e81b50be221d468c818b191924ee0028d0d199203ec08180d925ba020c0c58c7e8a3f01f402a851f19b20b5c05d8733105e1d1c235893a99b311bc2358dec8a3f11ac6c144358e1e4ba400286b519b229243728435098614bc28f4cd98e1e4ba423786e5086a130c236851e96932d2405d44358e1e001416e833525d201e403e8055199232bc16b8cdb017610d45a4c7cd0e6124ee5a48cd8886b0ed421a451f8a3e3642387c0051276116c52482df0dca48442308caf0e1e4a0c6f8493b8d6e0b7c00286b507160e648fa80791ae224ec07d8caf149203646b586e5010e24f42f88d52927701e46b88a490dca1adc16f80050d6a0e2c1cc91f51276370c8da80fb1b8e0364043893d0be235f249dcd710d6e0b7c00286b507160e648fa80790cae193c1eb8a490dca16f42ca893b01f603626b8d23f1aee11b46b84d778d6e0b7c00286b507160e646bb846b1b851cde39b8d909a2b001435a82df0d6e0e2c1cc923f1a2935de23786e50d6e0b7c00286b507160e646ad80050d6a0b7c35b838b07320e3491f807d00aa0b642ca80bb251a1cbc12f883f1a2a34d43b092d303c535c60e281bd1a39358e16a92229a9f03ec6a04d4787ee124a3e6c8410f99350604382db01b110ee044843a9a4f31d43724d2382da0cd43c44d0b81da2d2a673c2df195d3356044843e99a347d406c4c97948a291c3088a4c98e30b4c16c8d569697018416e80d894931ad497747738d6a1dca415c0c501ae0c223b9c2eb0c4901e63b980788f0f021c397883f0e32015435b828f043231c46934773800a1ad41dbc46d0a5d09ee29f852a849b11ec2974079a40209341db91b51bd201e413d8ce70a3f38143c382d708ca01f402a82110ee6165428f83b884f7037413d4079a402093470283b7236a37a42328d910e6e09346c883b701ca01e416d8db48a3f098c6da43b7849a147c07180e5076d1f0616d92f08a3f48041268e051be2118439b8d910be2147c3c3cc971ae1147e900824d1c0a1cdc6c8807d02da1ad435b87731b6a098c52491930a3e280a3b9c0050d6a1adc16f8cd507151cde03e800500aa1ad435b808716960b944f08d71051e0e2c14882d9041608641c68d4704be09243b9876b0fee20fc39b878701760be40de83b79b6a48fc68e424da402093405583b7049a001416e8cae849b0edc12687c105be348a3e0d201076e20ac12686e50112035c21f83af059a46d490881c500fa0b7c6a78cd10b2a357a126c3b7000a09346578d22849b20ac90086e505ae0edc8da80892422071403e800500aa02ec3978733107e20bc3928d411a9e221c234843b087e110400f83af01b21f0407c8595049a342a6afd2cf1ab5353e3728d631a7a369a6a0cd41076d32be0448cae9a8302240028caf88d203ec657843e905735041728d41076e022435b882a9a830edc8da8cdf99be33241968d7c9a47221c64140798112001435b80db01ba01e4147801d197520ae147802b08d210fa3b7c03101250ede27b92012422071403e8df5076e1dbc6c582e905be32cc6a0476f85ca0ede90084f71bea48440e2807d00aa0edc6c582d7196602ec399882f0e8e1dbc4158d229967038c0728cb31a31345e062830c876f480427b8df52422071403e8d4f1a2e0eda6a7c0e501ba36bc9788c8c9a8335ac6d78d3d84c6464a691c2d7000a1ad435b8d6b1a460e2a1dbc0550d6e021c5a5828f1ad60074015820b04320b646a080bb04be00d439783b9107e16341db92989a47015491182631b8e0e646d74d178196480427b8df52422) (ReplayFast.packedGroup 6 0x1a92626c085228105fe042817e82fb02140be4183810a060a1f8c06307e10fce03183f280cf109c0334c4b800a4ac2623c3bb232d310e024917285fb03d417e4c41800a31aa61fc00518cd30de0028c609867001462e4be7800a31625b3c00518a12cae0028c4c951300146254a87800a311a524c005188528d60028c3e9463001461b4a09800a3102500c6f10db127fe1768d2a93d346bc13e476b84c6039c1688059253a1c6441f876b2445279e30386d8927b158c1e2471d8ef620bc38e87c0927738cc0c68e20912701f4080818902e51e0e41387828fab3da43e0c0e5253906c622b8550835f06c436b81ae8f3f182c16147898f12062c0c48ee28f133bfc0c68f548ef3051c7f547778df20d8c8a94773882e42423a9c15921551d3e0a98f4a8e6705647f547318a8a462230ac1c301ca01f438c871d107e20bc3bb876504fa079414b851ba2ba44d205dc77910821cc405d43f580c60fd205dc51b01750f960e7852c84ff33f43a941e9a17e098c75340678cb6193c033920b0c29019e91f86c30d82196c327874f23ea0ce40eb877301e607a404387c10e6606d400b813b00ee2a2491889cb00ce33ca0f4c7730c9e196c3a78339247e09fc0f486c30d8206d409d8a8913a909fe079864f0cb60ce48fa923f0d861b0413f81d705be03cc04180d9008a196c32b8659056a01dc1148137005a0f941e247878f4e1f520f4c74f1afa17c417f81e88ee71cbc3a7c6b705be1ad41cc8c9907151d3641f874c8e8301ec070829d0076023a09ac0ff02691cde164873581da0c32399c6b70f3d1cbe0028c548e4f08c48aa470f80ae0164662470783960362371c13702291b7627785248c3f117c2308e048c27021c8ac451f80ba012403b443f8e6a02ea13fd27924f5093607d846b01b1081e07d818588da036205ad27d0125019e27b8dce800b1ad435b800504fe019c174838b071a0cd405a8185247e1e2430984730e0d061605a86dd00cd02d603380050d6a1adc174832b07164ba436186bd016a06141d69247248a081c05992d118f1081e03381850156001405a808505d2018491b86b70d6a0e2c35e86c306560eb40fe80d908f60cd413f8ccd038e36d20c2c0b500ce001435a86b705d20cd41c5838d25d248fc383861f0c2611ec37240b580ce0cd4974827f24a61dcc1034067800a1ad435b824d0112019c9058185005210fc06b847307164a6c1c6861280cf09340448a4904fe02b405a8067000a1ad435b8ced19e2147c67782e507160a3c1c6802b0e1e10fa28fca4900ce33c46768263049a46d421386e30cae193c28f86e50b7a4a5450089e7110e491228fc6b505da3242126c0050d6e147c0428185004e498435b851f010a00140c28015004e482c52480670dc6093437289ff0c3e491c92280b3047631e2385c8210e81187e13f80670dc61c9c2f889e8849b001490586b50d6e0bb41c5929b071a0934309c6b7010a00140c280fd246e061c905827f0c264b740e38d1c8c2732fc0e08ce28a3f292413f80ad016a019c00280550d6a1adc6768cf104c6147c04389e105ca0a3c148838b0416375a28fc6b5232a081a13fc27f0c26147c30f86dd946a02aa30fc27f0c26147c00286b50d6e0ba419a838b071a4ba4044923f0c3e48dc0c2893b0e0e061c07e84750e6e0b5c372461f84fe184c397851e8c2700143098ce71279147e13f8089000a1adc524851f030a00a421f80d708b611d443a8b668a3f09fc52491b500ce015432b864f19da33e4678826305a2187c37285bd08ca165436e88930e9d09fe03386e3000a1ad435b851f25d20ba41c5838d066a09fc6598613010a48dc0c2893d030e03f491f82ff0e6e17c4372427f8a3e001435a86b705d20cac1c592e90d861af413f8733246e1c2c3a3c1f907591c2e3998065247e1c2a399c067040e33bc16782ff19e109fe28f80050d6a1adc174832b0716018402a86c30d7a1e1c0429237030a03f449d83ad03fa036422d8733017601fc040827e8e670154399882f0e8e04d41958067255524ee35b8085000a061407e9237030e1ad4174833507160e34974806100aa48fc3838737018a116c03f9239017628c465f47878a3e1cbe195806719e5147e32d864f0a3e184c905893d0c2b2cac1cc83388c270394071806725c633a228fc0050cb6193c35a86b70c260b341c5838d0c2a02149059237030a4a6c19c8187004e03f41cc828f0a3e1cda30ac6b7000a1ad4166838b00ce33b4168924d19e1184e00286b7150e02140c2802724c21cbc52480670dc6015403286b50d6e1e1c37289ff08ca118495a86130c2a4b241318a0904ea4a023c3c93b0e5f2a1c5b382e50e5e01fc0408d8a8e5f019c3718a49150e2d9c17282ed13fe1b9402a80bb0e5e20fc38c87870be234f46b54b678d6e0214002818501fa009c91b81872416015435a838b25360a3c1c6873700fe02ec3978733107e20bc3b0874703c604d465f4a879492019c6788cfb19da2a1c22d84611a4d2a1e131806719f6020402a80bb0e9e1ccc6ff8cee9493019c002865b0c9e1ad435b82df07160e6495383388ee711ec3b94a3588ea1dca30fd1b500ce001402a86b508ea30c466a802923f233d46788cf919da33bc01b83fd01ca098c0368719107e1dac30f4a3180aa46c2517c29105f527fe6d78d7b0be236ea4a4c2630015)) (q (ReplayFast.packedGroup 6 0x844167871d05263d5c674c7c10e3221364eb824890431c343c8471d81ca08441678ce904fa1c747ab40b1904203840588eff1c4203840ac8f228163208405880db00020b3c041884d1cc2017468a8ffd19ea4a143ba87a70c3240bc176846f01b2076c0eb902b1f2a12f428f841f205133d617e902d0b2633d268ac211059e01fc149827d0ef6404402c8153028e057c7aa8f952052040401f8705097e0ebc62e90209a2302940d882089a1311ac1fa4cff88ae029a410c00104220b3c67f88211dfe398414a827d0efe1cb468482c59dfe1e241628f549043084402c82cf00fe34447108295104209f42c6877f0e5a24ec09c8e4b0386040c95983e108b63aec1fa83af001e00f4759493b9c4224ec1628e329a2305641088f231a1b0a543b94d0385da11e406c42c58072023a160c2c50daa0b0267fccff1a063984684c1532021340e0a6814f1d4d33fe0008211109a398407480450ee60a441498c9b014e3ff467ec50d03661b5410ec23b047a087417e858299eb4084668c4170a3d326610882cf05263262426c001109a33447534cf3894e2f3a678c04d01d60af40d380a299a3050c662c7711c9532ce375852c909b00040ac8141108f1dc47d8478b84221dce1678c988003213480180010ee63a0c137909b01ce41fc4238cb320fe331484c814b0d3e3e8c3c5907f19a20fdc0198101037a1cec3b0812103ca129429884f499c7474427c4cd1806601ac38c922719a133166628033020201ac38d82450242129c8454cb3a0fe0624423cf5d027a3e8c0ab909919e2422c2038cb300d51e2e9138c7884e71ca490e92b68003213480180e719c63a0c0008f0d052a062c018808f04e61ca2000c00120fd0a5e167807f05f2211c3c5800304e74ae4034400181ce0b3c14b8f5d009604f47d1800104e601a4678c037211509ce1488d691aca09cc0c3861581de028a000c1bd000109ce08181bd059e1c643a6817502e609cc30a4ce9841e00d4673c27d19d601a214bc05501ce06f46b48d65059e01fc0c48101006601a438c871b0e3e1c843a68743048a1d9c3c781750242079424d851309f24744421829705f5338e42690030ee741fc07a877299bf00ec1078cdb811e340c13e4773837a051c0a9815f1f463d7484c81030312336c81d851f097e1dca66dc0e7059e0a4c107803f04fa1dec3be873f0ece33fc0904cd9899e0482668c32d18f23e8a666cceb00d9332635d87b1072121364268f5d20fe0cb40ac8fa31d0603940198c7923461c7c035815d21323316203908a8003000463c877f234609f438f800300d132fe0348cb3932231e2657c6ef22f1328e07282cf0526083c64cd29f04f932560a6814f03d132464248c878ffe14d263dc1471f4927a634f85e490a7124c0d8848e909f1dec90e8c788ee3320c3b891a318f121360a7907e8177071c05d484b838a48ca003c081000d211e16789e8816b01ec05a43b980b20ee2422c6ad2525210606f927e907f018c8d04837810231ea37fc05b0dfd20be03d92ae904f1ab48a348258cda463a09ac1bf02690936031824c904706fc69c476f80f61dba410c2d525151c0e35987029027013c11d406d80aa01b2034c05500d101be02a806e80d70154035407180aa01c22fbc6af0bed17d635785f48be71abc2f945018d62140227ec6b109f913e635884f88af3199c2bc457b8cce15ea0b9c07d02e5092602c8248812701ec049427d80fe09f20bac07d02e90f8e02d83e2811f01ec0474431810210c2128c05904a1092e02c824a849f0164127442f810210ba219c0810865024603d8090864b19ac19243238cd60c8a193c66b064d12b633484ac895719a425543218cd60c82140c07f05011a4e33286928dbf1ab436f43478d660d1a27fc6b109fd13ee35884fa869b1acc1a6434b8d660d2a1a4c6b306911a5e3328696895319a425446e18d5a1b822bac6670ae915de3338576901320dc40947e7906e1f9a400c83710111f2e42388448eb3211c3ac4705905e1c123b4c82f0ed11cfe417873e8e8720fc3a146fd907e1bf23d9c83f0f951ec63d987b08f4b1ecc3d2479b8f661e6a3c2c7b30f091d7e3d9875e8fff20043ff47f390021fca3f4c8010fd11f8640087e08ebb20043ae481d904e207240ac82710291f5e41387d68f93209c3e4480b904e202a386c8530e19205e42988168f4f1e9c41247bb8f4e1eea3fbc7f710451d9e41087668e03210438047b790821eda35dc84f0d75212642686ba908b211435d482d90961aea414c8490d75190e41686428e1b20a4321400f8e1a003a384c709001d1c16382800e8e031c0400746fd8dfa003a641c0591ac531e608180572495224e0de889298eb19ac9094b3f8d622cfa639c6ad243131c604391c498d719b48de46a98cda1aa2633c66d23050ab604382ac98c319b48c24c5d80c6459a62cc0f522c9315607c91768153020c05440a78106029a2c2c66f0b0910e60448438887b022421e425b80c2096a147c087051d0a1e04382868513021c144428b810e0a2a628c08722ad0a36043828c8ddb1ad437646a18cda1a82259c67109650fbe03183ee814b020c05240a38106028a2c1c66f0b05162e337858a8b0f19bc2c345898cde162225cc671097112d633884b4896319c425844b78ce212da03bc05d00ed1a8e33686a28d4f19b435346a58cda) (q (ReplayFast.packedGroup 6 0x1a210ec2d11fc23bdc108874f01ce063c01c8772805f00bc10e8f110062062c6c28d8904c6039c03487190e361d3494b8245011e0a7c35d87a512763d7c09e88231f4924ee0808893023e1dae1898346843b0b44108821d006232fa10ec76b1dc604f44118eee805f00bc7498c7b005e3a4c10e825d04ca410c17e90b4843b00bc788818b1d2607740a9815f035e42cc49d9043043a339e07a851e927708ac14e82c112fd1c2609e8ee2805f08441688ce704ba099449d802f0e1233d4674803902a63e04679c0f522fd1c2602c82d104220974132893b0e1233cc14a884f909e09f2679c1531dc60104795493b997e24ea673c2110ee233cc6738cf59c42392c01c813d1c65339e0a98ce7007233a2679c77104220b4465f8e2119d3051c7774709820601f40738e21052a062c384827c99cf039c6868ee2997f039c0c58773852a336a0f4c001001e07a47f08ef71fa2084414a80e102b23964131877283d3000400780b11e22401c0ac8e9304c603840f481431f4907a60188cbe80033f6c000906e801f020c0078c3703d241d47f290a51d3a016410882d500fa339c80581bd01c603bc679825f04ce437c6748cf51f56017c0eb813d1ec604040c4827f068a1cec3a186fd08b60ebc06c82ed21c211948698415234933d608180e3037a01f45328cf500d61c643a186fd08b60ebc1ef8d19a34a434a67ac07d037a040c53280e319ea436c0ab8f63031209fc1a2873b0e861bf41d78d1507b2434a68ac46b23491cee39d8761023e078c1908d11a3d633f63d5838e99eb101c8654cf381c633a41ce4cf193ae320a674c0372195339e7f290a51b56050c7d5877104be099c82590df19e229942898c5508d6437426190d294cb105420e90d3097e436a429c46b0919144e0758852873b0b54124806883d3003c0f4906f1d260e747af813d1f4a053c4119006873b03947f0807d05a201640808033073a401c0de81890f821c6438d871f0e9a1d0c1228767112605d408f812103ca0c4c1a3849b0a261e8c3f984f8873b00cc7f080e504c6050c65f8fa483d3003c61b82cf19ce01641088a4704ba098c7398c5f1cb202c40f48ce9073a33cc13e439d809a06b407782910146029c0d584570db20e745324cf39cb204f44278e4a99d70afc15e86d8835b03bc0d68455014933a61678e591c66062408080e71ce60134077807f0e1209f414880a3014e11540d9836514c909264108718801f03a4022800f20ea3f948528059042201f40ac900b02a6057c7b190db0312040403b90cb082e0104253824921a5003e02280e9001e328e0af814721663e9410e8076858b0b442c891b30495087620b84bf215d003e074807f059e339c02c8211043a05640a9815f028e3d2c6518ff71f1e03fc13e877f097e3fcc20b8c5d0a3e0ebc7ea803f001d0876673821100b201fc02280e900ca02c410e826500ee054c0af8421082e3e048969115223e06241624ce780023f6a662c743247508d62b882349947011407482910526028c0538cfd1fa9325617686268e1702c4000870b008a0a4405180a70a1a325487e8149108d326629f8492992b132c25c8f6919e643aa3c5c4a702411c2e073878a85eb46e411d421d800202c410e815305e9087610e80e905e9087610e82f48e1306f43be928924861d9c975817503ca116c28985311d8a0e6e0ed8526843b020c0ee8211059e01140a3815f073609f414882930146029c28681b30daa08743b88f9a8737039c0de8059059e01fc3bd877d25124b14921876725d64a1422d858d0e12062408081e502ea14c42898c990736076c8328fc52256147c20b84bf22390e6e2c6805d01b20bb4385839b0a4e44aa385cf9b1f920bf42c88fc6873712fc293839b22391c267bf8f45097e3ddc1cdc41707e50bd61968cc4858b0104253810104930ec4090870b0e1102c60008211059e02c4131824905ea3bfc7309011052a038413e877f0e5a054c16242f584ca098c12e8211192a0b3c17a8f231ed20a54070818d0072336a17ac2cf05ea09f43bf872d0736038449dce211e060bf479b439b82b224ea17ac29502b23882124c26504c609740f48e611ffa0bf481641e98492099412e81e920ae0bf4880424984c6084412482cf05ea09f43bd921d02b2050c63c8e4a84930e6c07581cd0106098c12e821100b20b3c03f8159028630dc62f8e731c96013467881c31a2207ec1248c790e8a468c944843f04fa116c14880d90fab007411d4249859e01fc06b82ed1d8e0924532827c8493070c94492eb08ce461c76240b18002084405880e504921f546868efe909b01a40188f229043084442647d5849202c4072800104220b3c3ea814f1e460a540188ce68fab092405880010faa03941088059059e01fc0a1815d10420a547718eef1e6a040401987c103861c643a189d70dfa116c94283af097e16341fa8f2e90430844167827d0ef64ae467a47d584220b3c7918f69052a1f04675827c8e3b0d148ad42498492000438e9011027a1dc47ca427f82e609fc140471d849202c40008211059e33a47aa4297904231d2124c0b100020734072871d009a33c465182491ba606941488297071a03ac0028dc51a210926651824904f21c843ea4ca3829e092413c872119e9092610882cf04911c766519057029e1c7267ac0e50f8201a401b8f708e3b) (ReplayFast.packedGroup 6 0x35c0508490807f02ec6748001023e3964698803e838b11b420f8492807f00fc77b80df0e663f4201fcf4b01b61ccc7e8877b030e07147ea803f0ef1047e05d80db19d2000408f821d0492388406f8e611d4e04f46418e4a8493054c0a68276843b047c10e884f1d4d08760258153049204ec10e424981b601dc21091010ee2098482b421d82a6211a0f1c2bb19fd047e06d811f043a388406f8e611906078a10ec21d049209de79180df2021092610e814101b6320c7d8411f81b609247198cdf023e3a9c06d8cdf1cc20b7c1cc832d135a392c01f8e728493020c16f8211015a02bc06d805d19be0874808800f049243fc7b48291061a04040c4827d071a1df4921876702ea14440f34249808a0b7c64d80a70a1a06cc1ca830a843b0b7c06d92f2838b011494882b5014e14340d98365061d047e71981891cc102ee00080bb109e42aa05dcce9000202ec16f811f1fd60e64691411f85be047c0de81c5202203dc66d41c5823e06f40e181c504be092416f82d504220e6410e8eff073a213210ec399023e06f40e181c504be092416f80f7060a0a440a1821105aa3bbc13b821d031a3d12124c39f20ae32fc80841c5838a1c2439a41c58e12047c124884b010607140de8d3d2056017c007424985aa092497a4709823e070c0de82d510421c6497a8069006200cc1cf87091ddd0e7e1cc82df135a3e6c0a18ffc823f0b54108811f109e3c8c07d82df061a0b7c1cf90110316330c10e484f81f62992426c21d05220c1a39ac2d510421c64426411f85be213c49d871f0ece047c12f8735071a0e6482b901125864a4208fc2d512761c6410892bf04fa0a4438f87671a7240446ab811f1ed1355e16f80ed0096028c0c392fa9aa7017c0eb80d89a7324ec38c82d504224afc13e829101da0b7c1cc8304927703b416f92f50e6a0e6496d905690f719bc11e484f873e0b7c39a484b997e415a3c4c3a30db11d2e035872da3fa02421cec789073a3bbc0c58f94873b04f43968f2284ef053c7d8411f80660e7205dcce9000202ec72c80f305be0c341cc8fea817703ec05d811e83c7392c1968ea6823f299475340bb85be02ec0458cdf023e075c0a38277027606bc0f181bd2021078e16a805d042201fc02c90110e961d840f1838d060a0a4413e887b2512036422d92ea8e974afc6af4277828e1cb208fccdf05aa084408f872d127609dc0ed8fb120ae310c808874b21fa12f487f474b85aa01fc20c90ff21e6118c425427799be084416a811f0e5a24ec02e82771f62004c01182d50422415c427823a84ef34f416f82d5042201fc02c80d908b61d0c9758761251209f41488d57060a09dc7ca472d8316404208fc08b05be0e640a983050f120a4413e877f0e5a023c01c803d1ee102ee69c80bb023e0cb4791411f83ae017416f82d5042201fc02c8083028e036422d9011037a047c959843f030e1dfc3b381e325fe09f205dc2d5042202ec7778f2305be0e643a5484f8522213a05dcd3d14ca354c7d8808300ba0b7c16a821100fe01646ab81db21fe02ec6afccc304f9355e16a807f00b2036422d925a9aa7299469e82df05aa084402c8187023e076c7d8901121fe12f40c490fd02aa3da205dc77d2486040c05d81749a7b06f40e18f949a73050469c4c7b87160d8463d4d39990605647d84c83873e0b7c16a82110e9731e43a2830525120a4413e411f80ba01fc0418c9b01b20a4422d92ca807f0b541088059026a00fc07f87450e9609149448279023e09f41168c828ef70b541088c9b052209f43bd921d1a721de63bc8f8e9a73016409a8f4b1a63054c7f54d278a62149a383c05f0e0d348e07d830c99d3000407d8ce9000134761cf82df1a41346616b92749a1b035c2464cf58a8a0822674c2df25e641fa66fc2df19b70e7c1864cd98a121b6265fc39f05be26b2289c2b90a2531ee18b91ac94cb0e644ffc2df06190dbe1b780d8801f0b7c007477185be03cc96d420783b60a6a007c1db040d00060078001217d1cee0eb805f13fd1c2e0f2809107bf4a5c3b14001801e000485541e988f607a21ecc2d10b22186214dc2ed231502c623b83f2805f1cfc3944001801e3fac000821105a200bc00780b1197e00f4875402f801e3fac0078f2301620004007802f05363a9a1a2d2bb03c90a6e13180e705360b44124429b80d200dc875427f88ee46920f4c6eb192900be007827f005e01140748001001e07a43b8800084ff01140748001001e1c2c0f4c26500ee1084880402f82763ec2007c00f005e41d47f290a51b5236b478c82d5042207a480581bd0316037c1ef8e9d0062087414d827f1ec6055c86590db080e2994035427f85aa08440c5821d053600c406f893b037a01f402c8dad1b52040413f83450e761bf43a183af08b6299403583f707b23462532c0df0e3e1d9c89c81e287bf054c78c907505aa3f94805818b01be24ec7b1803920ea0b540de8211020209fc1a2807d00b21cec37e8743075e0f7c62e90d292770a6466f41e9a14a3f9478c81591d3a07a40a78f6283d30b540c681010062037403e805903d2099c86f814302ba3eac86d81c30ee61ca493a809108b6110407c8a65091d1dce95c873f19b201aa10ec03101ba336a0f4c03101ba0e72017c00f00020b440f480e7005e3f8477b8211052a09f43bd92b9043a3964131874f8062))))) (q (q (q (ReplayFast.packedGroup 6 0x43dc02f84bf1f69428606880cd21421bbc29650a181a2033435286810a59427e892909f212a163c8505125a48644942c89126a487164c2ca9132a47718942dd52398f62216a750c25d1d4138ce1b38e32a46f09947355233819e02fc186523184c6097c823522d89e6484a914c06300c2488e2b085b8a44303440668526a43b018c02e8ea504be415290cc2632179484e06880bf0925482e068801f089a10e2845c6d1211547fe16883b88dff1bfc12551fd8cba198411451f58a1612c205cc3e30172092a8f9c019003e0094015913d09690fbe8cf83eea3e311e41f751c985a6038493a516186c245828e2c3c30cc5094616a8250a37b03a403b51b183fe1a5a8d7c367036a1ccc8d3c10723ed468640e87f08fd7018412d802301b1064e3f58192a32f1adc1ae86d8a32b1a1c37651898c0246228c9c6f9234d34266848424a31f1a142f086a0a31715642ba509b8c6618d484d5189879617342ba5185839a3d528c1c6b50dca18861768620a2ff19d43485179879a368a895c561225545de28a84f8a2e70d9c30580a1058d459e33590caa2cb39f483d83fd20f9456e836907f0be2421a8acc68322af1bdc35151538dee13ac3525147810602140fc81aea2831a0489dc4f10d4944ae2eb8582a23f234c08d8884a23b0a7478750af8bfa42ba7abcf570a6d445610283ac9ea310ac89a491f8c0a247a152c2ef05493d267a88f4903163b72880c83323d649aa87ec32321c31e6c41e8694a1bf17f445850dd8106021c16382c10c12419286dc4e10961434e2bb90cd90161e5a864c3650106021486449599136173c4ac50cba33631d27a7c833118f47ac63a4891918e08b41198890918f223c11788c69e8f15642bb4ef9810e3d1c77c818b031a3d3a77ccf470106021c76c81891df1432628382010369247e2ff891ea16b10ac27c50b3893612aa857c55904ea42ae21585f6a13712ac19190998f361f8a848c013004608ea845c77105913f2e416880b0ae93d1e0418087010a3bc47e5818f1e8d41d6163906f819202f418650658026008c12050579ac617d2825c96b0bfe22da801c79b2005410e62183aca0770c4c8ea502f8a2a13ea3b7c03100d647f43b7502d81060214815c50703f606d2814c7150955402e06480bd061135f66be88289b4f369c25450078dae0eb2801c83d0d253ff6171821f04b53fde16e8fd09fd7289450d83cb14293f96318863d09890a8633591eb0f960a8419342278d5a17fc30891fe844b089411386629fb71fb47eac7fb0a6d3f4610b825a9f9336a41b380a49f8f14b47e2c0c109213ec607d84909f57016410686fc9f4b09bc8424fa383a60d5c0be4f9b8cf61b827cac1cd01b13e3e23c83f29f030b6c1844f7f88d6123a7bbc219050d3dc61c887ab0f5a47ac95e913a9ed317345be491b8b8e17045bc485190a220c22bdc5590af5241e7aa80d9010a46b247ec90711fa0f3448d4907879e0f244834f63a59a13ea7afc4f7085d3d762f8843082e7490c39580908207070c08181729eaf1ffc424478b80821e2a7aac08705ca03627a5c45709213d1608891f68f270a5410887929e6f159c79ac68b0cc53cbe06280c30dd61892795c5890c0e18240544f23859e083c149827c9e0711942c783e29dff035c062825b1ddf005c03b4db588e236d2763c35705190c3e07680a6860f0c3c06183069d77472c3d64e338a1a02840dc4e058aa613bc2474dff960627e42e78af29b5f08142818dae9beb155c2bb4df1893213342554dd78932375a6f6c51718e637a629b8de38ffe21626ebc4cd18e612ac3ee88569ba71bdc36c4dc78a0612c26e1c10702f91d663ac87fa9b7736442584db981de12426dac3bb07dd36be2a98dad801e0eb26d5c801103536a607780a69b4f1f844244da38fb6201c2ba863d0951140628e85009b3f145c26a85369b2f20b440e85f69b2319742c14d8b8f42472c9354d8589a236142554d898ff614d227ec51509f936163f08d8390761a526bec7dd095535ee33a86949aef0b941c54d718aca158c0164d6b86be1b626b4c6790d2a07fe970839083e707fc0f980d8832b046c0ca4d6589a233d26b1c81d1059357e35d862f0d29355e96b86909a7b1f5c3f84d3986260d32698c219051133fe040807f197d33d696b869499d301f403d81e10325337e59f8cdb8fde330e95e8694997f15642fb4ca3893613fa641d2750012092a532c08108c21d0a4f4c08301d603624d6c015047524ee28691c906ca036404181b4800f06f408184f7000d21360278240909703e467a484784de0ed4201843587c610d4036482188ee072462681ff0a4d1df60e780f903091dee01c805701be1de409a92270e491de60c7808e8ee319bc1204753806e0394137840900d91cd60708445007a02d2399c50703711c2601b83fd07c610d403545ad8b52435420390c88b530ff420090cc87bf3ce42ca8f2e877f011405243ab88de188a1d2c1d1021a05f21cfc60b08b10e7616f8308872b023c1ef81e484ef0c2406b848e849310744f4421d8b5216b433141a98a161b6205dc6890dd900fe1df83bd0cc5000600080bb007e06a474980e31a3a401a0d4c03f0176036c0d4900701be3c448558045194506a63a9803f817600fc00080e30352213c80841a981b6337a08fc1a9023e0eac1d286d8823f069c2a8830d061e) (ReplayFast.packedGroup 6 0x442728130868b038c008801d030e0d9c1a2823b243925262a4806300be055c7a18949195a00141d48f529293018c02f8f431c6a038c0678d2312923d827a9c8231ec138a60318f5302ae403a1a2c34500d102d67b784091e82002c1fb80b51c52018c7be869f1c6d02d67b780371e82002c0f583f701a2033c05f806300be014c00e8faf2442406c0e3848f21e6403c220860b08ae117c07182891e4242a416a80b5052a0c2485e4e3781a202fc71b4093853a024a80dc54f24253dbe0318f4121d2002c0ab8f6e9ef315842c14f7390721a5a7a0c3fd03d6002c261805f1f5a055c7a0478980be01740e081c71c750ea61d487889c6b01840318f5b05a23d841cc92329c53055c00548a1819a006c8fb836102fd204e3cd83268017002c409806300ba222645088891d4922862008e289027002c031805d07473aa487a83fd21d9002e005801b00220e8c2838503114204c44094e2f8cf21a52450c01b002204c4031805d114238c42038f6e9143100471743a380160fdc06880bf00be017424685090a1a0e8c40988a102c60d048c0481380c6017471a8f7907fa3dca1d1c00b07ee034405f92690919002e02f881300160ff42008fbb03d6130c005c1eb00c6018402f800b212612f47d0400b9026018c02f800b1f82101c7dc400b83d60e8c031800b097a43527bac2952161002e168881304c603940f581c700153ac634991ed0645204e0f5806300be01744098ebd09863932409c81303d50ffe1ff84051d61204e031805f00ba12ec25e8e488747018c02e83a3102638c471a8e2f87f238ba409c3a310260ff42008f729027033c031805f00ba3d9c8b881628747018c02e83a310263a947548e2987f23a8a409c063102643d4444c40721d1204e1fe840121d90e8e0f583a3075248ca2d4c5a9221e102c88945a9880e102489145439bca101c6ec453d87fa100c20091188747143c0a785531a8d07ae6a38f75111207ac2d483f707fa100429e8543000a376c06880cf017e43b469183a3091d14f629e91168b5338a46a38f75111207ac20083fd00c2017c409901b1f76423441185a8902715140a79102842b0fdc10a454785aa4a120f5c8891eea018c84a8d471c52151c2a2902301c63794030909321ea14f42a1800524ee033c00e910f006e07ac97a806920c2098c409884d0b5a182494586d883d7017c0318fc10a8a408c0df80e300c2424c067871f0ece07ac1c68d231046435284acd471eea22242a3854500be01740b48889080e351c7ba85470a8a14f42a1800507ee034406780bf00c6123c80c8dd9212a16b469183a3874645ec184509580c6017c7dc806110464222450c4d7099e24ca44ec2ef04c6491a2a3c0632242101c8884543819e018c37c8547113a150c86b489d8df2033c200854321c5151e2a383fd0802150c88b454780c601842a385432129151e13190cf00c622744118546913b102c37a86f111423b0c44e50cf80c6017c2a18fc28a8f44842a390229d87214490648899a8e3dd4893805f00ba15140b483f701a202fc444848e9d3f0d7c0be4e239d820fe475c48899a8e38a47ba91271112018c02e8c6318b60fe462b4889a4fa11042a285430a7a499c1fb80cf017e018c02f805d00a600744448ebd1c9a398c73a8eb5037e010c93f86d92442182c22b8ec306120a24711845d1d3e49e406f90cf016949fe02e8e7500c23a14067928b25023a7a444d27d24ce033c031805d24fe39c4444916f25063a6c945c3a31a454a0e030806300ba3a04940c25d112d222602e80631ce2018474080cf017e0074305845706120a2470f8e9b219e0974444527f80be01741fc84bf1c8d47fe12e91fea4fb150c29e926701a2007c008801d10261dc46758cd5073d49ee34086a0a4cf03440669266a4f3018402e82d1059e39e2867c295053a39a27bacd471c5201747ba853f02ae3aaa64fcc9f165524b606780bf0611245e068806100ba007c66a806780ce30da47ec8fd122e0f2c4964f759a8e38a48678f74a443034405f844f091d433e1fe80630a7e433a7bacd471c5214fc7ba50e1a1c249aa867c15721ed3dee42790ce9eeb055c8774e37891e181c2f34e2d8c6a0c8a714c05d00c638a47bd805f1c5a351a714c3f7242638a41fe8f7500be0174716c53f0a8a058a10ac0d1017e123a109c21504261c32714c05d00be389c7168e371c52057425f8e349c6f017471b805f03ba058c29f805d244238da93bc5311a8d49ce2ac85fb0aed49b62b08584a4d3006c00885090a1a04c2750cea11d1123e644181e111f149962f385e50ac216227e7c0cf017e179c3048308908301f442045bba3d60c9a2dbc5bb0ca216da6a3c0d1017e351a017c18f005d3bd677a8fcf031a3bf277ac18f03123bd2931c509096d498633a86dea4bf0ed4217525d9066496e8f58320a20308c463a4fd5a2021a5a709cfd51c2606347294fd5831e0624708402f812200bc09044358fb63f52006c00d000610d2635c68118d549660ee8160a4a700dc03583d324a31edc38d524f893247a28abc685067a455a926c6090db1492e24c84a88e130ec4384524780c6018402e8e81207340e41349072a487097412f8e9ea45b43341905203a4060bea850c33f2141438e69190e2a1af348c86b512780c6017c02e8ec91c9e12fc75f50a1a45a4284892d10300c6)) (q (ReplayFast.packedGroup 6 0x220c43083a902ba001407f80bf00ba014c00883b510c61b2c36886d710de217c7e48441000e01044a487610e8a04d463c8e528ec3018402e80530e021d844388211041e399a438c06100ba39e41068e688ec3033c00e82b10511001e22e80d1019a018402e80531cfe397474c8e57037e039c16881890ec2001c0f28d271d6d21be36b86d502ba0fdc06880bf00ba1164246853f09ca21bc2618eb690df1b5436b84591142045c02e8e13035e21c41e4886e90c7067420782470a96220c00283f710c6484c123815d0a9214fc2a684e509e2229c36c83f700ba085422088ab07f623f471b8e6491fb017413984c31c4922ae02e8e5d04e63872453c05d0d9a19bc62b845911f9218e1fb805d1a8e14fc26484c318c9091e06780cd048d2186068805d003e02044308cd5186d2186453817d01020fdc06880bf00ba21842288c5f0992124a430c17d07ee034405f805d091a218427284c910c60f2462b48a782fa020403d83f701a202fc02e8c3514623884905922109260d4e2a686d882fb01f403d807f019e033402e801b003a229c7088e1906a60a1c1b3817c914f01f404080bf00ba004442f8fc908a239621edc3db25d51d863b083db0e850ea6441854b081e067400283f700ba227445383f702ba034405f848f092624b42a4854d0c160ea2453cc6907f6315a1d4c917019e033405f805d00360ea436c830b06ce0ae41af817d1c2621f244ec91701a2033c05f869f1a463f3c24985e70612152433791929107220c0ce83fd0a96103c0ae83f701a202fc2618c992039220e0ce83fd000a152c20783f701a202fc029889d1106124c29f84c31ef522760ce83fd07ee484c2a5853f033a0184261908e910706fc07187c104c60b4438c92b913ae0f741ed8c828a97001408b805f00ba058c6a385450a9606741fe84010986445a2a5c54b097e06722a5c005022e017c02e8163033a0fdc06880bf092601742a284c31d9109ce01c80ff037e09cc3a8440f91060fdc06880bf07da103a2a1d10b21fe17c4856440f80ba001408b821380be059a0cec3f701a202fc10983ed000a017c0ce805d022e059a1d3c29d011d0676109840f000a0e9c031811707ee034406780bf003a406c2d68d470a9612e40ce8cad091e181c30582890a8622ac45383cd099e443a2a1c063125e133c7ba8f30833b0e9c031805d18660fdc030805f02ba16b42a1889d1f82424c3e08719244e484c2a8819d18f23fd244ec3f701a202fc203849300c6017c7dc8545097a44421d3c3a724650f1e2048dd88427018c109900f078e213c80443c7800a018c10980612002103c066801b0f820b4438c92bf078e061c44e8efd1dea3e8c0be900506861e4a44ec005081e084c03183c7030e018480087c10e421e3c168826301ca02fc0088a2f01450f1e031805f1f2603fc03090010f821c6438d8245252e03940198053024240641e483c7012238d477e900525da3fec7d5808110c2114481047e98cf213143f48d829107001408b805f00ba058242fc0cd017e006c00881a11d3e028a109c213037e017c03181c11f86001402e81171a8e1dce29f816284270fdc06880bf0426124a1a2c25f2091084e207800501c600cc08b80bf00223d043b292b900d2084c67b83451f9221f406780bf00c6004400e8e33061208ec44e434599ee4ae4071803300c6017461983f700c2017c1a28fa11ac203fc3b984c921250d16071806300ba30cc08b83f700be4bd41a2816309931524713434580c6004400e87711a75084e207800501c600cc3b292b900d21d8c94b811700c6018402f805d00a60d143998e4910be058c26584e509e221c44418669093219e42e98691107220c43e487e5081a13241e483c701fe1d443808f0b1912084a1a2c40f000a038c019876525721d8c94b83f701a202fc75f83451636024244ec89d248e4bd482447d580221f5278bc3a906090d1636b86d10daa018c02e8c33019e01847908f0b0f820d1478b4ebf819e033405f806300c2006c0c3818f1dea3c2c0be87c106ba0d7c75f4f418a62103c0718e4903c93afe1828f169c9303340c3801b00c600142078cf702fe3bd267bc189030e033405f801b0022029428284511c9205fc031805d18660fdc67b8ff11c4e101c7fa4e49817e061c00880a30312038c01980cd00c6018402f805300360ac415e835f02fa3fcc7e98fdf1fe23f647c683b325ea03fc71a871a8ea3063c3a84e3580fe0844380475181be02421a8c73f0ea10676066801b033a0d440be470b831e1c2a4a4c011003a33ac11d440f9a8e001408b840f129213c4031805d1d8225c42e988969293252402e8e2980be058a207c00500ba017c6a38949022e103c0b1402f8072037c017440f8b7e01740318ea509961a7c20787c910721a5c4b8494980ba018c02f8e490a8a153c75f84bd1d7907ae2c1800b8cba12da002c00503d6002c02e80631d4a017c2618e4480170014005806300ba25240ab8e309c4f153465686d89293002c002894903d532b606880bf08ae123a47ec3f711f902d61fb805f00ba28d461e8e4707f639442a4854d0d3e02d24a4c05f00ba130c0ab8e26868b0ea469140058016018c0308f41000a41f40ab8f5a816b38dc36c40059ede00dc7a08005001607ac03180b51a8e14c42a4854f0a9a38a40e089491ece370436c83450036) (q (ReplayFast.packedGroup 6 0x2a5c3028b9e94e317fc2fe8a709fe7136c7f8c11b1d913f6602680a499930784664480f901a203c3cd87e11fb20c927efc4db1d93426c7644fd98c8212b27e9c08b05953f3e2e08692944f08c45134ced99da12b27e4c66b19e910d628b84351be13f1e28b8f569f871abc2fe91389f8317ec3e54fbf8d5e15642fd8fbda33a15da7ddc3c10226467c66a4fb98a1211a4258849f19a935ae35b8d6a9f5f11a42494e378186031471b4fab818a33527d4c12700593e8e8f686969f43147427c4f9f8cfa14744224f939bc614d27c8c46919a93e361b18dd29f1719943338af49ef725dc28b894a9eeb49942c54f6f8cca19ac4684c338cf230ca7b4c2db051d3d9e06980d51c6d3d861728f5b83a60e2a7a9c7ed1b1134e60b68d389e97121406c4f438cda1bd436c4f41a5be1a5265fc5fb197d3cc608b816d036d3c8637891949e2f1bcc3764eb78d5e156c33b87491d6d088e111876a9e171acc466c66b207518b690691cd0ed518ae466862b0c5a17dc8d084fe919b210c6cb91d11199395e34385bc878733541e185829c6f0a3c0158cd499b719d426d8cdb1cad215e71b88569dfb13745b84ef583a204340bf4eed84561622764c69519df20cc8f587db19dd3b0e07c84929d7f497434b4e1d8d5a387275bc8330d253ace41986969c5b1f2c4148833239638b43494e9f83c2065a74ec5d51ef13a4e34f8e5a9d0718446004e738c222f2a730c61115f139662dd88329caf126c8bb4e538936328c8e984a89393046c4e44e518a2a3b0a726cebb07251c9e2e787269b0b12646c247f9a3a21fe2724c0190481374e3368dd29c87214434a4e3d879a46ea1edc4cd023607841ed8df09b0b046c33c8d849c7708e42c44e37a57a483271ac9d902362f52713d1cb06453896332866915b1388611583269c3b1f2c419920c9b2f1abc6cb4e118d5a1f2c419917e9b070b6c1864cad8cce32b26a3c41d1a8d358e10f82e3051d351e20985b69a0b10542de85de99ff07845a64cf999f2275267dc1c9041133e62fd89ce99ef17ec5fd4cad8d5e17ec6564cef895633b63208322995b15646cb4c898d5a320e33a8cf498e34b5c34b496792ce17ec4aa4c518cf233d2557c6b30d5e2aba61ac6ad0d5e2c02619c4d519e930c657985fb15f9309628391ae908f1174423405381ce014a1a9c0df06a52dde366908a945f01ec8e44a1381c607922d4c46d1f8d0b1613282c48537020c14d40938076024a29ec53d0b5126760778f4a932717047b4477980721de2280c49d0a0120be018882e904f199441349918a06436a4c5c1d502fd1d4601c87508af717ec2bd49818682454a4bfc0ef1f91212e0e7884a83c703bc0f1413580ae04d23c1c07d010233ec8da8cf900fe33bc9748ced1862341432b864f0f05255e35b894983a606021cac1d5072906762cf819c848f0b94123492d8dde49ea495c60521bd246e02291bc835b012c0d6491785c6314247ec5950019233631e84fe916b01f403f8d38854f25a415388cc8f0716542de895e854f19ac47e86af0bf222d4416807b00fe1e0c153822d113123f635785f90c12255c6b18cfe9157045c19348a7804e005412048a181ca003244ec6610671220e4c8806a8dff11d41738622801b003437f487188f6076c659425184220942437c04f0261218e4318c130c022e9a431c5fd0bf62e82430c5030965217e33f86790cfa30923eac68b0ac216ca3e0c11b1bad1e261e783cd14251d865bd891b16ed0a6e02e80e905351c2e022842123790efe07483be847f086411f47018ad200b2264c675240e1b7a207c5a123e10e9e10f8c70872b044c8fb4345a072098c1a240bb81760e2a10ac215072a262c1188992872b08b4117899c842b25fc4c182331301067632886490cae197411082dd04b505f63008574800f134426a892a800b0014003819d00be05f420083fd1f7505f602f805d1c9a0fe472340b58a1a06e2002c0051a8d014e0c783a6800b001c207819d000a0fdc05a83fd00a605f4019853f0a9e14c402f805d146a034405f84c91f223ef477680e303822c6c385417d80be334a029c3fd0a7e153c02f805302fa07047de417d80be3e42029c3fd0a9e017c7c8840307fa14fc1fb806100be014c071817d1f7a3e7c7df8eed08c6227442f8fa91f160b443e0807d1bc105f607180330a621c2c2208214816b14fc2a7805f00ba001c51a840f033a001461e8e3b1c9e1e2405a81030e0205f41ca8e0e8e03118c02f805d017e00447e4885f1c8e11042288e390762392c080818909ee10bc91e8174872b017c02e8007033a103c05a854f0a7e393c3c484631c761524298800507ee00e406f818f0e0239443b0829107291d8602e800700be018471f819d0b26118c61e8a35081e033c05f87d51c7a0d3c78b8e428e03017402f80611c7e014c44e8e4305a24bac94b83a7011e38f414887d4816b1b5405a454b893612a21edc7db0ff614ea1d4c6df228a1a521a9c0390e150d3e10691fe855f09e412542ad8a7e149a003c007003e034466a42878926040e2a48352800f06742a5888310c20ea4207815d000a03fc067806100ba014c00e80071cc23a0c7598e9d037e0ec402080e705a20f6c92492970e0238d41068e931ce60ab476382871cb20d0c0c48102855b0a4415787791c41091e1a782ac800f103c123819d0a96) (ReplayFast.packedGroup 6 0x19ac9518c888f6b38845dc451b97b638845d9866b173903ae94c80eb0a351bf637e87b507a503ae6cb80eaa4bb1a5c92e8320a29f15842c34d97a4420c5c26d849b0d6219ac42487e10fe612ac08b8acb02da2cfa565c361159503ae1c080ea973b19e46b240eb862e1ac43358a6f10921fcc988849b06c22e74215914f02da46b41388d970c6218fc1b08289002e19ac41492bd0d2647542df811701d64c0a5ced30f17394c466048a6f261f1344810451b87024c3c6c48e21236e1ac433593110856146a988c66b17a619d428a8844a61f38845c64d899c422f0256fc49b07924c3c2a5842b0fb62b7c6c4530f879212a4223930d8fae1f7a92ec22b24b94c2626c9308a617470434a51b7a36e18142fe8a7ca36f2e2c2ff8a6c95a30d8424d8ad1095605b408b8acba5ea46dc1448589002e03ae36980ea94a329445658a5495a32e5c6518ad108562c02984c3c921ad03ae0d981b701d6029a983cb9719462ec42158c2aa60b126c8a74bdb8d621abc5ed5303a5ea46dc2c24f358cde158479a4cdb8856336a5f8c6af17e140be6af879b064218ec31a8cf4972f126c8174a6f972e17f42ff8a6e972f2e5c3028a90a59f15942b192cea6033ea43e552ff979e17fc53f4bb78d621abc5db52fd8b06162c2b2823aa5f714343038019013a3e4297ac65f0aca0a22977c2f3071d3bf605e80cb0925389e24c8da6842701741094b5996b2133426a92ee96e7009c2518e2696b32d6477e8b7296b32f0c26b8b58a5e302140118288a5330e0494c4b73899e2dca977c4d316bd2b7e580851515bd4ba633287caa5c711cc23a8ff4a5c31ac43578ade9c430e0493c8e20a5bf145c2888ae4a5bb2b345708f5115f94b6e9108acd15c22bf48bb8b049c4304ac71052d1a5a227e296ac1cd036538862859299253a12e42658e21160630d491086650f9620cc34b92d393f2174c56052d18b922be2638c66518e12b2e3028acaa59f0d84966802d02f60a22486c00512194b3618e831f00594b260428083036d4b162b28228a3ab19ac8ea52c38d621abc5f752b58a22457a6afc83d1abd38861c08e209f233e4422c52b388b24aa607784928e7b048439e81e4a52b210c8e8914ea2ef10ac8bb4e278cde1adc18e85650cc538867138e21241730a42ff8aa89c43389c710920b17e949e62859278a417142c90583610cd64776358884323a2142c2888b3f1eae05b48ee4f538a223d4c89a5221a44217f42ff8a749f3718447cd4e279c424a5495492af1c4e3ea65f685ff1515389e28585f90cde0d8435b86d91c4e04bc825851521423ea42c185890d3608ec25891b9092e05b427d87f32563216463952af984e17fc55352aba55617f42ff8a76a5572a8c3028ba8a5533884356866b254f210c94fd14318e54a5628583610cde1adc346929f0bf24a5436c52a3a44217f45c9529f9c4219ac26a8c88a53b142c095929b89d212e2889c12b22254a6693f929586d61bea949c4cb09714a3e418914323b538867108c0ca51b0c441904e219c422f727d4c50b0cba15942b18fa9096d4a2e11683209c433014710928b152619ac3568b990856210c8e88fa0a51719ac3038a93251540262c190090b154a2e3568c0b1d3a300428e87170cf5389e25c84b70d363642710ce21152717fc5494e218d5a19ac28586bb19123874713879b099616fc32e84b90b0e045c71052858b7216d423c91a4a50711cc295c1db0a554a06303912aa4ff19bc30390e2a2ef1abc42191d10a2a45dc3198844a4fb466411d527b82da13fa7d0c49d1f4149e627591c897e31ab43588bf0a4ef13cc63350d78d62435a934c7ab072510d62668434a4cf158492ec5bf0b0d48f63f9885923b548ce30385888afb08cc2be522f853a0c9a910cba70c0a2a827fac6ef1fe9389e25b84b1022e132c713521d9826180c550520b8996472287ec6791f91389e713862f0c7643f2903d20d23ff4554419863f24b547c631a922ca3db012c05151cd9cb21a5a8e4c12b09714716119823113c546f628a867aa35f08cc11889eca2ff1974329917ea11f423c08391ac851346b417282889c4f199471351958cca33d28bfc2570b79355e3328d56864b45fc1924e279f9220a431a8e26a3031a541158e58946f08b451b517f822e12da869d0d3064d45ee27484b2a2c3013c25b515385e644e2893c66d0d6e0c5c3428662a24319ac3e547138e261a4a88cd1c122fd40161779004952f2a5c917867a93bf08cc11889dea22f46748c547f78fee1f0a889c1f903711c463348bf116022a946158c090d62180c11984db0e21433e3cd90cea2230f3c6d3510f89b20f3425450e38d6e458286fc5ff1091436e42c867b8c2219ec36f50d78936369a86ac22f22a9433e31a8320a163136c6be50a984663efa84ac0eb0145423e18b91ad06fe05fa845c6450c9216ca65fc271197d203e08d880f0af527be11889eea0c3145c36f481587ba171c26b8695107220542cb503b89aa2ef281cd0cd064d408635686751f9128b62e78a2ca03b1ffc28b8534a013197c8db4da78cd2369a802c1dd07253fd634086ec9f9f19dc7e74a7b8d5e29b453d85fd1fe9400610285529ff7129c2bd43c187824712409c8130d753fd6416881d152d2e7e119832694e317ec5384a978ab618442f94a518bfe17f45284a73952e180c3008a72952f)))) (q (q (ReplayFast.packedGroup 6 0x20a48e58801173d2ba63888ae90e22294c66f8e430cea28b44fa4eb38a3a2142721c71107022bba66fc711108a2bb2641d2a1098d1c467b984d50e212c0632084fa8e231c4466f8f7301d61ac45f290fc94ab430459f4a2d8ab217ec51647119ee6135466f8f730cce1c4452a86030d62320c1c08b00991319d4721471199be1c441b085fb0cce4772388c5fb1ee6199c64487109a7b34f42bb4cdf9ee6135456d8f7315cb19d434a929f10612b6e1c08bf49597143c5654a8d8cce3e7a541c4d519bd28b62e790d48e233dcc3328381108a2fc451687110bf61aec416879b10162a0c7598b0495072a345cf8ae4945b19945418bd315b628b48544f73908a03ac60c8aa3908a302c4228381185a2a8c3da8667254d2a8e30185fb15453d8e0758bfa973f199c3018233173e3fec8174eb389b6199c81787cb21ae15c47594e218f661c9269ec80b1ee515ee2bd84a7064d338e630879097370f3c1e68b5288970f248dd930d0895111e69e844694f711b4293480599c62012422c84501d62fec4228a7b18092a1633e849d0a3a3d8c8ed4a7ba4f20e042fd8667150a0c5c53d4a85908a2a547cf8a8494f721141c083610cda1a14710816d0cce29ec3f98bdd17362f0204ec09d01693a0e7418c0c93df08cc4f749818a162602860c16d036537a66f491da9303260432990da93df27bc52d484581d621145f2d21d0bfe17ec54c4845a18205b41c08bf101d621145f2851717c619f491e8b3e97cb2f9459f87f3109219ac57b4845a1be145c333867d1089437e860866702da0e045f8884323a22cfc5fa50db825613ac25950c186c219b418b868524f23882804c33f0d493efe35791169e8f48b47a34fa98d621abc5f64be18d621abc5f04f5188e6149a7a5c47d1e95394e8d085f29c4f0f3486b4cbf88560f3c2a58e530fbe05b440e8cbf235929ce1e78e2694e329c45394e218d6e0a248d680271c41389601f83f49c4300ac25182249b13199c7df4a7b8d5e437a113c695228a1b82075ca7b044e49fc37780ea99bf19e466f4ad381aa1232113ce21044e2bac5698ad695bf183c2878ff495a719a497092211086474496e4ad18cca322253dca7b044e2baa53dca7b044e2b4497d860701d60d842ed90090b06021496792df21412b461138e2115ae19a496d4a7b94f603aa564c469087529ee1138e2115be29ec2ea82271c422b2493f869b15d62b5c5828afd060e18847308ac109b2439452b8abb05e627e253dca7b15932b4c1138ad1159131868e884fa95a338845698227158a2b4c1138ac70cd22b4c5f8822718c213645288843109247443f0831715a131861138abc95a7089c7108aeb08822b4a56fc6f724fe2bac5668ad394a22b4c5608ad709b22b7a569cae515a62afc603c3c91767136428b91e123750bd61e484d923c2152a113c0eb044e0bd48ab4b918d621abc5c8469d89e60d0463042f581d6089c17a8e210dee49fc2ed85d506e248843358bf10f96215434e8bb30cd636246038b6922ee2e1a603c4d9180d36265eb91771771301e33586bb0f361f2c3fd8535180e0f2486b8da7151628cc320928a980f145c5eb4bb3979e2dfc9848bec8d3b2e9c5d78b93237a2e92113c381044e301c34e82f50cd603ac6c48bf12442388442487f30f9621541b08bb302da2cfc5fa8f9b17d1362697d8607044e4bf253dc361062e4bc497d8607242629ea34ec22705ea1a740754c0781d6158489386831b221b1c5e1c33f0d452e762b08a6d8c0e160a34ece2117e219ac1b08a6d24422ecc424816d0d3929b61b083170c0e4c0c0b692fb25e23884536920b1f5214548508a7ba59e160a53cc33f0d4d29b65f888490d3b1fcc5ce8bce844f388434e8bc301d6175417a866b1ea21abc91088490fe6089c5368baf260a2fd2536cd891505089e35788490fe629b4113925c94db362453d8a6d085629e234ec0eb24fe1a7434d8bc30baa176c17a8e2106c2301c0b692f51c49301e60392ff24163ea42ff8b970a2a2a7c3f990da980f1abc33590c110921fcc6038aa924bb2e5c5454c078cd60c1c1138b4f149a301c5c342278d5e21243f98227172e2fa2860c66b14fe36265eb822717952f0e6c4922105ea19ac7108bcf17863d460b6836125ea03ac7108e249b130bd471080eb24fe1a745e7869b0bb63622712c361062e0a248938d97804e00ac2514d89860e2a845a38a4716fe301e17984d921812f0e5f888490fe62e766148b9717d90bd61c08c0d05ea30147108b9d17812ece18b868505122dce0158b72973b19ac5ee8b9909362eca17ad2fb173a0d8430392f505ea16225cecd89180a19ac5ed8a9310921fcc0b68bdd1737303424d851d09f51b7e3e588550dbd1ed635686af1855146e1e491ba81d74a6471080eb1c4a29443da8ae31c42146c56947b59c4203ac3da8ad925322b3c5768e2509364ad457f47b587021ed2565c60f0dd91ed694c80eb1c42389496d8e2115aa294428dd2e1173903ae94c80eb17e60e0428d87b51596126c33584cd1736303c5d9c51d22bd2b2e2668c068f6b0e0428d866b25864aac42487e1093612ac08b87f318164c1c0b683171595146e71092c30cd64aac42487f317862f447a88b8e81d74a6407592a30a361ed41c092a309b619ac5f88829257a472c5d98d970c6a19dc5f5856124b9365e5f88fc89767) (q (ReplayFast.packedGroup 6 0x14da14bc313052d4c363638e9ca61313545724db988a236e2981c4f71fad228616888a0a45b291c8e0c5fd143d32ee0e4808501f232ea354c6a90925449601981010312038c0ba922d00d5426607a805d03b606123a5c101037a05d2299c407088a1d2a1d0c5330382284a086c10d13150e5e1d083970db140c620f80f50a7e1232812c0ef08d21144052801908713e5e98487aa9ef713ac657497b89e632ba4bbc7db0f8d250e9358913a13237c247cc0e500d9220e33c90e08a73182489540d181a214e4265894b1ef64704717413581c604d401988828a7303444a580050a72428427989128a7325ec981867d0996378a068c0d112ee14e47bd8c888a734c34068c94b12ee034402f805d0a2e42840b181dd128631cc42c87ff0a7103464bb81171296034428b90a112a2145c6448dd7126503467bd902501a2033429691250256428406880cd0a5a252c0a7833b11f23e5c8185025929613546444f9792960344066806300be4c0c2968f97097e409291cd23907214c3626a894aa6134b948ee530782de2cfa8bdc50b025645ea489c51712254c0e28b897aa33b46740be52fda0fa130c84152f580c2017c978c65f0ca20ce2973c6b306261c3296ec6b30f954b3e73e85951d4940a68148690a48f0bbc115825d248d49a6304800b0b1125460038933099a25427b1c5af1ec5014e01c805298c3028463045f38bf617ca92ac60b1c75462e2fd918a8537076c14d409381c2024a3bcc0df0ef148be37792cea3e318248f84b218d5a2c827c5c66b1f1544ee34286f5067e44ea726c05724a936be37c8dae823f03bc08f429f853e48ba150ce4d24d50a7e35c829f054249a2917c7cb10521eac8e5922f0725378e29a8de323b50c0e181830101b14b6e2b391a4a59f1a0417686eca58713842a951cf8d26473c27d52b5823649aa8a0c6f122814a9e07c8d2a8eb706443ad926aa5471394430437b86f60de406c500189ca400294fc1e10a6d4a6661385fd17594a5616582c906020a3a445c0c311153af6041808908b13ad629e8eb51d7a3b2a92fc45f09ee497a92ec137067131ee0428087018e032463d523d81d2029a918c5630b0548b6924871aa43b0d941008732a4271a2c2dc5207894247da8f8c565046e16128f1c17b0dc7048c37151e18a2e3242059cb67016628c28eec31306913aee1168eba956b1acc55a4b218d621acc59051d9893e12da8e4c085010e46b288ec6cb037141060948050993f428c88e9040950f2d9c64f8a86a34302f4064830495a71b648f181b493c3030456940b393c202cc14a8b2aa313197c2c1517783a647da4d6c027135938463328e10a28b158c2c4511785ca0a3a559cab314b1327e4ee8c9ea1cb17c413e50df89ca12e286dc65d0b112f7e28e851717bd435e3ca8320a1ab0ba412d417782ee06cc0e58114a1a7476463a4ebba5de3aec63a4ebd87f63af25ddc49d09322eea619c275186542a63458eb70cc53fee019806a99eb33d47369231206d3dce1168c74821f0ce4087866295ff030c060838a95672acc13a8afe9d6f0c647b94c25819e3092721c6651d6d33d67218cf49ee70c6c016448d88da12327b1c2eb04b5089e33a8226875319d41d44e97a3b64b9c1a54e4384d2097473e4e279d5a431413190849acb06e40db81ef23ed33d683892311d2d337e2838f42997f04240858662973f2e7c83882671d2d3186286839e9867088c63a4c2b9e9e4832612c0cd071530560f980d9012a30925e9c6790d252e7e132826f1cf9215e3328d6486df215c930436d86da0dba516c4d715811836075860d09962f4c5164a8d8466434a516cbe50c1a0e043338a2d182a2e7c2688bce945b18345468a2d09a229fa516c4d10cf228b45144a8d97ca30541c08bf3151a30b260ac60d099603ac37a868520112e0e26b8b82981315648c44bef8b822be25e2c233240d17de13885f68c1b18345e280eb17a7141c8e445f7884e17da5e8c65309612f1630684e501d517ce2ac85f28b87170c6104ba98b9a173c50c460d8c1a2f941c08bf1178a2aa433a8ba8978b199c5e28233205d2f163338b051f3e2b825d4cfc914ad2ba634585b495471ab43578bd294e7173c5084a71879e2a8a306c3170c1921165538233160518361c08ae914e218343da836117aa211424e87b50cce2ea465f8a7297533e7c5d84ae987022ba25cfcc2b1f3e2fba5cacc6110852bc63418b9495d303ac5f28ae915e2120c5468e27170d2e5637a84ed0bb21a82578c6671f3e2f5a574c0eb17ca2ee45f884991b4e0f342418b6895470f345aa4a7397a244445d4484594e62e52306c36101d6141c35b860d1e8515ee243847f01b103ae2bd8f630af621140758aa3182a135407588450af62a8c60a867915e22f845f28fc8954703ac5f28f730d5e2a563328c32947304ac388c50b096d15ee388857b1809278e3579294900347c42bb457b95462ba438885fb0ab2200433a872713c62a8c400867515d208cc2fd92070b9a1c442bd929d16e12006388838118191c062b387008af72ba4388857b152208cc3018f730702302433a92070b9e28e22bdcb9f0ab217ec7b9838115d21c4454a86750e4e2f144f185fb0d5e199c1198829239620042bd4b9f9ee62e7c33a85fb0d5e199c67a4bc58e4e288a5cfcf7307022ba43888a958bf61abc3338bc5152a) (ReplayFast.packedGroup 6 0x3c448e58293064d29d653a8e179222256e4ad824294eb13a448f8a750971215e33c88569c2b1acc35788e49c27126426884aa992322dc7348c9112452596303896499fb09d4648c0890106021c042808d1e223bc4215816f11c92bc66c8899094eb1b4c065c0cb017a12444b2c5091d79256e2e9889a9257141c500491f8a06138425c48c9923e24ac53a48af8b6a170244fc51119211a7621585fd1ca613e2121c9750486032c012869d07e9209604180870d8e1b2c164469d8196009412191a50b7e1a7441285bf09ce1a0c53c4825904a1a0c44f80c9018e02f404180210026021c01185bf09e61a8435386c70d921b2c18682c704763a344578d6504123be444048af8106008400980850262053c0da4825848616fc47880cb004a1b2c2798824913f090c065802512ea469457883f49123046c771486786ba4722182c60b22c5090e12180c9017a25d4433889f060a0c3486e43059136219c05e80c9060a09b41378013004608ec448832b208d227e34285bf0d962f0a448c0c9017a004c011830504761f3a433c5bf22ad1f3e133826f04da40d2121c89f1192090c4ba913b0b7e1f3c8ab80c90046096c06380bd01060084009808712b625948d9850d0a12082411d81311122219c45749658c0e3af24adc0cb12a702f424848f1862e4722471c087010a0c5c1ad48c9819202f42df830d22ae25d244fc2430b7e1f544ba80cb0192189444ac5bf067e31aa433c083010e021444a889f0b263a4473888671c61227e0418087010a39e47338e2b10cf0a647098866912b387c2c98e169123020c0438e19112238541498e1a91230a5414c8e6a911f3b542b88ede8487090c2df89750f9f1a1405e801300ee13cc53c424384860e0412187cf2342223c9b1858f0b26032401185bf18d6096c745832d0dd638fc2618e86911f032400980230b7e254c4b288e322ae23c412d8895048223241188c751cce47ac1328cfc84871f3c06480c70b7e090c448888f12c9224612185bf1122171444f80c9018e223a448c0c9018e256c447d1570715090e3e791a10192004c0438023010a0c5c1ad82431c72164c44788ad1122096c733488fa342164c009802304861f3c2e280c90046096c447888d0466399a71cc0130046021c042831706b6090c1b580c9017a254c46488af0466096c44a8305246e399a3e7ce390f9e46840448e4112d6391c2618ec49c8f391c2f884c31d99391e0438e949c83390406580c90c491f3e3e78e399c824d9a707c18b03c91f3e3e78e41019603242df868b066a48ea3e7c58d234202240428e391c9e392c27b8463076a383c21787cf24e20f8c1fd8e469c1f022472580831c1e1114723536b818e14b29b4c6c7058d390672085bf18d625d2720d1a112ea0cf42df808726d20cac19685b71c821bac74ac4c31d294da606480bd0026008c186838104823a360418087058239a645b896b04ea23aa70cce191cd20a7474651a1a34225d29b3c0cb018e14ba8d0c083019202f40098087004616fc8ab82411ce246849b2c30d058146860418e1f010e3a4414c91a1111a09ac74d536392b6171444f536189ce12e2005c509001648ca9afc6af0bfa1f2a81fc5cf207d280635a8a00a6bb04ac7194e3b8c1238ea9adc2c901da029292dc565046e48ca8e2d1c515b12fbe5f78af2a38b0f3c567463fa4b618fc2bc4ae78b1a177a547cb4b0b69294e5e48231145527d64fa8ae7045e294a51bd1c5146e2a3a9acc23113114d5e31f8320a64f19bc33685e6842b063c10a4bbd8cde01241208219047a1b44366891b18860b1a56ac66f0ce22ef4511823115a94b5e22880ef264d3f3e96b8fcea693180c9a453558402154a157c7c3041a0b441575353841a4d46168824aa59310546ee511f823626da7dfc5fb1f7d24d608b86cf0da219b433892c9223e24d29a7c0cb0a4d4d3625f84bd1bcd4d2e338836703513e8e08b926b09963e8a9a4c23310014d1e142835a8153012c054503f84622002750c6090b0939de81f8ea11ced40fe81f826304be413a81fd03f04d241e2543c6c30d7e0b0c5434e8984d609747445345842e21325e2c6750c062f129a1c00f1fe94cfe28a9260a38719e428891c2990719f464191daa47b126433e8c730a2e1334641473d81fe06fc39e51b38da61b5c16350b5808a48f2402c04d1b5105f624d8559079e05f421588049f9b127485a4efba67e3f3477d40e1853a03848d953418c0e162a953c08705ce4a9a99fc18f1df523f623288fca67b11ac1f950c5a67a416c862825d21094cf699e826b04c241c299ed04704ca40da99dc50909714ce607c8552a66f19a43e553359a2a4cc600c80769df73bec0c48ef293630fe425389b09f9b06347e645c18b824cc452549fb948227ec11989ec95eb08b41178af48b834cd451f85c114894cd62e485cf18214cce024927ca66330642e28c20a65f174460c5325806a4c92996c26f00e14cae018808ea6530d940da532788d2123a992c26900d128264ab8a08a647354c0b45321876a11741f1531f806201aa98ec0c101aa123a98dca5724d6297a98cc07f00fa3bc298bc049048208ec98ac6090b054c4e07a84210926246c245846908b14c4694882ab045147fe2b085d50b091fde23883bb07e906760ce8ff70b1118663fb8618900347fc3188800a3ff47fc349530f8a22))) (q (ReplayFast.packedGroup 6 0x3b7c01b82ed1c5203642078085037a3b42207c46f03ae036470b802524350fbe679815f084200647728147081e340a1a7c46f03ae0fbc1a78ed687b311bc0eb8cd101f238341ec826308e33b5c1f7c2eb0b461faa1ecc4711dca39a423783ef0b623b6438c8cf11dae0bac1ec447181f211bc23845b199a23834038842d880e3b7a1f7c0f908de075c04382e7254e1c1c0318ecf1dc20fbc25f8ee487df107480d43bb891e141424942ada3ee3b420c2c4631dc210541dd411181f639ea012c0210046004c012808901963b8c774845d1dc2168420a83ee81fb116c0eb86eb0a5a04cc3b9402180520444770802108b616c2010c8211dce04447708e911d9e075c25f8ee50042061406b82ac804304447708e911d9e12fc77288211dce006c01080fd037e3b4c3be854101ae461a07ece911d9e353c07e8e4d10423b9c0148081085a3b8a239c473230d061600d802103ae036c0c248219d223b3c0888e528007000c90d45ab88da0ab2088c46b0052469408891a30e3e105c70685ab1db639a40e3c4151cf23ba2088ce911d9e00a40eb8c6f18da208405b81bf038616ac7698ed11db6334408881131c1a071c76b826307ea087407c8eeb049710541258ee8838f0ba40e348219d223b3c07e92b68b570b7c01081d70499071e010801b03ae03647488ecf004e31bc63681c7037e070c7738ed31da2208408885ab04b516762ce83f4909f213c76e4e91865a3b722d8c45d19aa3b8a2d5c5ab0b62198a6a7ce191a9d3a36013828e9a9f3b5c00d82d91dd6075c2378d4e9d17105468a4e8784c623e273dc2e11a55392e072806a98f3038c035477785ae4392162c2c5087e3b8476e8147097e3b3a21fc27f01ea4cc20ebce191dae03040eb8e0d087e3ba43bb82611daa31e428f4d039d9e12fc77047778eee31e60eb8e0d083e105c7728ee1097612fc63c8ee68eef075c70680c10a3e10fc774888f263a4d0451f443f83ae38346688ed31c323b5c6378c6d0eee3b6c16880e7087d1dde21080d50182034c1848d2309261ddc98e443f83ae383421081db1dce0eec21f807d1a0531e60ec8ece8777118c1dd8ee0887f075c7068e191dae01640dd843f2346330463c41d79c323b5c02c81bb1c963ba40e681d703a6076c7698ecf1da23b9c071807d1cf63a1c77083bb1dba213c76d8edf05a2098c01b921a8777119c22f8eeb07763b8a743c1db1dce075c2618ece9cf71054729c4c31dc10eee1dd840e9c97394c0718e4a9ca7394c73cd26f1dbd394e38c92271ca539de112828e9cd7104c99e4e6981ce03947698cd11c19399e07293249ca7075c63cc1d318f23b3a727c5a704b5392e0e68ed29a07074c76847a7809209042b093168eeb104c6234471883a0fb21ecc5a30c450aa615483088497018c06580d91eaa0b3417482df1db23b5c76d82111a06092c07287750f4e0f642f884711dc509ee0ed827a9c8f03cc16e92f31db939061d984309c73105c99891689a07032c2c985911dc2340c7754ce1837e3382713c2cf05260bea105c05d01e603620a1c20b1c72389c0a18edc9c73052c76e48a99152093a6a7c2d105aa3b6c6a78ed884f711bc375827a841731bc6368333066e38ac7708465041638c61768eea9c5700fc62e4e27865a05aa70fc8a900e1386e1dd8c5c93cb3b6476a8edb05820a4c13589e48417118c1058ee69c330cac76e4c7998f23b4270bc07f01023b6477184691ea933460ac8edc869f099412e82631dd23b5417e8e0c858b3b940af8edc848f0ff476f400981ce0704004420b88ba3b8c044909880131644132820b00fe01f40048ed91da20b141ab82e505220a2a105c2d100b20ee41a792150416084476a82911db2091c763828d06aa0a22238c47100c616441328f551db208442a382c513ae0a4c38c8ed51dbe1d4c6688e0c9b8744fc5254d8b86c202d2670c3351d9d33060a38edc9923362c8ee4bfd86ce02540dc4bc3896647d46e14aed8d5e2bb25cfcefb1e912bb635886b316392b566a18cc1097e34ea53ac3b11e0528f623c8f630b5e00ac1fa4a25834a28323b7c0dd0edd2836025813092b719b43388a0d12b6133426a8ad892b72834336895b15a92836337866d141a2b542688bfd046228f2506c66f0cda19c426684d514a527c651284d11481278e25f84bb19c1258666b934d1bc9256e2688aec92b3114421b494f929e416c842825f1d59253e4a7826704c239b24a7d03704da39f245bc1d306b507d60fa855291232e7c71347cf9cee22dc3e788911cee22dc3e78e6a919327c44ef8a0c916f39dc135826d04c239ea448c2651ccd22063428bc2861713c429242438bfa278a065c24312b2250435882430cca032405e80890106021c065895b20962324220893112d622dc24d842b1122324473488811e22233c4b0829d214a0c2c8a390c9022e42c44a7496192b6032c464894112d610ac44888eb20961ac412186652195224645b89310112020c010801312c2233c0988881011a22424b0c361205a03aa464c9231c2e4a04464495b9c2e14e446448f78c4a1f52464c243113617244b040cb8196232447b895b12ca2504488929d11020dac64848c99192032e2df86091c2e2bc406548c994ea04ac08b8243071a25944a086b10cca032405e80890106021c464830b119e248c4b588b7110210ac04688291e32) (q (ReplayFast.packedGroup 6 0x38a61b192949c4f17ec7a34daf8cd640ba6afc6651abd205633c881496db13946d7484781ca211a5b1cb6d0a2e2d8a571c6650cd62b8a70fc04f23c9383e06f8e0e9c3b0a549954e1983a63d5270bc2e71a6129d61fd8a74913b194c44e4e0d8ca2197c32b84469bc7145c6f14df58dfa03aa6d6c4eb20111bf630590e28abf155c2af86fc892b12547174bd9867e2f62114c257045135f637c83651b5935ee2828a009a9f05bc5ca4d2b893642cc27d8d03822e4302678c561246533863328e1c99a3141c9aa4cc18c1635aa659c66f249931be237814298db140c8004bd98bb249da5cdd339091d2d6e6108611184d2cee237849281c3097407049af9676046c4d74b4b845a08bc5794b018cce19a45ad4a1d8ad20a3a50bc07f259527964d6886e8eb340e46fa422186720ba4110419183221d6498749938a063d0a44fc6691af9226633292d8911f08c42bb484f899a37b22bbc66b105a1aec405879b0aed20de3018233100e47ac2bbd3570aed20867a78d7a8ff3135471747eb899a071a3e1cb9b16ba0f2c5c647bf837e07923c4c4d3113d1dde34385210c361bb22cdc67f1fca166a1a4d1ef10aa4b943f68b010691009623080248dff1bfc3b08a1c8ee7022c14a8c9e8edb00fc8d247619fd61bfc1e48a168dff1e247f546eb8df2465a1eac26d0ae201bc92883d48b87101c1d092bb18f116c622f8f5e8af303547e24541836a012c0d944c9905218dc2ba4473820e05fa238c04b0149111e01f83f0887f16f42dc860f0b7e1322219c5370ff213e2216c5151fb613ea1a7cbdf181d0086010834f0b9a171c608434f8b8630620bac231069e0c9a0b9c03d01be062c0b98174881f35c42c343ef8cd644e21ecc4f30d0a1a9a1ddc63722a90ee61b381b2869f43342bc432f809e01240b3407180e23c6c78282931e250b6e5c9860117c50ab628b8bd885532f7428b8bf4850307547a84279862e3d12130c60b091d093e2fe842b088e3f32125c0fb22e9091e30485888417194432991be83af048c71941c789320f3c25441a98d921b1c30a845882e30d8435b86710351050e1768f9481fb039c197407180e2429c14c904e80e30a7414a904480d31b2488e402587663d72010c76113262e12004c0ed05563e02001ce191dae3a4476780030012383407c80fb1da6208c76d400d8a8211ca001c003001a3b84031846b03ae01c4065820a800703f40068ee1028601a47718eeb001a3b8423581d700c603f40018f551db217c470c8ed70422009412782d10012383413180210a8e1db494487cd05020d0c2478441086605c4156400380d23b8c0408003001a3b8407e81438b1a4cf2001c025049e386476b82d1001238341318e6900aa000a07eceeb001a3b842358025049e386476b80091c1a098c0eb824a80d300348da8ee0804b00347708063049e386476b80091c1a098c73481d708b63d5476c802501fa3bac2308edf1dc600dc6da8069082a1c6477489d70b22151a07ec1d7001a3b8403180251dd61184771845b049e386476b8e69001238341318f551db216342a38c4713ae1c640e3402581fa3b9c0068ee100c6009410340fd801a3b8403181d708ce117c7758ee305da495a006c0fd016e050c00640fd9c323b5c07e80091c1a093c13182d11cd2091a07ec5950b2601c4775400d849e386476b82d1001238341318e6903ae3b3c130858d04f23bac038846f001a118c77380fd0a8a32ca13cc0091c1a093c70c8ed71d9e0b441318e6911fa0fdc20084c31dca3b9c29f917484c3093c70c8ed705a2002470682631cd201541308eeb0b2a11944af800380060ee2130c24f1c323b5c16880091c1a098c73480710b26100c41b8ee30dfe3b6470f854684a31e3c713424f909e3b6a124c48f0776124c30591928443088412d400d88060032004c0f500123bac1248ee9019601740eb8d2b001238c2105c2ed01b100261248ee9001216342c78ee101ea38e2004c0091dc211941248ee91dbe0fec1d883e30f8609e41058ed705b203d41248ee9049e094413282611db23b6c76a82db0551082e1a7895f00123b8423282491dd23b7c1fd83b107c61f1407a805b19a23b4c7fe8ed905ae338439c8e691db60b747fb825b041647c4184434f80120924774860f0196017401085b7069e012410b802d0ace1a2c2d9434f8c1e092400485b71dc211947748edf07f60ec41f1927100b633447698ed51c8e3b6c734826b11323384197c2d324e9082e1248ee9111e3b540048ee108ca3b7c1fd83b107c61efc94480f50196075c76c89e5041e2d2c16e84691dc60c241488776801311ac0048e191dad00261978ee708ce092477480cb19a23b4c0eb80091db60b7c105432f882e10fa162c41b0b4e3bfc1f942498492108407a9334849310846608ecf058a394c77341e981f62d2a0c2c32f02d501c61a780f51c1a213c76d8ee91dba0f6470c8ed704c60b4473481e90b1a168477080711dca0614123c247001906160c28ee701fa0fba038c58d069e03d4706884f1db6386476b826305a239a421688a900e107a67748edd04923b9420784151dc207a425d8ee6881f0cfc2f2434f88de3ba40eb84711dd23b74237834f1dca107434f84930bca14fc2d08ee71dc2130c1f7c14b1d9d0d3e7748edd109e3b6c1a783ef1c1a0b4402c83d91da639a423781d70996) (ReplayFast.packedGroup 6 0x3e32121c367014231840db842724f506461bb8b5d05e222541788243161206445bc8a691582180c11980cf0aed06465b486ef0cda1ad41828ac1136a046c89d833f16e21b9c65784cb03210bc65d482f117090bde30580a105910bc65bc80cf16fe17ec14fc67911310a5e2158ac9267a093c25d910c84872d4c5b48b7904862dfc5ae817d88560f3c24d817d0b7e24b4265854b0fbe1f6440e91d10be62b7c27c417d879e10ac0be8adf146d090e5a98b5d10c62c040678b0916f22da45bf8b850ab210ac24d83cf1b4e3efc1218cad0d1e1c720f6c3630759079e3008b7881ef2d7c5388b7a81a3447c5af40cf8d622da205fc0f71b0502b612b8ae880c70ec41e840618c5e18e4814405f8932227a02ed0f521021654883401f8df20d949434005800a243200dc5151a55001600d800506ee034200dc0050676006a00ec1ed015a079a008c66f0c121542002c897003a0044002801f04820a7c19f80cf017e018402e830d0bbe1f3a00fc005067e25c414f895d11e6225c486805f00ba3c0c419883d23d61ec4465801f04561c5200fc90d112e23cc00f82f31166232c4328f03107a1ec441991eb019e02fc186806311e60bc417b806100be01741c881dd02c6045c1918327062a09a4923825d1c7e0f840df8e4c80c7182446580cf003a132c27484ef125e03447f88381051e21f41b382c2803f23cc00f86770b7e1c4a00fc8970abe018c115801e80c723cc002833f1ede018402e93410f9e24944b682ef1f85007e002833f121a018c2af8933053e258c4688f6f00ba007c008801d04764c542aa896d1a121abc277867f093203441c0829711d9157e46588f3121a0a7c030805f00ba157c744895d1e0620cc41e91eb0f621c561938c750722045c47381dd0702058c27780d08abf23cc14f838f0f5a4af4781895c853f2434345829f0bae48a214fc005067e225c465896712aa40fc4b842138d6220a2031c06300ba13a4212416786ce028430582ca819b0d9c3048cde800f18042ab919c800b0014479855f02ce033433c800700be01741098161022e22fc06890e10702236a109c1dd000e35a2066c90d019a02fc02f805d09d2084c0b4812b0411006e030805f09de006c14f416780ba017c48684ef02d207ec76f806100be006e44e8dc6800b001400d88d102ce252c252829f921a13bc14f416780be017426d816703ba058408b871482cf136c6b488f2803723cc02f805d0036045c0b38161099607746b4855f800a25c214fc05f00ba157a00dc8f3000a24344808669094a0fdc02f805d003605a40b38edf03ba28940c381fb12a23aa46e58f25053e20ba2afc55f02d124062658ec909de252c0688943070223b238ace2f0e2a384a2afc1fb1dbd0016030805f113a4bd48938c25195e13cc002913b1296428428889008abb15742af4bf784d23a12350c2e517ed07ae303850903d5139e2ed84e70d421b1c3648dba9b5b1a146d6504f8a1612e26d5c6510ca6139c8df45858aca085c2c24a37a31636ac2f949f5946e27d256ec5f1217d296e96f8a5b15b9412e5d48dd0a0733ca40c79016a06b14747e64ba9a06a2ea45bc85d3147d40d65c2932f14953c061498f00a05f12746a747a780921e9c07a80769def01ec0408ef6a037074c2394b4f89a22f5a554caa905e62d3a804c2f3154d40063468a729fef44f425b49cd939a145c4ed47a7842e435421087a69fd73b4425a49c183f6141c1dc47a7842e1e9a4ddc9bb10ae27027f2c9d50bfa26fa539cb4114e62d327edcd2301ae3d227e2c6f118de154a7d2c86f0b113e5e026824096671ab43598b329f2b44fc60584cd17a93e065fd851718353d8e6068c2d160a3fcc5eb46e7966a26d40f08b7084fb084416a827c8a5b1b9c2964f5f8cd6046c4094e839d0630127aec47508713366072826f24061d4a577c0c101aa124a101c6d7075a080c0a14a5b8a3a2bba4fec67119b127be4f789fd045e08c452d4f4f88ca1c227a4c0fb09252d6e5ad8c2c9e8f02843058f9092ef133c8dd897708193c6e3b685bc9e33475c32e92329df305b477c4f1389d24cea716c6651c593c1626d90b29e0719dc2e486929dff175c9364b8d979e17f45c64efb8ac2091a77ccf9707213bc604182c09dd70bb41c54ee98bfa2b32773cb290bfa2c3a772c029003204c276fc0110036017476f4ee38cf23ac2671c16f19c649aa1a4c16f06913b86174889c9dbf04c40b3474f81ba1d3a76ec3f700d9088632f82209c4f0c4c1188e26919b046c4664edb9db22c5a76bced715f93b664d4811b15613b5e4d3811b16293b562fd8b4699ff302c67f89d88e0708ac3814ed383120e4273bc9cf15e62f1c7f88c1897ef1954326865b0cc239da198c65f0caa0cc42da4bdf97be2fda768c125025a00b2707c1bd1c1d31be07c8c6e9d9f133c80e479385a21e4a766c1bd2249170e01b85c29d8b19f48304e8984d23a22543c6b7150d3a56072932c8c1b15ac3064e9184c63e92706c6491c1939ee07d8b3a98db1be46364cd18df233421ecc33f07b102ce92280b29cf314249b04d0b8106342a734c0dd263d031e063934e9b7311a46dc461788ea185a3a5c1890e95217e346885e8eef1bc43bb4e5380f64c62723c1d1244938e635a864f0cae18842dc8479191538c628190de9a0b34142f3462b8d6218aa087c31b021d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe1c06c4ac386fa0dfc06c4a15813e3e4230ec5090962142430dc49f121a12e22b3c5690cba159c48684b28b9f1a2c942849f1b8d16de2db85b508ee4b6a2e6c2c31f2e0b1a2b7c4d1142913162e985cd148511d649284b687cf11ac3b642f183b60362101c68d05e22ea41018dff0b9e199406583e7130e36145148503146610fc5268f9f0bf6291a21fc3870c350f9e2e78ac309a238bc41987db0add080e34685c10d1a2ea430e82f10b9e28ec56f8a2909aa1994574900106ee2934356851704062c0410ec36b1409080e19d86710d16032c2df812d024a1c04101831904ae02b4262843f1c72125c10e4203819604b4092870109d216fc0be802d23ae0f9c2d984b1078a11d43648fb104052c067898a1f146618048174ae983c2079c5194adf8d1a3fcc6ff461d85e2173c51d898705e21a346ff84d50cf21a5441987db0b9e1874561d29d1451187626a856fa49615bc2b88dae898b19d434592130b6a0f5c30784c5254249821a4c49d19c50bc6178837705e20dac593861d139e306c5f1851d06910bc63468ba905e22b0c1c380cb0c36140c2828be3178e1ac4431885695872bcc30e89cf18362d0451f8be30a3a2a148f7885510b647ac3d8838f072209ac0c483268c3713bc378861a86370c6c92e4a959a2231d2499c6f11265187606582f1152a0e1c346861d17512a563468ba918362f8c538929d178d29c628e84d119111f7e19d84ef05191876378850709de186e0fa829685e32fec5798a3f05e219e426a861b0ff22c9c419831321c247ac1908117251608ac54c87df1682186c59386b303f238cc30e47df8ff220f43d88b270d66258c30ec8631529186e1c093091835125630e861b01b10bc65fd89cf05e20cec5a081e109aa12542888be285e30bc41b589cf168207843ef8a3f0d1a2ea417884e906fe19e426a8f41202609bc10480751d5129ae35686af182d24b63578b2491e71a2c2da921307d21892465c37501b10bc61788bfa911f232c33147df939e2f1c7f98af286630cc433142f1939e2c9c1788be28e4f1b4c258471d96fe15643938a1889f3143427c47158a3a2d8a389c3670dcf028428681b48a471ec44b144ff8df24452146c201219223cc66842438a1a090a112c225051907d629181f483cf13540f342f182de2a0a0c9c19309fd03461bb80d0849f045c94940d18e260bc449685bf01a21bbc12786b5019e2de45608a190e2a223a127c0d112da2e1438987df0e3a1b9c5b884d5049d1c763ef80d1019e140c4888b0916f22e1433c89b516d212743e1871c926724cc376471d8cca353c44c850f004224cc7904713966a1ad40688a6b16f21c4c377871509c6199c0678a7119922dc238ac5f90e3a1c541af89fc8e27132c3ef80d109ca1c4a55ec6870e02198a538c7df136929ae06884eb09962ea45bc8b09170a1a5c41991eb1582440450c4a399f4e3e641348e44946f47dc99447df81a225b43ef494b8cd645723efc94b01a21f7c4f4c19101d51f7e068812b12960d844f48b71170a13543ef8e3316d207740f347df970a034433c836113d22dc426a8b79019e1c543ef49e98256142c33886f103f62804272855317fa14841304971822e258a4a5c0d1129625b63778dac92cf132c827495d91960ce24a5cba912960344095904e9297034428580cf099604ac5bc896d12e212844ae871d12ce2b0c4a5857692e328e4068496d89962e1438a8967819e31c24b1ce33200a059a4aec367014235924a5c94b15850bde1b382f68e6f1cdc161495589aa2dba4a8c65d0cc23c6a4a5c23314d524ee0e992d4832304ac272904e81a306441b880d0800b00147fb4933800a3f12497c0051fd5080e0028202924b001470f490d800a3b42483c00518dd24060028e1891e700146be440f800a103a380c0050e0123b60029256822300140884143800a050a473c0052151236e0028d7091a300149a14303800a0c0a1bdc00506f50db6002836c9197001475b48bf800a3052459c0051e95225e00292cc912b00148c2487d800a3502432c0051ea91fae00289068f5b00145b6477d800a27a20f9c00503e51a3e002893a8abf00143be4207800a081a007c005001d036600280d8852f00148a5402d800a00b20bec005227903465ae8b0102fa03445bc89b516e22b043e1811b019e21243f08df081a344ec068417d81a21bbc33681911602033c0be8df516f21c542af8b5282fb06440688b790cda141c377829716a62dfc0be8b6881a31a3c0688b590e272e145b886e7049f2da40f3c5110929034612785050d1e079c38a8b01019e126438980d083cf2c045bd8b5116ca079c3d682128d1f093c28685070d1d093e5bc87c3049e2d645c28679019e1f7e7e48ac08d1f2de45ac868f0e2b18045a9424f849e1c523e1c5fb16fd1eb633c84d119851c763018a688e2b2e145608d8513691c4e26880cf18a1034642480f715861f8406884ac849f2de4378819106c2093c14b864d23920e141c1857b800a15ea14bccc10c19093e5bc86f110c60a5c3bb868f099613445cd8b6b16aa03dc5c0850f049d0a5e431849916f21f0c38984d116d60a5c5aa4713819e369a347c499019e1a3c5aa90fd15791a3e0679110852f0a5c5c0455f96e220a43ee87ea8aa3182c8d444f9800a02847198c61197606da1f0c38f04e20bbc8b943158c16) (ReplayFast.packedGroup 6 0x1bc40fa4ce38cd64b9a66fc0dd1c390eee31783ba998713548e14cbb8bb636aa659c56314d91a8603e8ef686ab0d543504c8b893e498a644d22b002a255c36186c10d6e01140238d64990719ac96e4c6f8cd63f3a070c2d101c1314635790568993199c26447898d621e225e1c05524350f5601a83d48a6700f4299476188821d821ddc6b907751dce177877291fb481c5e142d985b223f2450c263114130ce35991668bef0bdc2fb8c60942b006450a4061815a31c40308bb683e707cc0d94c1d9bf631c23f5c09701690e162688aa287070e141c187ea982f0804283921d020e4ca2600c6c70d960b0a187c2b5061d2f4608b8f12974b135451d4b9d89a22f1a5cdcaeb09b62b5a5c0c16b020a05a25bdcd4717a216d25b6c17b00592d9616c82110be2285a5a1c6b30d5e280a572c4d120752a7e32e8c6f11b50ab628e82ac94bb10dc2124a238bfe305a4f9cb9b058523ce3468b588fab03bc163470781de3f622e3c66f0c0e35ea198c22d1431080e5bf85ff14d102b619882030b8e13a40568b810c121c1c369929b07022bb408b83770bf208ac33287cb10521eac8e58327157627e4977931a8b8f080c2df85c70ac24c542df82030662171c2b08a6d25a61c1c11580ad0d12488490292851876160c3698a2309711c1e19882270405161635986af14b915be1b38cb288eb3ff465d4331866202b41c480cb070e11d414b85c68663080c33780ad0b0a0cc44f9856e8b933b6c193456f8d121ad44794475866202b41bb85850456080c89f87070c121f54968856f184a3dc46d781dd0b92048c71984748b934b4464585c9179636144e847d58b7e080c3ea870693e716fc3eac6091ef11c1e89f83310b0a08ac10180cb0b7e26b446d870713e64b42383c585066208ec10b80cb040626b446d9205015a0e0411586890b7e4a1494092210e0d0cc62c2822b040616fc00c823900920cc42e392d10faa3424511c4cb1b5d0cc610185bf0b0a02b41c08389070e08ac33780cb0ac2160c2fc86d30e0e0cc42658a23052e4b4a198c3870712032c3bb80d90032005434486b50b7e24cc79784a30661288e2c2822b040616fc2b089f39906160a383c665227e1c1c5578c5091ef20cc71748f3935a481411d84a323311f5654f85c919591c5e7748afc8e0f44fc6d745cf809a013c0dc4585815a080c2df8b9d0b8e4b449a083770ade16141c480cb070e0a5a2c2c475144636bc6af87b1071e09ac5148b65148d15be50885c9168511d620785c92459103e60e85fd17490cbe093812f081d0ca638b8ec4844f032c2df85870b1619742b185650da6243425b420b8a0e1be48e341858c12464a056c2030b7e061411380ad0b8e247c27089910e4e082c330849f1a121e9c09d8153067102b61018227030a13942b08503019616fc194832f2536264409680ad02f90cbe30485610a0616fc93385cf187612e2194c503019616fc895923108ea23dc2c2817d16f5096691f80b2844f089c2e482591796308c2e48a7117d109663ea85f904b22b5c61a885684b3080c3ea86090d7e17e45ce822b135a481412c8bcf14fe30cc58b8317065d096611584d11b5d089e12c8a0b044d09665ce820315ca18242b785610b7e0964056823a84b315bc0c28203173a2b9464484ef0c1226b490286bf0bf208ac027825906520cbe2518f3486530cec188832902c627cc47981dd21ad09665ce804f040615bc2df8c89030a13bc24084890ac21a2c065832f02d61c1c12c81430b692b962b7912b040515be2b787d4941f3fc44c34a0b89a228a24f9cc3510ae27ca479ca0f16ca282a2b7c5f925a62b942b784dd145102b612b80ad05da23ca572d021149906165728c01030a171c1018b6d09d2054c5c086d325352db66008cc315ca06142e382030f4e012433785bf09d22db466f820b23f61b4c999929b02762272661c185040616fc2e38ce315cb06145118ae5030a288c1134c01830a171c1018c010996288c2df872719863422393c5870b1619743934ce38b0e162c32e86d309d212c25b6c5bf16d930060c28ce315cb17246008ae51845338e0c2822699bf16fc304823916db2db42c14227949a325c1134cc3805200649028609184932ee12d82dd0585322e6458a28995b44dc4f54a9f983a17fc54f4c8b947627e47f989868ba7030c06b84908b8f171c50c85c916f9171e2e985c714892ba62688ae8991316fc2b085870d161e9c91185b507d2322a641c5f91b5d2e76933820291ef15843459285234a096447b45858ac21a2c2c280ad08f2488a3eacc830405061610185610b7e4c542df8203191215845ce92810922030c44580f901ea23cc3ea84130b0e30ec0c28162991311ac23787d4990715842df8582973b16fc5ce848a96f724349514475802a2dec2df92310cde032c2c1865d0cae194423a4c6f824e1c42612c0cb0b7e236c2c14bbf89d22e02511c4d109aa2efc2e48a2296db032c2df8b6d026e236a60ac1d31dd52e6e7ec82c6970316fc91880cb0b0619742b2892e96db197c5b64b7b8b7e162a5b6c65116da0ce25b7c517253d2db62c290d48413031406a820896d7241c0b14b658d5e215a44fc11b113d2d5624c85171906375c6f48117026649625a8c6010f952c9600a80a6925b1acc4964b0186ca444a2a0c541014e4ca2033c06701652ba626a8a2295bf)) (q (ReplayFast.packedGroup 6 0x197442f8bf1048e186a47ec8fd175e2b4447e840f174e156c308881516a523f605686971066199447e935f185123f63468ad10bf23dd2030c0ad00c22e345db829e913f1acc3578b1480c302b4268863300c1209624c8ce28c27445c4cf82c280c3018463886b10d5e4b844e48bb6870b19941c287ca876f31c431786911066355c7e78e1d15450d161a28f791ce108161028feb040a184c94e83b6824f197409387108c270edc412836b0c26182419d858b0b1206743288565063638a404190088c270dac3098825876e0ddc10287df01d6217c59092211e81186e9108d56876f08147f58205104a0ddc1b583b7015a227c304861a913f38e42c4812d024a15942b188db233e254a412c37710be0dac056889f1049184e30483630c260b0a110c65d0cae088230dc61b10662f4a30dcb210cca48843e543b786ee0dd41db83770c3602b444fc89f19c22d3a44fc4d11719186e30d83772051186e30d8609040a3bfc056836b06ee2c844128677081e31c2412cb211aae18ce5c6871719de046c7f2461b840a02b41b58377164248847088d570c6619dc7f58bcd15f6227c4e94613848e159488b420586ee1a3460b82770c26132c102861b160220942858375025607e447e83b89603184c265833b025607e458090b502d5186e3468c170c26132c102868d06d627747e98561045221b47ba8bf70da6186a7e9c68d09961794393486d89ae21b2102c68d0c262d6430984cb0df213fc10286d71fa6154a580c50b16012c965928a3687330e643974cef971a33bc38b45418402141c1b285409f4b32fc7d24fb1a4423ec2309d02f0ac2091c1bb86129f6338546384613815a0dac1d3cb21051748846384229863208a2112c68b074e0a2c309822501ae25423a3c36506761d1a197cfb10cba0cbc388502f8d1a305c1bb885f244202b41b58b211aad40a6281820509ca31b47e9c46d1fa50ede1db8c6c982f18247ba4a378402141c60b8a3689ff0cec27f48258c121adc9a588252043142c123812724d1404e075858524421994414454b97ea152c5eb50098c12159446d809b1c5140162fe8c289a074c1468190b2a003046c677d09b19de1a427fbc63918e13fae2eb914e925f13a44974fd38df24b1c2a94fcf8cca1f2c7088fc58d5e2eaa7e1c6d705953f060ea80d8895312a48db8e1117ad3efe5e583dd16b9094e7fe82530e6d2e3e5c7847101860a3a7dec6d9037207ec37d4fb18bca161a7b4cf6914bd02568d5809517fa1bb48b893689ee33dc45254e759cea291a7d7cc9b1e0503260438083017a03249b24adf87122b7a7d3c3870af53e662e98d229ef30d14740825d1d352af635a8abc9ee340245a64f6f916e05fa187c04d061d3da63028b0e9e8f3d1c51f4f55822e3ada003c3cf000d3d2e0f081e69e8f180450f4f41a27e4652797c9eb0c0a287a792d29f142133f62868f4692df309c2fd8c18928b0bbc7e948efa45e188a07bc3cb01ed22164b7888511de22e44938cfd12893c865fd86011731360e2688d829cff18c473f4f1ba57a2bb44144bdf97be2a9a4e2c4cf13893c5e46d85889e071b5c36a845915de03d44764ef784123b0a739c6031331307e7d7845897ff2ffc6398c1e98072f5c7398bce97472e8c60c46df8d5a1b7a156c2ad18052e8e3008bac971f4d6c16143cb87962f241e483cd17450f2e1e583cd171d12ce27584b30d921a9275ac6f50d4939fe3338fbc97d72d6c88542ad855a14445f54c03855a300a711c2a922112f7e3018c18869f0d3c2888bde95bb2b748ad453d90563d221ffceb50a7a0ffc7114e758bf628fa5fbc4b10da616225b1c46b092511e623c8f169213142422c48898a06464a1d1c8890745241674083f91cfd23fe47f85910b2643ea47fd07d0b1e421a46bc8d7248639d4131904c91af41dc5fb903c914b4cf45b18e8a90db242447f88d7114a21b467e89049afb40dc784829920d92b7656e82631af92b768518add218d3a16742908d07fa424a775c46b1e913b7e01f919f0ed92d8e2d2803e8e2b1c545b1851116e9388e29e8e228b5b132c20384010b5a09a482e4edb88da154a13bc0fb04ed3b4e5f9851d1859369e30389fc8553369c1544ed181623e3c7fa4e938baa4562154cc0d0a3a0aa26d3c5110551202e0a690428c7b19a4416880b079a15d431e8da692ef0f244bb4e639cca3a4c7314a9f92ca2a7a75bc00b12ca142430391d91f220134002925b0c29239e79b87018e02239a747c26917853a2633c84d51aad39368ee8ed324d539164b2800b2466049409688da9c27384c93444c98d2620cc95e88070991390e043808320e938fe48d82ca9c7313a42c4865d0969387e31e84ac9c3b0f240674e198016496c709c239000937ee2aa85889bd342cc08b82429b97021c04182c89b77246c73e40738ab23504939405180e601426d5c4d716a5360e26b8b5c9afb3a9c75785f11d1d35c62fe8c70907317fc52b47c9906619949af8acc863b04ac1af91c9063a2432260c96524b61872206c83b0ffe20e43e48535098210326afc6af0cca3f0218ec31d050a46b445b84729a9f181c9329340949f08ac08b800a817f38cc0b380bf05ed04be1648f690595049e097812711b5277e4ef88c9045e293a533c5ff14cd351e1fe8eac9a8308ac2fb4d2b8932390a299c0dd0a653446335935e83eb) (q (ReplayFast.packedGroup 6 0x39526d5c0ad00c133be056867511310ffe1f883fe905b36ac1fd84091cbd17de2fd86671b1220b4115881d0bed25fe3378cee902719ac40942bf809a25fc40282bf22dd37fe2d08f8e9bc70f9c1ff4daba032100c72e4ced8b5a33b41fc8e989a2f035c68b4d57878210e2686c0c31a1934f60be84b499df181c8a84ced9ef2412265dc6851d6931ee02a805b1d49307e233846521ed234673d88d0983b02c47c786ec8c4f11bc3134c17a0060c9a5fbc6c9200d2fae3108525069e2faa4b5c0ad104d016602c82109247248c2fe896a97c317543514bb7947e0bcc54c4a179a4645ca4f9cb9d172e2642114c28504510b565ce850b0256384a108c21105aa285a1c2c6090cde162411088db02920e120ebccb303ae2eda477c8ef1fe906763048ffd04b6067406189f297b71b5c15e839e979b02b41a74bb7a3e200b411c934097572dc491e8b86974f182400b8239013e38a25cec6090aca08dc2c44b978cba38ec0be4b918cda1ad43778304971f140c272817d09612e2e09590de96df2dbc2b28a6c9707156c6284b6f996624340f54b558bb60f625a8ce0d0b05299e5338b4692bb01240a4895c969f14343038ad293cf14344f34b3f8cce2d424cdca810236266a592c2311b1108be117923513d508be117823313f12c5660f848a9603180c4f54afb8b3e4bc2568c6ad1f8d2b161e0843c955b1b1c36a83ac800f199c003409d86ca07e404e4a1b95822e1c3e089b48c731ab48f045758c7215d24a9c04d0c29203662384588c7318e44a9880c93bf13ac8f349c98c2a24224dfc083010a0d9428681b6937b062459f457d8c0615f2473c31711cd26ee2b589de933f398457e495589ae25524a9c7e1221d25461c48fa69117362457e486d810e3bc242fc21910990276094809c8eff4324243847f06f500ae0158e488a83150459291f684fb1dfc13e47c999f230147f98bce8a6f08c44c2424f93422b8456b8aeb09b63c1428a8b97031214da112c051049e02b4112867917c22262393c833107a47ac97287b11c991b8e3468b9d1ced1a764a9812e865f1474197428b879e12b2127c17b049e2e4447e424f82f6093c4df817b022a014459b8f211e960b6a127c69d02f6014414586e310c61c9c1c080ad0a062eac357824e8e4f02b4374cafd0d5e0a7a371c69d0a0605ec056805110c61b8c576824f98e2093c30946e3815a2ab4359829e851702b4145469d82f602b4346869d0dc626f435785fb13751b8e371903f0c26046c50d46e38bf636145c5469d958a2bf435785fb10ad197e08d83270ae633b20bdc17b070202b43008bf1053d05ee30080ad02f518c61e784c98cca1324318862f1f950eae1d58af28c2738b4317863b1d6115a628192c289f30d9c27c42298ad208a2273c49f23ad12a665d84e688eb1afc360845887ab1ad42928481258d0eee33e8b5483e7141c0f943b98cfa378a1dbc40907a905ce0de8172822b0ddc08a43ab8c022b321d3c4dd20010cbe24e869c822b02b408a430d8ab217ec69e4115861a0a2c08a832f207e2932197c601175d0c36145805118350a2e33a86ad113208960288862822b2c14028868d1bfe2bf43e4920c80c30eec73f889880a3014477d805100c23fac08a86b50ac219bc14584cb07020894114858917ee1b4c24f84b9025621b4486428b861a2bb4056828a861b01447f58381022b02b49108115133e0a7a102cb2118e1045605689c880c301447f58d8300a23fac056806107021a5c91086651e350256062888b12a1018691083b70d2e20cc3ed8ff70951014603083a706ce18241978115040a0eac23a8253048e1594304836701921a2435a80510772236c2b7812306360e1c88b86e9058602541864475875601841d3832f022a081434686fb048e032432b856f0773091c2b2865f0cba0d9c304805111b61b8c0d1812e87570e9c030832f048e1974471831700a2478c46d43a7865e018494e83ab022a01840568697257a03ac1d39221202631c46d7822d16850eae08a913e865f2bec1d5868d0bca0cbc2658726865f1a342f283ab022a018407580ad1f620cba1d5c11524421a3405685e516b21a3427a8c1c874f29445578c70870b026c820411580c2141c08a86b50de215bc0569221070205ee576829e82ef1bc41d586ec822b01840c8806102f60d9c5688507040a40b408a817682f705ec056885f0d2620cc910838482f72b440308507040a05ec1d380c902ef091c2b2865f0cba0d9c304805111b6048c0bb861280a3026c094805084a7094c23a43a7815a0e9c0bdc061040a02b463d89c9022b141c0fd8115048e236c09483b8822b0d8418b817b024604dc8a6811495a32b4457dc6090d1a3dd2568c0ad1b0627221dcc361077206e40bd809b11b527265f8828a933f1ab43578b828c3713545ed40618c360e04576806111fb02b414f406180c223f44cf80ad0d2e20ec3ff8205139217f47f28c05168e274e0f0853a939320f43d88fe5166e477c5cc499f80c217e427290db1b8d254e0258b8e8c370184056861b10be267c47ec2050bf248844a988fc933f2fc444c48fd9b5617f426b8b7e8c3701840568697106623f430d8fcf040a17e491089538b12032432e85650ac624ba30dc61b040a02b434b883b0ffe217c4a98bf12329254e2fe9005168e3f945b78c048c3702b403088fd1322) (ReplayFast.packedGroup 6 0x32dc65a86d884e319b43778df484cf48144d684a281a7034c41e42498cde279a123c1b704e234e20fbc3130d2e3f5475f876b107907be9358791255a0c4c1b382f702ce09c4177834d054205b40ee86e683af07648b540d38f624bba059c4cf249d016671a8b0280af195c30485830d6e015c02c8237222d016632d86570c9e19644d940578cae4954361809d0c12015c79582c880af1b0c36086091d7a015c02c82c7073e11a407d80ab85be036202cc6b5013a1104148929100b2221c17e916d17ce28245958c37187e480405583b30b621b9454487d30be209f202cc09d05224a4444382fd14122cac5b38a49186e48040de80e7188202ac2f8846100b22a2202bc6090d823af404e89570f06110406980c101aa06ec05980291f22335494881db1aa6073417e920117ce2cac5b38a49146a30fc61b8c41015621d401280e700ae48445a440b38c121b0475e8237013a0a4413380b3252207340dd80d50182034c32b8659110e0bf41e28c3716562d9c5248e4f03b6354c900861f01ce1b943878b65151102ce06986c30d8202742208609058e0e7c17f842705fa31045188c4b17ce2824595805b08ca00f416b8841149245c4397409d8cde0d9c050809d01661b9c0eb86fd060a2d3c3c680d3051e285a0ebc0b31c660d9c3738107013a075c8b988351a460df48fb41d783ae1af40598e3306ce1b9c08380850cde07bc1338c6107820d647b38f4483df02cc71983670dce041c04292fb11b6091a0ebc651048e075c0598e3306ce1b9c0838c6103de3d9c8fb41ef816638cc1b386e7020e02141338cb30d32075c32892550caa194c04e866f050605e418d88b30df62af42f241d7813a45cc16f8d22816733f40fb81ef03f60274050850d06ce19bc0148cb30ac6318412388ed08d20bf40eb89e7016607ec1c386fa83af1adc6b2814f0e5d02ce2ed8ec2813b07e404e897106ce1b9c0eb82fd18c211a4050850d0c1209247c68a230165092604e8971047208dc0eb8c6108d219bc124848511ce0c0e1ba830291cf0d9c373890122e5092663083670dce3eec719810708d21794511917314aa09244738e3694ab1adc7b391f89447074c181409d92e20d9c30481f91c661b9c083809d1e2d075e0eb8971811231820ebc1f903ad25160f087b10ebe0e4c4a28e9e8ed708ac3d8897087c3288c08b926b0f2247ac95687ab07c21daa511c50d01420d9c71981b703ba3be2381c0a10e061eac8f592e524d63cc48ee470387220e3c0ee82ef0dce059c0b6870294371f8470f4a1988563ce24fdc51110923d5c3f981dd14a926d60718cc4936719bc2c486bf0cc5266e2d182eb1fa124465ab8abf023626ca487c5e72095242e28b8f931d8923ce1d984450b62388404842f188da0bc2427c07f1a311f0e46d8a6c8b9f266c52c41fd83fa03622e3c23d1a92148e29189fa8abb173c11d45238a462bd48d78a588a47290457a8a9a8663288c54e40cf86ca19bc35a86f313cd006e2ae801b170a2b044278b09019e0466115890a819f213c584801b02322e1c3e18b351582034406789b5170a2444028890b06620d9c81085c716ba2dc44798fdf0d2e045c291883c921731d442dc79b107a2f4a198ca6906622b02427c11907022e1a3e1c11906ee2e1a08cc01b02322e121c2d23300a10c6e141857a819f2b042ae801b170a061c18d82250456199406783850e3b1aec8678898870b0c6c5a985fd16fd0c6e00d8b8506360e122aec01b015a2e1218dc01b170a02b40c3831b16f2157400d8b851222080c75b925b022e2e5c8eb84cb239a08ac722455d80362e14067861318e2045c221c4cb26750e16056801b170a0e145ae4223844649aa1ddc22b1a9d0e166c190008637006c5c2856b0e3904669068831228647bc28e8b6880372b0489d8b7100362de408c8b87143208c418d836b1612434c639431b80362de418d89b5158228641188119170e44ec5b880cf166a0eec0ee8c7310aa216c8f58b3f0f620c9c5a992ef022e0e121ddc119170e44ec71c8b708637061c08c913b16e20c6c89d8b7100362de433380cf09d6479c59a87c319910a361a084f105190e167198a68803704645c3913b16e2006c59a91e709960ee200dc119170e44ec5b88c7310b61ec428b8685067e006c3528dad1432132c5ae92ef109e2eac6eb83bb0ef6246c2928f26803704645c3913b16e231cc42c87ff10aa1fb43ed85170d921b2c1c28b5d099a213c94f81dd136a006c5b4438582322e1c89d8b7118e6216c3d8891114320e4497781e114d20b544da431b94362d7208ec68317c1046608c83811611046656086ef0d0a034419f8be116fa32bc2658f7b16ba44ec5b88a191222250c08e811b023226d41bb84431ee631d4534822b0c120d9c129831b0709110e33f84990cd2243c48580cf0f221e643cd91d119c61f8435d924b0aba110c89a8b689c7348e4639471d81a22e1c33a8b7915821f0c38e4e2d8fb647ac32f93369c5308ac08a48c78456231a5e2c0ad1789387654582f314652ade3bb8ade94c71ec43cd87a51c99099e11c8237005909961338a631d8209947404a6384de098c84b4267a1b23a6c13390729377016c040845d24e9038610680e104ba4d422c8c59104ca2912464c9bb11922adc1168a629c272d044e781e117f5239e35b88f111cd38467538eab09ee)))) (q (q (ReplayFast.packedGroup 6 0x35646ad845722de12f4841403f82aa420401e8f09035605446ac8d5b20fa00fc22b8090807f41ec0aa9081007a3c240d28fff033e3f5c0de81ab0096061c0a880531ab2356c053803f03c602468b784bb210500fe148853100a635646ad907101ce07943b287690976420c15f846d22de40dc24782b3008610848369085218a083c11a403da0f600f406e80df054239f201ec151007e42040948f9d02aa00f40c3853100a639f42a78fff0f7e1d943b192b9252e39a4937809122ca4214220846b258104a611f803f85923e7401f834d016f3f5c0a88531080e39a438f87671c1e04e47ff403f85923e740c3803f20fa0fe405b8441088a2b2483f40b7807a0c6c1a6403f83323ffc04282c91f3a041401e818702a214c40298d591ab602dc22080910e561d9c0f281c1210611dc1998337158604a4712803f072a1c0205bc1991ffe021401e818702a214c402981ad01221c9439587b30ece079405b81c1210611dc21b8901040e41fc8ad8e408593132c25f84bd20fa420c0a8803d030e14c416480910e561d9c3df81fb1ffd0b26099844520fe386c2a28168835b111421b907e82a30bfc1fb907b02a206b40c382ef08821144784803d06360b2473e431b9cd2037439642ef863605420d6c15100a606b42288470835b06b473e82ff0593105c83e8155210204ec1ac41ad85fe3c240a88469035a0bfc1fb815108d20b24029849108821dbc14889e4835b0fdc7848e690e364a5c0299037092211043b78093052235f48388cbd10f905460a881ad047f04fc84041ada0f6054409d8e7d006e0bfc1fb82ef047e3c240d68c7907ce06947ff41ad847e3c240298151027639f483d907f07661c6438f87b30ece06b40ec81cb03a2420c7ff8fd7074216c40c3844108e106b638c823f1e120b240a8824d05de4214065805302a204ec26582ff084a11ac06c82cd047e3c244ce81ad1cfa015483f907b1ab2356c0c381a50356067c7ff86d91fae038c2e181bd14ca420c2969086849b0414506423f85de421406581510276132c17f84251cfa41ec83f83b307ee14cc73480dd088a1c643b792530f660a442b58571206e013c09c823f1ffe41b40c58295004a3f5c838908703a20b8412642ef82a20bfc20a907d09760bba0a8c2ff1f3a054420e841521020de625f907c82a33e7483f815106f242020a8c2ff082641f422e81551cfa421483d84c3210605441f2d07d01c61c2413d88fe86f342140658f9d05fe132c25e84bf210641f4236841708ce05a42af884b06f20f92233ce7d099641fc83d81870a663c240d2816887cf39f40378e691122253c9488f08861711c478442ff87ce0bfc0a8c1511ffd0bfe17f805307ce055473e80e320f600dc23382c91dca04fc7ce8d1520fa45941d8806b0e36130c3db9083091a11041e9856b01a20c2a17fc3e700a6055473e80e30ac63f5c23982ff0e321ecc8ba848b092636e4841846b20fe41f4220925e85ff41ec1f381551cfa00dc17f806a88e741ec1f381551cfa00dc0c384728ac741ec1f381551cfa00dc0c3819f08e73c2423980910e524ae417f8e6888e7014c220844513c23434476907e88cf0f9c16484f485ff014c17f43e7a1020b245ac8caf0a4a420c657908120f612ec83e8c591cfa101c38a43c5897a09fc841434d827639f2164c05305920d34429848d20fa420c1479083073f41f425d9080869b41ec1a6907f07660b24252805307ee13a4840812b08e23c2401e844507a21eec3918e691cfa105c09d907d06b312fc7ce434d85920c6e029846909210b26164831b20fa11ac273850900a635646ad91d70ca6197433083e707ea3a2c8428b7b01960d3218dc2c909ce420425d831b210611f41cd42c9888205441648ffe869b1cec44e431b9a2a41f425f84bb1f3a0bbe84181d914f50b26252805302aa39f483d80e305920bbc17fcb6322c90bbe07182c9006e01ac38d87b700c60f4483e83af1a290b2601b83f7082601ac83e871b0f6e018a150c14d1ffd077e7668fd6818305247ce405381b603bc07a8f091cfa00c4029806b22ca077c84380fb20e203d473e80ef1e12014c3a78e910062036c03583f71bfd014e38d92970e321d3407a8e7d01f23ffc0778f0901f641c406180c11eb2063c029877919be40dc148906d1eee08641a18ec711263f5a060c71b252e077c84380f51cfa03bc784803101f23ffc07d907101b60304164808f0e820a82164c187031611cc7eb42a199be40dc1488e1720d90a3e261813f1f39077e0ef9081051e420c06085aa851f03e47ff81c101de3c2407a8e7d08ce036c07d907105a6077c840907b00aa28bc95c8753210a10741509165051e3a2c623907f0e6a0a4490242a19cd239f20efd07b01f641c416980f51cfa01540778f09006201ec07c8fff01b6101c63c871903be420c23381c10e85077e06d80fb01ea03bc78480f91ffe41ec73e8031080e31e40ef871b252e41c406182a11fae062c66f808f20da0a4469842a18e364a5c38c80fb20e20b4c07a8e7d00aa03bc784807b01f23ffc06d82a10e8606fc7ce810d1c8e061c66f835720d90a8606080c3017a1194230907d20fe10dc2bd91aa83bf1c843c7871b252e4ae483882d31cfa015467a903700a61d0414e8f59030e062c17c8fd703be041c517898b08ce420a147c07b1cfa00c467a8bc284fb) (q (ReplayFast.packedGroup 6 0x3bd2048c08501ba15242a68531007a3d6483d8041001a41fc00780531ab203fc39e8091030e3c24261907d1a2a00a400c8183014a330405140dd8072003483f907b076600f47ac8041001e117c0e0808100a6122c249844108d641f402d803f24ea1ee41e8806380c64592060c1a119350216006907f20f6003c01e8f59210203747eb808501fa0302042c00d20fe020483d800f08be070401c80851cfa105c25d907c820b11ac58d40fd83a235646ad84bb20fa11ac68a83f3077a09e479b40dd8202062427b878b015f0d443a54039801e014c01c8e7d015e02dc99a907c816f018c00740af882e107c1cf4039815e0b3483d800d20fe003c22f80dd07ee03f483e87090976130c8408f9d083a00e405b908520e2032c08888fe81fb0fdc029841308d610548409085097a032c7ce80b701b10376032907b1ab2356c00d840922ca421423583f30b421694843876d05ae0d5483640b7801a41fc0e89303027100e602982cf05a641b484380870e75003e83d90830072003483f800f08ba41f42309087016e420401e8f5901ba39f40198c790e361edc22d8053094e0ecc1e8844508523c2476680831fae075417680d881bb420c01c800d20fe003c22e907d08c2421c05b9081007a3d6420b907b094e02c468a8dff18ce47cc84280ad16bd030601e81dd02c902de84083f720f610146ff908481231114017408580aa101c0718de1016d003e01c81dd007a05ac01e8f590072420483d84a72106003483f8053001e421c14d82071e120214222802f004b04047eb400f807a3d6483d80412106076c029846d10ca41b401c81dd001a41fc16b8025001e02140418fd7035e2e7c784885d088a2102012c00d20fe41b42f8907b00a641c4048842105fa40dc79187810f0e2c6c0124091a0da0b5c006907f0be2420483d9085080a024483e84170035024653a858f0c3100e601c9082807f037c0718dbb1e1100e6029846d1932003483f803920fa117483d841f083a39f41f290848073014c23b853f0c51003601c8775007e3c240068fff007a3d640c7907b008200e4082844101ba39f48b2831a807f11440068fff020a00e2006c039028a3e740069083007e130c83e403f8eea00e601c88871e1100e6840803d1eb2014c045803902163ffc06f818f0122420c01f8fd703aa23b483d84a701823e7439e85310501030608681091c8e0d8439985d2807f042c7ff80912106420406081d9007e1cfc07e410b8282109c08581998e62420a0a0d1b5028105ce25e815198aa420a0a0d08106f204ee0a08f9c8123109c085908109760242085c10b20fd04e601e8f59039607440ef8ffe8217420473e805308d2042c248803d1eb200cc0298d591ab61104228844d089e3c2483d84070636061c0c7818d1ffe3f5c1cb8cfa8217420473e810b090641ec094c4070035042e84084bb086e41f2084cef51b16391a083c05310a6123497e40dd8882109c22880dd20f63c24395876702123f5c70d8106821300f47ac84cb0202383c7a98172820f041c0ea85aa820f41f40319082820b11a402981051cfa107c2474105807a3d6407181050e3e1d9c0838187031e4094784410788d2014c24885310a7e07940e09082820b038c01e8f59006611a4029806b07ee123a07ec03d1eb2062408090810f1641ea06ec03d1eb2110422887511e1100fe02988ed007e0b7c838403f80a623b41769087007e06f403e805b08ca03f2060c1dd007a132c0b240919c3641f2031c4bb09860304840403d80c641f483d8091007a05446ac8d5b08d6041c06e85030962194c330849f1c561db47458e7d07ee00dc1f340dd81ba3e74082907b0122420409d8e7d080e04a2083c06320fa11ac08391a500c641f4048803d02a20ef46e38ee4820f014c01e8151090611c4784871f0ece03747ce853102723ffc7078ef51fad0376031907d20f60244840803d02a214c40298d591ab6066401481090216041c7eb80dd034a39f401b81ab07ce1c7c3b384bd078a420c241854508e23ffc7078f08835711ac2ce41a5833200a40318c5d20f9037608581090052018c83e907b012242046ac8d5b07ee101406e41998266018c83e8091007a05446ac8d5b0332069473e80470262140c25886530cc238aa0d2c09100ca05a20ccc151033215148414199812212f48404129807a39a45068f08816f00dc63c4063812242041ac8151016e0244252907b21020fe401e853100a604e477a8fff1fae04ec73e803701c601ac38d871f0f6e1d9c0318e0f08820c2a05bc03d016e3c24094824d1f3904a604884bf210102de048908106b20244840907b007a04ec73e84bb2106043405b40dda10a11ac41f4091a0f605440aa8e7d03323c2401880dd0a9e14fc7ff9083012241fc0948fd7007a406a094c18b11e502460948091188d06660298151007a055473e8d591ab647b4238860b033240dc01a854f0a7e11440818fff210641fc15c82b101c6070422f808120e241b41678e8e83330544029803d08e247b43058d591ab60af4081412982a214fc841828f20f902462778150807f46d483e403da0f600f478481a51ffe067c7eb81bd035605440c3853100a635646ad803f1cfa00dc07181e50eca4ae403583f7080e4594840846b091e115c081403f807a3c240d5815100a60554840803f08d6105c09d8f9d091e) (ReplayFast.packedGroup 6 0x7d400d84d713f208ac1bb8a4d104208720fac9f903fe28a4636846d03ea226c2418489044a08ac1b68c33140907fe0ff823fa276292a0ffc4a51416283c2528a0b0cf207d4056869110661f6c3f681ff148e141c10083651466340c3bf8a1e846b0f2400d41ff99c229320face7503fe07d408f8cac83ff141491641f5948e32b402b91c083cf25143f141e58cca1c72039c5fb00e5078e1b091c916da0a220efcc7519c608ac2aa838483b32e245ba89b91fe62d820e8c0ad2419072e1d38bc081cf1f6c3f680e6839317f485541b190b60c9a0d6caa9149906ae1be8d22834f142470c41a598d2066e6f583fd1bb90666813901f07fa39920c4c4410449061623b847882e71414660416b8046004c86e823a82cb1814414415193de290c54e822d15ed05062918d3282770a0c459413994da259409340fd899a19a431c40d3815a2bf407e8ab101a62b5c57086e91dd204244d0816f0cf21a4c41992e50fda328c2f7834a820f02b434940fd95fa03f40698107173602b434b883310761f6c3f687ff027204ec084824f06ee2c1209dc10715c2034c5cd80ad0d2e20cc35892e88273034c08380fd15d62b5c5708acd19b60dc458240fd81a6041c5cd80ad15c21ac4332869710661f2c0698b9b015a2aec5758ee9021203f44d04107815a2b8408381390c120d7c09d8b051d66483209dc0ad15c21ac4083866f01a62b5c33c8d7b0d263ba499b8832827302b457086b110720a7a08fc66f0309041e0698ad709a238bc4198ae10d6230c499b41058906006a069cae101a602b46618aea81a7041428180d315e60eac5c58225045636aa069c0d3020e19e4516912b0bf202b4970889881a72be433b8ae10d62034c0838105119e28b44f980ad14a22262069c1050d621a3457c86770756034c44c410795c2041435886790e2e4652082c11f15fa02b43578c31020a3a2457541058322047c6188107160a04141bb8aba823f047c0c8811f1d6e181c28484e5025a139c26081219f22028c7d589c8823f2bac570810d815a330a085d25b172e0432083c0ad19c1041608288cf0a12041c575810b03ba13940fa848309ce154c30e84871a2a15ec5608a2d15c2143c24e87e907ba2be424a856704aa395a086c4e523ad042e0838aeb1ad2120c5164107934207840ff87f8820b1bc43798aeb15761354056869710761ffc08289a1253e144457041058de22bac08286f1173623dc57086b1020e19943e5810995fa30c404e8838820f1bc45cd86f315762bac4d087f910761ffc4e941058d961b2408281dd025606cc0b68a8315c104160f38ae081fb07848d840e7893637a206ec50d06ce028412382f681a72fbc58140c181ca3c8c01a8ccc816f14147a140af9d5e098c8634091a59e3aba042c22b23fd018e2f6896a80c302140318061168228fc54c867901a61a4a030c08500c608bc0308a5717ca2002030c063010a08bc3018060810b02b4031caa7060e3dc411e852300c634bc5ef8f8b14e6454c525406398322a9c5818b4d149620dc3d592ee80a715dc445404595263012020c33f12f500fe0658083010e402c03888b8807b0e745564033a2363cfc2229130804b2fb42888c04801f030c1708a8e801b41ec0319081008a0fdc01e8f59008239f4019803f001e3ffc006907f1ab2356c1d984a708d6105484283b7206e009438d8e6900de0f9c7848891034e047c18781b11339009601e8f5900c6420425380411cfa003483f83b3007e011401983f7082a42141db9037001e3ffc02987b7048a0f4422084451e123f640c3819b004a1e2a031c045082600fa022c00f1ffe01140318150808b011483d80411cfa003c7ff8053080e0fb48404063807e01148d28019007a3d640208e7d001e3ffc0298d591ab6018c7fd8e6901ca3c2483880c1023e144c84a4063801a41fc031803f008a4694014907b076600f47ac80411cfa00cc0078fff0e321c6c3d987b707a616c42b58fd701a207240bf81fb0e29018e01f805302090116235803e8083003c7ff815b001e3ffc09d9081007e105c00781731ffd00fe0078fff20fa00fc84084bb033100fe0078fff028a3e7483e800f1ffe130c0cc40398a8a1232007c00f0382003483f803d1eb241ec0208039010a00fc1fb841f082639f483e80e300d64ae44dd403fa0f6003c0e0800d20fe00f47ac8045007e3c242888108807f003c048907d00c600fa048c09101ba021201fc039007a3d6483d8041001e0704006907f007e26ec95c80b6808b024402280850072003483f907b076600f47ac8041001e117c0e080e71e12037483e803f137602bc95c87cd085e0f2405bc06b016e39f206ec0531ab2356c06e40e7876611143a88e21085d037668a8019005211ac0608f7f08aa0a1c36581a1030635ac05140c188ae09846d440af8072003483f800f08be0704040805b007e4baa048c045010a003483f907b0766003c01e8f591fae13dc3a587550f0e16c4220844507923c247668e7d02920efc85a8f9d1382041a022c03d1eb241ec020800f001a41fc0228fd70202062427b80af02410116042907b001e0704006907f007a3d646ac8d5b01ba14c40848f090122038c0738e7d20e201140f1810305720302048c0dd010a02447ce814901f90426222835281fb14c401c800d20fe003c22f81c1010239f402a89b5030e))) (q (ReplayFast.packedGroup 6 0x135c00d42efa4d62c8a16bc5a104fe3fd2164cd992271044641a8110857f097473742b998ea2c8a159c4d30c710ac662684b4854326f4987429b822e0a2c2dd428f867a1cba0bac11b04620c9c0ba8a1b0f310a2e1188006851317ec67742719e320142122c36300ae369a121c807046218fa11fccf5000d07ae283856e833319e4348901d107505c64168198800f02fc0cb836b140a001c08b89f902e228ec4ef81ea832f04344f589f902e228ec003811714963f7c51480ad0c264d247978a3f1c8a08ac0d8410d817e04341bb8a4c821b05c451d85170cfa043452584d526150436086860b02e228ec0428987017e0d8c4fc86f714662a143e0816f1452281435b89fc821b05c451d8085017e27e40038117021a292c6eb89df1451043633e822509aa460205fc085130e05c451d8a1103c21e5404289f9142202fc4c38007022e05c451d81e1047e065c045810d195a0d7c2fc8327045606ac165423f810a28440b88a3b130e08260f0875d0f5e0e42086c08513f228440b88a3b130e07840038117140a1d6c51940bf942205c451d8085130e27e43358a470d5e3322042c08504120e045024085817e29340428f47147e1ab450f8007022e27e433591d5109219043f0828b021902160b88209140a03ac05f8a472382182452686ad000e045c4fc866b19de210c4148a4b2286472c7cd8327010a2912104c0bf000e045c4fc86b3062648b48ea40bf82e228ec4fc8007022e02fc0958a29128628120f5c943145102fe003811702e202fc51481eb149609c45268dd7147507ae4fc8007022e05c451d8fdf021b04ac51440bf8256001e003820902e228ec05f8a1f146614445238fcd0fde4af43fc9279149502fe05f820906c2001c285867113f219ac0b88a3b1bea28cc358810d149639e4138801b149a127426989fb047e2c0451f81eb0d3612e211fce33014207740db816d085904360b88a33021a28ea104c0bf0412292c0568171130e001c51d8a33047e3c4c121801b0d2e20ec28887ff06d6091211fca330d6227e4112922d04560792104c987017e001c0b88a3b06d61a1418b8a1103c213ac6d6833f06fe32bc36584b3189a46b4172852505523dac80a8fed031a08243be8f26817f05c4003823f149602fc275848b000e28cc144904f130d0a2605f823f1496001c2548f4702e2281435989f90cd628ec42191d1260d08fe05f8a05048627e405686b318e21a5c7a38833118e014205fca050d66001c33889f902e228ec28480bf149602b41218697106620c48f5828918ea08ac0058a3f045e1544526867518e215b42b98f1319c608fc00d4289800e02fc5258243015a27e4502831314223afc115828900160182144c1710d2e20ec3ff8a0513f228ec0fb89d3130d090e0b88ba4817f001c4fc8a05062605c451d80bf04560c843c8914318e60a2205fc00713be001c0058a3f02e228ec5088243017e261c0f08e39051325b4526424393f22814580822f1865001e0b88007149628ec57480ad0d2e20ec3ff8a330a2214d2003c243000e0a1e27991e6800f05c41438a4d145227e451d8a11000e261c0f0811b0869001e121800717b22912003c243000e2d5451f400793f20a1c52686ad048628a40038289160208bc1478576800f287c003828f8b7e0f62144c36713f2284444d850d1c66028438181b7140a05e409d917306fa3482143c041048728a44fc81711476090c5088287130e046c6f887e30f360dac95a8a04850f090c50886f71452126400d866d02e227e43358a3b050e2934356867d180e3b3c50f88591bea3b145238a0510920c4c2f48642850f090c1bb8a10848728cc4fc8171147628a412183db130d090e4fc866b0d62006c14388490bf205c451d8a290036144417a8a1f0932136414491e9148a3a7451f8e3d16021f648e8824285131f9c3fe8534850f05c451d8a290a22136464340c184d20302140c86706d9077e32881de84f319c4444403981f200e20d3c965034d09564b28b6e849f034c581424d83a609e2123c64712ae1afc36186c10d7a1e342ae82b503a62b4a122c4df1e4908fe269840c84433af4459421d82a6202a0ffc6ad0651077e324822082e328cc0b88987043a28140b781df149a07fc514849d0a061a2444d913b09ca292c4998679015a143c8e7421d83be0e0452641ff93f205c44c38d85047d07d608d816f1921077e519913b14963acc0e8417182e229340c8913b14960914514417183fe1bc451981fb02e20874525849d0cca077c51485690a1e120c50f915f148d077e0ff8171043a292c4fc867903f628cc35886f10d6a141c2688fc90bf213bc24185531b923cbc1b3916e82e31bc400d8247149619e44fc81711452137434a883323d61f6c71e851b147e287c6a7927f045631d4502417183ea091c52586790cca006c51986f10d6a127426b8695106620c495e91eb02e217e41094171949627e40b8934b140a077c030424783fe450210ec4ed195d07fe10e81ff032228a47d48cad10ad09165388a32843b0cfc52541ff8a0e0d9c19f8a4b015a07fc337809d0c122804526922d19c107fe19f8a4b015a06445148a3f03fe287c7a3863083ff0cfc52580ad147e291c35785590bed07d60fa89f903fe064451441f5a276292c0fa801b13f207fc51484e509ae08741128e450bce2ea419d9104843b) (q (ReplayFast.packedGroup 6 0xb6c028822b18ea1e6c41e87f8869730cc115805117c602fe81f80be85cb0e04172834b01a10dce5da8373138d0d2e5708b1f167a0b2418980ad06962ee41b989cb09a207da1b9c11b1dc50d2e5708b1f09062f7426a8bd111050b961c08ae1163e006c189928117d202b433b8eb10d26045c41991eb18ea08ac0058bed1a562ee2164c0ad04ff2b84545934917c509ce349883323d606c41938f5503a906c6349883323d631d44d281b1162507560568693106647ac63a8b1d1a222c2a0e7c0c3018a22fa06ec0dd0f3a258a0d8c11b0361063602892fb153e0e120c4c18905320a746bc41899a520a546964069993e1dcc14c904680733674164402f81ea00bc884933505ca43e2017c077003200bc13f90f8805f246c03b8015008e00e401790f11ba20404882815b206214fc03481af1bea07548fb410187f2006a01ccf6d1e52061c81c818d039e05fc7f7402f80ee0064236802f234a43e2017c077002a00bc4c58fee805f246c7948077002e004c87880471eda00e480b846d0a3e04040179105029240c47db844104e500be26584a707f21aa40178189136d00e60ad8039220a18744d842e5897644140a484c31f6d0a9e1728087112a4c8a126d2330bbd0826489832683a31a1453c419388da3f02046c193165e334410083650a0e1be40c884ef17aa093c00d808d17e62eec08b8733036607440b6919706e219bc7698c1909f6474c71e41938322093c66890c904020d942838bd5011a045c39981b301de05b4277801b093247743d087a30fba1fcc28d8bad08fe2fcc1bd819283a3022c2fc845708962eb2046c36b011a2cba0c9ced309f5023693587990fc225d40c887df17aa0dd41b9801b0af6146c5d64081a63a28da03fc11701b901f656789a3011a296203cc07900fe01f4040897903a220cc3f68501127d01fe03e807f032620cc9728381069623a20d0c22d032d064e03c80b3815a2f4a03dc22d000d01e603c808100f6064c059887310ee21a489a87f50f4a22d41c0886a816702cc47a8193129a0824674407b80f609320c9d13b12e501ee15380b300fa020403d81a1128e23ec0f0849d0325068603e8081034233a43ab91d109fa24fa153c07910fd09364b9913b1299068605988f480f325cc059913b00f203ac0d0807d00fe09344bc88e90cfa3a5a126c1a1129a145c4bc41a1834201e403e807f13ba0cfc7ee41a180f2277412683e725c61bbc35a866d0342068c36c84530875093637786b500f219b412683950342068c15386d8872b01e403e808100fe27747f0424d810201ec03f89dd1e2101e6040807b00fe0f941ed8395049a3c443508079245e3a348bb407980f20f9412686a100f6020403f8f1107b62bfc480407987b60f9412686a1010201ec03f8f1101ae035403c424d87b6093406b80d525c60e2a126c3db07ca19b403d807f07be31fc72983ed07fe1a045c8824d1aad0ffe60a8e5287db0f94729807b00fe31fc1ca83db0cda3fd455c824d22e61a1456243df872a0f6c6178ff51aee0f6c7b3439583b60f6c1f28f51232219b4040807b191a1a848fb8f45072a009c331852700f6020403f8f1101ae11ec23b8a1d07be257a1edc3e507b60d9c28683ed0e2606dc03e807b029e3bca1f6c3e506ae0f9e03d807f067e3c3a1efc3df04b63c321f2c0a107b7248403e808100fe25a449f85fd0c5502ce0598973032b13c48f340b3929a25cc8f3807d00f613cc27580b31186240c494849907b60dc446f88b50f421e8c3ee875d221e146c0ca89391232033c43943dba3ce13ac49484f31206251c76792b08167479c27582a709e60d0437b80b306821bdc8f384f309d60f6c3fa87a5116a0f9c1b8807d07ca2a1449b43e58a2212741a086f723ce13cc27583db0fea1e9445a83e706e21d7c3f787e70fba132c03e807b032a0f944af91e9150a24521f2c66d1d3a006c887851b10f237d448e40b387b61fbc3f387dd117a230424e8511221e02cc1f288c487cf0f6c3f787e70fba237446a849b0a22443c05988e107cb04744af43db810244d21eac1bd03823fb21e9c68d00c10bde05682f6878b0dcc46542ef85de2baa1ded2f705950ede0168897268d086e10d802c81e31cbc0788076876708bc54c43ab826a33921d3c83915f90ae615c8aea87431aec8ea879b06260c9c503822d14c10e7e69187d4872f25bc94c809d255d0de66538ca90db10d6610b8f968437086c10c8f6f23710d4e1ff801a86a3030c97c434d845a08c454c4337846217143ac4333899e006a194ce85120a101c2009088853f13040c881208233135c14f8329023223f2194c38115d90a7e14f831b97e223f214fc4d70233046414f801b0906218c49189f324410c2e2fd88fc853f04646c18fa909a2120c5c688fc82571af41ea85528233046489f41218a12139c75b8607025a048208cc4cb015a046408b812b053e2bf430984d50cf20c2c758822b06220c4c138822516462fe4273831d0c062a4214fc31b0d5e02b414f84d519ed0c6e08c8117099602b4138822b0617135433c8c1715d5046608c822b06160bd208cc11909aa2bac265861b015a079499d8f208233135457584cb0232186c05682710456110c0f28a6f11c608e411b8d3c86173c4c265904f0449046626a8967015a2bac59184430232089217fc327049d0bde9a480d285eb) (ReplayFast.packedGroup 6 0x2adc60e891b07b50f4e35a85070de215bc2f342f5870202cc41982110cca042617a8aaf0f960424528436995da4c0217ac36907a602cc41991eb015a014411582f487a72bb405988330cca0f4c52f844b0f950f4e1b4860715da19e4059883323d6199463a822b0f9620c497f84991bf6338a1b4c37707a5084620686f106ee084435a83ed12fe0e041b4443182324002206c0b31066084420686b901a61b8c73986031c5a29fa206c211016620cc33287cb0d620b221f6c0d3042210d411242f585ea10321e1c6650f9610345574211823208421a5c71718ea3b9a108c3810d12252457680b3257a20cc1c480ad05221a3433284370c12044c22184830bca47c43e586f1222e1a342f28c1d088211fc1a583c308a615142d5903322463fe485b8ecb225a016c0de80e30bde0ed422e8211086242743c3825b059a0fb2229c6ed070e188a221c6650c6620a221bc38115da02cc4198665086e218c3e544378c162544217c5051d7910063588b948793268c78589aa80d3327c0348f011e2909363468051049a3a82022c04509b64bfa1d1c1b5234e06e21cfc2b502290c964e780d320022f1a17aca5118ea3da204bc097134e17fc4c640978626025c94585ff1309025e08c8097131e34ac4ca42e58bfe2752133c0950bc9095e33f88248477057c4ae4233815a1032114c5d51b21080e11982e483b302b42e58c208397100400d41c3893e24f20d0c6b524f9025e4cb900114f90256345866f0ac2025c35b83170cc6013414880950396181c2b08589012e01341488443012b025c1b5866f0d1a068430381c3070202520e1c0b3106647ac0698561070a08ac19381171d6e06862b083850456013406980ad081a0a44910404d812e1adc33785610d160c5c33181a1009a238c0d1c1c3172d028e08b8e30809b01340698561086a0e12026c097070210dc04b86b70cde158434583170cc606841c286070099025687181910df50136284849f0d6e1a2c7c8804d0476095c04a89e9014506860d181d90a0a044c34580970ac22dcc0d0836103f6157491941a181a6044c0d080ad0406044c53f4203a00226620ecc1130d16025c35b866f0ac20c5c33181cb84ce01420d1c11301a602b40d18051045610ba0d1c097022610dc06980b3107602b41c0868d1a9e08ac206920b25fe0114767820282271a2c2b0809711c6068421b80d30226068c1bf837d0af5070e11b822883471a3427a86090d6e02741ff80b30702068c29286090d6e02741ff866f062e198c24b8343016620c43f288330fda02b433c81d917ea072c26391031f0a13ec07f81c306764adc4d787452362492444941cb8a22072a0ecc09d015a076428b81cb839627320ecc679251e02ca0d1c5250d1a13d438a81d91f0a3acc48841138226025c1c080d300a24bb404b843706be068405681a306ae40ac24541a397e231c45c690011fc9044e3458561012e0c5c33786b7085a014411b84370c12198c1af81a1016620cc3ed868d06d60e041ad88b70226313476f82f5018a345c28f82c7034633ac37d801b064a0cac8a48baf0a960f245eb432582060e8a17ac35f06fa0dac471839f1585068621b82f4812f025c303856101a602cc41991eb03423bb463a41a1812e0c9404e8a5f08a6034c34681a088a7034c1928097013a02b4206844f94be112e2ff8b28812f034c059883323d6025c028822b18ea2c3a04bc0d3016620cc8f58051045631d404b84370fb62c5c28d801a864b025c06980b3106647ac192805104560c4202bc50500ae047a192c6070ac23bb404b80d3016620cc8f5831198ea172204bc0d30ac202cc41991eb070a08ac04b8311064e045c75b80b3106647ac1158c75015a3da4206431181a602cc41991eb0ac20e141158c75064a19bc3458237172e0c44360928d0cc50c9605689651c2a239446c81191ae10c462b08385046e08ac06980b3106647ac5cb83110d56015c059883323d631d477381e5815a079204bc0970ac20e1406980b3106647ac1158c7511d60b52188c5610cde1a2c1888662812f0c944b2843701a6142c059883323d615841c2822b064a48144d6831125f600b4455850b0c0e48147c880970ac229b433792630cb222948bf846f1c62124a192c11901a602cc41991eb0ac20e141158c751ed236ba188c66106220c92221c6b7062e099c79a44378bae158498a80d30ac20e149408435845602b4217d221081910b611c925500a106c626c81b10c7910a61008365041606cc3c6855c881b0794317863b25490ffe3378fa480f301e43e843ed80f21ce21f3c0790e850f9603c870487bf01e490b43dba1e2351c87c43958bbe0a1c2f0434b81ea123c28f8d4e85cb180c2bb40bf8db602fa0bac0bf17c62fd457086ef00820fdc6d6913b067e22045dc8bdd023a16fc5f48ed107ba0ddc0ba8381163e250c08d89cb013a25dc5c94175967a0c1c70e90bc817f02fc89d8bdc817f010405f85d1000d02fe5fa8ae1017e2ee402084d9079a15ac0d8857d0c7a2a2c16d8b91139605d400341b1879a18dc35c8574820f387459e40bf92da2fd2020cbf5017e2fcc020801a817f0ddc35a838105ca2b8458f801b069619e437881b1020e2f8c05f8ae0820f01441158c750f3620f408341b18cf225045c982db0c0a0144545822b13e607ac05681b086972c7c5708bdd0696))))) (q (q (q (ReplayFast.packedGroup 6 0x192432286c50cda19c409a8413028216d4010814f027a05746d8413d802601e41fb80ab026a104c0a08021029e192432285bf0b6a032c36786c50cda19c409e8c6302bb050c2a98f9482870bb40ed829710e104f6009807907ee02ac09a84130282008409e86490c8a16fc2da80cb0cde03941378e950e421e3c43d814310be002436886cd058e363466380ef040e12f46c7414385220b3c17d40218b1a002461c8ca51956328401b80208283002433785af268a32e411e8c39194a32ac169829119b104d62df86490c8a0cac2dc413381fe02aa088c593184103fe33783c2815701e400986cf0da21b1436680ab082a31a407f827d001236dc09e8ce50cde4d146b9814f1046347a07fc0790156004c20a84131bf2045c1968ce502c612f43988e00815701e41fb80130d9e1b4436286cd015603fc212815704fa04440a58ce4822304d40ae8d1e81ff01e4337866d083a177c07f81330cde08f4832801300121b44366811102c6050c10b85cd05c6157c4b084c30281050e099816301f2192432285bd08de050a0a0c4bf1bed044633788a7047a419400486cf0c92191436886c50ce21b3408840ff8cda19bc00985df047a229c83280090d9e192432286d10d8a19c436680ff02234d14426886f029e16f41de821922e611bc0778491040e381207fc66d002601e420e8671065a337466b816313c615147ca40ab80f2004c62d8c69083a318c25f832d187901e600d9327034a19bc235802b2349004e6de80090cde1924322866d0ce200ac6cd8c53002637442f385df082a10741fb858d1b82372403c800d0b7a098c450845d1b8a370c2418f5c80f300246cd80e513363d3c6ea402184c60b444548e86802700246cd826f000d003e51583cf144100260b480ab0cde19b42f3800900260eac0884009801202ac00d866f0cda003c2f1802118d203cc03b8ddd00320fc46f583f91bf2057c6e8400f85ba0024055866f0cda422c0078ba918d1003e07993348013066c05580fb08d6123c055819b264e11ac99e80fb002619243228009061232f400740098cde066c0558d1500564c9c3368c470ce2006c1e983c709ea2ea46a486cf0d9a20340048d93041e153c68f80e30a7e38040e08df308be0e541d78019005211ac07d805500261b443628c61026209f403c814113fd01e66c98671012e37440a58ce501fe0f9403c884f059a1894704419b8156006c993806580ca0c0c0cd43d38816101c6ee43c79bb610246fc4395806e00d469b41a5834a0c0e18183c718b50c0e1fd840318ad0b76055932682d302ac337866d175102ae05580138026021c011808316ee402a055c2dd067605a41bb8335199e02ac33783950b4e370425f84c31b921b746e642e18cda065a0b4c0ab0842347417080ab0cde1924322866d01f61074682873b02d10b8619d82dd85c20b7469142e19a460b843228649015619bc3368d04815703ec05543018d9e1b4436286cd18d2347c6498dd1105e055c0c7827c830b16e42e040ab81560eac0c2866f0cda1704845846f015605041fb86cf0da21b1436680ad1ba210340af815d0601050619d830302810eae19d8dd0830b0fdc36786d10d8a1b340c28119015a37446fc815d08320c060ab814b1a3e31a41d5827c830b10b4180866f0c8a19b41f4818507a50c0621680fb07da0c0446543ed8cde1924322866d197a20ac18483ed001e1702216c0fb0157345c41a80aa87a717041e9440d823202b46fc4221844204520a0c66f0cda08f40a043ed8cde19b42e343d38cda18845ad8e08878719b42e043a384620432192cc130c22306a0e8c4eb03a1037608b80dc84af045c27c419989aa0662119c5150a690136216866f012e1a241c2804d046e17940be9231111d04e62f2813881a30c1c8234097815a02cc41991eb0fb6025c12b80d104662bf417ac11b0cbe184a119c0970166357c41940d18212025c06886af046614dc57e40d181a2042404b856b01660e8c419425781a2042404b856b016620cc1d186af0466289c57e4097815a0bd404b82570862034a12bc0b3107a1ec406883771672025c8ef8bc0812f042406989c3021202cc41991eb015a0f0c332825707020c9404b87ca84af0424059883110660f0c1c091eb07a608ac12685551352095c4e843d398ea26a21e1c095078508ce35c86af04662bf21e1c109016620cc8f583c307020c921e1c0d1021202cc41982f507471a3433287cb0bf61f2412743258d6618ec3578aaf1dae0c8a17ac0d1015a0424572832482130bd4084809d00a208ac0bbc0b3106647ac056838102ed0bd61bb80d102120e0434682f50786093c0568bc716822c9c1d18bfa87870bd4056868d15da23f41278ed50bf62f3c6028b290747136c0fb42f5816620cc056866510c609843e584c90d661abc44f83cf1619098649687ca8213199406880b3106603ac08442118ab6095a0e7cf73000d05de1a583c281a3084417a8367205a0344283843e81a3084417a8367205a04641c480ad0d6a141c378856f0d1a1a2406881fb0746179c1e9892b02ee0e1c3bb8ab7117e2ff418b815702a6378a0bbc3890702073c13080d70a4205da1e9c367205a141c0fd86b50de215bc06886891bf2055c0af8bfd18d2377455b83fd183a37aa1d1c367205a0fdc34483d307021bc428381fb07120fdc1b381cf0746) (ReplayFast.packedGroup 6 0x2b54291895b05960b0c241855305ce00d41df40a58112000c00984211bf1022603280430b7e0294044832b00f10226052806f00ca010c009814715aa02246ec84bf19a50296001841700250226337866d0ce2129c2b88bc880f335b46fc86490c8a19b46f285b9022101b6009815f00d901be001801308420194021801300121b3c33786d10d8a19b43668153193a329413e826b148215c465540038026002436886cd00de38fc001406f977a004a001c0131236004c021815302be01bc00d80650d9e1b443368671037201e400180891a0e31dc6a1818f13890226032866f0cda148a001c009193a329414e800280f3006c33686711502173c2678cb080df010c0ac801280cb010c009815900ca11ec338809700121b44037816b00f24daa037c06500de004c03a820680df01942878671012e183c337801b09ae01bc1d484c480df006c26b804300260024337866d02be36c46fc85e312362ef42c685a3191e350c0708d6c80db054c658406580260194210841f082e02b47008df9097637aa032c0650086004c36786c502be154a032c01300ab03d459d4043802619bc32486450cda010c21084171ba206140098043084237446de841f1b9200246cd87a71a6609ac03240438cde19b448740298cda19bc8254021849e0d3400340138012004c01480210086313c6318c45015609ac02a4043804200a40098009008636c46968da104da01962b880558cde19b433889f0808700a413782e0806b11b40c981f309210086014866f0cda2ea4014801300121b443668413004200d4036806508de010c2c6805505960b0c07780a50c2e01bc2778088815731142b88c56814b193436883831ac50156209803500aa245c337866d06d60182044c66d179901be0048c651bce36cc4238dee80ab104c01a806505d611bc312806508de01b420980290196004c004866f0cda19c404b890700c2148c1c6837b1a5a311469d8d071a52351406d80ef059e015413781c108c60f7c0048189190231dc1498c7c80cb104c01485bf0cde1924322866d00c901b620980290b7e19bc32486450cda09ec032c5b30b81010e07f8028806b00a42df866f0c9219143368184805301941fb8029083a31a400980091b6e352413480e5082637ac01a853f04f6031c70482d91ae60ba42af82f101de0c0414e8c92806b104c20e8deb1c02130c672814b1ba100a603280130c8a1b14336802908de11b424086ed006a04641a7895b1a8900d6014846d0c8a0194240846b08de1b14376866d17e219bc23e88630026350c01a8dfd1bee0ab45ad8a5b18de3e02014c065002619bc33680291bf2350c20a80350bbd00a6055806507ee004c004802900860084036808901b2029438c806f1a5a3a1c692406f87ee00240608d5504be01ba052c0090f7a275c05280b904d2039406093530e4209446a840a5801234b46928d2904c6151a044c3f702661c643de89d7014a0fdc0048089017336946aa8da10762097c05c408987ee09a49a981351aba0ec499084bb07c6359c6b784650112050c6ba406d8026019405580290086008403680870656036468980e31b8236f438484bb08ca37340a18dd48267002463c8d0f0182341a06cc0f9112901b617483f700121b4436682c300da1c6409983f718f20024367866f0cda1b340608d0f039a148c1108060818309a447c406d80121b4436682c305d20fdc3de80a500da35fc6c084bb07624c846c783e31b0e076c2328089052e21c46ca40a587ee34ec69b83b1264212ec1f18d3f1a8a119404481431a9901b6004806d1b4a12fc19a8cca80db0fdc337866d04d20394167829300da1c843c782f9071a0182021c029015601941fb8013001210546db8d49004209a4072806d0e321c6c4eb929726a635cc0528d93018228f40218e090be237ca052c2e91a9200246db86d10d9a087c05280f901de347c1658c931d8e1d040c58d00814b021c1788d530127380425e8ce48087002420a8db714ba25642208093192500a6055806507ee004c00486cf0da21b14366858d008610549648db71a92008413480e500da1c6c38f87b70ece1fdc1fa8df300320ebc014827d094e0f442208445192603bc0528da9127621941614029805237cc3388ee5030e14cc6498a25033e347c68085c3037a380450981db1a4d010e03284250b1a010a055c66d0cde31a4573806518d2105462d8013188a318c0048c4f0cde1924322866d0156312468282ed01b2097415740d987ee4c8425d895b18be319424481db11d902ae1958c5280cb19bc33680650bce31a40558df880cb006c00980090d9e19bc33686710d9a050402a85e71b6e352413480e500ca377437f87611cd63af4733858d08d600246db87190e36275c94b9353012635cc64982e90b5e03bc96b8e0901b237cc16981bb14c90506337866d0bce31a209ec41d264d04d60048da526a63582099c0091c9634b2037c3f700dd00d61fb858d001237e46318db11bca00d413480e51bb601b41d887190f7a275c1f184651bfa168c6b680b9841a02e2055c3d3003501e6368864d23920024436866d0d9a10bc81682251109010e337866d0bbd00861ca8c5700863112009c0130656004c1968021022e02ac06585bf00f2192432281330b7216d42098b6a804302ac337866d0b8202ac06585bf00f20fdc00980090d9e)) (q (ReplayFast.packedGroup 6 0x188429280090d62198432e9311054e47f41158089001a18846188e75064e2b743c8800122862ffc04882631fc613dc861408980a6204c4fb8add15f9021603a84e909ce14243058f910132022c75e8f130962198418e929d00de045c23e8483078a2f6403cc0090d623e2c4b783c9105221245a691cb0eba3a7c177407589d214242738f130962198418e8117001202b4059883323d6120c66182ee80df13040904065901a11ac9544041a5fe1f2a00fc0030a0e080437c83630c1601b418280a10e2628543c68241025d0026020800900de2604004804100ea01bc04283650dee0224124836b067a0dd400f80651725007e1b286f70492007c51b80cd00f101965ee8075003601946038bb8811302242c6804100ea01bc2f091568113010403791570b7e0dac0448bed17c62b8458f8e27000d022602085d517d102168f3828f1912482203cc0ed0a8101be0378b3c80eb01bc0208287167901be570804100de01d41ec85bf000e2c945f64075808244ec19f806f003601d40018041017e01e45ee8bf50d5a15ac00485250552373c269910309d61a6c5dc820303622a2c18282da80f314947114075808244ec5ee80bf17ea16fc0e88bb9079a2eca039cebb000d01be020913b17c601040378b55003501be004806f151602745c980730bfa2fb2039c04117ba05d433582b280df01bc148838d0012041c003822d152a03ac58f406fa2760102032c1750081013617983ee80832fb4020806517e602cc41891431f3602545f4404180ca2fcc004807300de0d9c3048e4305222fd402086b502120fdc093804c80cb01945f980730012046436d8041016620cc40c8807015a2fb45f185fb18120c342ac8d41172501965f98bf517e201945f6407395c22a2c0048073045a0212039cbf317da02cc4189143106647ac63a8b1f00e62fa47cd8ada80e72fcc056809504fd01be5f9806f016620cc40380ad00e60454115927317d901ce03a8bf300de02cc4198819100e02b4004807317d901be5f1806f00eb2fcc1bb8bf50cca02b4906883300ea0d0c1b4407586d62c7a037cbf306ee2fd40568bed241a20c48a18f9b17d2000c304800917e60274028822b15c20ddc5fa80ad18562c7c35b820b008f44ac245402381ba07ba004c02317e644ec0044029879a006a011c9cb00462ee46c28ae08047002402380b31066008c112822b00522b1c3008daa8053028c2dd40238012008c27289410c39008e03780470632008c2b5800909ca00a4164406f963e011c059883315c247ac1458c74808f2b840048be3008e01bc4b2810a80df011c0048225047208dc4a08b8e808f011c112822b016620cc95e91eb064218ec3328a8b02ca2e4a023c0090d1a0954241826680531874013801709ce0c7414283b7116e0ac2004c00900522f7459e8ae113962c7c0238bf30e4e02ca005c0ad04e23e8c005404780122cf44e581e11c7205d2014cbdd00522fd40048b3d1396078471c402980521b6c0ba8bf280530e045fa800913962f74059883b0ffe2cf40f08d9e8013011c5ee806f005200245f980b310662b8c1b4406f80ea1be4570802900122fcc1bb8bf50d6e0d744bf806e80eb2b840048bf306ee2fd433a822504560dac0ea406f95162f145f1406d800605ca014c36b011201e403a806f00da143c6368028811301e40048bf3016620cc58f8bed0bf6320a03cc00901a62fca03ac00917e601bc02b822504560ddc5fa8675015a09ca037c04717b901b65f6800917e60ddc5fa80b31062450c356867b17d20254032c28917c5011e2988377055200245f980ad06ee2fd426a911880873914112402980122fcc0568b1906260dca004cae106d644ec5ee8009163e250c08d89ca8027192c951400993be2ee2001c0430052002400180130cde19b42108417211617046f584bf19c9010e01480130842000c01480130cde1924322866d028e37448be85c0805319bc33693271752004c00d80090d9e19bc33686710d9a37741fc84d71bd60f2c48d880c801319bc33680090bce002401480130846051c6e44009805200240238db11bf2010c01480471bf2000c009866f0c92191433687a7115d011e0a48012805319bc3368029008e01945d48df880cb4c9c023c013084200a43368df90cde170400180091b6237e400986490c8a16d43d380439a8609ac0034029827a00a4001908b002619bc336815f0b82374201ac0f50a7e0712014c0290026191432684190162057c0aa8035058a0ce201ac0290006004c32285b70f4e246c032402980521b1400986cf02be056466e8df70aa6316426189608053000c02180130cde19b4014841f082e00d46fc40298052010e00980f508420bf400980090d9e19bc36886cd123601dc165804700ca057c0ac806d1a86323c0218d1a80cb1b3400486d10596004c367866f0d8a37246998379190a056c68980438372085201ad08b0b81000e0098003084200d403780130086057c0a380931bf100d60098043006a000c037815902be1b1436785530f4e019433686710b7e105c7ca807880df004c36686d1006a19bc11e80490ee200241de80e920ca081a01ac0430026057c037800300ca004c337866d0ce202240528035083635246ee84a714a62b6201ac06f014a019449a81170006010c00980090d9e19bc36886c50cda1b340ac814700ea) (q (ReplayFast.packedGroup 6 0x64415c40a5a2c20442050c0b3106647ac04b80a101360144115838106960222050c0a106ee00145a080a5012e04640598833094a02b4002866515e6040c593826103ee218a052c005139e0464059883b0ffe274c05240b98a220022052c377000a2d02050c3770d1a018405992bd0cca027c9108138813f026c04b400b98ea08ac005409b80021a3404a80938bca0952005c00b00a100160bd80f3000a2c3c1c0800501261ab47e24093800a15ac43188fc811302cc95e86650271001600280970172006c06980b310661f6c8f580ad0ad61994049809b011217ec0648cf88137025c05992bd0cca137455188290bf62f3a049c005013502268bc8aa30f95001604480f106be1adc05c860b000a029405080f6800b03c406980b310660224002816722e608ac14182570b750016284808901e20d7c47180d3016620cc3058005045616ec08b8c8b24c63e44250809f04350016044860b01e21adc1af831711c602e4056856b0d1a0b2c3cf809f050a05f400291d702aa243400d809302ae042207bc60b062e0d7c35b80a5055603da052c90908d23ee40528f4882134cf42ee83da81ef423c1ad837f189a498a078c0f101e7034c059883323d602241d18c7481e3034c078823115da0c2c50140f1815a02cc419880724e62ca206fc91b0dae049409780f31ddd00162848ebd000902e605c800101a602cc41987db23d6201c0568089021a08c493989d501930bd45e740b98002026e04b80890c161a3428683670142026c71981b703f2487c084409b81a602cc14d8832813305e409d9172811f4194064408985ee02cc4198807015a08bc9398aa0810319943e58ce1156900ee9ac89a2801f1af43a38365007607e404080a10cae1afc32c839912360a1c8bd8589067634d40078dbe81031b0435f86b7025e1e340da403b8d820d940fc803b0d7a1d1a01dc2b5048e06d200ec2010df2141c1b2828d03221f7c040801f003a03dc08a84ff06ea0e7c15b80b8803b02043ef86f9051a0804283853105220d940c3838d1752179c80f8ddf003a02643b2876325724a5c044921d1e5a037c047803b0062417c10e8eb88113377c48d808905763ae482f8e6721a102063ef85070c12047c04e80c70102026c19d80f0801f08ac08a8c19238a08c40074105899e0412011cc330456008a090c66b1085040e0a58103178e1adc1af812d0c1627f4090801b016e2fec2698af30cd6053c1b586ef18363e040ae800917f612745688159086505760ee935d1c2505665fd85eb1215053e60c80b300123acc1c08c1a825b048400d80b715e6218c5fd866b0f12002205bc121016e04b427186f5231d02de1af86b7029e182c05b80e31832306c0a0c1410165053e34580091742048418b86b70856043c89d84e5183202b408c85e72259048600088631742053c5ec8c19015a02cc41987ed0242140c0ac8c1b206a00220acc8e3087d053e0008863182204b41c08af318360c9433581ff22762fea096cc11183202cc418914307023e6c60d41218d5e3a245fd4103829604b4081853916aa2f54056809717ae300c4134103829604b400d810302422f2c2ad913b17aa025c60188148243044c0908bd48207052c0968609062e1adc0a7810304523cd2081c3810c42300c34283170d6e0cfc7df810321f5053e5e08bd50166044c04b883117ae300c8a1933f001104b6357812d02b20dac11c8147029e238c5c78381028e053c86a88e3172e0574893857f03a1057615485250c42006c003860906be1adc12785e503b21bec5a8913313fa427c5ad8955081e43f20acc147029e04b411588e3172e18243578001095227cc1278381125e13a45df91f3022e204c2fe9299175e06645cc412d86d618248a288e3028e053c5cb835f000e43540ac82cb025a0574497891a82bb1f3c49785e4825b0c5c35b86850952006c081891b19ea1f3c34f812c82b318240ac82831a4505661af837d0e6d053e304835f062e053a0a5c35f062e304c5e78609028e052c0a7c237050a4b141b582528297238c5cb8159034e00040a58117184e093c1dd814e82b318241af86b702b212a44c9848a82b3238c613824f00a202cc08c822b047220cc41d87ed0ffe053c08b815913aa2e3c60282a1001105665cb8710829f3964059414b89d6475a0a3c8e3062e1adc0d18f34828708ac0f341419d66002209ec60b0a0a026209cc213001104d687790eb09ee3f9a099c263000d04b619488d7068a33b42d683f9057d04963698fc28243182474e407f98ea49ac115807e8237000409c4003800610a2088c0030341043e0018ac48213000c7de410780060f02081c003088d03fe001892a81d3000c10540e3800635ea070c0030aa10376001892481b3000c6fa40cd80063302063c0030dd503060018304817f000c08740b980062b4a058c003197d02ae00190e2814b000c08140998006464a049c0031e6d02260018cea810b000c8b7407980061b6203ac0030cc500062748f13025a4a740378001047a121423e86151f7206a46d6806106760dac4ee83c5073a032c034888d114622c459288ac8003021403a84e909ce14243058f910132022c75e861d253a3c4c09284b10cc20c740c1806f025a045c23e848308a20fd4000807906760ddc5f5400189d20a1c6d681d10d9616fc679800106b2094a000c33f195e) (ReplayFast.packedGroup 6 0xc0ca80588007045c283921d04020d94864801d036603bc0e9803d0d7e483c8fc8015014e15ec24182df1236000c543403d822e1be4100850706ca487401e833d011a045c29f921d01de1be428382011db643241e2403d875a01e407682bb007901f6409807c82fb44d4055417b829e08c4127417382e6001a04cc51d0a220262035c3f700d505e61fb83e28037104400d417787fa006a0bac403003505ce2e5801a82e30fec00d416b8812006a0b4c4050035059e1ee801a82cb134c00d41638bb20b5a0afc4e5053d04ae360812a80ab108402a415d973a06720acc6db192d02ee335814a812700040494005800a078405d400583c2006c2e880051b11055e807869f2045038e0b8801a811f34241a94087810e09d4047403b8c16038a002c0050075053e0028c1880fb001403e408d800a02320a5c005074100fe002803e80b3001402c4141800a308209dc005156504e60028844826f001471a412f800a4aaa096c005174504960028bde823f0014599411b800a33fa08cc00516b5045600287b4822700149574111800a25ba086c00523190426002892681ef001446940f3800a25d2078c00512f9039e0028b4c81a7001453b40c9800a2b3a063c005175902ee0028988816f00144ec40b3800a309a056c005155502ae0028c0a813f0014616409b800a2ec204cc005181d025e0028b10812b0014597408f800a281a044c0051441021e00289ec810700145ea4081800a01d402b896e80eb001494c4071800a183493f8c1880c700141cb4051800a2a9a022c6072289010e1ab8f6080831e9c11d402d864a3042012c6b7062e01d2009c0010bca29b2005c505018d001600980950012004c0028043031a08ac038868d023602cc41991eb257a19941a58212800b01c400281190015001600280b31066023c59086650082004c3e58b8d174e034c8f58b17126231d41158095000a00b4009400b800e023c0098005016620cc00580d3015a400459091eb004a181c4d48c751ee608ac4cc8363174e372c04a802d849a236c013c33b026e077a012c6651fca1f2a005c11900e2023c590800b016620cc8f580130cca0094004808f1642009c059883b0ffe20cc0098665008201144d6849b0cea0e142aa82330e922bac1898b228017023c01380b31066001400980ad001201c4016800b022e018c1158051070a4bec4df88da805b2fc4059883323d600b2038c36b0009018e06980b3106647ac15c8c751ca22cc2022d20b0f9500b63328025813a014411580f080172c84056866500823b241d38080800b023c18d802d016620cc8f5868d011e009c009824f008a2d1c00285fd160e2cdc005809d004a2ce2022c02d016620cc8f580270026023c0028045013a0144115834a808b023c0098027005a0014346824f016620f43d8883325ca47ac01280991c9a023c0098027005a001404f4025811e004c013802d000a1a3412784a50106018c76c8fdf16450016346824f0df602cc4189143000a025c08184a5004a01c402280839ec6276a022c0b31062450c05680451d060aa41b740459fe601144e840718bfa03642078baf173201168de8008804b30a40128850805b1a340138007005a01c41278a670106011497f8ff1010e113c07582e51331021e059883d0f6202b4977896b0c5a17b4550408380e202249104071815a3384016c0b3106647ac04780070cca482c05d87ca804f02ac24180ab0026010c97d804301360504009808f015a1a3404a85e5004e00b404380832122432483780711175009e04d80130156181c34680950bca4624659808f0232010c0a0920b015a009c0f18204805b1a34056808f0026050404d80950166093c05585e5196620f43d8883323d6181c282933d0c42010c9a0802d0456085c193811700060c1c0d690d920f2439c2ca838f1689010e04d80ab00261a3405b804300023adc4b28095009e26b42f287c2816f023c0a080b6817718ec3578aa5251630d204dc0ab0282004c047809d013602de08c868d17ae276c7f8824e8157004c028822b0282023c3468baf049e40145f881e48143254c7c840998132034a031c0ad241a20cc97291eb256a0c4c03189d4813f3b9c04d8b16813326a400589c2812f051c08940898136004e009808f01664af40028a6b0cca02241988828811302b45f28ce0802702640028c130112025c0098005016e00143714013800a2c9c0448097013e0014056920d106647ac3468665139e093c050935f256a49ac37c8ba1178e045c009409f815a48341b1809f0143001434689cf049e1c9c5a04097812e001404780ad241a20ec3ff81191f0214d2044c08906d602840448099015a00140698b27241a20cc97291eb185601fc71440a1800e022404c80ab015a483441991eb000a03ac05040ab815a483441991eb000a00741b580a1813e2bcc7b98a988133023c0028c1a81131a34030808f011200241b3860b1c8602cc41992e523d600143468af300fe027c05581030df6039c0fd84dd0e26006c0d580988113218c044409f800a2c9a031c063068d025e0028bfa811f025c050800517f6025c346837700c2023c05988330de20e241c0809f0192035c2378521017503262438ade813f0014332886304c1025e04b80c9008608ac04f817681e30d2c3e540c98142025c1c0818d0456025c059883323d6)))) (q (q (ReplayFast.packedGroup 6 0xa8a038c00b0166050402c8001025e0a746a58b8280c702cc0058001025e17d440f87851e0e0a9478e825d032d00fe01f8f071e660a4c78e8cbd105614bc79e84bb09d23cea01fc299052a418c8288cbd105613a483384bb0a5e41a2019c00b00b2000409780230026050405986210232156c7038033007e161c2c5906b0cba049c36984b70152314402882991e7d00ce0058001240a018c873882b061e10e401980c680c7002c0008063087201c4402803280e3002c00080c680c7002c00080d7018a035469890b9100a23b40198f3f052a034a02cc0130046179402c86210232018c706858680c705040b985e502ce44a202cc14102e61794011920507e200f4245800702ce000c7be90f91876054c13b8264807b095400540138046002c06186f30c0e004c2848001048a197432880a51ee9008e2e0824f029e001c59280b2803f138432c812b10c2053412c400b8046002c1bb809e8017007c026800b0156020c33480630d5a21243f080591be1007e12780950106007c05b86b300c6233200fc0950d6600f4041866900c61aec3cd87a5003e01fc127401f803e053c04a8063049e04e4619401f80c6020c334803d012a0274359824f0d761e6c07f400b807a007c011824f0106181c0058095000649ac3cc87e10932041200fc03d049e141401186f90106053c00f80b700e2025406681390166203c241802880e3053c1278499000649ac3cc87e1090600a4256401f849e1be4001801f00e2014404a80b304ea088a01ec007007a008c041866900c6030c04f86ad0d761e6c039801d01fa02aa039c24f0106008c05b92b506d6025201ec24f010619a403180c3013e1ab435d879b004601441168f73064e025402c800301d5008e127803d0046018c09b8f0b012a0e04033403d80c6008c04180b7049e02cc357805100f63d7a011c06301ce00f404f80c3049e013404a8023049e018c619824f00f6014201ec24f01ce1ab4041866900c6013404a8073018e210c4248f0b18661f84115803d01e501ce04a83e100e60142031c06300e9015e05580e700ae046c71c4063810202cc2ff85f90106014403180ab016e057404a810d06d6039c12780591be2050c104415d80c60204055808302ba093a040c0b30bfe01440318081016e01b404a8009010607d4127406d80ce1bc4036415d826e250a07fc1cf00a103ce0418f95038e492c0a782351fd602cc1088140818700240798531049e030c03a86b30cd6210c8e880c702fa10ac05940f3849e19ac06186b300ea466c0798051049e073c06140f38156002424e86f10186093c189866b018e1acc35a80f303d602cc0a7842b0ab203fc93587970f2220748e8870d0be63f343398aca81ff02ac079803d018d03ce0558009093a030c127866b01e601d405b816f1e16045c02c84e52546140c32989330a1e1002061c381012902f606280c3017a0d9407f87ea828f173410b8c00827b43dc7f484f721e503b619f80ed1d5a04f487c817721e104f644086c90d8e44ec03240ed91021b24363913b067e03b40328ea502d643a2032c065091503b619f817102ea3a8a033c067010b0444042814e80cf093c03380ed013d019e33580b3022a020c09e87cb10aa019c05b809f1ebe3e6c1158efb0281041608284aa827b039c033813700ea0d7c478837f06fa04f41c8857b023504f604f87ab0f5247ac8a182ff064608ac31a86e11df60462076c0670cd61ab41af86b7016603b43e5814710aa3e6c0a040ed816601d404b86fb1b4d022e4d68cf0807b00242208191022e031c04181fb0a0e02cc031842b01da0d8401e81b90fe2022c3eb844881db02cc0318083022e19a47d480951086031c0fd850723a2205c982816d138206bc0d980510daa42bc13a814f039220146fd403d86c202cc01e81b2812f15ac2528103016e039c33586af012a298c0af80750d75022604480c9012e05ec619404d86d6039c076804d049d0496335824e808b4814022404d80121ac4031804d000d03fe0f881fc81db0144033c3810166019c0a785fb010b00243338f9f013d019e004824f0cd602cc357809d00c6031c21588490fe63e84033809e80fb2a5c04f4067801202cc03e8609049e018c1b080ff00cd01f604e80c680cf10ac357894b02f9015e04a80e707c2093a01ec16d007900ee6198094804f04bc03e40118076004402b80270ca24c5202bc6b50311009e0c3818509120044092803b0c12062c11c8c25003a015c033800915e20d8c001808506ee1884013818303a604f2013c02707fd019e18f82808023061c01d8057087600740c58707030a0d8c210815d00ce00ec3048363002209e40c2841d0842062c0048187003a03b4437833b1701062e0c2848900761824004818700ae0d8c00e8dcb173a0db434e80ec831304648c14187890206160a085e502e60492076c03b00ae0ddc00186210166046421d80ed1f05060e01d801d00ae0ddc3108003030204f608c843b1e9a3e1c27b8f82824b0ddc01d80570c12007400181190c42382c13c80091f1202cc772843d226203b621580c68077060c2ef85c101da0d8c09e803b0232188470540ed8b8205040a78003024a03b20c1c14f025a001c0a08003066e093a076c55701d9017e199805e81db0144546824e8147000c2fc800b011b02dc1a48094807b4c1400440038146) (q (ReplayFast.packedGroup 6 0x2b61998165178102ae03780508087181c2f0400381da000a007c00f008502a60078ef6814f003c0d640a5801e384a051c00f1a2d02865c88002813f23bc001409d801e20d204dc00f1fb5026665d8002812f04740014095801e390a049c00f1f31023e7688002811b0f64001408b801e2322044ccaf0005021e0078afe810b003c7ad40839fea000a040d127000501fe635800280fb003c691407b98ce000a03ac4f3000501ce278800280e31bbc001406f8d0a000a036c6830005019e007838a80c7175400140618bb2000a02cc00f060d015e2ed800280a31a9c001404d8d4a000a025c69b0005011e19f80028027004c4e140458162283201fc22f176d00f600186ef0d0637fc0b186ed07d60e6a01dc0030996038c2df869f02ae398c0bb900c8067003c0d680d0804f13ac0014013800e000c009913b1781004e0098003067e009c5eb8c6b0172003c0b28b3903c24a7c3fd87fd100647ac3f388090f622cb41c98a7f000616fc56b8bcf164a2f1c08185d506223efc5e5825d0b35009e0078165167207846f6401380062d541ec8ad7178e16fc009400f80060d04001828706d6003a009cb25179d003e00191e70026056c00191e70026153c07c800f18aa124c577846b08d2009a009c003032a000c245800f0dee004c07a849301ae00ec1d6803322ad00ee1b18fae8067000c62180f5092611a4245870b08ea14f418a860b01bd004e001848b002614f477583630c1600ec1478dd28027000c0098e9306ee479c26586f703da08f4019802302a20ee44fa4033955a2fdc0324013806611ac7758db517ee2ab4009403380061a14001803b0066122c37b86a30bc2181c22c8b1508d203ec0f6804519a900ee577848b001e11340048bf70302092c005403395de122c007845508ae36e4077801322ea11ac013c18100160022011d05520a605dc736400f83f2003c011848b032a000a007c0030dee0d941d682df001e065406c882b061232f434780bd024647da007c0030dee003c0604023850e000a00dc01b1b461f1a010c0371db90076468800280274acc245400b801604d2008c003261a0472005ce1102ee04f2002d13b000700441278003000a007400580b30026027404b4013849e19ac0098008803b0074002800b0042259407b81090cd602cc00485fd1f3d0086010800500160b540084021800a00440058021173a2e5c001801d0db6019c12784e9096a002408b803c8043122c0018011003a1b6c0338056803b007401180210155008e002800b12ca030c0784021800a002c008809f0216030a00ec011000a008404e801c804314c4002801100160084013896524b62e5c8eb84cb0046109c7a98008804f030c04d402188820076061809e8023002408980108027030c04f80c7093a004a008c24f0022030c00e851d013d0076358812123a202cc7e680c680271474019401180220134009800b000a181c2848cf1008a0282009c00b01260012008c011013e030c12780950d620c4c002800b23aa293c6194011824a3e7a002c0850222053c002824f051600ea002c0c30022002c001806d000201340598111029e199c35787cb0ff602ac0b280030016030c000814f01ce001429d401180c2000e00580110006030c00e83710025007628480e10d0e1ad4067808b19e23adc022896501ba12bc03740138006030c005850901c227740598001047a00845d485e7208a021c05980030186002c28480e10042053c0008ba913ba08f42f390450276389c04a40038012004c0018027049e00741b5809f007b1474046402780a200f401386b10026000c1b5803f025e02ec064403f80260dac3588003049e19ac0a58013013e1474051403d8016064400940278c0a1ac4009836b000602ec127402380161424000860b1dfa3adc03281c31219004e1b580070026008c304811f0bf2093c33586bb0f3602547b980508047004c2fc824f004e00ea009c0090676004c011812d0132149404480b308562b2487f4033a2be02ca013c17b000d008e00980470021004e008800b0a1200040098cf100ca339c19d800b00020dd48b58009013243dc87781771d55007e75490ed02ee43d2009c00b00022ea42f3833b001202642929108802300f40118013003e00440138609028204640199231001602cc2ad800100ea04541eb867f0b7e165c01f88108067007c009800b0046004401381190c4200040a0867f0066002201fd121049d00f600986210046004c00f8011004e002c00081410232002403a80b3001619fc04c80330386109c03e403380ea018a013c5e5007a122a00fc0230016016400f85bf0196009c270891f13222bc424f86d5011e054c3d64027803e004c011800b023218840398226803f004c08c80130c4200cc02c800b0282004c33f8023003e009c01f8001123e012c6d4403f8016000409780710016000400c81c3014e031421d4027882a016200fc03300b2007c20a803e803f002c02c80010026008c11585810166045403980031322007c07486530cc200240638027021e2862039c141002648140058059000204bc33f80718012018e059843d013214948978e030dbe10ac04d403f801601640008013028202cc2ad803f015a034c1978008807f050400580b30ab60164000812f002619fc01f85f51036207c40487850b32018c038824f00f6) (ReplayFast.packedGroup 5 0x2bbc1a88066802b00dc0008075003201241a88aef000615fc00a80670083000401384a3010100de0008075005601bc832804100631784001402f9dc23f4444e402d806a0154041401f86a2122c0ad891b02aa007a010d0bd02ee42ea00fcf030169005e03a8000801f01cc000c099002e02240078001003e02ac02b8415084208f4003802120aa12fc25d8a3903ae4162010cb4b0765003e02c80018112005c02e86210042005c23e80010042028c04c806508d60082000c02108d6026404480010a4a442a000c06f005e005c02e867d23b62154044805100ae16fc04c801f001e00040ac802d133e300c1188243094e16ea007c099001e007a010c02105be01f2010c06f00a2005c02d84150062003401090bd02663a92010c031001a026400f801700ba01bc028805b082a00dc02684bb21ee442c75590ef21860ec460f80e50041016e00b806f08420142026c099011214aa01bc01700ba022464a40178132005a019c0b1026100c60198031013a028c6854031806e01bc02686cb0d8e014404c8031028d00de0378051013200da019c06f0132013402886c70d9600cc01bcffd00c2005a019c095058e027405181e8805f00cc0448099006e30342668bd7000200ba019c033006f026400f4033813202240b28c0c8063015c00b402f8112001c049848b0ba60174313805b006600dc00680ab082a10840578c230122165490c400f812602242d4802f001e307c1da8427097600c202dc057015500ce044823d02a200ca018c01700ba02242d485d32186189c8858031001a1644010910901ca10847554031a216430c0448ffd006e3f442a180a720b2267c0ac822d154100862c88595221205e421087c51d5643bc39182630041003e017805b002e0174044806500da16a42e9857921fe02344768db9183e0b4c06d80f501f23c9c755807b006201ac38c92bf07ce06fc1ea8fb5001e021419a90ad06861e4c006408d8c42442a03dc089202a4a0c808406d8b52430a032c02f0976007a01bcffd1fa201bc600804c805f005c85e808d011216a487b805d006e174c31390fb05a6307c2108c7b1d4a43a40728519005d0176030807a806f174c04486271d0643ea017c03707ce1c6403540178916017400f808918b2005c2948101097643ba00bc05d1dfa007c8748169005e33cc00b861d0159017602e801f267a02ca02ec01f00da013436386c900ca02ca00fc05d00da01ec02680610d8e1b249898065003d0176044805d0a4a440a02ec089055a0174044862080bb02dc87a805d066a130c7d940b7816e4414235841507e502de2df80aa816702cc752812921d102ce08081cb1d45))) (q (ReplayFast.packedGroup 4 0x1bc2348ec302c202c4005823d014221ba005c469000a3b0c0b081171b720004013800300e2025c1c08025058201a45f2858500be29fa004c003000201fc002802c800f11bc0414003801e001c0008075002e02a4004800100ea002c0018063002a396c00d85a70075005600a8009000201d4005800300c6009c00b8ea3002600a405240158012000403a800b0006018c01380170e5e01bc00d859f0b4e007c019804f0136008c00c8014803f000403a800b00060024031801b066a058200dc00100ea00360068263013633d40158d150041005e005800100ea000c025848b06a22bbc06c8066801700040058017003d002e000807500150046014801a8017002407a80a90002055401a8011005e009c0a480131236001c28f802900162d2c829402f9f02029480a4015802a008a012c06f1ac60d5419c400b9f5a3d9478f877b20190026004800b004a001c000807506a2000c2458043013633d412d85650b110096005800100ea00c200cc17704d242f200acea304d242ea005c001004e01bc0a481df00320c5c04083391b2e4352004c00100ea01bc00a8009029201dc0ef802f004a021a004c00100ea4cf40008075000600dc2bf804b0e5e01bc2458aef06a245ac7e880bf00320c5c93f80410e5e01bc083800902fe002a00cc00100ea) (q (ReplayFast.packedGroup 3 0xe240028009000e031453d809e800f000c0028adf22ea001a004c003000a002400e848b070e0e040008071012e002c09f8145066a003c115823d248202841d28015057a2e7c0018cf907020014000802700fe16fc2658017001a273c0088012802f000c67c807f0b7e2d0c0298982802b182c03886b5058e115403c400f80060024002801d00160cd411f400b800601c404b800509160e04005800f004600545f2808b007e00e200ac00300fe2bec002848b0002009c35a806f014202a40128161008a0b02007c00300e2025c35a823d17b6182c03c802508aa46ca005c00300fe2bec0388097000a122c00080270d6a) (ReplayFast.packedGroup 0 0x8e000403a80051dfa000c003808f00fe001401e40078006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36503 : (runProg 6 (evenMask 217) (s36503,get4 s36503 0) p36503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h56 h64 h76 h84 h90 h91 h95 h98 h104 h107 h109 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s36503 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,Z7416,(R u1 Z5 1)⟩,⟨Z800,(R Z5110 u84 84),Z800,Z800⟩,⟨Z1827,(R (R Z5844 u56 56) u120 120),Z1827,Z1827⟩,⟨(R u62 Z2789 62),Z6702,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4112 u56 56) u120 120),(R Z7593 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,Z5275,Z1049,Z1049⟩,⟨(R u104 Z2061 104),Z6058,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z3045 121),Z6811,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4482 u109 109),(R Z7757 u28 28),(R u1 Z392 1)⟩,⟨Z1210,(R (R Z5414 u90 90) u117 117),Z1210,Z1210⟩,⟨Z2321,Z6286,Z2321,Z2321⟩,⟨Z3319,(R Z6949 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4905 u84 84) u90 90),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u95 (R u91 Z1592 91) 95),(R Z5703 u117 117),(R u95 (R u91 Z1592 91) 95),(R u95 (R u91 Z1592 91) 95)⟩,⟨Z2599,Z6466,Z2599,Z2599⟩,⟨Z3525,Z7161,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,Z7468,(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z5146 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1863 104),(R (R Z5866 u56 56) u120 120),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2873 u117 117) u120 120),Z6725,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨Z293,(R Z4186 u84 84),Z7631,Z293⟩,⟨Z1095,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1095,Z1095⟩,⟨(R u121 Z2119 121),Z6118,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3118,Z6837,Z3118,Z3118⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4543 u56 56) u120 120),Z7827,(R Z462 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5565 u109 109),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2435,Z6344,Z2435,Z2435⟩,⟨Z3357,(R Z6994 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z686,(R (R (R Z4949 u56 56) u90 90) u120 120),Z686,Z686⟩,⟨(R u95 Z1642 95),(R (R Z5740 u56 56) u120 120),(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨Z2645,(R Z6502 u98 98),Z2645,Z2645⟩,⟨Z3593,Z7220,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R Z7502 u28 28),(R u1 Z44 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5181 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1924,Z5968,Z1924,Z1924⟩,⟨(R u57 Z2947 57),Z6752,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4275 u90 90),(R Z7693 u28 28),(R u71 Z320 71)⟩,⟨Z1123,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1123,Z1123⟩,⟨(R u43 Z2200 43),Z6178,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u126 Z3198 126),Z6867,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z4640 u56 56) u109 109) u120 120),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u76 Z1439 76),(R (R Z5640 u56 56) u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2487,Z6380,Z2487,Z2487⟩,⟨Z3417,(R Z7045 u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z714 7),Z5010,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R (R Z5771 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2668,(R Z6542 u28 28),Z2668,Z2668⟩,⟨Z3645,Z7274,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3931,Z7548,(R u71 (R u65 Z126 65) 71)⟩,⟨Z974,Z5233,Z974,Z974⟩,⟨(R u7 Z1993 7),Z6008,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z6787,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4399,Z7722,(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2279,Z6222,Z2279,Z2279⟩,⟨(R (R Z3233 u31 31) u64 64),Z6894,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4700 u56 56) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1536 126),Z5671,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2535 121),Z6422,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3469,Z7121,Z3469,Z3469⟩⟩,⟨⟨Z774,(R (R Z5065 u84 84) u109 109),Z774,Z774⟩,⟨(R u43 Z1782 43),(R (R Z5824 u109 109) u117 117),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6628 u98 98),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3713,Z7337,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,Z7437,(R u1 Z13 1)⟩,⟨Z808,(R Z5114 u84 84),Z808,Z808⟩,⟨Z1834,(R Z5849 u117 117),Z1834,Z1834⟩,⟨(R u126 Z2816 126),Z6710,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4122 u84 84),(R Z7605 u98 98),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1072 u117 117),(R (R Z5288 u109 109) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z2074 104),Z6075,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6816,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4500 u117 117),(R Z7766 u28 28),(R u65 Z421 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5529 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u126 Z2391 126),Z6296,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3323,(R Z6961 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z653,(R Z4919 u84 84),Z653,Z653⟩,⟨(R u95 (R u91 Z1598 91) 95),Z5707,(R u95 (R u91 Z1598 91) 95),(R u95 (R u91 Z1598 91) 95)⟩,⟨(R Z2611 u98 98),Z6471,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3546,Z7172,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,Z7475,(R u65 Z32 65)⟩,⟨Z859,(R (R (R Z5154 u56 56) u84 84) u120 120),Z859,Z859⟩,⟨Z1873,(R (R (R Z5870 u56 56) u117 117) u120 120),Z1873,Z1873⟩,⟨(R Z2877 u117 117),Z6733,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z298,(R Z4224 u109 109),(R Z7645 u28 28),Z298⟩,⟨Z1103,(R (R Z5311 u56 56) u120 120),Z1103,Z1103⟩,⟨(R Z2157 u46 46),(R Z6132 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3123,(R Z6844 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R u76 Z477 76),(R Z4559 u109 109),Z7832,(R u76 Z477 76)⟩,⟨(R u91 Z1370 91),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2450 u107 107) u109 109),Z6354,(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3375,(R Z6999 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z693,(R (R Z4976 u56 56) u120 120),Z693,Z693⟩,⟨Z1650,(R Z5748 u117 117),Z1650,Z1650⟩,⟨Z2651,Z6509,Z2651,Z2651⟩,⟨Z3614,(R Z7240 u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,Z7515,(R u65 Z64 65)⟩,⟨(R Z938 u27 27),(R (R Z5189 u84 84) u117 117),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5978,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u121 Z2951 121),Z6757,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4296 u90 90),(R Z7705 u98 98),(R u71 Z325 71)⟩,⟨Z1127,(R Z5366 u90 90),Z1127,Z1127⟩,⟨(R u43 Z2213 43),Z6188,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 Z3202 126),Z6878,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4648 u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5648 u117 117),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u104 Z2491 104),Z6394,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3427,(R Z7058 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5032 u109 109) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1723,Z5777,Z1723,Z1723⟩,⟨Z2675,(R Z6554 u28 28),Z2675,Z2675⟩,⟨Z3656,Z7282,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4059 u90 90),Z7565,(R Z162 u12 12)⟩,⟨Z982,(R (R Z5255 u56 56) u120 120),Z982,Z982⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6022,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6794,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4411 u56 56) u120 120),(R (R Z7741 u28 28) u98 98),(R u71 Z361 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5399 u90 90) u117 117),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u76 Z2283 76),Z6236,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u95 Z3246 95),Z6899,(R u95 Z3246 95),(R u95 Z3246 95)⟩⟩,⟨⟨(R u76 Z597 76),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1547 u90 90),(R (R (R Z5684 u56 56) u109 109) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2548 121),Z6427,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3491,(R Z7131 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z782,(R (R Z5069 u84 84) u117 117),Z782,Z782⟩,⟨Z1797,(R (R (R Z5829 u56 56) u109 109) u120 120),Z1797,Z1797⟩,⟨Z2720,Z6644,Z2720,Z2720⟩,⟨Z3722,(R Z7355 u28 28),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R Z7447 u28 28),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1844 u40 40),(R (R Z5854 u56 56) u120 120),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2836,Z6715,Z2836,Z2836⟩⟩,⟨⟨Z269,(R Z4168 u84 84),Z7612,Z269⟩,⟨Z1076,(R Z5294 u117 117),Z1076,Z1076⟩,⟨(R (R u104 Z2080 104) u120 120),Z6092,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R Z3092 u64 64),Z6822,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4504 u56 56) u120 120),(R Z7800 u98 98),(R u65 Z430 65)⟩,⟨Z1235,Z5540,Z1235,Z1235⟩,⟨(R u43 Z2402 43),Z6308,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3331,Z6976,Z3331,Z3331⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4929 u109 109),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z5728 u109 109) u117 117),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2620,Z6484,Z2620,Z2620⟩,⟨Z3563,(R Z7194 u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,Z7483,(R u1 Z36 1)⟩,⟨Z879,(R (R (R Z5168 u84 84) u109 109) u117 117),Z879,Z879⟩,⟨Z1894,Z5898,Z1894,Z1894⟩,⟨(R u57 Z2939 57),Z6741,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4240 u117 117),Z7669,(R u7 Z306 7)⟩,⟨Z1110,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1110,Z1110⟩,⟨(R Z2183 u98 98),Z6154,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6856 u98 98),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4580 u56 56) u120 120),Z7842,(R Z491 u90 90)⟩,⟨(R u95 (R u91 Z1378 91) 95),(R (R Z5585 u56 56) u120 120),(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,⟨Z2454,Z6360,Z2454,Z2454⟩,⟨Z3384,Z7018,Z3384,Z3384⟩⟩,⟨⟨Z700,Z4992,Z700,Z700⟩,⟨(R u1 Z1663 1),Z5752,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,Z6518,Z2659,Z2659⟩,⟨Z3619,(R Z7251 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3880,Z7521,(R Z87 u98 98)⟩,⟨(R Z943 u27 27),(R Z5197 u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u104 Z1954 104),Z5988,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2955 121),Z6762,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4306 u90 90),(R Z7710 u98 98),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),(R Z5372 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2245 43),(R Z6196 u28 28),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 Z3206 126),Z6885,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z585 76),Z4666,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u95 Z1476 95),Z5657,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u104 Z2500 104),Z6402,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3445,(R Z7072 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5048 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1734,(R Z5784 u117 117),Z1734,Z1734⟩,⟨Z2682,(R Z6562 u28 28),Z2682,Z2682⟩,⟨Z3666,Z7301,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4082,(R Z7578 u28 28),(R Z166 u12 12)⟩,⟨Z1023,Z5262,Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z6036,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6799,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4452,(R (R Z7746 u28 28) u98 98),(R u71 Z365 71)⟩,⟨Z1187,(R (R Z5404 u90 90) u117 117),Z1187,Z1187⟩,⟨(R u76 Z2287 76),Z6252,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3293 126),Z6920,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z615,(R (R Z4722 u56 56) u120 120),Z615,Z615⟩,⟨(R u95 Z1583 95),(R (R Z5690 u56 56) u120 120),(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨Z2576,Z6440,Z2576,Z2576⟩,⟨Z3503,(R Z7146 u98 98),Z3503,Z3503⟩⟩,⟨⟨Z787,(R (R Z5075 u84 84) u90 90),Z787,Z787⟩,⟨(R Z1815 u107 107),(R (R Z5834 u109 109) u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2735,Z6664,Z2735,Z2735⟩,⟨Z3738,(R Z7370 u98 98),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,(R Z7461 u98 98),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1853,(R (R Z5860 u56 56) u120 120),Z1853,Z1853⟩,⟨(R Z2848 u56 56),Z6719,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z289,(R (R (R Z4179 u56 56) u84 84) u120 120),Z7619,Z289⟩,⟨Z1082,(R (R Z5300 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6108,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3102,(R Z6831 u98 98),Z3102,Z3102⟩⟩,⟨⟨Z450,(R Z4523 u109 109),(R Z7813 u98 98),Z450⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5560 u109 109),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u43 Z2408 43),Z6328,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3351,Z6986,Z3351,Z3351⟩⟩,⟨⟨Z679,(R (R Z4934 u56 56) u120 120),Z679,Z679⟩,⟨(R u95 Z1637 95),(R (R Z5735 u56 56) u120 120),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨Z2635,(R Z6493 u28 28),Z2635,Z2635⟩,⟨Z3569,(R Z7205 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,Z7494,(R u1 Z40 1)⟩,⟨Z909,(R (R Z5174 u84 84) u117 117),Z909,Z909⟩,⟨(R Z1920 u117 117),Z5958,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2943 57),Z6748,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4248,Z7687,(R u7 Z316 7)⟩,⟨Z1116,(R (R Z5348 u90 90) u117 117),Z1116,Z1116⟩,⟨(R Z2188 u98 98),Z6166,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u62 Z3181 62),(R Z6861 u98 98),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4627 u109 109),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u91 Z1391 91),(R (R Z5614 u56 56) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6372 u98 98),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3390,Z7026,Z3390,Z3390⟩⟩,⟨⟨Z704,Z5001,Z704,Z704⟩,⟨(R u1 Z1678 1),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2663,Z6528,Z2663,Z2663⟩,⟨Z3635,(R Z7265 u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3885,(R Z7528 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z961 91),(R Z5206 u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1975 u98 98),(R Z6000 u98 98),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u121 Z2959 121),Z6773,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4380,Z7716,(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),(R Z5380 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2253,Z6208,Z2253,Z2253⟩,⟨(R u126 Z3210 126),Z6889,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4684 u56 56) u120 120),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1490,Z5665,Z1490,Z1490⟩,⟨(R u57 Z2512 57),(R Z6410 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3452,(R Z7097 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5054 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1766,(R Z5818 u109 109),Z1766,Z1766⟩,⟨Z2700,(R Z6602 u98 98),Z2700,Z2700⟩,⟨Z3707,Z7325,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z194,Z4099,Z7586,Z194⟩,⟨Z1041,(R Z5269 u109 109),Z1041,Z1041⟩,⟨(R u71 Z2022 71),Z6048,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6806,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4462,(R Z7752 u28 28),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1203,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1203,Z1203⟩,⟨(R Z2316 u46 46),Z6268,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3306 126),Z6934,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z628,(R (R Z4727 u56 56) u120 120),Z628,Z628⟩,⟨(R u95 Z1588 95),(R (R Z5695 u56 56) u120 120),(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨Z2584,Z6450,Z2584,Z2584⟩,⟨Z3519,Z7154,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z796 76),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1820,(R Z5839 u117 117),Z1820,Z1820⟩,⟨Z2772,Z6694,Z2772,Z2772⟩,⟨Z3758,Z7393,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,Z7417,(R u1 Z6 1)⟩,⟨(R u76 Z801 76),(R (R Z5111 u84 84) u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1828,Z5846,Z1828,Z1828⟩,⟨(R u62 Z2790 62),Z6705,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4114,(R Z7594 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,Z5276,Z1051,Z1051⟩,⟨(R u104 Z2067 104),Z6060,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z3046 121),Z6812,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4483 u109 109),(R Z7763 u28 28),(R u1 Z398 1)⟩,⟨Z1222,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1222,Z1222⟩,⟨(R u126 Z2386 126),Z6288,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3320,Z6953,Z3320,Z3320⟩⟩,⟨⟨(R Z650 u109 109),(R Z4915 u84 84),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u95 Z1594 95),(R Z5704 u117 117),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨(R Z2607 u98 98),Z6468,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3531,Z7162,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3824,Z7470,(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R Z5150 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1864,(R (R Z5867 u56 56) u120 120),Z1864,Z1864⟩,⟨(R (R Z2874 u117 117) u120 120),Z6727,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z294,(R Z4192 u90 90),(R Z7633 u28 28),Z294⟩,⟨(R Z1098 u30 30),(R Z5308 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6124,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3119,(R (R Z6840 u28 28) u98 98),Z3119,Z3119⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4544 u56 56) u120 120),Z7828,(R u76 Z467 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5569 u56 56) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2437,Z6348,Z2437,Z2437⟩,⟨Z3359,(R Z6995 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z687,(R Z4950 u90 90),Z687,Z687⟩,⟨Z1643,Z5741,Z1643,Z1643⟩,⟨Z2646,(R Z6504 u98 98),Z2646,Z2646⟩,⟨Z3595,Z7221,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,Z7506,(R u1 Z45 1)⟩,⟨(R Z915 u90 90),(R Z5182 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1930,Z5972,Z1930,Z1930⟩,⟨(R u57 Z2948 57),Z6753,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4283 u90 90) u109 109),(R Z7694 u28 28),(R u71 Z321 71)⟩,⟨Z1124,(R Z5361 u90 90),Z1124,Z1124⟩,⟨(R u43 Z2207 43),Z6180,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u126 Z3199 126),Z6870,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4642 u109 109),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1447,(R (R Z5644 u56 56) u120 120),Z1447,Z1447⟩,⟨(R u104 Z2488 104),Z6386,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3422,Z7046,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5018 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z5772,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2669,(R Z6544 u28 28),Z2669,Z2669⟩,⟨Z3649,Z7275,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3935,Z7551,(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,Z5241,Z976,Z976⟩,⟨(R u7 Z1995 7),Z6014,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2964 121),Z6789,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4404,Z7727,(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R (R Z5395 u90 90) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2280,Z6224,Z2280,Z2280⟩,⟨(R (R Z3234 u31 31) u64 64),Z6895,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),Z4702,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 Z1541 126),(R Z5680 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2541 121),Z6424,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3470,Z7122,Z3470,Z3470⟩⟩,⟨⟨(R Z779 u12 12),(R Z5066 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1788,(R (R (R Z5825 u56 56) u109 109) u120 120),Z1788,Z1788⟩,⟨(R Z2716 u84 84),Z6632,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3715,(R Z7343 u28 28),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,Z7438,(R u1 Z15 1)⟩,⟨Z811,(R Z5117 u84 84),Z811,Z811⟩,⟨Z1838,(R (R Z5850 u56 56) u120 120),Z1838,Z1838⟩,⟨(R u126 Z2818 126),Z6712,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z247,(R Z4123 u84 84),(R Z7606 u98 98),Z247⟩,⟨(R Z1073 u117 117),(R (R (R Z5289 u56 56) u109 109) u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R u104 Z2077 104) u120 120),Z6076,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6817,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4501 u56 56) u120 120),(R Z7767 u28 28),(R u65 Z422 65)⟩,⟨(R Z1232 u120 120),(R Z5534 u109 109),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u126 Z2393 126),Z6300,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3324,Z6964,Z3324,Z3324⟩⟩,⟨⟨Z654,(R Z4921 u90 90),Z654,Z654⟩,⟨(R u95 Z1603 95),(R Z5713 u117 117),(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R Z2612 u98 98),Z6472,(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3547,(R Z7180 u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,Z7476,(R u65 Z33 65)⟩,⟨Z864,(R Z5155 u84 84),Z864,Z864⟩,⟨Z1879,(R Z5871 u117 117),Z1879,Z1879⟩,⟨(R u57 Z2935 57),Z6735,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z303 7),Z4230,(R Z7646 u28 28),(R u7 Z303 7)⟩,⟨Z1105,Z5312,Z1105,Z1105⟩,⟨(R Z2159 u46 46),(R Z6138 u98 98),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3124,(R Z6845 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z479 76),Z4562,Z7837,(R u76 Z479 76)⟩,⟨(R u95 (R u91 Z1372 91) 95),(R Z5582 u117 117),(R u95 (R u91 Z1372 91) 95),(R u95 (R u91 Z1372 91) 95)⟩,⟨(R Z2451 u109 109),Z6356,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3376,(R Z7010 u98 98),Z3376,Z3376⟩⟩,⟨⟨Z695,Z4977,Z695,Z695⟩,⟨Z1652,(R Z5749 u117 117),Z1652,Z1652⟩,⟨Z2655,Z6510,Z2655,Z2655⟩,⟨Z3615,Z7242,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,Z7516,(R u65 Z66 65)⟩,⟨Z940,(R (R (R Z5190 u56 56) u84 84) u120 120),Z940,Z940⟩,⟨(R (R Z1950 u40 40) u46 46),Z5980,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u121 Z2952 121),Z6758,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4302 u56 56) u90 90) u120 120),(R Z7706 u98 98),(R u71 Z326 71)⟩,⟨Z1128,(R (R Z5369 u90 90) u117 117),Z1128,Z1128⟩,⟨Z2242,Z6190,Z2242,Z2242⟩,⟨(R u126 Z3203 126),Z6879,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4662 u56 56) u120 120),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z5649 u117 117),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u104 Z2495 104),Z6397,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3428,Z7062,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5033 u56 56) u109 109) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1724,(R (R Z5780 u56 56) u120 120),Z1724,Z1724⟩,⟨Z2676,(R Z6555 u28 28),Z2676,Z2676⟩,⟨Z3661,Z7295,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4067,Z7566,(R Z163 u12 12)⟩,⟨Z983,Z5256,Z983,Z983⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6028,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6795,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4412 u56 56) u120 120),(R (R Z7742 u28 28) u98 98),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2284 76),Z6240,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u95 Z3257 95),Z6900,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u76 Z598 76),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u95 (R u91 Z1580 91) 95),(R Z5685 u109 109),(R u95 (R u91 Z1580 91) 95),(R u95 (R u91 Z1580 91) 95)⟩,⟨Z2560,Z6428,Z2560,Z2560⟩,⟨Z3498,(R Z7134 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1803,(R Z5831 u109 109),Z1803,Z1803⟩,⟨Z2722,Z6646,Z2722,Z2722⟩,⟨Z3733,(R Z7356 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,(R Z7449 u28 28),(R u65 Z20 65)⟩,⟨(R u1 Z825 1),(R Z5127 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 Z1849 104),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2837,Z6716,Z2837,Z2837⟩⟩,⟨⟨Z270,(R Z4171 u84 84),Z7614,Z270⟩,⟨Z1077,(R (R Z5295 u56 56) u120 120),Z1077,Z1077⟩,⟨(R (R u104 Z2081 104) u120 120),Z6094,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6823,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4510,(R Z7801 u98 98),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R Z5543 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2403,(R Z6310 u28 28),Z2403,Z2403⟩,⟨Z3333,Z6980,Z3333,Z3333⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4931,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5729 u56 56) u109 109) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2623,Z6486,Z2623,Z2623⟩,⟨Z3564,Z7195,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,Z7484,(R u1 Z37 1)⟩,⟨Z882,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),Z882,Z882⟩,⟨Z1895,Z5910,Z1895,Z1895⟩,⟨(R u57 Z2940 57),Z6742,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4242 u56 56) u120 120),Z7674,(R u7 Z308 7)⟩,⟨Z1112,(R Z5338 u90 90),Z1112,Z1112⟩,⟨Z2185,Z6160,Z2185,Z2185⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6857 u98 98),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z493,Z4582,Z7852,Z493⟩,⟨(R u95 (R u91 Z1379 91) 95),Z5586,(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨Z2461,(R Z6362 u28 28),Z2461,Z2461⟩,⟨Z3385,Z7021,Z3385,Z3385⟩⟩,⟨⟨Z701,(R Z4994 u109 109),Z701,Z701⟩,⟨(R u1 Z1666 1),(R Z5761 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2660,Z6522,Z2660,Z2660⟩,⟨Z3620,(R Z7253 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3881,(R (R Z7523 u28 28) u98 98),Z88⟩,⟨(R u91 Z954 91),(R Z5201 u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1960,(R Z5990 u28 28),Z1960,Z1960⟩,⟨(R u121 Z2956 121),Z6764,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4308 u90 90),Z7712,(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R (R Z5374 u90 90) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2247 43),(R Z6202 u98 98),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 Z3207 126),Z6886,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z586 76),Z4676,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1481,(R (R Z5660 u56 56) u120 120),Z1481,Z1481⟩,⟨Z2503,Z6404,Z2503,Z2503⟩,⟨Z3446,Z7075,Z3446,Z3446⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z5050,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1735,(R Z5785 u117 117),Z1735,Z1735⟩,⟨Z2686,(R Z6564 u28 28),Z2686,Z2686⟩,⟨Z3668,Z7313,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4091 u109 109),Z7581,(R u76 Z182 76)⟩,⟨Z1028,(R Z5264 u117 117),Z1028,Z1028⟩,⟨(R u71 Z2018 71),Z6040,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,Z6800,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4458 u56 56) u120 120),(R Z7748 u28 28),(R u71 Z366 71)⟩,⟨Z1193,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1193,Z1193⟩,⟨(R u76 Z2288 76),(R Z6256 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3294 126),(R Z6922 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z620,(R (R Z4723 u56 56) u120 120),Z620,Z620⟩,⟨(R u95 (R u91 Z1584 91) 95),Z5691,(R u95 (R u91 Z1584 91) 95),(R u95 (R u91 Z1584 91) 95)⟩,⟨Z2579,Z6442,Z2579,Z2579⟩,⟨Z3505,(R Z7148 u98 98),Z3505,Z3505⟩⟩,⟨⟨Z788,(R (R Z5078 u84 84) u90 90),Z788,Z788⟩,⟨(R Z1816 u107 107),(R (R (R Z5835 u56 56) u109 109) u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2740,Z6666,Z2740,Z2740⟩,⟨Z3739,Z7377,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3805,(R Z7464 u98 98),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R Z5138 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1854,(R (R Z5861 u56 56) u120 120),Z1854,Z1854⟩,⟨Z2868,Z6720,Z2868,Z2868⟩⟩,⟨⟨Z290,(R (R (R Z4180 u56 56) u84 84) u120 120),Z7621,Z290⟩,⟨Z1086,Z5301,Z1086,Z1086⟩,⟨(R u57 Z2089 57),Z6112,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3114,Z6832,Z3114,Z3114⟩⟩,⟨⟨Z459,Z4530,(R Z7817 u98 98),Z459⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5561 u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u43 Z2412 43),Z6334,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3352,Z6990,Z3352,Z3352⟩⟩,⟨⟨Z680,Z4935,Z680,Z680⟩,⟨(R u95 Z1638 95),Z5736,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2637,(R Z6494 u28 28),Z2637,Z2637⟩,⟨Z3570,Z7209,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,Z7495,(R u1 Z41 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5175 u56 56) u84 84) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5960,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2944 57),Z6749,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4252,(R (R Z7689 u28 28) u98 98),(R u7 Z317 7)⟩,⟨Z1118,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1118,Z1118⟩,⟨(R u43 Z2194 43),Z6168,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6863,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4632 u109 109),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z5616,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6374,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3412,Z7033,Z3412,Z3412⟩⟩,⟨⟨Z705,Z5002,Z705,Z705⟩,⟨(R u65 Z1698 65),(R Z5766 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2664,Z6532,Z2664,Z2664⟩,⟨Z3641,(R Z7268 u98 98),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3886,(R Z7529 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z966 u84 84),(R Z5207 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,Z6002,Z1977,Z1977⟩,⟨(R u121 Z2960 121),(R Z6783 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z334,Z4382,Z7719,Z334⟩,⟨(R u71 Z1158 71),(R Z5381 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2254,Z6212,Z2254,Z2254⟩,⟨Z3211,Z6890,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z590 76),Z4688,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1498,Z5666,Z1498,Z1498⟩,⟨(R u57 Z2518 57),(R Z6412 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3454,Z7100,Z3454,Z3454⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z5055 u56 56) u120 120),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u43 Z1770 43),(R (R Z5819 u109 109) u117 117),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2706,(R Z6614 u98 98),Z2706,Z2706⟩,⟨Z3708,Z7326,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4108 u117 117),(R (R Z7589 u28 28) u98 98),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,Z5272,Z1044,Z1044⟩,⟨(R u71 Z2023 71),Z6052,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3029 57),Z6807,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4467,(R Z7753 u28 28),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1205 u56 56),(R Z5411 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2318 u46 46),Z6272,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3315 u120 120),(R Z6936 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z631,Z4730,Z631,Z631⟩,⟨(R u95 Z1589 95),Z5696,(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨Z2585,Z6452,Z2585,Z2585⟩,⟨Z3521,Z7155,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5086 u84 84) u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1821,(R (R Z5840 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u62 Z2777 62),Z6695,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3759,Z7404,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3775,Z7427,(R u1 Z7 1)⟩,⟨(R u76 Z803 76),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1832,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1832,Z1832⟩,⟨(R u62 Z2792 62),Z6708,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4116,(R Z7595 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,(R Z5285 u109 109),Z1054,Z1054⟩,⟨(R u104 Z2069 104),(R Z6062 u28 28),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6814,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4484 u109 109),(R Z7764 u28 28),(R u65 Z415 65)⟩,⟨(R Z1229 u84 84),(R (R (R Z5416 u56 56) u90 90) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2388 126),Z6292,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3321,Z6957,Z3321,Z3321⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4917 u84 84) u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u95 Z1595 95),(R (R Z5705 u56 56) u120 120),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨Z2608,Z6469,Z2608,Z2608⟩,⟨Z3534,Z7167,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,Z7471,(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z5151 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1868 u98 98),Z5868,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2875 u117 117) u120 120),Z6728,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨Z295,Z4208,Z7637,Z295⟩,⟨(R Z1100 u30 30),(R Z5309 u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2136,Z6126,Z2136,Z2136⟩,⟨Z3120,(R Z6841 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z470 76),Z4546,Z7830,(R u76 Z470 76)⟩,⟨(R Z1312 u28 28),(R Z5573 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2448 u107 107) u109 109),Z6350,(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3372,(R Z6997 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z689,(R Z4971 u109 109),Z689,Z689⟩,⟨Z1646,(R (R Z5744 u56 56) u120 120),Z1646,Z1646⟩,⟨Z2647,Z6506,Z2647,Z2647⟩,⟨Z3596,Z7232,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,Z7510,(R u65 Z62 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1931,Z5974,Z1931,Z1931⟩,⟨(R u121 Z2949 121),(R Z6754 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4291 u90 90),(R Z7695 u28 28),(R u71 Z322 71)⟩,⟨Z1125,(R Z5363 u90 90),Z1125,Z1125⟩,⟨(R u43 Z2210 43),Z6184,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u126 Z3200 126),Z6871,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4644 u109 109),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1464,Z5646,Z1464,Z1464⟩,⟨(R u104 Z2489 104),Z6390,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3424,Z7047,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z720 7),Z5019,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1706 u98 98),Z5773,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2670,(R Z6546 u28 28),Z2670,Z2670⟩,⟨Z3651,Z7280,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3963 u56 56) u120 120),Z7554,Z141⟩,⟨Z977,(R Z5243 u117 117),Z977,Z977⟩,⟨(R u7 Z1996 7),Z6018,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6791,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4408 u117 117),Z7729,(R u7 Z340 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z5396 u90 90) u109 109),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u76 Z2281 76),Z6226,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3235 u31 31) u64 64),Z6897,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),Z4704,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 Z1542 126),(R Z5681 u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2542 121),Z6425,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3471,(R (R Z7129 u28 28) u98 98),Z3471,Z3471⟩⟩,⟨⟨(R Z780 u12 12),(R Z5067 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1792,(R Z5827 u109 109),Z1792,Z1792⟩,⟨(R (R Z2717 u84 84) u120 120),Z6638,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3716,Z7347,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,(R (R Z7445 u28 28) u98 98),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R Z5121 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1839 u40 40),(R (R Z5851 u56 56) u120 120),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6713,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z267,(R Z4124 u84 84),(R Z7608 u98 98),Z267⟩,⟨(R Z1074 u117 117),(R Z5291 u109 109),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u104 Z2078 104),Z6080,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3071,Z6818,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4502 u56 56) u120 120),(R Z7797 u98 98),(R u65 Z424 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5538 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u126 Z2394 126),Z6304,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3325,Z6965,Z3325,Z3325⟩⟩,⟨⟨Z657,Z4923,Z657,Z657⟩,⟨Z1606,(R (R Z5714 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2613,Z6478,Z2613,Z2613⟩,⟨Z3548,Z7181,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3840,Z7477,(R u65 Z34 65)⟩,⟨Z875,(R Z5156 u84 84),Z875,Z875⟩,⟨Z1885,(R (R Z5872 u56 56) u120 120),Z1885,Z1885⟩,⟨(R u57 Z2936 57),(R Z6738 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4232,(R Z7649 u28 28),(R u7 Z304 7)⟩,⟨Z1107,(R Z5329 u90 90),Z1107,Z1107⟩,⟨(R Z2161 u46 46),Z6142,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6846 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u76 Z481 76),Z4566,Z7838,(R u76 Z481 76)⟩,⟨(R u95 (R u91 Z1373 91) 95),(R Z5583 u117 117),(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,⟨(R Z2452 u107 107),Z6358,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3378,(R Z7014 u98 98),Z3378,Z3378⟩⟩,⟨⟨Z696,(R Z4987 u117 117),Z696,Z696⟩,⟨Z1658,(R (R Z5750 u56 56) u120 120),Z1658,Z1658⟩,⟨Z2656,Z6511,Z2656,Z2656⟩,⟨Z3616,(R (R Z7249 u28 28) u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,Z7518,(R u65 Z67 65)⟩,⟨(R Z941 u27 27),(R (R (R Z5191 u56 56) u84 84) u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u104 Z1952 104),Z5984,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2953 121),Z6760,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z7708 u98 98),(R u71 Z327 71)⟩,⟨Z1129,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1129,Z1129⟩,⟨(R u43 Z2243 43),Z6192,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3204 126),Z6882,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4663 u56 56) u120 120),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1472 u30 30),(R (R Z5650 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u104 Z2497 104),Z6398,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3441,Z7067,Z3441,Z3441⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z5039 u56 56) u120 120),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1726,Z5782,Z1726,Z1726⟩,⟨Z2680,(R Z6558 u28 28),Z2680,Z2680⟩,⟨Z3663,(R Z7297 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z164,Z4076,(R Z7568 u28 28),Z164⟩,⟨Z986,Z5258,Z986,Z986⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6030,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6796 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4414,(R (R Z7744 u28 28) u98 98),(R u71 Z363 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5401 u90 90),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2285,Z6244,Z2285,Z2285⟩,⟨Z3258,(R Z6909 u98 98),Z3258,Z3258⟩⟩,⟨⟨Z599,(R Z4714 u117 117),Z599,Z599⟩,⟨(R u95 Z1581 95),(R Z5686 u109 109),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2567,Z6434,Z2567,Z2567⟩,⟨Z3500,(R Z7135 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z784 u12 12),(R Z5071 u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1813 u107 107),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2723,Z6652,Z2723,Z2723⟩,⟨Z3735,(R Z7359 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R Z7450 u28 28),(R u65 Z21 65)⟩,⟨(R u1 Z827 1),(R Z5128 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 Z1850 104),(R Z5858 u117 117),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2839,Z6717,Z2839,Z2839⟩⟩,⟨⟨Z287,(R Z4172 u84 84),Z7615,Z287⟩,⟨Z1079,Z5297,Z1079,Z1079⟩,⟨(R (R u104 Z2082 104) u120 120),Z6100,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6826,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z436,Z4511,(R Z7806 u98 98),Z436⟩,⟨(R u57 Z1245 57),(R Z5547 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2404,(R Z6312 u28 28),Z2404,Z2404⟩,⟨Z3337,(R Z6982 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4932,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u95 Z1634 95),(R Z5730 u109 109),(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨Z2632,Z6490,Z2632,Z2632⟩,⟨Z3566,Z7196,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,Z7490,(R u1 Z38 1)⟩,⟨Z887,(R (R Z5171 u84 84) u109 109),Z887,Z887⟩,⟨Z1897,Z5954,Z1897,Z1897⟩,⟨(R u57 Z2941 57),Z6744,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4243 u56 56) u120 120),Z7676,(R u7 Z314 7)⟩,⟨Z1114,(R Z5339 u90 90),Z1114,Z1114⟩,⟨(R Z2186 u98 98),Z6162,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6859 u98 98),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4584,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u95 (R u91 Z1384 91) 95),(R (R Z5595 u56 56) u120 120),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6364 u28 28),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3386,Z7023,Z3386,Z3386⟩⟩,⟨⟨Z702,(R (R Z4999 u56 56) u120 120),Z702,Z702⟩,⟨(R u1 Z1672 1),(R Z5762 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2661,Z6524,Z2661,Z2661⟩,⟨Z3632,(R Z7254 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3882,(R Z7524 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z956,(R (R Z5204 u90 90) u117 117),Z956,Z956⟩,⟨(R u104 Z1965 104),(R Z5992 u28 28),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2957 121),(R Z6769 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4375,Z7714,(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R Z5375 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2248 43),(R Z6204 u98 98),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 Z3208 126),Z6887,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4682 u56 56) u120 120),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u95 Z1484 95),Z5661,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2507,Z6406,Z2507,Z2507⟩,⟨Z3449,Z7076,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1736,(R (R Z5786 u56 56) u120 120),Z1736,Z1736⟩,⟨Z2694,(R Z6566 u28 28),Z2694,Z2694⟩,⟨Z3670,Z7314,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4092 u109 109),Z7582,(R u76 Z185 76)⟩,⟨Z1032,(R (R Z5265 u56 56) u120 120),Z1032,Z1032⟩,⟨(R u71 Z2019 71),Z6044,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3019 57),Z6802,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4459 u56 56) u120 120),(R Z7750 u28 28),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1194,(R Z5406 u90 90),Z1194,Z1194⟩,⟨(R Z2289 u107 107),(R Z6264 u98 98),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u126 Z3302 126),Z6925,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z621,(R (R Z4724 u56 56) u120 120),Z621,Z621⟩,⟨(R u95 (R u91 Z1585 91) 95),Z5692,(R u95 (R u91 Z1585 91) 95),(R u95 (R u91 Z1585 91) 95)⟩,⟨Z2581,Z6446,Z2581,Z2581⟩,⟨Z3506,(R Z7149 u98 98),Z3506,Z3506⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5081 u84 84) u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1817 u107 107),(R (R (R Z5836 u56 56) u109 109) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2741,Z6672,Z2741,Z2741⟩,⟨Z3741,Z7379,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3806,(R Z7465 u98 98),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R Z5142 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1861 104),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2869,(R Z6723 u98 98),Z2869,Z2869⟩⟩,⟨⟨Z291,(R Z4182 u84 84),Z7628,Z291⟩,⟨Z1088,Z5302,Z1088,Z1088⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6114,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3115,Z6833,Z3115,Z3115⟩⟩,⟨⟨Z460,Z4531,Z7820,Z460⟩,⟨(R u121 Z1279 121),(R (R Z5562 u109 109) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2413 43),Z6340,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3353,Z6991,Z3353,Z3353⟩⟩,⟨⟨Z681,(R Z4946 u90 90),Z681,Z681⟩,⟨(R u95 Z1639 95),Z5737,(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨Z2642,(R Z6495 u28 28),Z2642,Z2642⟩,⟨Z3589,(R Z7217 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,Z7497,(R u1 Z42 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5176 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5962,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2945 57),Z6750,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4267 u90 90),(R Z7690 u28 28),(R u71 Z318 71)⟩,⟨Z1119,(R Z5352 u90 90),Z1119,Z1119⟩,⟨(R u43 Z2196 43),Z6172,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u126 Z3195 126),Z6865,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4636 u109 109) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u91 Z1427 91),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u104 Z2482 104),Z6376,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3413,Z7035,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z707 7),(R Z5008 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),Z5768,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,(R (R Z6538 u28 28) u98 98),Z2665,Z2665⟩,⟨Z3642,(R Z7269 u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3898,(R Z7539 u98 98),(R u71 (R u65 Z115 65) 71)⟩,⟨Z971,(R Z5231 u117 117),Z971,Z971⟩,⟨(R u7 Z1990 7),Z6004,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),(R Z6785 u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4383,Z7720,(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),(R (R Z5390 u90 90) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2256,Z6218,Z2256,Z2256⟩,⟨Z3228,(R Z6891 u28 28),Z3228,Z3228⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4698 u56 56) u120 120),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 Z1530 126),(R (R Z5669 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2521 57),(R Z6418 u98 98),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3456,Z7101,Z3456,Z3456⟩⟩,⟨⟨Z758,(R Z5059 u84 84),Z758,Z758⟩,⟨(R u43 Z1773 43),(R (R (R Z5820 u56 56) u109 109) u120 120),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R Z2713 u120 120),(R Z6622 u98 98),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3710,(R Z7333 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4110 u56 56) u120 120),(R Z7590 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R Z5273 u117 117),Z1046,Z1046⟩,⟨(R u104 Z2057 104),Z6054,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z6808 u28 28),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z387,Z4470,(R Z7755 u28 28),Z387⟩,⟨(R Z1206 u56 56),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2319 u46 46),Z6280,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3317,Z6939,Z3317,Z3317⟩⟩,⟨⟨Z646,Z4732,Z646,Z646⟩,⟨(R u95 (R u91 Z1590 91) 95),(R (R Z5699 u56 56) u120 120),(R u95 (R u91 Z1590 91) 95),(R u95 (R u91 Z1590 91) 95)⟩,⟨Z2586,(R Z6456 u28 28),Z2586,Z2586⟩,⟨Z3522,Z7156,Z3522,Z3522⟩⟩,⟨⟨Z798,(R (R Z5087 u84 84) u90 90),Z798,Z798⟩,⟨Z1822,Z5841,Z1822,Z1822⟩,⟨(R u62 Z2780 62),Z6698,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3760,Z7405,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3776,Z7428,(R u1 Z11 1)⟩,⟨Z804,(R Z5113 u84 84),Z804,Z804⟩,⟨Z1833,(R Z5848 u117 117),Z1833,Z1833⟩,⟨(R u126 Z2815 126),Z6709,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4121 u84 84),(R Z7596 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,(R Z5287 u109 109),Z1070,Z1070⟩,⟨(R u104 Z2071 104),(R Z6064 u28 28),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z3055 121),Z6815,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4490,(R Z7765 u28 28),(R u65 Z418 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5518 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u126 Z2390 126),Z6294,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3322,Z6958,Z3322,Z3322⟩⟩,⟨⟨Z652,(R (R (R Z4918 u56 56) u84 84) u120 120),Z652,Z652⟩,⟨(R u95 (R u91 Z1597 91) 95),(R (R Z5706 u56 56) u120 120),(R u95 (R u91 Z1597 91) 95),(R u95 (R u91 Z1597 91) 95)⟩,⟨(R Z2610 u98 98),Z6470,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3545,Z7171,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,Z7472,(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R (R Z5153 u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1871,Z1871⟩,⟨(R Z2876 u120 120),Z6731,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z296,Z4214,Z7641,Z296⟩,⟨(R Z1101 u30 30),(R (R Z5310 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2151,(R Z6130 u28 28),Z2151,Z2151⟩,⟨Z3121,(R Z6842 u28 28),Z3121,Z3121⟩⟩,⟨⟨Z473,Z4548,Z7831,Z473⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5574 u56 56) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6352,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3373,(R Z6998 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z692,(R Z4975 u117 117),Z692,Z692⟩,⟨Z1649,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1649,Z1649⟩,⟨Z2649,Z6508,Z2649,Z2649⟩,⟨Z3613,(R Z7238 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R Z7512 u28 28),(R u65 Z63 65)⟩,⟨Z917,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z917,Z917⟩,⟨(R (R Z1945 u40 40) u46 46),Z5976,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u121 Z2950 121),(R Z6756 u98 98),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4292 u90 90),(R Z7696 u28 28),(R u71 Z324 71)⟩,⟨Z1126,(R (R Z5365 u90 90) u109 109),Z1126,Z1126⟩,⟨(R u43 Z2212 43),Z6186,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z3201 126),Z6873,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4647 u109 109),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R (R Z5647 u56 56) u117 117) u120 120),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2490,Z6392,Z2490,Z2490⟩,⟨Z3425,Z7056,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z723 7),(R Z5030 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1714,(R (R Z5776 u56 56) u120 120),Z1714,Z1714⟩,⟨Z2674,(R Z6548 u28 28),Z2674,Z2674⟩,⟨Z3653,Z7281,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z160,Z4056,Z7563,Z160⟩,⟨Z980,(R (R Z5244 u56 56) u120 120),Z980,Z980⟩,⟨(R u7 Z1997 7),Z6020,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6793,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4410 u56 56) u120 120),Z7732,(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R Z5397 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2282,Z6232,Z2282,Z2282⟩,⟨Z3245,Z6898,Z3245,Z3245⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 Z1546 126),(R (R Z5683 u109 109) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2547 121),Z6426,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3472,(R Z7130 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z781 u12 12),(R Z5068 u84 84),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1794,(R (R Z5828 u109 109) u117 117),Z1794,Z1794⟩,⟨(R (R Z2718 u84 84) u120 120),Z6642,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3719,(R (R Z7354 u28 28) u98 98),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,(R Z7446 u28 28),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R (R Z5123 u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1843 u40 40),Z5852,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2825,Z6714,Z2825,Z2825⟩⟩,⟨⟨Z268,(R (R Z4128 u84 84) u90 90),(R Z7609 u98 98),Z268⟩,⟨(R Z1075 u117 117),Z5292,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R u104 Z2079 104) u120 120),Z6086,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨Z3079,(R Z6819 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4503 u56 56) u120 120),(R Z7799 u98 98),(R u65 Z428 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5539 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2401,Z6306,Z2401,Z2401⟩,⟨Z3326,(R Z6972 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z663,Z4927,Z663,Z663⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5715,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2619,Z6482,Z2619,Z2619⟩,⟨Z3550,Z7182,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z7478,Z35⟩,⟨Z877,(R (R Z5167 u84 84) u109 109),Z877,Z877⟩,⟨Z1893,Z5886,Z1893,Z1893⟩,⟨(R u57 Z2938 57),(R Z6740 u98 98),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4236,Z7667,(R u7 Z305 7)⟩,⟨Z1108,(R (R Z5336 u90 90) u117 117),Z1108,Z1108⟩,⟨Z2166,Z6148,Z2166,Z2166⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6847 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z484,(R (R Z4578 u56 56) u120 120),Z7841,Z484⟩,⟨(R u91 Z1375 91),(R (R Z5584 u56 56) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2453 u107 107) u109 109),Z6359,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3382,Z7016,Z3382,Z3382⟩⟩,⟨⟨Z699,Z4990,Z699,Z699⟩,⟨Z1659,(R (R Z5751 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2658,Z6512,Z2658,Z2658⟩,⟨Z3618,(R Z7250 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,Z7520,(R u65 Z69 65)⟩,⟨(R Z942 u27 27),(R Z5195 u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u104 Z1953 104),Z5986,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2954 121),Z6761,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z7709 u98 98),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),(R Z5371 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2244 43),(R Z6194 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3205 126),Z6884,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4664 u56 56) u120 120),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u95 Z1475 95),(R (R Z5651 u56 56) u120 120),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u104 Z2498 104),Z6400,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3443,Z7070,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5044 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1729,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1729,Z1729⟩,⟨Z2681,(R Z6560 u28 28),Z2681,Z2681⟩,⟨Z3665,Z7300,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4078,Z7572,(R Z165 u12 12)⟩,⟨Z989,Z5261,Z989,Z989⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6032,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6798 u98 98),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4416,(R (R Z7745 u28 28) u98 98),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1182,(R Z5402 u90 90),Z1182,Z1182⟩,⟨(R u76 Z2286 76),Z6248,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3291 126),Z6911,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z609,(R Z4716 u117 117),Z609,Z609⟩,⟨(R u95 Z1582 95),Z5688,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2572,Z6438,Z2572,Z2572⟩,⟨Z3501,(R Z7145 u98 98),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z785 76),(R Z5072 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1814,(R (R Z5833 u109 109) u117 117),Z1814,Z1814⟩,⟨Z2729,Z6662,Z2729,Z2729⟩,⟨Z3737,(R Z7360 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R Z7451 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R Z5132 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1851 104),(R Z5859 u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2842,Z6718,Z2842,Z2842⟩⟩,⟨⟨Z288,(R (R (R Z4178 u56 56) u84 84) u120 120),Z7616,Z288⟩,⟨Z1080,(R Z5299 u117 117),Z1080,Z1080⟩,⟨Z2083,Z6104,Z2083,Z2083⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6829 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z440,Z4514,(R Z7812 u98 98),Z440⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5548 u56 56) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u43 Z2407 43),Z6324,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3341,Z6985,Z3341,Z3341⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4933 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u95 Z1635 95),(R Z5734 u117 117),(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨Z2634,Z6492,Z2634,Z2634⟩,⟨Z3568,Z7199,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R Z7491 u28 28),(R u1 Z39 1)⟩,⟨Z897,(R Z5172 u84 84),Z897,Z897⟩,⟨(R Z1919 u109 109),Z5956,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2942 57),Z6745,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4244 u56 56) u120 120),Z7683,(R u7 Z315 7)⟩,⟨Z1115,(R Z5346 u90 90),Z1115,Z1115⟩,⟨(R Z2187 u98 98),Z6164,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6860 u98 98),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z4587,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u95 (R u91 Z1386 91) 95),(R (R Z5605 u56 56) u120 120),(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6370 u98 98),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3388,Z7025,Z3388,Z3388⟩⟩,⟨⟨Z703,Z5000,Z703,Z703⟩,⟨(R u1 Z1677 1),(R (R Z5764 u109 109) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2662,Z6526,Z2662,Z2662⟩,⟨Z3633,(R Z7255 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3883,(R Z7525 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z958 91),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u104 Z1966 104),(R Z5998 u98 98),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2958 121),(R Z6771 u98 98),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4376,Z7715,(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2250 43),Z6206,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 Z3209 126),Z6888,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4683 u56 56) u120 120),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u95 Z1487 95),(R Z5664 u109 109),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u57 Z2509 57),Z6408,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3451,Z7089,Z3451,Z3451⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z5053 u117 117),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1765,(R (R Z5787 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2695,(R Z6568 u28 28),Z2695,Z2695⟩,⟨Z3675,(R Z7322 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4095,Z7584,(R Z190 u84 84)⟩,⟨Z1038,Z5266,Z1038,Z1038⟩,⟨(R u71 Z2021 71),Z6046,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),Z6804,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4460 u56 56) u120 120),(R Z7751 u28 28),(R u71 Z368 71)⟩,⟨Z1199,(R Z5407 u90 90),Z1199,Z1199⟩,⟨Z2310,Z6266,Z2310,Z2310⟩,⟨(R u126 Z3303 126),Z6926,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z626,(R (R Z4726 u56 56) u120 120),Z626,Z626⟩,⟨(R u95 (R u91 Z1586 91) 95),Z5693,(R u95 (R u91 Z1586 91) 95),(R u95 (R u91 Z1586 91) 95)⟩,⟨Z2582,Z6448,Z2582,Z2582⟩,⟨Z3517,Z7152,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5082 u84 84) u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1818,(R Z5837 u109 109),Z1818,Z1818⟩,⟨Z2744,Z6690,Z2744,Z2744⟩,⟨Z3756,Z7384,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3809,(R Z7466 u98 98),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1862 104),(R Z5865 u117 117),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z2872 u117 117) u120 120),Z6724,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨Z292,(R Z4184 u84 84),Z7630,Z292⟩,⟨Z1092,(R (R Z5304 u56 56) u120 120),Z1092,Z1092⟩,⟨(R u121 Z2117 121),Z6116,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3117,Z6835,Z3117,Z3117⟩⟩,⟨⟨(R Z461 u12 12),(R Z4540 u117 117),Z7821,(R Z461 u12 12)⟩,⟨(R u121 Z1280 121),(R (R (R Z5563 u56 56) u109 109) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2417,Z6342,Z2417,Z2417⟩,⟨Z3355,(R (R Z6993 u28 28) u98 98),Z3355,Z3355⟩⟩,⟨⟨Z683,(R (R Z4948 u90 90) u117 117),Z683,Z683⟩,⟨(R u95 Z1640 95),(R Z5739 u117 117),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2643,(R Z6496 u28 28),Z2643,Z2643⟩,⟨Z3591,(R Z7219 u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,Z7499,(R u1 Z43 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5964,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2946 57),Z6751,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4274 u90 90),(R Z7691 u28 28),(R u71 Z319 71)⟩,⟨Z1121,(R (R Z5355 u90 90) u109 109),Z1121,Z1121⟩,⟨(R u43 Z2198 43),Z6176,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u126 Z3197 126),Z6866,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z5639 u117 117),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R u104 Z2485 104),Z6378,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3415,Z7036,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5009 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),Z5769,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2666,(R (R Z6540 u28 28) u98 98),Z2666,Z2666⟩,⟨Z3644,(R Z7270 u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3899,(R Z7544 u98 98),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,(R (R Z5232 u56 56) u120 120),Z973,Z973⟩,⟨(R u7 Z1992 7),Z6006,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z6786,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4391 u109 109),Z7721,(R u7 Z336 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2259,Z6220,Z2259,Z2259⟩,⟨(R Z3232 u64 64),(R Z6893 u98 98),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4699 u56 56) u120 120),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 Z1535 126),Z5670,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2522 57),(R Z6420 u98 98),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3458,Z7112,Z3458,Z3458⟩⟩,⟨⟨Z761,(R Z5060 u84 84),Z761,Z761⟩,⟨(R u43 Z1776 43),(R Z5821 u109 109),(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6624 u98 98),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3712,Z7336,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4111 u56 56) u120 120),(R Z7591 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1047,(R (R Z5274 u56 56) u120 120),Z1047,Z1047⟩,⟨(R u104 Z2058 104),Z6056,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z6810 u98 98),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4472,(R Z7756 u28 28),(R u1 Z389 1)⟩,⟨(R Z1207 u56 56),(R (R Z5413 u90 90) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2320 u46 46),Z6284,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3318,Z6940,Z3318,Z3318⟩⟩,⟨⟨(R Z647 u109 109),(R Z4904 u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u95 (R u91 Z1591 91) 95),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u95 (R u91 Z1591 91) 95),(R u95 (R u91 Z1591 91) 95)⟩,⟨Z2590,(R Z6462 u98 98),Z2590,Z2590⟩,⟨Z3524,Z7159,Z3524,Z3524⟩⟩,⟨⟨Z799,(R (R Z5107 u84 84) u109 109),Z799,Z799⟩,⟨Z1826,(R Z5843 u117 117),Z1826,Z1826⟩,⟨(R u62 Z2781 62),Z6700,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3762,(R Z7413 u28 28),Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36503 ok36503)
