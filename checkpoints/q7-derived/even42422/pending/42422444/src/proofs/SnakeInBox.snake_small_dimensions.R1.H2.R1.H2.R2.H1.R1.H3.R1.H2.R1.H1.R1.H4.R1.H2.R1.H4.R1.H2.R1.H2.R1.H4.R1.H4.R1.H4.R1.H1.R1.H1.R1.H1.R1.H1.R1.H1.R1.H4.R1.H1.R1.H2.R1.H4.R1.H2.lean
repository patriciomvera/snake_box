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
private def s25383 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102265050841116) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 1130480481410842632) (lf 12013887651) (lf 12013887651)) (node (lf 129756131049612) (lf 6272631650169745866760) (lf 129756131049612) (lf 129756131049612)) (lf 210015244697710)) (node (node (lf 1269899) (lf 126450683035688) (lf 1269899) (lf 1269899)) (node (lf 103915460059277) (lf 1103512760522489876) (lf 103915460059277) (lf 103915460059277)) (node (lf 136903762026697) (lf 6272586616372495335436) (lf 136903762026697) (lf 136903762026697)) (lf 3195179)) (node (node (lf 12013707411) (lf 1144037459110920244) (lf 12013707411) (lf 12013707411)) (node (lf 2023575) (lf 1103490771363348516) (lf 2023575) (lf 2023575)) (node (lf 9003074085041039229092) (lf 7305658335394219212826) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3441023)) (node (node (lf 2214830093) (lf 1026932871938129996) (lf 2214830093) (lf 2214830093)) (node (lf 55530505150531) (lf 138004280049768) (lf 55530505150531) (lf 55530505150531)) (node (lf 1144045712428351662) (lf 891813893100847152) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1117004867103031372))) (node (node (node (lf 1597575) (lf 1026906483659063324) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 134699301765128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714439) (lf 8560036922513145774088) (lf 16040714439) (lf 16040714439)) (lf 3219847)) (node (node (lf 7526974222789667537028) (lf 94565113954348) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719399) (lf 1130512368188047382) (lf 3288719399) (lf 3288719399)) (node (lf 794701) (lf 891813890684928012) (lf 794701) (lf 794701)) (lf 3350935)) (node (node (lf 117108525670533) (lf 1008908577555562554) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550758555) (lf 134701315031078) (lf 12550758555) (lf 12550758555)) (node (lf 127008828350631) (lf 1044936279357980704) (lf 127008828350631) (lf 127008828350631)) (lf 94567060045864)) (node (node (lf 2214846487) (lf 1026937269984641108) (lf 2214846487) (lf 2214846487)) (node (lf 927851487757353094) (lf 1103509465611436106) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2056403) (lf 118759604551748) (lf 2056403) (lf 2056403)) (lf 15033171979))) (node (node (node (lf 4630683653) (lf 94564040146984) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128487) (lf 1103472078054785036) (lf 57727649128487) (lf 57727649128487)) (node (lf 696403) (lf 999900281473581064) (lf 696403) (lf 696403)) (lf 3260685)) (node (node (lf 1433739) (lf 94565114265644) (lf 1433739) (lf 1433739)) (node (lf 35737416622121) (lf 1130512368456482842) (lf 35737416622121) (lf 35737416622121)) (node (lf 139653010940062) (lf 1044936278552674324) (lf 139653010940062) (lf 139653010940062)) (lf 3195211)) (node (node (lf 12416458901) (lf 1144019866924957760) (lf 12416458901) (lf 12416458901)) (node (lf 2089147) (lf 1103490771766001706) (lf 2089147) (lf 2089147)) (node (lf 66527500738633) (lf 7969786163542802956324) (lf 66527500738633) (lf 66527500738633)) (lf 1026915282369413164)) (node (node (lf 35736342749213) (lf 123152416637018) (lf 35736342749213) (lf 35736342749213)) (node (lf 12101532535098123534404) (lf 7305541231908302716936) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16712130791) (lf 972886377069330500) (lf 16712130791) (lf 16712130791)) (lf 17046683659))) (node (node (node (lf 1630343) (lf 1144016568389681192) (lf 1630343) (lf 1630343)) (node (lf 102815948431523) (lf 1130488178797658132) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376071191) (lf 5534689831825006821388) (lf 6376071191) (lf 6376071191)) (lf 3244315)) (node (node (lf 9731940489) (lf 12885426228) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 1130514567882424352) (lf 3959857203) (lf 3959857203)) (node (lf 7181475939) (lf 101165136642070) (lf 7181475939) (lf 7181475939)) (lf 3482023)) (node (node (lf 50031738724379) (lf 123158724870216) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557105825) (lf 1130514568956166192) (lf 106115557105825) (lf 106115557105825)) (node (lf 1630361895557480490) (lf 972878685722574886) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 12483354682)) (node (node (lf 123708011454621) (lf 126458870415456) (lf 123708011454621) (lf 123708011454621)) (node (lf 99739700883462732043010058) (lf 6493929528659879837704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 9187586568371679461560) (lf 774704904928591900)))) (node (node (node (node (lf 286731) (lf 7822320292945868685340) (lf 286731) (lf 286731)) (node (lf 29140078370853) (lf 1130485978969063432) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449731147) (lf 7305649318299359805448) (lf 7449731147) (lf 7449731147)) (lf 17114718431)) (node (node (lf 42334217805837) (lf 123152416636968) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511117) (lf 1103472078725873686) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101272265) (lf 828750301761896460) (lf 15101272265) (lf 15101272265)) (lf 3391789)) (node (node (lf 14161240211) (lf 15435874356) (lf 14161240211) (lf 14161240211)) (node (lf 2039993) (lf 1103500666968145956) (lf 2039993) (lf 2039993)) (node (lf 1892455) (lf 891797393312874522) (lf 1892455) (lf 1892455)) (lf 112159246352395)) (node (node (lf 86322065875085) (lf 1144026463994593356) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042086981) (lf 134704670638148) (lf 55531042086981) (lf 55531042086981)) (node (lf 811059) (lf 1071957878195994672) (lf 811059) (lf 811059)) (lf 1117009264881107028))) (node (node (node (lf 1335443) (lf 1144000075715526684) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 1103492968507588616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15101190345) (lf 7453250292487068925960) (lf 15101190345) (lf 15101190345)) (lf 3318163)) (node (node (lf 385041) (lf 837764095804915756) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 1103503964563554326) (lf 7449468967) (lf 7449468967)) (node (lf 630813) (lf 7969885229540465754124) (lf 630813) (lf 630813)) (lf 3522881)) (node (node (lf 1237139) (lf 123157785346106) (lf 1237139) (lf 1237139)) (node (lf 12685107373) (lf 1103492970520854566) (lf 12685107373) (lf 12685107373)) (node (lf 9076870068535266394310) (lf 1044923081460056096) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 125353654517800)) (node (node (lf 6375596055) (lf 8486511196778003169364) (lf 6375596055) (lf 6375596055)) (node (lf 1035941177349128326) (lf 1103512765085892696) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1728691) (lf 972886383511928902) (lf 1728691) (lf 1728691)) (lf 1117018061242564708))) (node (node (node (lf 11074084997) (lf 94565113888808) (lf 11074084997) (lf 11074084997)) (node (lf 57727112224777) (lf 1130496974353940492) (lf 57727112224777) (lf 57727112224777)) (node (lf 116562394103954) (lf 909801896486141960) (lf 116562394103954) (lf 116562394103954)) (lf 3260687)) (node (node (lf 1695879) (lf 125355869110316) (lf 1695879) (lf 1695879)) (node (lf 11215841098488869093392) (lf 1103509462390210586) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1843297) (lf 8191246162823429537812) (lf 1843297) (lf 1843297)) (lf 3359063)) (node (node (lf 14564139157) (lf 918844281186779208) (lf 14564139157) (lf 14564139157)) (node (lf 2089119) (lf 1103500667370799146) (lf 2089119) (lf 2089119)) (node (lf 108807751456828358694338600) (lf 1044936279626416164) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 11543863340)) (node (node (lf 10625756967207516225564) (lf 15301640282) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 13490512009) (lf 5534689829625983565832) (lf 13490512009) (lf 13490512009)) (node (lf 2023655) (lf 1044953867785797700) (lf 2023655) (lf 2023655)) (lf 954848888546983964))) (node (node (node (lf 9740205138888510980100) (lf 13422362664) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 837764100167843978) (lf 1103473178103300116) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12618104419557378146326) (lf 6124985642184786214924) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 3211553)) (node (node (lf 10805715081) (lf 112156226453556) (lf 10805715081) (lf 10805715081)) (node (lf 1466515) (lf 1130531060557086752) (lf 1466515) (lf 1466515)) (node (lf 15369789603) (lf 1044936278686892054) (lf 15369789603) (lf 15369789603)) (lf 3375481)) (node (node (lf 102815008792731) (lf 125357748158536) (lf 102815008792731) (lf 102815008792731)) (node (lf 9445602263833815416992) (lf 1103509463866605616) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 130307430383788) (lf 891803990382641190) (lf 130307430383788) (lf 130307430383788)) (lf 1116994971498381370)) (node (node (lf 8265006124671624773776) (lf 136354475212896) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 927853687049044106) (lf 7453160220494521352200) (lf 927853687049044106) (lf 927853687049044106)) (lf 2105595) (lf 918820090991247388)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150485866255372320796) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 1130493675550572552) (lf 55528894275589) (lf 55528894275589)) (node (lf 1695947) (lf 6272640657369000624136) (lf 1695947) (lf 1695947)) (lf 17249067201)) (node (node (lf 95118293082253) (lf 1117018059967332392) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 1130496975025029142) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107521051) (lf 828753600296828940) (lf 6107521051) (lf 6107521051)) (lf 3260721)) (node (node (lf 10182836931262867980292) (lf 7527136375461634375738) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 172627285393450) (lf 1103512761596231716) (lf 172627285393450) (lf 172627285393450)) (node (lf 61029808136231) (lf 7305649331493499338784) (lf 61029808136231) (lf 61029808136231)) (lf 954848891969896476)) (node (node (lf 103914386137229) (lf 9371954907919625748556) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 1130514570432561222) (lf 1630279) (lf 1630279)) (node (lf 2056437) (lf 1044931877553078320) (lf 2056437) (lf 2056437)) (lf 737287))) (node (node (node (lf 1089541) (lf 9150593952646429409308) (lf 1089541) (lf 1089541)) (node (lf 11745419427) (lf 1130525561388253192) (lf 11745419427) (lf 11745419427)) (node (lf 15101141137) (lf 7305703361494888349704) (lf 15101141137) (lf 15101141137)) (lf 3211529)) (node (node (lf 647215) (lf 8265042159511796252716) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 1130491477735243802) (lf 16040468655) (lf 16040468655)) (node (lf 8523620447) (lf 828747003763834900) (lf 8523620447) (lf 8523620447)) (lf 3342661)) (node (node (lf 14563860629) (lf 1144016568390074426) (lf 14563860629) (lf 14563860629)) (node (lf 12684992669) (lf 1130525563401519142) (lf 12684992669) (lf 12684992669)) (node (lf 9076870068535266164902) (lf 828753601907441700) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 327691)) (node (node (lf 14966595743) (lf 125358553464916) (lf 14966595743) (lf 14966595743)) (node (lf 40136939708425) (lf 1103512766159634536) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007253) (lf 999910180299456586) (lf 2007253) (lf 2007253)) (lf 1117019160485757030))) (node (node (node (lf 1105927) (lf 123151745187880) (lf 1105927) (lf 1105927)) (node (lf 58827831877675) (lf 138001058463756) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933972254741) (lf 7969885227341442498568) (lf 48933972254741) (lf 48933972254741)) (lf 3227925)) (node (node (lf 7600842271574581133446) (lf 11543593004) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 1130493677161185312) (lf 106114751766673) (lf 106114751766673)) (node (lf 17248821471) (lf 720658408315027478) (lf 17248821471) (lf 17248821471)) (lf 3391845)) (node (node (lf 14564139145) (lf 8265096218100487585864) (lf 14564139145) (lf 14564139145)) (node (lf 21475368992) (lf 1103512761998884906) (lf 21475368992) (lf 21475368992)) (node (lf 136904835899593) (lf 828755801064947750) (lf 136904835899593) (lf 136904835899593)) (lf 125353654517812)) (node (node (lf 10805829789) (lf 868442) (lf 10805829789) (lf 10805829789)) (node (lf 14564270217) (lf 7305577260705321746440) (lf 14564270217) (lf 14564270217)) (lf 206716307161176) (lf 10469310492))) (node (node (node (lf 13490069641) (lf 1026932871938015272) (lf 13490069641) (lf 13490069641)) (node (lf 26941055131661) (lf 138001058529300) (lf 26941055131661) (lf 26941055131661)) (node (lf 8120901717) (lf 666609715228344332) (lf 8120901717) (lf 8120901717)) (lf 3162407)) (node (node (lf 1319057) (lf 1008922871206674484) (lf 1319057) (lf 1319057)) (node (lf 169328347856916) (lf 1103475378200330276) (lf 169328347856916) (lf 169328347856916)) (node (lf 57731139018789) (lf 1044917583901917206) (lf 57731139018789) (lf 57731139018789)) (lf 3473785)) (node (node (lf 837755303000948874) (lf 139651399532616) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 5033746499) (lf 134703463465030) (lf 5033746499) (lf 5033746499)) (node (lf 69826438324303) (lf 8191246172719034187814) (lf 69826438324303) (lf 69826438324303)) (lf 109960223211592)) (node (node (lf 2886000675) (lf 15301689444) (lf 2886000675) (lf 2886000675)) (node (lf 113263322349706) (lf 5903651732698609958920) (lf 113263322349706) (lf 113263322349706)) (lf 2105581) (lf 1026906483658752028)))) (node (node (node (node (lf 1335429) (lf 112160655638556) (lf 1335429) (lf 1335429)) (node (lf 94569074278532) (lf 1103478674856214536) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893198023) (lf 7305658325498614562824) (lf 13893198023) (lf 13893198023)) (lf 1157564758855778496)) (node (node (lf 112710479093893) (lf 139646433312808) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 138001058545686) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 745557) (lf 8560054939110678544396) (lf 745557) (lf 745557)) (lf 3473717)) (node (node (lf 117108525670547) (lf 918836584605384762) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685107371) (lf 1103478676869480486) (lf 12685107371) (lf 12685107371)) (node (lf 131407277777063) (lf 7305703374689027883040) (lf 131407277777063) (lf 131407277777063)) (lf 10470121500)) (node (node (lf 846763051944411276) (lf 1117004865827848268) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217785703672605851654) (lf 1103509465343000646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023651) (lf 8191327243009885143088) (lf 2023651) (lf 2023651)) (lf 136348502523994))) (node (node (node (lf 4630585349) (lf 1144000075715657756) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 1130484879725854732) (lf 26940786663461) (lf 26940786663461)) (node (lf 123159128408208) (lf 101164197117960) (lf 123159128408208) (lf 123159128408208)) (lf 3326217)) (node (node (lf 1302673) (lf 116559775957036) (lf 1302673) (lf 1302673)) (node (lf 1433767) (lf 1130500273828397082) (lf 1433767) (lf 1433767)) (node (lf 140202833862863) (lf 828753600833699860) (lf 140202833862863) (lf 140202833862863)) (lf 3293511)) (node (node (lf 12416376969) (lf 1026926275271098432) (lf 12416376969) (lf 12416376969)) (node (lf 17114341551) (lf 1103478677137915946) (lf 17114341551) (lf 17114341551)) (node (lf 57731273498697) (lf 828755800930730020) (lf 57731273498697) (lf 57731273498697)) (lf 139647037456424)) (node (node (lf 1302679) (lf 1117009263874359380) (lf 1302679) (lf 1302679)) (node (lf 57730333745221) (lf 5682227753418909384712) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523800679) (lf 1071975470918910040) (lf 8523800679) (lf 8523800679)) (lf 16644104312))) (node (node (node (lf 581639) (lf 102260621656104) (lf 581639) (lf 581639)) (node (lf 90068884478223274941366282) (lf 1130525561656688652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1098997070630109332) (lf 8191264170624869285896) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3277079)) (node (node (lf 3288473613) (lf 139649520484396) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 1130500274231050272) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101272225) (lf 747680006079299606) (lf 15101272225) (lf 15101272225)) (lf 3391851)) (node (node (lf 972878684649324680) (lf 109958277054536) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953526433) (lf 134701986119728) (lf 12953526433) (lf 12953526433)) (node (lf 136355080093896) (lf 8560081975002093977638) (lf 136355080093896) (lf 136355080093896)) (lf 136348770959412)) (node (node (lf 12953329821) (lf 17046683738) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 5903633718300100444168) (lf 1663051) (lf 1663051)) (lf 136904835801273) (lf 774704903854850076))) (node (node (node (lf 221195) (lf 1026937269984591912) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 1103500665894404116) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526426865737) (lf 8191020978444014092300) (lf 66526426865737) (lf 66526426865737)) (lf 3309863)) (node (node (lf 1812111379) (lf 737332) (lf 1812111379) (lf 1812111379)) (node (lf 1515671) (lf 134702523777060) (lf 1515671) (lf 1515671)) (node (lf 1603336999258325028) (lf 828750302701420570) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3416479)) (node (node (lf 18143888236557) (lf 8486457149184428113996) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 134704671424600) (lf 14161633475) (lf 14161633475)) (node (lf 139654017630414) (lf 999900283755282474) (lf 139654017630414) (lf 139654017630414)) (lf 954875280248963148)) (node (node (lf 11476967587) (lf 139653412798566) (lf 11476967587) (lf 11476967587)) (node (lf 5167947789) (lf 7453205256490795139080) (lf 5167947789) (lf 5167947789)) (lf 1941693) (lf 837755298638151708))))) (node (node (node (node (node (lf 286725) (lf 9371783744745506291740) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 1103463281693196296) (lf 15235113123) (lf 15235113123)) (node (lf 1695823) (lf 6493992579054663139336) (lf 1695823) (lf 1695823)) (lf 210015244697694)) (node (node (lf 1400971) (lf 7114276904) (lf 1400971) (lf 1400971)) (node (lf 130303739125901) (lf 1130534358286712852) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564368585) (lf 828747003226963980) (lf 14564368585) (lf 14564368585)) (lf 3244331)) (node (node (lf 14161191059) (lf 15301640244) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675349635222) (lf 1130512369127571492) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1099005867797004452) (lf 7305676349792728727578) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3539327)) (node (node (lf 88521223397525) (lf 112157300310092) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734412161093) (lf 134706147819630) (lf 46734412161093) (lf 46734412161093)) (node (lf 1144045712428351662) (lf 909828291610361904) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1008922873824018516))) (node (node (node (lf 1204363) (lf 85769021243420) (lf 1204363) (lf 1204363)) (node (lf 125355869642884) (lf 137997836648456) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040845519) (lf 8781397851398063046664) (lf 16040845519) (lf 16040845519)) (lf 3227907)) (node (node (lf 7527046280383705464964) (lf 11543150636) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 1130514567211335702) (lf 7449485359) (lf 7449485359)) (node (lf 794653) (lf 999900281742016524) (lf 794653) (lf 794653)) (lf 3375425)) (node (node (lf 954848892909928580) (lf 1035930175722438714) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102816351084699) (lf 137999849914406) (lf 102816351084699) (lf 102816351084699)) (node (lf 135805726941383) (lf 891800691847757856) (lf 135805726941383) (lf 135805726941383)) (lf 94560953106443)) (node (node (lf 6375612447) (lf 14227816532) (lf 6375612447) (lf 6375612447)) (node (lf 8486430125394151096454) (lf 1130534361910591562) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056371) (lf 122058139484228) (lf 2056371) (lf 2056371)) (lf 1035953267949748324))) (node (node (node (lf 4630814725) (lf 1008900880973791272) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241161) (lf 1130493675819008012) (lf 57727112241161) (lf 57727112241161)) (node (lf 745555) (lf 1044936277747367944) (lf 745555) (lf 745555)) (lf 3162383)) (node (node (lf 1695883) (lf 11543461932) (lf 1695883) (lf 1695883)) (node (lf 35737416605737) (lf 1130514567479771162) (lf 35737416605737) (lf 35737416605737)) (node (lf 1144037465621381278) (lf 891794094777991188) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3244363)) (node (node (lf 14563942549) (lf 136352327729216) (lf 14563942549) (lf 14563942549)) (node (lf 17114292399) (lf 1130512369530224682) (lf 17114292399) (lf 17114292399)) (node (lf 66527500738601) (lf 8560081973902582349860) (lf 66527500738601) (lf 66527500738601)) (lf 1035922481624170540)) (node (node (lf 53330676293661) (lf 15033172058) (lf 53330676293661) (lf 53330676293661)) (node (lf 12101532535098123534344) (lf 7453115184498247565320) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 2040055) (lf 999907975236206660) (lf 2040055) (lf 2040055)) (lf 774704900767809564))) (node (node (node (lf 1122313) (lf 918844280247222312) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 1130491477332590612) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973270551) (lf 5682263784414951669772) (lf 5973270551) (lf 5973270551)) (lf 3277083)) (node (node (lf 10805715085) (lf 109957203165236) (lf 10805715085) (lf 10805715085)) (node (lf 3557187603) (lf 1103500666699710496) (lf 3557187603) (lf 3557187603)) (node (lf 7181492323) (lf 891813891356016662) (lf 7181492323) (lf 7181492323)) (lf 3359091)) (node (node (lf 50031738740763) (lf 9150593976835685220424) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115288670369) (lf 1103500667773452336) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906676941) (lf 999900283486847014) (lf 15906676941) (lf 15906676941)) (lf 12482723851)) (node (node (lf 12953329809) (lf 9371981940512506298464) (lf 12953329809) (lf 12953329809)) (node (lf 99740291179273090748661770) (lf 828744803935240200) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 9445854496202495295672) (lf 94568469331996)))) (node (node (node (node (lf 286739) (lf 900805693421453340) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 1130488177992351752) (lf 55528357437477) (lf 55528357437477)) (node (lf 6375989319) (lf 7453223270889304653832) (lf 6375989319) (lf 6375989319)) (lf 9445881521099734106334)) (node (node (lf 80999653353768227677749252) (lf 15033172008) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 1130493676490096662) (lf 130304007577741) (lf 130304007577741)) (node (lf 16711950553) (lf 7305631306099873546252) (lf 16711950553) (lf 16711950553)) (lf 3178801)) (node (node (lf 7748434236364146507923) (lf 868404) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 1103503965503078436) (lf 16711688377) (lf 16711688377)) (node (lf 61029942616135) (lf 7453376403172240179226) (lf 61029942616135) (lf 61029942616135)) (lf 116557292929035)) (node (node (lf 103914386186381) (lf 8412724216084984234060) (lf 103914386186381) (lf 103914386186381)) (node (lf 97926090784102505085681668) (lf 134705744511044) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 679987) (lf 891809487940780080) (lf 679987) (lf 679987)) (lf 1117009265149542484))) (node (node (node (lf 1597587) (lf 8412724189696705167388) (lf 1597587) (lf 1597587)) (node (lf 10847144904496058220550) (lf 1130514566271811592) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15101173961) (lf 8191120055436793167880) (lf 15101173961) (lf 15101173961)) (lf 3449251)) (node (node (lf 253963) (lf 102266124582956) (lf 253963) (lf 253963)) (node (lf 11879702699) (lf 1130525562327777302) (lf 11879702699) (lf 11879702699)) (node (lf 1826911) (lf 675621312529612820) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 10805764245) (lf 125356808634426) (lf 10805764245) (lf 10805764245)) (node (lf 12685107357) (lf 1130514568285077542) (lf 12685107357) (lf 12685107357)) (node (lf 9076870068535266394278) (lf 7453376406470775062560) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 126450682626059)) (node (node (lf 10805829787) (lf 123159530176596) (lf 10805829787) (lf 10805829787)) (node (lf 1646665) (lf 1130534362850115672) (lf 1646665) (lf 1646665)) (node (lf 9224480056518695862450) (lf 999907981276201030) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 15436144742))) (node (node (node (lf 10000375941) (lf 11543085096) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128457) (lf 1103478675124649996) (lf 57727649128457) (lf 57727649128457)) (node (lf 1744981) (lf 972852292208853000) (lf 1744981) (lf 1744981)) (lf 3293455)) (node (node (lf 1433759) (lf 9150611975841031946284) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 1130531060154433562) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332690018337) (lf 8560181044298291658772) (lf 53332690018337) (lf 53332690018337)) (lf 3424599)) (node (node (lf 12416458889) (lf 112163608428616) (lf 12416458889) (lf 12416458889)) (node (lf 1144019870952046750) (lf 1103503965905731626) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 136904835916005) (lf 891802890871013412) (lf 136904835916005) (lf 136904835916005)) (lf 1116987274916986924)) (node (node (lf 87046201075363972919820304) (lf 126450951569498) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 119310502125705) (lf 5903624711100845686792) (lf 119310502125705) (lf 119310502125705)) (node (lf 2039929) (lf 8191327255104513048646) (lf 2039929) (lf 2039929)) (lf 85767947091996))) (node (node (node (lf 79791760605864921497911300) (lf 954875276826345512) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 837765199679471754) (lf 1130496974890811412) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1777753) (lf 6272559594774731063308) (lf 1777753) (lf 1777753)) (lf 3244321)) (node (node (lf 11879456905) (lf 1008918473160097844) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 1130534359092019232) (lf 12550824099) (lf 12550824099)) (node (lf 15504007363) (lf 891795194289618966) (lf 15504007363) (lf 15504007363)) (lf 3408249)) (node (node (lf 6862900449933387776138) (lf 9150611991234194735176) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1597507) (lf 1130531061630828592) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 972868784883269670) (lf 1957999) (lf 1957999)) (lf 1035933476740448320)) (node (node (lf 1335331) (lf 139653010145376) (lf 1335331) (lf 1335331)) (node (lf 927853687049044106) (lf 7969669054559328321544) (lf 927853687049044106) (lf 927853687049044106)) (lf 2056429) (lf 954848888547082268)))) (node (node (node (node (lf 1106053) (lf 918820091930968092) (lf 1106053) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 1103473177297993736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695943) (lf 6494001586253917896712) (lf 1695943) (lf 1695943)) (lf 17249018081)) (node (node (lf 112710479126669) (lf 1144039658134208552) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486564) (lf 1103478675795738646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232909840411) (lf 7305658327697637818380) (lf 52232909840411) (lf 52232909840411)) (lf 3309873)) (node (node (lf 10182981046450943836164) (lf 7822284280641524072506) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 172627285393434) (lf 1130534359360454692) (lf 172627285393434) (lf 172627285393434)) (node (lf 108203214782563847118798918) (lf 828753601639006240) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 85771235835932)) (node (node (lf 720662262378037388) (lf 125358016593996) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5302198343) (lf 1103500669249847366) (lf 5302198343) (lf 5302198343)) (node (lf 2007267) (lf 7969885249331675054128) (lf 2007267) (lf 2007267)) (lf 1106010))) (node (node (node (lf 872488965) (lf 9371954881531346681884) (lf 872488965) (lf 872488965)) (node (lf 15503515811) (lf 1103509461182251016) (lf 15503515811) (lf 15503515811)) (node (lf 123159128408264) (lf 7453277314084833198088) (lf 123159128408264) (lf 123159128408264)) (lf 3227913)) (node (node (lf 81605370723245044590002182) (lf 109962706092076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 1130493676758532122) (lf 11745452199) (lf 11745452199)) (node (lf 6510338079) (lf 6272613642368306118676) (lf 6510338079) (lf 6510338079)) (lf 3162439)) (node (node (lf 10805764233) (lf 109964048269376) (lf 10805764233) (lf 10805764233)) (node (lf 1581243) (lf 1103509463195516966) (lf 1581243) (lf 1581243)) (node (lf 9076870067985174806694) (lf 7305658340891777351716) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1138728)) (node (node (lf 10671579287) (lf 9150611997831264501844) (lf 10671579287) (lf 10671579287)) (node (lf 57730333745223) (lf 1130534363923857512) (lf 57730333745223) (lf 57730333745223)) (node (lf 8523817079) (lf 1044946176573243466) (lf 8523817079) (lf 8523817079)) (lf 1117019160754192486))) (node (node (node (lf 73735) (lf 426024) (lf 73735) (lf 73735)) (node (lf 58827831894059) (lf 1130512367516958732) (lf 58827831894059) (lf 58827831894059)) (node (lf 5704818709) (lf 8191246156226359771144) (lf 5704818709) (lf 5704818709)) (lf 3162391)) (node (node (lf 1187857) (lf 1116987273641803820) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 1130494776672829472) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101321377) (lf 7305631311597431685142) (lf 15101321377) (lf 15101321377)) (lf 3457381)) (node (node (lf 828750302433935496) (lf 116561655005256) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 175926222913568) (lf 1130534359763107882) (lf 175926222913568) (lf 175926222913568)) (node (lf 136355080093924) (lf 828759099599880230) (lf 136355080093924) (lf 136355080093924)) (lf 126453166161972)) (node (node (lf 123705863954589) (lf 136347495776346) (lf 123705863954589) (lf 123705863954589)) (node (lf 15638012041) (lf 7969660047360073564168) (lf 15638012041) (lf 15638012041)) (lf 206716307046488) (lf 774704901304713244))) (node (node (node (lf 900799099506311300) (lf 13690830888) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 24741897609229) (lf 134700107071508) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510288969) (lf 7305577262904345001996) (lf 6510288969) (lf 6510288969)) (lf 3211559)) (node (node (lf 1450129) (lf 14227767348) (lf 1450129) (lf 1450129)) (node (lf 1387137825643986964) (lf 1130496975964553252) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1603338648727339076) (lf 7969885235038023893014) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3539321)) (node (node (lf 837756402512576650) (lf 954875277229064268) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13624729795) (lf 138001998348358) (lf 13624729795) (lf 13624729795)) (node (lf 69826438291535) (lf 828759099868315690) (lf 69826438291535) (lf 69826438291535)) (lf 1026930675263766600)) (node (node (lf 3422871587) (lf 136354743648356) (lf 3422871587) (lf 3422871587)) (node (lf 1679437) (lf 693629113969360904) (lf 1679437) (lf 1679437)) (lf 2105533) (lf 85769020932124)))) (node (node (node (node (lf 1597573) (lf 8412670146501176623132) (lf 1597573) (lf 1597573)) (node (lf 125355869642914) (lf 1130500272620437512) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972619) (lf 7453232278088559411208) (lf 14966972619) (lf 14966972619)) (lf 3162371)) (node (node (lf 112711552835717) (lf 16643981352) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488437388) (lf 134700241289238) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 745549) (lf 828759097855049740) (lf 745549) (lf 745549)) (lf 3522869)) (node (node (lf 10537312389) (lf 8265060181606887161914) (lf 10537312389) (lf 10537312389)) (node (lf 12685107355) (lf 1130500274633703462) (lf 12685107355) (lf 12685107355)) (node (lf 135805324288199) (lf 891813892027105312) (lf 135805324288199) (lf 135805324288199)) (lf 1116978478555529244)) (node (node (lf 846764701413179532) (lf 136353133035596) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 113812943986883) (lf 1130534361642156102) (lf 113812943986883) (lf 113812943986883)) (node (lf 2023635) (lf 8560262124484747264048) (lf 2023635) (lf 2023635)) (lf 136348770959450))) (node (node (node (lf 1409392645) (lf 136349911810076) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 1130485979237498892) (lf 22542605918217) (lf 22542605918217)) (node (lf 123159128375440) (lf 891813890416492552) (lf 123159128375440) (lf 123159128375440)) (lf 3178765)) (node (node (lf 1433745) (lf 9150539918246993887276) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 138001058578458) (lf 16040452263) (lf 16040452263)) (node (lf 140202833862815) (lf 7305658332095684329492) (lf 140202833862815) (lf 140202833862815)) (lf 3342663)) (node (node (lf 14563860617) (lf 125357211287616) (lf 14563860617) (lf 14563860617)) (node (lf 17114341535) (lf 1130500274902138922) (lf 17114341535) (lf 17114341535)) (node (lf 57731273498665) (lf 8560054952304818077732) (lf 57731273498665) (lf 57731273498665)) (lf 954857688062918700)) (node (node (lf 14966579351) (lf 136353669906516) (lf 14966579351) (lf 14966579351)) (node (lf 48933166948361) (lf 5903588682303826657288) (lf 48933166948361) (lf 48933166948361)) (node (lf 1040503) (lf 1044957171689521246) (lf 1040503) (lf 1040503)) (lf 16643981323))) (node (node (node (lf 1122439) (lf 1035930175722176552) (lf 1122439) (lf 1122439)) (node (lf 90068884532267570048622602) (lf 1103509461450686476) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 134154714497172) (lf 8191327221019652587528) (lf 134154714497172) (lf 134154714497172)) (lf 3293463)) (node (node (lf 2214731785) (lf 102261695397940) (lf 2214731785) (lf 2214731785)) (node (lf 105564995960976) (lf 134702523744288) (lf 105564995960976) (lf 105564995960976)) (node (lf 17248821409) (lf 7305658333195195957270) (lf 17248821409) (lf 17248821409)) (lf 3285391)) (node (node (lf 972878685320429704) (lf 13422510152) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953460897) (lf 138000521003056) (lf 12953460897) (lf 12953460897)) (node (lf 136355080077512) (lf 101166210383910) (lf 136355080077512) (lf 136355080077512)) (lf 954865384644313146)) (node (node (lf 15100813469) (lf 1144050653250650202) (lf 15100813469) (lf 15100813469)) (node (lf 50033081294923) (lf 6051207670890045292552) (lf 50033081294923) (lf 50033081294923)) (lf 9445854497302812360920) (lf 8264916049926136627228))) (node (node (node (lf 352267) (lf 14227767336) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 1130525562193559572) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709622493385) (lf 8559955859918876213260) (lf 123709622493385) (lf 123709622493385)) (lf 3326247)) (node (node (lf 1812127763) (lf 123152416636980) (lf 1812127763) (lf 1812127763)) (node (lf 12416508055) (lf 138001058660388) (lf 12416508055) (lf 12416508055)) (node (lf 1603338648727093284) (lf 7305631313796454940698) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3359103)) (node (node (lf 2214830107) (lf 116561923440716) (lf 2214830107) (lf 2214830107)) (node (lf 15235375299) (lf 134705074077790) (lf 15235375299) (lf 15235375299)) (node (lf 139654017630382) (lf 1044936280029069354) (lf 139654017630382) (lf 139654017630382)) (lf 1026932874287022156)) (node (node (lf 12013838499) (lf 16643981418) (lf 12013838499) (lf 12013838499)) (node (lf 15906480331) (lf 7969714090555602108424) (lf 15906480331) (lf 15906480331)) (lf 1153058959936815292) (lf 8264979100320919928860))))) (node (node (node (node (node (lf 548869) (lf 864776897476165660) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 1130484879457419272) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214727) (lf 828752500516749320) (lf 5302214727) (lf 5302214727)) (lf 210015244632158)) (node (node (lf 1663115) (lf 737320) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 1130488178931875862) (lf 97318390243469) (lf 97318390243469)) (node (lf 16711885013) (lf 7305604284502109274124) (lf 16711885013) (lf 16711885013)) (lf 3260715)) (node (node (lf 10403111059) (lf 1117018059967332404) (lf 10403111059) (lf 10403111059)) (node (lf 1581241) (lf 1103492970386636836) (lf 1581241) (lf 1581241)) (node (lf 1099008066820260004) (lf 999900282681540634) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 85771235328007)) (node (node (lf 88521223397517) (lf 13690945612) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505183301) (lf 138004682702958) (lf 55530505183301) (lf 55530505183301)) (node (lf 974947) (lf 999900284157935664) (lf 974947) (lf 974947)) (lf 1026937272333533268))) (node (node (node (lf 1335435) (lf 10469720092) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 1103490769484300296) (lf 1368103) (lf 1368103)) (node (lf 13893214409) (lf 828755799051681800) (lf 13893214409) (lf 13893214409)) (lf 3252619)) (node (node (lf 139271) (lf 1116987273641361452) (lf 139271) (lf 139271)) (node (lf 3154468903) (lf 1103500666028621846) (lf 3154468903) (lf 3154468903)) (node (lf 696397) (lf 1044936278015803404) (lf 696397) (lf 696397)) (lf 3408193)) (node (node (lf 1237015) (lf 102261695660090) (lf 1237015) (lf 1237015)) (node (lf 9224218816401005428890) (lf 1103490771497566246) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 131407143297191) (lf 972865486348386336) (lf 131407143297191) (lf 131407143297191)) (lf 94567328481320)) (node (node (lf 2080595991) (lf 1117009263874228308) (lf 2080595991) (lf 2080595991)) (node (lf 1035937878814244998) (lf 1103503968992739416) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859795) (lf 127555697705028) (lf 1859795) (lf 1859795)) (lf 15301927012))) (node (node (node (lf 9463472261) (lf 1026915279751708712) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 1130494775330652172) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916739) (lf 1071957875511640072) (lf 14295916739) (lf 14295916739)) (lf 3211535)) (node (node (lf 1302663) (lf 1008900881645305900) (lf 1302663) (lf 1302663)) (node (lf 35737416572945) (lf 1130522264061280282) (lf 35737416572945) (lf 35737416572945)) (node (lf 1144037465621381278) (lf 972858889278619668) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3260747)) (node (node (lf 12416360585) (lf 139650862661696) (lf 12416360585) (lf 12416360585)) (node (lf 17114292383) (lf 1103492970789290026) (lf 17114292383) (lf 17114292383)) (node (lf 57731139051561) (lf 891813892295540772) (lf 57731139051561) (lf 57731139051561)) (lf 94567328989228)) (node (node (lf 10625612834976808796176) (lf 1117015860944044122) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14564270279) (lf 7969624018563054534664) (lf 14564270279) (lf 14564270279)) (node (lf 17114783975) (lf 1044943972181000260) (lf 17114783975) (lf 17114783975)) (lf 85765396955164))) (node (node (node (lf 40134926016521) (lf 954873077803057192) (lf 40134926016521) (lf 40134926016521)) (node (lf 783720904639398026) (lf 1103472078591655956) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375923735) (lf 5903624713299868942348) (lf 6375923735) (lf 6375923735)) (lf 3326235)) (node (node (lf 11879456909) (lf 1008916274136809524) (lf 11879456909) (lf 11879456909)) (node (lf 1532083) (lf 1130525562998865952) (lf 1532083) (lf 1532083)) (node (lf 15504023779) (lf 972878684648833046) (lf 15504023779) (lf 15504023779)) (lf 3391859)) (node (node (lf 85231410240267290920763402) (lf 9371954905720602493000) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197695665) (lf 1103503966308384816) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676909) (lf 1044936279760633894) (lf 15906676909) (lf 15906676909)) (lf 12483387450)) (node (node (lf 15101075617) (lf 15033253984) (lf 15101075617) (lf 15101075617)) (node (lf 99740291233317385855918090) (lf 675614715459846152) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2089211) (lf 9150359765465805717532)))) (node (node (node (node (lf 548883) (lf 900805694495195164) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 1130491476527284232) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449731143) (lf 7969732104954111623176) (lf 7449731143) (lf 7449731143)) (lf 17249067257)) (node (node (lf 81000833945388945089052676) (lf 1117015860944044072) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 1130494776001740822) (lf 103915460010125) (lf 103915460010125)) (node (lf 16711885001) (lf 828752500785184780) (lf 16711885001) (lf 16711885001)) (lf 3211569)) (node (node (lf 1220629) (lf 136347495776308) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 1130525563267301412) (lf 1531963) (lf 1531963)) (node (lf 61029942616103) (lf 7969885237237047148570) (lf 61029942616103) (lf 61029942616103)) (lf 1105931)) (node (node (lf 88521223348365) (lf 8486511192379956658252) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681079912863791333380) (lf 138004279394372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1666396739890462770) (lf 972874282441408560) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 126453166162010))) (node (node (node (lf 1597603) (lf 1008892085552283676) (lf 1597603) (lf 1597603)) (node (lf 10847144907794660253702) (lf 1103500665089097736) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13758963857) (lf 828759097586614280) (lf 13758963857) (lf 13758963857)) (lf 3383707)) (node (node (lf 385055) (lf 864785693569187884) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 1103509462121775126) (lf 11879702695) (lf 11879702695)) (node (lf 6510338139) (lf 7305586274501646270484) (lf 6510338139) (lf 6510338139)) (lf 3195205)) (node (node (lf 10134659209) (lf 12483117114) (lf 10134659209) (lf 10134659209)) (node (lf 12953559213) (lf 1103500667102363686) (lf 12953559213) (lf 12953559213)) (node (lf 8781695141208057757862) (lf 7969885240535582031904) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 126453166161960)) (node (node (lf 10805829783) (lf 9150593983432754987092) (lf 10805829783) (lf 10805829783)) (node (lf 48933166964805) (lf 1103509466953613406) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040053) (lf 1044943977549987910) (lf 2040053) (lf 2040053)) (lf 15435874315))) (node (node (node (lf 11074117765) (lf 1116987273641295912) (lf 11074117765) (lf 11074117765)) (node (lf 10920940892388331913224) (lf 1130500272888872972) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5973385285) (lf 999873890375729160) (lf 5973385285) (lf 5973385285)) (lf 3326223)) (node (node (lf 1695903) (lf 9371972904725949218860) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681310224) (lf 1130534358689366042) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15101321433) (lf 693636810550755350) (lf 15101321433) (lf 15101321433)) (lf 3391835)) (node (node (lf 14563942537) (lf 9150503904843137646664) (lf 14563942537) (lf 14563942537)) (node (lf 1581121) (lf 1130525563669954602) (lf 1581121) (lf 1581121)) (node (lf 128108608659657) (lf 1044925280483311652) (lf 128108608659657) (lf 128108608659657)) (lf 1144008872681259052)) (node (node (lf 10625756967207516225552) (lf 15435874394) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 128106595147913) (lf 828743704423596040) (lf 128106595147913) (lf 128106595147913)) (node (lf 1693419988264484952) (lf 8560262136579375169606) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 1008892084880736284))) (node (node (node (lf 9740205152082650513412) (lf 112156226453544) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1417261) (lf 1103478675661520916) (lf 1417261) (lf 1417261)) (node (lf 6510288981) (lf 6493920523659648335884) (lf 6510288981) (lf 6510288981)) (lf 3277089)) (node (node (lf 1187977) (lf 13690830900) (lf 1187977) (lf 1187977)) (node (lf 12550824083) (lf 1103473179177041956) (lf 12550824083) (lf 12550824083)) (node (lf 15504007331) (lf 972859988790247446) (lf 15504007331) (lf 15504007331)) (lf 3424633)) (node (node (lf 711654513434574986) (lf 126457259802696) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4765294659) (lf 1130534360165761072) (lf 4765294659) (lf 4765294659)) (node (lf 69826438324327) (lf 999890383050145830) (lf 69826438324327) (lf 69826438324327)) (lf 12886007872)) (node (node (lf 2617548835) (lf 9372063005305799114848) (lf 2617548835) (lf 2617548835)) (node (lf 113263389532298) (lf 8191029983444245594120) (lf 113263389532298) (lf 113263389532298)) (lf 2056381) (lf 85767947190300)))) (node (node (node (node (lf 1138821) (lf 8412634117704157593628) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 1130494775062216712) (lf 125905692565667) (lf 125905692565667)) (node (lf 1827023) (lf 828753600028393480) (lf 1827023) (lf 1827023)) (lf 17249018049)) (node (node (lf 112711552868493) (lf 15435874344) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 1130500273559961622) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12765570287405265141786) (lf 828755799320117260) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3375413)) (node (node (lf 10537312403) (lf 105565599039546) (lf 10537312403) (lf 10537312403)) (node (lf 172627285327898) (lf 1103475378334548006) (lf 172627285327898) (lf 172627285327898)) (node (lf 128108608643271) (lf 7305658338692754096160) (lf 128108608643271) (lf 128108608643271)) (lf 10470088732)) (node (node (lf 846764701413228692) (lf 9150611993433217990732) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 6912811079) (lf 1103503967784779846) (lf 6912811079) (lf 6912811079)) (node (lf 2007219) (lf 8191246178216592326704) (lf 2007219) (lf 2007219)) (lf 737291))) (node (node (node (lf 1409359877) (lf 125354795368476) (lf 1409359877) (lf 1409359877)) (node (lf 15503581351) (lf 1130534357481406472) (lf 15503581351) (lf 15503581351)) (node (lf 1008919579920498832) (lf 7969786148149640167432) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 3260681)) (node (node (lf 1187979) (lf 918828888023990316) (lf 1187979) (lf 1187979)) (node (lf 1433771) (lf 1130494776270176282) (lf 1433771) (lf 1433771)) (node (lf 8523604059) (lf 828750302298767380) (lf 8523604059) (lf 8523604059)) (lf 3211591)) (node (node (lf 12416458903) (lf 116561118134336) (lf 12416458903) (lf 12416458903)) (node (lf 1581215) (lf 1103512761730449446) (lf 1581215) (lf 1581215)) (node (lf 1908841) (lf 7969741127546529169444) (lf 1908841) (lf 1908841)) (lf 136348502523944)) (node (node (lf 1302683) (lf 126458065109076) (lf 1302683) (lf 1302683)) (node (lf 48933166964745) (lf 5460866824533992112136) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121147495) (lf 999917876880851032) (lf 8121147495) (lf 8121147495)) (lf 1138794))) (node (node (node (lf 188423) (lf 136347495333928) (lf 188423) (lf 188423)) (node (lf 58827831861283) (lf 1130514566540247052) (lf 58827831861283) (lf 58827831861283)) (node (lf 134154915848402) (lf 8560181037701221892104) (lf 134154915848402) (lf 134154915848402)) (lf 3211543)) (node (node (lf 1140957193) (lf 1144008871808679980) (lf 1140957193) (lf 1140957193)) (node (lf 105564995961004) (lf 1130496975696117792) (lf 105564995961004) (lf 105564995961004)) (node (lf 141302345490593) (lf 828752501456273430) (lf 141302345490593) (lf 141302345490593)) (lf 3457383)) (node (node (lf 972865490509791368) (lf 9150539933640156676168) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953559201) (lf 134702523875376) (lf 12953559201) (lf 12953559201)) (node (lf 128108541542600) (lf 7305703377987562766374) (lf 128108541542600) (lf 128108541542600)) (lf 1105972)) (node (node (lf 15100813471) (lf 139646433312858) (lf 15100813471) (lf 15100813471)) (node (lf 128107668906121) (lf 8191020976244990836744) (lf 128107668906121) (lf 128107668906121)) (lf 141303956300009) (lf 7527046286976412385308))) (node (node (node (lf 1138699) (lf 116554273030184) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 1103490770289606676) (lf 26941055082509) (lf 26941055082509)) (node (lf 8120967257) (lf 7453151215494289850380) (lf 8120967257) (lf 8120967257)) (lf 3227943)) (node (node (lf 1204243) (lf 1117009263874179124) (lf 1204243) (lf 1204243)) (node (lf 169328347742228) (lf 1103478676735262756) (lf 169328347742228) (lf 169328347742228)) (node (lf 1603338648727339044) (lf 8191246163922941165590) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3187075)) (node (node (lf 1286173) (lf 8265096220299510841420) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 134703731900490) (lf 14161600707) (lf 14161600707)) (node (lf 13503516619794991923246) (lf 8560081977201117233194) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 13422878792)) (node (node (lf 6644097059) (lf 139653278580836) (lf 6644097059) (lf 6644097059)) (node (lf 5167996997) (lf 7453178234893030866952) (lf 5167996997) (lf 5167996997)) (lf 2007277) (lf 10469408796)))) (node (node (node (node (lf 1204359) (lf 116558702215196) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 134702523547656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714443) (lf 7969741112153366380552) (lf 16040714443) (lf 16040714443)) (lf 3187075)) (node (node (lf 112711552966797) (lf 17046683688) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 137998776172566) (lf 1433647) (lf 1433647)) (node (lf 745501) (lf 7305703363693911605260) (lf 745501) (lf 745501)) (lf 3359035)) (node (node (lf 14295474325) (lf 112162668904506) (lf 14295474325) (lf 14295474325)) (node (lf 103916399583387) (lf 134702523793446) (lf 103916399583387) (lf 103916399583387)) (node (lf 128108608413863) (lf 909828290536620064) (lf 128108608413863) (lf 128108608413863)) (lf 1116978478823964700)) (node (node (lf 1302559) (lf 139651667968076) (lf 1302559) (lf 1302559)) (node (lf 127007083520195) (lf 1103503968053215306) (lf 127007083520195) (lf 127007083520195)) (node (lf 2023603) (lf 8781695110963702595632) (lf 2023603) (lf 2023603)) (lf 139647305891930))) (node (node (node (lf 2483134469) (lf 139648446742556) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 1130488178260787212) (lf 57727112241189) (lf 57727112241189)) (node (lf 123158994157712) (lf 909828288926007304) (lf 123158994157712) (lf 123158994157712)) (lf 3195149)) (node (node (lf 1695889) (lf 1008900880974168108) (lf 1695889) (lf 1695889)) (node (lf 1958063) (lf 137999044608026) (lf 1958063) (lf 1958063)) (node (lf 139653010940110) (lf 7305703368091958116372) (lf 139653010940110) (lf 139653010940110)) (lf 3457353)) (node (node (lf 14564139159) (lf 9371981922920320254016) (lf 14564139159) (lf 14564139159)) (node (lf 1532079) (lf 138001058709546) (lf 1532079) (lf 1532079)) (node (lf 66527500755017) (lf 828759099465662500) (lf 66527500755017) (lf 66527500755017)) (lf 94567328858156)) (node (node (lf 1826975) (lf 139652204838996) (lf 1826975) (lf 1826975)) (node (lf 57729259970569) (lf 6272523563778688778248) (lf 57729259970569) (lf 57729259970569)) (node (lf 974951) (lf 1071978769453793374) (lf 974951) (lf 974951)) (lf 16644137080))) (node (node (node (lf 1237127) (lf 102261695397928) (lf 1237127) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 1130534357749841932) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 134154915848340) (lf 8560262102494514708488) (lf 134154915848340) (lf 134154915848340)) (lf 3162395)) (node (node (lf 3288473609) (lf 12482723892) (lf 3288473609) (lf 3288473609)) (node (lf 105564995944592) (lf 138001058627616) (lf 105564995944592) (lf 105564995944592)) (node (lf 1153045214564909216) (lf 828759098526138390) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3309935)) (node (node (lf 972878685320413320) (lf 1117002666804461640) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 17248559265) (lf 1103490772168654896) (lf 17248559265) (lf 17248559265)) (node (lf 61030076604459) (lf 891813892429758502) (lf 61030076604459) (lf 61030076604459)) (lf 1035930178205564986)) (node (node (lf 106113677893777) (lf 125359358771296) (lf 106113677893777) (lf 106113677893777)) (node (lf 58829979623499) (lf 6124994647185017716744) (lf 58829979623499) (lf 58829979623499)) (lf 9445854497302812360888) (lf 8412490002516081475612))) (node (node (node (lf 614411) (lf 1117009263874179112) (lf 614411) (lf 614411)) (node (lf 103915460059301) (lf 1103509461987557396) (lf 103915460059301) (lf 103915460059301)) (node (lf 136904298930389) (lf 8781316788803793485836) (lf 136904298930389) (lf 136904298930389)) (lf 3457321)) (node (node (lf 10134659219) (lf 15033172020) (lf 10134659219) (lf 10134659219)) (node (lf 1466519) (lf 134701180813348) (lf 1466519) (lf 1466519)) (node (lf 128108474425509) (lf 7305649328194964455450) (lf 128108474425509) (lf 128108474425509)) (lf 3383707)) (node (node (lf 15944730714125) (lf 9150539935839179931724) (lf 15944730714125) (lf 15944730714125)) (node (lf 1017928978064261315) (lf 138003608961118) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 131407076245678) (lf 7969885246033140170794) (lf 131407076245678) (lf 131407076245678)) (lf 13691347020)) (node (node (lf 15235063971) (lf 139654620758136) (lf 15235063971) (lf 15235063971)) (node (lf 13758980237) (lf 8560009900915381501960) (lf 13758980237) (lf 13758980237)) (lf 2089087) (lf 8486340029205837201436))))) (node (node (node (node (node (lf 548871) (lf 7527172387765978988572) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 1103464381204840456) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 738665110243147784) (lf 6375989323) (lf 6375989323)) (lf 141304358887647)) (node (node (lf 1155085) (lf 139646433181736) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 1130491477466808342) (lf 130304007577765) (lf 130304007577765)) (node (lf 136904298930377) (lf 6272613637970259607564) (lf 136904298930377) (lf 136904298930377)) (lf 3326251)) (node (node (lf 12013756563) (lf 1144039658134208564) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 1130514568150859812) (lf 16711688377) (lf 16711688377)) (node (lf 1099008067021611172) (lf 1044936278955327514) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 85770966892555)) (node (node (lf 103914654638235) (lf 1117004865827717196) (lf 103914654638235) (lf 103914654638235)) (node (lf 55531042054213) (lf 134703462531140) (lf 55531042054213) (lf 55531042054213)) (node (lf 974899) (lf 1044936280431722544) (lf 974899) (lf 974899)) (lf 14228185172))) (node (node (node (lf 1597579) (lf 1116978477548650524) (lf 1597579) (lf 1597579)) (node (lf 10846892702916925472774) (lf 1130512367248523272) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15101190349) (lf 7305676339897124077576) (lf 15101190349) (lf 15101190349)) (lf 3285391)) (node (node (lf 253969) (lf 1144008871808237612) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 1130522263792844822) (lf 7449468971) (lf 7449468971)) (node (lf 696349) (lf 1044912086343778316) (lf 696349) (lf 696349)) (lf 3440961)) (node (node (lf 1252017190627065862) (lf 12482986042) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12953559227) (lf 1130512369261789222) (lf 12953559227) (lf 12953559227)) (node (lf 135805189808295) (lf 999887084515262496) (lf 135805189808295) (lf 135805189808295)) (lf 9328558120)) (node (node (lf 6375596059) (lf 8412724220483030745172) (lf 6375596059) (lf 6375596059)) (node (lf 1035941177416278150) (lf 1103509466550960216) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1859763) (lf 909835988728627270) (lf 1859763) (lf 1859763)) (lf 15301959780))) (node (node (node (lf 10000343173) (lf 1035922479140667432) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128485) (lf 1103475376589717516) (lf 57727649128485) (lf 57727649128485)) (node (lf 14295916691) (lf 891787497708224520) (lf 14295916691) (lf 14295916691)) (lf 3244303)) (node (node (lf 1433735) (lf 123156845821996) (lf 1433735) (lf 1433735)) (node (lf 91880723694654925561987088) (lf 1130525562596212762) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 139652943691934) (lf 999880487445495828) (lf 139652943691934) (lf 139652943691934)) (lf 3342667)) (node (node (lf 14563844233) (lf 7822338331533634011208) (lf 14563844233) (lf 14563844233)) (node (lf 2089135) (lf 1130514568553513002) (lf 2089135) (lf 2089135)) (node (lf 66527500509225) (lf 999900283352629284) (lf 66527500509225) (lf 66527500509225)) (lf 11543830572)) (node (node (lf 10625756950164884652048) (lf 1144037459110920282) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15638012103) (lf 8190984947447971807240) (lf 15638012103) (lf 15638012103)) (node (lf 2089207) (lf 999917870841004100) (lf 2089207) (lf 2089207)) (lf 918820090991149084))) (node (node (node (lf 9740061023700435124228) (lf 1026930672914726952) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 837765199746654346) (lf 1130493676355878932) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12618104422856315781190) (lf 6051198665889813790732) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 3178785)) (node (node (lf 1187981) (lf 13422362676) (lf 1187981) (lf 1187981)) (node (lf 1466531) (lf 1103509462792863776) (lf 1466531) (lf 1466531)) (node (lf 15369789635) (lf 999900282413105174) (lf 15369789635) (lf 15369789635)) (lf 3252619)) (node (node (lf 85232590831888008332066826) (lf 8486529204579442917448) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197630113) (lf 1130525564072607792) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906480301) (lf 1071957877524906022) (lf 15906480301) (lf 15906480301)) (lf 1116994971229945914)) (node (node (lf 123708011454609) (lf 1144037459111002208) (lf 123708011454609) (lf 123708011454609)) (node (lf 99740291233317385788735498) (lf 7305586267904576503816) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2056379) (lf 9371720694350722990108)))) (node (node (node (node (lf 548899) (lf 109961632350236) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 1103472077786349576) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449862223) (lf 8560027915313891016712) (lf 7449862223) (lf 7449862223)) (lf 17249067233)) (node (node (lf 81000834017446539126980612) (lf 15301640232) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 1103475377260806166) (lf 130303739076749) (lf 130303739076749)) (node (lf 1117015867454554312) (lf 8560027917512914272268) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3244337)) (node (node (lf 46732801187861) (lf 139646433312820) (lf 46732801187861) (lf 46732801187861)) (node (lf 32439015923739) (lf 1103509463061299236) (lf 32439015923739) (lf 32439015923739)) (node (lf 57731273252903) (lf 8781650062872800903194) (lf 57731273252903) (lf 57731273252903)) (lf 918820094950866972)) (node (node (lf 103914654638221) (lf 123158993305676) (lf 103914654638221) (lf 103914654638221)) (node (lf 97926681115941660810297348) (lf 138004682096708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2023669) (lf 999895880608284720) (lf 2023669) (lf 2023669)) (lf 9329000538))) (node (node (node (lf 7158066364012550996100) (lf 123155772080156) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 1103503963624030216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15101173905) (lf 792708305771692040) (lf 15101173905) (lf 15101173905)) (lf 3178761)) (node (node (lf 647199) (lf 900814489514475564) (lf 647199) (lf 647199)) (node (lf 1450159) (lf 1130534358420930582) (lf 1450159) (lf 1450159)) (node (lf 69825498701915) (lf 6272586620770541846548) (lf 69825498701915) (lf 69825498701915)) (lf 3227973)) (node (node (lf 12416376981) (lf 1116994970223198266) (lf 12416376981) (lf 12416376981)) (node (lf 12953559197) (lf 1103503965637296166) (lf 12953559197) (lf 12953559197)) (node (lf 9076843046387410583718) (lf 6494001601647080685604) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 1105960)) (node (node (lf 1319071) (lf 9371954912317672259668) (lf 1319071) (lf 1319071)) (node (lf 57729259987013) (lf 1130534363252768862) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007269) (lf 1071965575314260038) (lf 2007269) (lf 2007269)) (lf 15436177510))) (node (node (node (lf 11074183301) (lf 1144008871808172072) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 134702523580428) (lf 1400875) (lf 1400875)) (node (lf 5973385237) (lf 1044909887320522760) (lf 5973385237) (lf 5973385237)) (lf 3195157)) (node (node (lf 1695919) (lf 126455380754476) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 1103472079396962336) (lf 106114751783085) (lf 106114751783085)) (node (lf 123710025179297) (lf 7305604289999667413014) (lf 123710025179297) (lf 123710025179297)) (lf 3318163)) (node (node (lf 14564139169) (lf 954873078205808712) (lf 14564139169) (lf 14564139169)) (node (lf 21475369008) (lf 1103509463463952426) (lf 21475369008) (lf 21475369008)) (node (lf 136904835915977) (lf 7969885242734605287460) (lf 136904835915977) (lf 136904835915977)) (lf 116557292929076)) (node (node (lf 10625756967207516209168) (lf 1144040757645852762) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15638143177) (lf 666607516205088776) (lf 15638143177) (lf 15638143177)) (node (lf 206716307161192) (lf 8560262138778398425162) (lf 206716307161192) (lf 206716307161192)) (lf 1026906483658653724))) (node (node (node (lf 9740205152083120300038) (lf 1008918473160097832) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 26941055131685) (lf 134702523645972) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973385289) (lf 828743704692031500) (lf 5973385289) (lf 5973385289)) (lf 3227941)) (node (node (lf 11879587985) (lf 116554273030196) (lf 11879587985) (lf 11879587985)) (node (lf 169328347856932) (lf 1130494776941264932) (lf 169328347856932) (lf 169328347856932)) (node (lf 1876069) (lf 999881586957123606) (lf 1876069) (lf 1876069)) (lf 3449251)) (node (node (lf 837756402579759242) (lf 136352864600136) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 5033730115) (lf 16443179076) (lf 5033730115) (lf 5033730115)) (node (lf 61030076833871) (lf 7969885243834116915238) (lf 61030076833871) (lf 61030076833871)) (lf 918844284206678088)) (node (node (lf 2885984291) (lf 126459138850916) (lf 2885984291) (lf 2885984291)) (node (lf 112163810721930) (lf 8559964864919107715080) (lf 112163810721930) (lf 112163810721930)) (lf 2105589) (lf 1008892084880834588)))) (node (node (node (node (lf 1204357) (lf 918820093004709916) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 1130496974085505032) (lf 125905692565637) (lf 125905692565637)) (node (lf 1958095) (lf 747672309497905160) (lf 1958095) (lf 1958095)) (lf 17248821441)) (node (node (lf 95118293049477) (lf 868392) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486540) (lf 134702523662358) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 794715) (lf 7453250294686092181516) (lf 794715) (lf 794715)) (lf 3391797)) (node (node (lf 14295408787) (lf 109963645616186) (lf 14295408787) (lf 14295408787)) (node (lf 1414162721943142426) (lf 1130496976098770982) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 131407277777095) (lf 7305676353091263610912) (lf 131407277777095) (lf 131407277777095)) (lf 10469212171)) (node (node (lf 846764701413228684) (lf 13691076684) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 6912860231) (lf 1130525565549002822) (lf 6912860231) (lf 6912860231)) (node (lf 2056439) (lf 8560181059691454447664) (lf 2056439) (lf 2056439)) (lf 1138778))) (node (node (node (lf 2483101701) (lf 10469851164) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 1103463281961631756) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113263389507728) (lf 8560081958509419560968) (lf 113263389507728) (lf 113263389507728)) (lf 3293449)) (node (node (lf 1187975) (lf 112161729380396) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 1130496975293464602) (lf 16040452267) (lf 16040452267)) (node (lf 69825364451359) (lf 7305631310497920057364) (lf 69825364451359) (lf 69825364451359)) (lf 3227975)) (node (node (lf 14563942551) (lf 12885639232) (lf 14563942551) (lf 14563942551)) (node (lf 2089153) (lf 1130534359494672422) (lf 2089153) (lf 2089153)) (node (lf 66527500755045) (lf 8560036937906308562980) (lf 66527500755045) (lf 66527500755045)) (lf 136348770959400)) (node (node (lf 14966579355) (lf 14227947604) (lf 14966579355) (lf 14966579355)) (node (lf 57729259986953) (lf 5534653800828964536328) (lf 57729259986953) (lf 57729259986953)) (node (lf 991351) (lf 1044953873154637912) (lf 991351) (lf 991351)) (lf 136348770959466))) (node (node (node (lf 319495) (lf 139646432870440) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 1103500665357533196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1098997070630109332) (lf 7969903241739952013320) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3227927)) (node (node (lf 2214731789) (lf 136350985551916) (lf 2214731789) (lf 2214731789)) (node (lf 97318457409680) (lf 1103478676466827296) (lf 97318457409680) (lf 97318457409680)) (node (lf 17248821465) (lf 828753600967917590) (lf 17248821465) (lf 17248821465)) (lf 3342697)) (node (node (lf 972878685320429716) (lf 1008916274136957000) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12953526449) (lf 138001058758704) (lf 12953526449) (lf 12953526449)) (node (lf 1117020816129425608) (lf 7969786164642314584102) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 136348502523956)) (node (node (lf 10805813393) (lf 16643981402) (lf 10805813393) (lf 10805813393)) (node (lf 1044953874296258696) (lf 5682272789415183171592) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 141303956185305) (lf 7822194192156302082076))) (node (node (node (lf 106507) (lf 1008922871206674472) (lf 106507) (lf 106507)) (node (lf 1351106279510409228) (lf 1130514567077117972) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8120901705) (lf 7969660049559096819724) (lf 8120901705) (lf 8120901705)) (lf 3260711)) (node (node (lf 1543675923) (lf 7114276916) (lf 1543675923) (lf 1543675923)) (node (lf 1515687) (lf 1130500274499485732) (lf 1515687) (lf 1515687)) (node (lf 13134550210374361710628) (lf 6272613645666841002010) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3219847)) (node (node (lf 18143888236565) (lf 8412670172889455689804) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 138002266783818) (lf 15235342531) (lf 15235342531)) (node (lf 140203773452495) (lf 891813892698193962) (lf 140203773452495) (lf 140203773452495)) (lf 13422911560)) (node (node (lf 11208532131) (lf 136354877866086) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 720650711733633032) (lf 42336231399437) (lf 42336231399437)) (lf 2007229) (lf 7527109337371195686940)))) (node (node (node (node (lf 1335431) (lf 9150539909450900865052) (lf 1335431) (lf 1335431)) (node (lf 125355399856260) (lf 138001058430984) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972615) (lf 8191102041038283653128) (lf 14966972615) (lf 14966972615)) (lf 3195139)) (node (node (lf 6346382602072256233604) (lf 1008900880973856812) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 1103490770423824406) (lf 3288719403) (lf 3288719403)) (node (lf 794709) (lf 8560081960708442816524) (lf 794709) (lf 794709)) (lf 3391803)) (node (node (lf 14295408773) (lf 116560715481146) (lf 14295408773) (lf 14295408773)) (node (lf 12550824107) (lf 138001058676774) (lf 12550824107) (lf 12550824107)) (node (lf 131407143526599) (lf 999900283084193824) (lf 131407143526599) (lf 131407143526599)) (lf 94560953106439)) (node (node (lf 2214846491) (lf 1008922871206723668) (lf 2214846491) (lf 2214846491)) (node (lf 127007486189767) (lf 1130525565817438282) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056419) (lf 108863999754308) (lf 2056419) (lf 2056419)) (lf 15033491552))) (node (node (node (lf 4630618117) (lf 837764092583575592) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 1130491476795719692) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 972878683709308936) (lf 1728595) (lf 1728595)) (lf 3244301)) (node (node (lf 1302667) (lf 1035922479141044268) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 1103490770692259866) (lf 1450033) (lf 1450033)) (node (lf 123160269275294) (lf 891813891221798932) (lf 123160269275294) (lf 123160269275294)) (lf 3162443)) (node (node (lf 10805747849) (lf 1116998268758081600) (lf 10805747849) (lf 10805747849)) (node (lf 1532063) (lf 134701583466538) (lf 1532063) (lf 1532063)) (node (lf 66527500754985) (lf 7305703376888051138596) (lf 66527500754985) (lf 66527500754985)) (lf 1026915282100977708)) (node (node (lf 1318945) (lf 1035951066443415642) (lf 1318945) (lf 1318945)) (node (lf 57730333745161) (lf 630578719186059272) (lf 57730333745161) (lf 57730333745161)) (node (lf 17114800375) (lf 1071984267011932264) (lf 17114800375) (lf 17114800375)) (lf 17046757502))) (node (node (node (lf 1368199) (lf 12482723880) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 1130485979774369812) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376071239) (lf 8781650052977196253192) (lf 6376071239) (lf 6376071239)) (lf 3195163)) (node (node (lf 3288604689) (lf 105560230330420) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 1130512368859136032) (lf 1466419) (lf 1466419)) (node (lf 1859683) (lf 792716002353086486) (lf 1859683) (lf 1859683)) (lf 3342703)) (node (node (lf 1269787) (lf 1144024264971337800) (lf 1269787) (lf 1269787)) (node (lf 106115557171377) (lf 1130512369932877872) (lf 106115557171377) (lf 106115557171377)) (node (lf 1630363545429098570) (lf 909828290939273254) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 102263910383674)) (node (node (lf 123705863938193) (lf 9150612004428334268512) (lf 123705863938193) (lf 123705863938193)) (node (lf 58829979639883) (lf 6272568599774962565128) (lf 58829979639883) (lf 58829979639883)) (lf 9445854497302812229816) (lf 8486276978811053899804))) (node (node (node (lf 1155211) (lf 123151745499176) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 1130531059751780372) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101272277) (lf 675616914483101708) (lf 15101272277) (lf 15101272277)) (lf 3162411)) (node (node (lf 10403094675) (lf 1117015860944044084) (lf 10403094675) (lf 10403094675)) (node (lf 1368215) (lf 137999715696676) (lf 1368215) (lf 1368215)) (node (lf 1099008067021611234) (lf 828753601236353050) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3408255)) (node (node (lf 18143888187405) (lf 1008918473160212556) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734143692867) (lf 134705745166440) (lf 46734143692867) (lf 46734143692867)) (node (lf 139654017433774) (lf 101166881472560) (lf 139654017433774) (lf 139654017433774)) (lf 1117004866834595916)) (node (node (lf 11476983971) (lf 1103458883646619656) (lf 11476983971) (lf 11476983971)) (node (lf 15906480269) (lf 6125057697579801018376) (lf 15906480269) (lf 15906480269)) (lf 1720444884563640414) (lf 837755299711893532))))))
set_option maxRecDepth 524288 in
private def p25383 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x94c41c4df382223a2c15785e70bca37cc1a54e8f8dee197a746ca5d02223a2c7428aeb01ae39cc157807704da179c2f2827904d62c4c014802d007a1a445668179011618ec30e865d1d1a0d2c06681bd03720fc45d78aaf174603ec24981669d1b04446f98e8b8bda17ac2f382970536020c15a8e869d1304442f685eb0bce179405a80b901760d2c16880e7052e0a6c743c1f904d51ace37a86b28d8b1bdc322400782ce197c33186210c4e191436280b3000e0f82742c1af0bce1794157835b069504460888b849d07198c36d86c49d03199c0e34e7b81f639ea72cc5ed0bd2179c2f28e589cff179c2f2834b01a20d3420181c50166397c3334e4d8bce05be040816e9c83168c2cb805d00be0c0a088c5e70bca3904166811116da0d5c1a580b905a50d6630e862f00cd0b362f385e5035e0d641a5411190822d4c088826f162609c452e804d00fe0a7c72085e715d639cc73c8a35059a05d404f80b902de0be417b8acd155e2cdc07d81f11c990b3602980df1ce60a7c03d82cd037a06e40da8baf155e2b3472d8e7d81f602cc73dc6430c8a187431086670cbe071c2568166859b0a7c2f385e506960bdc1a682cd166d39e6026807f0bda038410c809f005205140ca8691836a3922166c23f01be39cc0e2866d0c4e1a441664e41817603044208b5302220abc5b6826f162609c452e804d013e0ae459b81f1053a032c17c8e41155d399e02b82270ce2187431780dd1ce6393400080669c83013410c80291c922b340d280fb1c8239340a28a349c9b015c11f8e45824e089c32c86db0ced390656680fb034a015c2f68a83032a052c51a8035047e0374708c12700ce2e3e329873d8dea18ba327c66903971bdc327411182222e141ab8b6d0396391410d8b1304720bdc59b41118222179c2f2873d0695044672081108e7b072c72282b9055e2cdc5b6823904362c4a088c73d022202e40de81b9036a06bc5d78aaf159a03ec5c78e109c8306f40dc81b5175e2abc56684931c232e8c7148465173537ce1ab8b849083179c41fc0831be51c7e1fe83ec8c0b03d407d8e4c87bf021470842558c5219e20e5c5e5109e21040e581bd096a2eba0e5ce411092179c41f87251cce2d4c12982551c8a2324270871f0e4621042f2884f0222168c2cb81cb06960ae41578b3706062db411386750c4a191c1ef80b301be0374575814b14690f7e72d83df0c0a157c73bc6ff0db31be436c41cb970a0d3442485e7107e1c947338b5304a61c7c3918841022217941ac835715d62db406f8e630806396c1ef81cb175e2e8c261842f07d939d633c80b30c52192a732c5e71cc9399e2f38df3856a099a111cdf3175d04460888acd034a39a210dc21b0032088a088ce7315d6067405580a71c8a23242f3808102de05cc0c18175030a005c01480f51506297401d808b0c7a18fc31086250d1a1944733821d162608340884e679ce62bac0ce80ad014e179c2f28e6706960d341ad82c716d939ce0ce85e7033e06845668aaf1ce302047324e6f83e2089a736c4c3175d399e0ce85e50182033c7338e6b898e2eba734ce41155d399e2f381a9034e2abc5668e65820a05ca731c2c71cc302cc3458e5f8dea190a0e5c5e70bca037c163868b0d22187431386430cda02cc72d8baf098613240e581751cbe05bc5664b8f959a2bac72f8e5b00f217b424987d902ce065c0ca86630096028c31383f30d8a0f841b78b8e9cbf05d40bb81791506297472ec04b013d396e2058407173638a45d14e5380b6396a722ce530bd2165c2c88e4506121772722ce531c8a17645c24e539c96394c46b4e5b8bda17a42f385e500e605440a680b91cb302ec0758e5786d20d2a729ce4508d614d47298e558bca2362729c5b30c0237642e64e518036393e01682189c9b39245664e4b8bd6167c2c884fe9c8b390472244558b42164422a4e498bce391e04081729c8b2eac55785e508c2118c5d78b9b037a107c2634ddd8b663772721c2f71709390617c8b849c7f16c422a4e339c661a7271ec5b30c0538ee3758e398df21a5a315c6ed0c561a9c1a74e378b8616b430a83070bbd1a8e0fe802e8c5b18b43514e358df638ce37e86948d931bf43644e31865e17ea21ec2b304c910ce21980bd087938be2d784549c5b18342ee41fb83f607e47114e2b9c46020c0fc82b504c909f60fc827d04c50fa61b983e89c53021420c837307e1178e30985e29c4f0b24712c6710dea1a2a192c5e706520c92711c5e70649388605c80bd097d387e19685fa9c3b01841d04e1b8db6196270cc3a30a2b145428d85aa9c2f030c064802e83fb07ec0fe85aa9c2b018420c83a09c2702145188e1188360fc2707c0610bb617041d44e0d88460342705c4151c1306c425f4e078c2a178a702c5c10bc1380e02d8e0187a601ca6ffc5ad0b7e177a6fec4d31bf7105421d4df980b603ac0394df781de0d8c16d43e9810a10641f444db89b617ea6fac4d10bf5130620a843b0172130a25ec4c1019a12f26f5c4131bd537ce0d884d31be310542614def80b6104c1e483a29bdb104c1e483a09bd70f2421d4de9866217ea6f3c1ff04c537962e784f50dd61b4637c86d09bc7159c2fd4de1885210c40684ddf8b6614bc29985350ad637762e78ddb8c0237663748dd78dfa1bea6eac10902d9374e23a8471135537462228447005d) (q (ReplayFast.packedGroup 6 0x88c052819d037a06e40da81af04a5399e51880b29c871b9c32b425380fe094c41c8b571c030a8c54c8add1576015407d80df024e390c32b86e70c8d28c63138648873b0f2429440a58572380405281f7009a01fc129805f044617b42f485e70bca0d2c068834d06d20bfc748839d04da20e411b8e8916ae167c2cb8a31082614a2518c2a3080607dc02f851d1cce2a6402a8a3101ba0b2a518ca27082a119451842cb8166192c16586938c521a4a744ca99034a2aea73ece6b158e06a45424e6b834a069c5554e69800a0e62733ce6700e520e603c807b156d0e760fb810b809a0862052c2b900fe094c02f82230bda17ac2f485e70bca168c2d08293107202941a5834d05ee0bfc700836901a23a441ce8e6b021639a459e8a9916ae2aec15381a500f2100c2d0859f00aa398c06e8a1f008a1044209837d1c2d39ee55b81a5152139a65ab8e6915f539ae03f818d1cb939a61378b3c9caf1bd4329439d85ee39a40228e56814b20e42f685eb057201fc129829300be088c2d0859f017206740de81b9036a06bc51a807b054e39ac052823705ee391402280730146027c0ca8115005e0e741fe837c9ce708344514e6b95ee2a2c5598ad1161a037c2078e6d00fe05d40bb809f0096299a052c223057201fc1298a35054e01ec0d781b5037206f40ce80b90bda17ac14980a515b22ae454a8b67081e39ac50d804501460ff45b0855d0926220a736c0551cf939ae02a803701b6397e0338e258166397c31740a584460ae403f8253146a07bc0d781b5037206f40ce80cd0bda17ac149826f05ee389403f80a501be39ac38f8ae09c4b0a9c03d8e250d1618743218e4395322df402a840f0165389615382c8946b0bdc59e48398bda17ac15c807f04a60a4c1118019005200b43488e251cd202e4066819d037a06bc051809f07e206541f98175107206e451a483980521a440f585ed0bd60ae4129829300f60a9c7218055107239b455c8b6716c203ec20784930aba0f9474181668cc71b6c3314e6d848a09bc7358b77028a28aa735c2a700f610242ae88c104b21a0431086450166037c558849315c920e657b8ab315a22c3458380fb01be20e2734c5ed0bd60ae403f8253052617a42f385e506960bdc700836903b2027a72bcafb1c8b2d5c1228a1e9c870bdc17f8a98946b28d45484e258bda17ac15c807f04a60a4c11182f704662ecc44b885b167938062f685e90bce179405c80e31cad2bfe57f8a1107622c0a42dc5e70bca0944430856d10b52ece2f28849109e15b44234a3595aa2cec55b8b4d168e037c151807901f620e62078493000d094e2f381ff04d5088e721811184462c4c1298e89166e044411d823d146a2ecc02d80451c0104461118b13166e07b402b811104da17b42f585e70bca20e405380ad033a39cc5758e8516da0a4c15a834b15070d346f9483984462c4c59b81ed00ae094c03f8e890222179c2f2883916da0abc13d8b5300f60a945418e2506960d5c11386750dce390432380d1080602ca712c11104a609ec5a982a500f6015c0de8baf1cb62eae0598647170b189433a8e6e95072cdc088825310722db413d8b53054a088c2cf85a3040a3a145758b1303da01fc74480db146a011454181b9036a2abc56680fb00ae3912313c6270cb2049a541c05b055e179c2f285a30b42167c2cb834b01a20d5c208841306060df40948e169073088c5898b3703da094c03f81110bda17ac2f382bf05260ad413580290d222b3403c88390c0a037c57582cd170920e62f382b504a601fc135801f1d12100c72d80d1037a2eba302c2a100ae02cc32386250cea089a111c253022209fc1428b5316da01ec14f8223033a06f40dc81b5035e2ebc5578acd15d6396c02a80df0166191c31286751c862cdc73780df047e28d45c288391cf5088e1298111050a2db413f8b53053e01ec13685ed0bd2179c2f2860502ea39345668e6d15060ae41a582f705fe0d341b48aaf1cd201540d28a3501ba088a541c5e5170a2a0c57582cd05f2033c557814f175611847354a839506389451a473d8e7a19c2111c5e51cc6396c1114a838c0a05d47268a83159939b630281751c9a2b341298111050a2db47218b37047e28d4541cb851073052c0a28aeb02ee2a0a302c25302220a145b68e6d146a181411f8e43166d1816129883915d63a445668e6d146a014c088828516da09fc5a9829f1d1a187432986711cde2cdc17f8aaf0c0a3a4e0d281269d1b094c088828516da39b451a80dd00a620e4575827f16a60a7c13685e70bca168c2cb862f0d16019c74682c7006a0d34541834b02820ae41814e91830a3932746c0530256019c01a8a829cdb20e4575814b170939a6129804d00b601fc744859f0b2e0ae40fb80d100e608dc1cf85291ccf153410f483984a604441428b6d0bca39cc06f8839019e0ae459b80571cce28d45c282f902a22abc5d58605024e194c30e8667038e13242658e6c9ccf20e415c8e25966e094c088828516da08fc13f8b5303e20a7c7338e689be70b1c712822694bb1bd43384839837e094c08882850bda17a42f385e506960c141b4425384a602fc6f9425394ba04447458e8515d6035c03b85ed1d1a2d4c6f981bd037206d45d78aaf159a065c0bc80fb00aa396c73985e51cf602cc09386530caa187431086670cbe071c0b38165095e) (ReplayFast.packedGroup 6 0x23da750c3c7086d39e637786ec9cbb3a147454e59953239565538aba9c270b841784e0186ae2aea34ec3130c5b0d3c316869c8af33a842848578976716ec258860297030b841774af38102179c13482670052032c7244ae9849e0d8c7488a43149a09cc57b4aa78366380237dc6fd0df638f2055c0ab1095079e55b855d158502ae15f8a67014a088c0558e41163e08e411f824115f6287c5c081e701d302e40748e5883cf01242cf859700e60f340f34a678bca298e15e8a3f882e15fa25bc163096e2b1a51ec41701a1288e14f82a1162d28465a684651685283620584071db928160708eb0919f0af4460c5e50afd189607f869081570afc0558625142921260fb82188faf02e405f8e5c8e8b1d143eb8a3902ee28f23ebc17f02f229823a2ca63156205f451f42258bca179c112468d817a15fa055c0ab0c4b0af42f285e7044a115e15e85e5019a15fa112c305069502ae055814b08ae02ac346819d1c02189411182251082167c2cb86270aba39542b687231c5214cc467472395c20684551462588ae179c4608849115208e40b186248d1b052c09c863c8c4b179c45488a10ae70b8476d40ab88ae02ac0ce82a100ae21042f285e70ae6230442488a911aa08fc0b184b7142e282c0f88e4904b200ac07a80ff0d06384c50286e71456188c511836f008200422b9c457033a088c150822500ae21042cf85970ae6189c2ae82f90c7a3924014801704322844312463d9da22a140cf8a868c4f067456a819f03422adc7008a908ae7115c05580a70446210417c82cd0182033c2b98e7b142e08fc31e45738542089402b859f0b2e15742b9823f0c4b2ecc28486218a6638a475b4573833a282451581a507e2282c0158e4888af088c150805710820be472a868d047e115c0a581411412285c502807b03e203dc09386590db61a142b982591db23ba222bc68d048208fc11c822310821c8c22b8a170c4a188222bc68d047209043918e5504460be415080571082051422b8af31516299c03d81f101ee189c2b944579082115c03d80771cf2292222bc68d04720904391822305f20a8402b884108ae2a443a281270cb21b6c32480b3081210347764457809205442c885a1028a115c506868d047209043918e5504460be415080570bda179c0f88e790432066c012802902e215cc36d865915a22a9c52f8a9d08a228ec0bf87d695a3049c07d80f714c115ce02b86490cee02cc2b9822e941b1a3411c82410e4608fc15f82f900ae21042f685e7150e2b545068ee515a201ec0a28a6301ee049c3298e7904321bd451f819b004a00a431d803b02e2022c0be8ab08e47034c76a80df15d20b2c568468d9caa088c150822500ae167c2cb8bb310921c8c29985711c523984774868d01be052c2ae8ae08cff1bd433f4a439dce290c524462588121034767462180ae088c151807b0166191c31286750c8a188434081f104b215747758ece83cf14cc0f34eed968e38a45a14bab80ae0a8c5d5460581060ad42f3826b03d61812775c511045d3ba606e868d0aba28aa508c239047e2842773c27504e22bca772c5ed002e011402480470d223a2c51f819715a2298c558817d04ea08e43e14ee38cd618ce37386329d9f28ac7148a269d37015c11f8ece942b0be40528075142a088c5468ee3033a06840d28ad3156a0b340408e491d22033c15a802b1d16291458b83f104e22cac2ae88d080eb179c03a807900f62ad458b81b51d35285606f8a1515a53b8e0528a8d00aa088c76f82a30166191c31286571dae3b8602a81269dbf10242068edd965638a45934a1581ba052c50a4ed781ea03ec76b4edb85de38cc1894ed981ba036438f8a009daf1a4455a4a53810a38a41f683fd14a53b5606f80dd14193b4e71d85ce8d1b210406f80dd15aa052c50b463d908206d472480ff14d639340ba82a31d22292401d808b0d1a18f2768c1a1034a2ac2346c68d0591290e1378a429d9f00d40334ecd8b46165c16683029d972cac2888b909d931bdc31e4e619cc20b22763cab5158614447148ac09d8b013404f4ec380fa3b0c02b81b91d722d340d38ec19d8202ca761c0df01ba2b540998a169d83191c312867504593afe37b86809d7b07841b44ebb80ae3a8275cc41f1d393ade5958a2b1d4203747134eb5833e05e4059808d1d67190c37a863a9d6301fc022809e9d5f04b40ca4e698bda011402381988e3f104438f4629881210345c8461d8ce219e430e86290c5e1ae47344ead8c4a3aae32380b29d5302cc32186470c3a189431786b71cd339a40354ea78dce1ada752c1eb04d53a8e17c8b7c9d4307c4114471f80fe1c7a74fc5a30b2e0c0a74ec5e5098d3a6e72482b51d3300a41354e97856a09aa74ace9115b13a36204840d1ccb2d847148b5e9c03020473241e78bca233c468856d11b102960528e8b10820bdc0f38b3c8e8b03d407d8691156d079e11182f7057217b42f485e70bca01ec74681e706d20d2c17f819d037a06d470041e79d1a088c05282f71d160ae42f385e5035e0d2c17f81e714a100060338001024d0b2e0248e0283cf2a6402f8e95034a015406c8271069a0a9c03d874503ce034420182ca83cf179405e81e709862df446c88c3095e231a3a2c0850e8a15745bb4e9595760764726468d8dee1a32746c2f716ad3a26042825388220342052c2f70572))) (q (ReplayFast.packedGroup 6 0x14c03c80fb0d2e282c329865902ea05e437a86db045618bc32486770fe6160c1ab869c8fe7014c11d803700cd1a765288ec515f51a3e319868e80630d3406d81b5033a02e406580530d3a08ac55a80790d2e194c32c86f50db618ec317864915fe02cc0188aef006e019c1228b1b163e0b4c49f826d0fe62912018c0db017202fc0298e4b00ce00c40198a451d8a027c58d827f1445392e0da8ab500f20d3406d80b901960b0458d8ec505a6291413680330fe52bfe5068e4a845706d40ce80b901962b1c11582db157108ae0ce8ac70456036c02980790d2e194c32c86f50db618bc32486770c5a29342c180330476019a563c0db047e0a8400047f382f2022a115c0db033a02e406580530fe601e434b86530cb21bd436d862f0c9219dc115823f04760b6c2c1c19d019a032c2f28ad103e20a94059822f1d1a14242c18b6c8d3b0d340df81b50bda065c72d87f300f217b40df81b5032e014c0ce87f30d2e194c37a862f0cb21b6c33b822b047608fc32b86e70cc203ec0ba8ac702ce124c34e81bd16cd1a76065869d037a2c32115c0db033a033406580530bca000403382a1054a0aa4001803715a208ac49785090b062d4a3f9c0db036a067406587f300020a841528ab9125e2ada3f9c1b5019608fc11d87f2958f05d406d81b5033a014c2f28aff0db619643368697038e2b0c2648e29097a2b042328ac695ff06fc06d86351c9e2bfa3f9c7f31571393e33b85ed037e06d40cb871f006e000c0658b071cba08fc7274e5d81b6067406680cb00a61794000822b055214242c1811095ff17b40da8197032a032c029806300ce01a411f823b15fe2c1c727c69d16c12bfe02580cd017e38a41f683f115fe02747274e5b8bda06fc0da819702ea06740298ab500f203ec34b86570dce19840b38e5b0e3e2caa72dc4931c9706f45984e458e3e2d1a708c0cd019617942028409172e2ebc59bc5250b052c0e2bf8b3695ef014c01c83bd00d12bce5838e2908ca2c0a005c0cb017e179c73782271d4a2b52000c05300021b3c33c82270016000c708400180a618dc32d800095d7103c72d4a3b925e28ea574c40708162a8c7148aa08d8b004405986c50c3d2b462f38af71676020c74346af8dce1aba4a0c1f9052d1aee35086ba927f0a74072893986ae0b6a497c07f0bce09ec133492d856215fa487ceb301652436026827f03f2086246fc645016523560418930915b05d40bc8ec514a1212602788489143014c06a808b00d21bb6319863e8d2f03ec09346858bca179c0da82af069518b606588048b2301ec12b45738d0a228434885730c5a392c10f45738d0a15cc2c886ed115a24bc2f385351db21bac37c869712162e0449648ad83563a4472e48a18dda1a1404088a10356392474880291219228634286ed00c618942f685eb036a089415a82af05251bb62b98685112e018c37688a10c4a0bdc0da822515de0abc11f8af69153392407f819a914315cc376889715f63a1417b8af7047e2bba376c6850c5a0864348c0290d211a7e16183528c5b02042f685e7002e013c026817102e606ac0cd45918d0a18b40d58e4900523a442f285730102164446a8ed5121916460d58e49002e00a4748826d15e608645218e8515ed15ce3428081112e179410385730c5a06ac7248e9100522434487820911a915ce34f88970492091434280631db21bb437786a70ae616443128305069e237a2b9c89704921a7c76c86ed0dde1a9c12282070d0a020403181bf035624e47248e9100522434579857304120d4c46f8ae906c62cea2b9c6850102081c0d58e911c9200a448685e700c6225c49c88a1115215cc18288ac8d3f225c12282070d0a020403185e7125e06fc0d58e491d2200a449c869f0412243445488d30ae60c1c456490d8bda17ac2f3829b0532236e155826a8d3f17942f3890f121a236c767830711be0d4c35286a90df21aac34f87030626161c30149399d0a3912497c68500c624bc3128309121924be34280630c4a0c2418288970bce24fc2b9892e8b23225c124868500c618943168ed90dda1bbc353820d048a081c182834f0b2124c62f38ee48b2316442cf85eb0a0a24e2316c8970d0a018c31285e50bce24c41828941121e15ce1708573062609143164625954e18940a94acb8afe2baa530c6f90d3d282e02980db034207140938e430cd5201605c82da8d0b1a1453088051596282a402c897100a2ae411f8eeb15752b2e0a28aba958b179425e8429098d20167008804956703bc16d4805900a1a1453081491575201656285e50bce0abc1a581b9037a2a142308ac68fe72acc34ec0e5050a0b4a342c89715761a140a58a0b05ee3a1476e468595761a1417c863c8d0b2b2c55c85ed021a065455d83050d3a1d147628ab301ca0bdc17c82af156a2a14169805703da2b44136827b0cb22adc41c86db054a1a1412c469d8bce1fcc40287ff05c21a72565c5ed021a065455d88970bce2b2c3f987ff0ae608e47754acb821a2aec44b87451dde0bdc17c8ab502aa08e412080e115660b2c5654eef9576225c0a88a0b047e3bae17b8ab49d8b01fc07282851d893ba67428ab89dcf39e43534ee583fe0acc1354edd956a08fc55c467d8dc219f276dc57f155d3b662d985ce9dab06bc74286911d2200a400b8e8b04313b4650a8b1a8d9b1be43664ecf896a) (q (ReplayFast.packedGroup 6 0x2bba12bc0050bca10542634075899a130a006c423098d002e533800d00ea38a45cb800b04ae2934129cbaf0c960a9c206807900a607c41298511096e05ea12bc0d504ad002e533800d175e01d47148b97081a2d34113800d169a01d406e800b05562d9a25bc23f16cd01d600684b701b6037403a4675855624ba25bca67001a2ebc5cf8409044e2d342ae84b70c9724fc59844b794ce00345d78227169a01e40af85e50bce094c5b3823f11322eac25b885c84a700142f285e7055e29141a5422780f2001402985e50bce020c49882b510822cc4135834b04da0aa40f581f9069a2c3411d82270cf219c436786f50c961a2c05982c7033e01d65b38e8515c90036533800d014a01d40068005055a20e2006c075001a19d415782528ceb299c03a8675001a088c04280cf07e20dac14e8e2915d6069c03c82af14be28ec2888a76801b01d4002800d1072094a006c67514ce088c15380751c52021457581a700f2001402980b30c86191c37a86e70c76294c52f871f08220fb41f883f300420dac06886b701e214440068ad294ef3b4458f4a5f84462c9c52c8b5e94a7294c03a4839810a20e2529c085000a20e620880f310720fc233aca53056a294c03a80850bce19d2529c0751c5228465088a9105f22cf2129c71f1469002e04280050bce034c06a800b04d6007c129467584d600b420883f08cb700cc04740758926299c57581a700f22e8c03a865b168e0ae41578a0d14bd196e15a807594ce124c5d18aeb034e01e40298075168e0a9c50680b30c8e1b9c32b86750cb6294a506c0db01ba28345704359817a0b6a03aca6709262e8c57581a700f229dc1ac807494ef037406a8b61125e295252fcb2b16c2296611f8baa94a70a9c00285e50bce2cac529834a80eb014c2f38083126209ac595801f005a07ac0fc82a9160e02cc11d80370c8605ec37a850900ea3b2a529c0531cde08fc5bb835716c10d660618a6709262e8c57581a700f2014c2f3893104d62cac0fc82a9160e02cc11d803706b2190a528c6330d051a7606e84050d3929367518e6a948b0d5c5be465b85fe1a5c32d4a3b80a6102c75686b6946b037406a8a4c8d6f014c35b867507320ec45918b5b03e208fc1144a0d9d0a2d82340c5e7010609ac00f85ed0bd6179c041826704d603440fc86809073008406847d7883a15fa372c2bd0afd1a06073829a8cbf179c04182b704d600b420e83f088af0adc2bf4005835e00121d0c4d90875095e38f8a5880172d3452484931c89001600280db00160bdc56e4005801606d406680cb147600145608e290dca2832002c1bd00162354002845704460a9c51a400588ae002c51d865f05ee088c3eb86811c5206d400588d51072067402980b30c8a1bdc36086430dea18bc12b800507ce2dda002c0cd018a014c1b5800507420eac03447d794762dca340c00b11aa2cf2326c64d0165095e0d782568cb72aac2498aa284af06f412b425b9dda10245a94257947606d400588d5107206740298a450cbe06e45288223054e02cc32386e70cae095c34b8aaa84af095c00588d5147629140da81b914a2088c153865f10720674249825b1c522b847368aa284b728ec0da800b11aa20e40ce8adf1cda2a8212bc1b50016235441c8a3b0cbe06740298a4514a2088c15380b30c8a1bdc340817502c2095c12d8b9684af05840ba81b50016235441c865b1476197c0ce8053148a06e45288223054e02cc32286f70d02124c5298e2915c22a8c0bb817914ee295476287d704da095a529c493019a2b7c5c8817914a5294600582f71476033406586e516e5197e06680cb11822bac5cb8e110cbd096e5728e2902ee05e45cf8a7b14b215743eb826d04b529167768493169928ee0de81b900160bdc54c846516f9095e0da800b11aa20e412b825b03de2c4c586855d15e5285605c80cb05ad283600588d5036a079e2b981e715990f9e2ae83e6927f0bdc5be46e58bca2cda34ec24b076e014c7544677806e0914033465f9c522e7a32dc00b019a1794065857f014918a63148b9b080a2e8a32cc6430165194e41c8ab703e205ea005c1b9001501d63178652801b01e45918a45007205e4046400b837a002c0da819d019602fc02985e7150a2a34555807900ea2ba40068a9104d600b40fc8a8b0476115c55782a90cb205ec06e80d514762a5232cc0cd018a142428883a9154105ee73a8228801b002c06680cb0bca3b6c0058a8d054a06f45558ae9036a2a1403c819d0196014c32c8aa3092615747668a8701b602cc32286f70cbe1b041f3800d02f6059a32cc075036a2a1403c819d019a02fc0298e2907e22a841b58511153a00e41d883990d6a1adc37b86e70c3e191c00880b301f2036c52f8a8702822a6203ac0cb017e179c0f581f104d62a42018c0cb0afd002e0658125006201d40da8ecd1562002c05c80cb047e2b7449c8ad88ca70e8c1d5806a8b071be4372858c801701d40188125019a032c2f28ecd00160aa4565400b80a6067400586790d9e196c34b422b878a10ea03ac031024a032c7668ad28063160c018822b037a2cc45068ed700ea06d455a80db033a033406580530bca1a5c505865902f21b6c5228649125e02cc58b82a71605160e018822b024a033406585e516363a7c2bf8a14845706d40ce8ac70b062ae455d83570455160e0ce8ac701b6) (ReplayFast.packedGroup 6 0x3d420e8253054e088a166c06504b615bc0e2425b800a0e4444c82cc838b019404280050bce19c412d817300560fc40678403083a19140e2425b80ca19c4714800b00a6167c2cb8ab515822ae411f82a10af2088c299840d0a22194c395860480cb002c2b980050bca179c12d88d505720d2c1a682ff00ca28341c880811c9a05cc166817501ea3a140d382530aba088a032c25b000a17942f382b905ee0d2c46a85ed0bd201942b88e4d0c4a07641b446258ae2018c74286248ae3002c0f38ab7053e069c55c406584b600142f285e705720bdc1a5805f00a617b42f48571010239340b980f50c860da40ee80d10806191c059807b00fa0192323c0530c8e1b9c32b812705ee002c72c46438bce0204002817301ea39340ba85e505720bfc1a5834d11aa017c0298e8501de094c05e840300f639fc0598677150d15c612d856f85ee002c55d425b8b46165c12d8391154e0b341f3c68506ae0c0a1c8c0dd01b6002c7748ab084b700142d185970bca179c12d829d06960d341c88081154e39340b98ecd060605d401480f506ae09ac1f382528723179c00285e5053a0d2c0058ab50542380455c425b800a179c340808102e600a474b825b0ce2002c2b9805300c617942f38391044612dc20684091dbe15bc2b88eed047e21841288eb687230e4412dc681038a0ad412d807b00fa2d1a12dc00b0ae619c434081c5056a0af425b822300a602cc32186f50c5e096c2ae8a59165507162f38081000a05cc07a80291c9a05d455380530bca0d2c766826b069a094c03d80b30c86191c37a86e70cce195c0e28127150d1a06338800b15722b0c55a8681080610244984681847e002c561807d00a602cc3028647170a2ada338c00b000a168c2cb85e50bce0abc1a583571caa0c0a12bc42304ad197e20e82568af338a4005800500a6179420e865f112e00ac7248abd15722b0455a8ab700720ec406e823f00d618bc37a86710af119de0298a308c4309b416444b796c22cec2ae8b6c861f08fc00042cd800a036c06e8e951469096e2f38081000a05cc07f8b3b14d63a6c58b40ef8bda179c07741e78016079a129ca9114162b52077c0811c9a05cc00e80ff01a20394077819a844f1acc31741a7882e19da032c00b000a179c5618b471d3205ca005c0050016069c06980db01ba094c51a8ad900fe1c7c506825b0446029434b8b1b16be104c3408b3b0aba220c0328243044e256212dc2bd082e0b3442e4253834e036c52f4227878e2daa0d3c00b000a094c0d38403016212dc11180a5061e103476f868104b608fc11344b7834e0e4620188ce861f3a345b641a784a6002c1878a670446029432281a70d16089e02980630b3e165c2f285e710b2221c441856d04a215743108880834f094c53380a50c8a088c187800b00f2057c00280530b3e165c2f281a70d022c5c11f8887110615b4440853307223bb47618e7b1d81069e1298a67014a1914111807900a6105425b80b3034e089a25bc0050bca179c067834b069a0c3c209841504a6299c0528645142212dc314c053047e18a225bc0cf096d1c4e1f98436861f094c00580050bca179c5338b6d014a2c6c34b8b5f1cca104c3408b3b0aba24944ea8883061e090c11d8b57061223dc4e982ef0b663b4a340c2b50d011a5e0528b1b16da17b42cf85970bd6179c1c885110a66272c491888104761a5c127855d04a22d8445f871f052d1a5e59d82b515a11a2e11f8a768c8b1a2c0884629819e030c2f3826b04ce07ac1368df287cf288c1528b1a84a7002c00285e50c52017c15682530806230411180f301a21e742b8878e84a718a41298e85125d094e31482ad11aa017c005815f000a17b42f285e704a63a141a5834d05fe0f9c46082230c8a03cc41c80d100fe1e3c0cb855d0e262b840bc8a548c8b001456a8a9101e603ec0688a0b00fe05e452443e780f2014c1f38645054e02cc32386e70cae104c34b4645882e104c5cd43e788262d0a129c62911aa00142f286450cee088c1f38465098e094a322c62911aa105c11183e708ca105412943e78c52001415682ff11aa002c03c8053152220e41538aa301660f9c36086448d2f1a5c55043e786e20f9a129c253169918a6002878d080619dc157822315d6102441c86291d722e7a3c6c5e7055e00142f2834b06ae390400588ad0f1a03cc41c867701a22cac11180830f1e157458b478d801622b433b82230bce0abc00285e506960d5c720878d16e638a40798b7701a2020c3c7855d16791e3645685e7055e00142f2834b06ae3904005859f0b2e0e4433b82230a6614443c680f301a122b674288ad082a294a456c5e7055e00142f2834b06ae22b42098b72844f089c5a64a5f800a179415785e706960d5c7428adc915b105c11185e7055e00142f2834b06ae2c7c00285e5055e179c1a58357069a3a1403c8053055214440598ec10c8608ec37a8add15f6199c45681c494a7069c0cf8ae4949b0a947374a4581e624fa51dc3ab08751b0637b86c0927f020c15580d087db02141f64931919e088a497c15f05fe18f2496c0e50cf122661578838912f02141f8485d9c82034235bc895112e15b444e468b85460aa458d467980be0ab406846778bca24b212bc5e504ad192e05e80cf05ad095e15d857e8017095c00544b78106190c37a862f00a6179c13581f90cee)))) (q (q (ReplayFast.packedGroup 6 0x1b4a291c0f305ad147e28f85230b550dde2e3860a86cf0ddc1ba85aa86c327541b383610bf527560c784db05b60b74067809d08711b9e14586e6918303cc46049cb80ba06e406849318b5e086a497c35f0bf5249603489238dda0232487c4c9097d077602e81dc91ef03cc16d435b86b60abc55948db854e3aaa46ac0cf0869233e26981e88d9f0a2436748c186ae22fe15782da814b0abc05248ad837a220a052c1bd01490fc60dc805d07e122860e3808d11333b2433448478846211a443c2a10a1a15d2441c2bd1c19220620f83a690c3194431f485d9dc6071a42dc41f1c39211e30487228db718cc32886db00d120e6019806686230b84188483781da380a402c4131c391e7671c86a58d4a0d3a32fca5d0cbd1e3e20984348d9f038c367478d851e0a342fd47458542143471382288e571964740421389e2084a391c2bd0b011bf6266843a8df3114408941fb83f6086237bc1bd097d1bd600f82188d2b2e042c686948ddf104c08846e787fe028a14ac2bd08420342148c2950bf20a42371c3c902e51b8630484c48dbf18fc7218ee08dbb039c04f46db88de044a36bca5100d51b563068dfe8da717642ac46cf88760e4421b400780fa001a006c077001905ee02b817a8d97035c75a46c780c2386234ec07d0d39187602c861c8d7f01dc45046bd8b5a383a093c1a1024d02b603080ac8d630684563465b80ee196a356c04f043101ae029806a80cf014c033406d80a601b2034c05300d101be029806e82cb01e40b2408f80ee023a12cc07b04b1059e03c8166873301641cc408b80ee022a1f1c07d07c508be02b822e8453015c114422d80ae08b21f0c07d07c10f9603e83e4811b01dc046425d80f60972355c6ef0d951a2637c868880231b9c008466f8dce19ba328c6e70ca1196637a86588c371bd430d46a98dea1afa350c6ab0d511a6e355869a8d2f1b8436a468b8dc21af2342c6e10da5163637e858c8d031a8436f46778d421b5a33ac6a10d6119c636786dc8cdb1b6c336461f8dee187a311c6f70d591636371858c8023188c008461f8c3e004230dc61b0021197e02b8a4c8cbb03ec02a8e928753067c1d4443d810610f232bc5ad1c59178e2d685e28ca716b4702427d810609f2324c5ad1c0d191e0308dec8c8b03b46f5464381e237f2051c07f014514062d7850087d702141f543ef810a0fba11bc05f046d09ae041826a84c7020c131426581060992133c08304cd18f60418de684d3020c134460b8bca182a2edc5ad0bb50e8e03083a2814301fc050409f80fe027a27fc5af09fd141e2d785068a0716bc28145058b5e141222ec5b108b911662d8845888b716c422d407380b601ca2eec5ad0bb917862d685e08bbf16b42ef4629810237520b6c08102d905ae040816a82e302040b843a580c20e921d3c061074d002e1ec800a8c4f0dcc70a4625809237e2165c0ed059518160028a2a8b2f00145134579800a286a2b9c005142d15c60028a088adf001450044b78c1e17ea1f8c2bd14790f9e2b185fa875301e407c817702c90e6e06e8e9a87230ffc26d437d8c2e0cb46f1425389a6382a088c061075103be0d884c48017168c2cb800b154e0f9a005ce850bda168c2cb83911c820c0c0dc83f101d603bc041867504a6065c00c812d00e61d14562882500162aea077c3f10b2e168c1c883031d0a03bc08885ed032e04b43a2883681df03ac2cb85a30606390474285ed01de06e415780eb00fe034402285a30b3e16841428073040a04a4017839b06f9069e35086c682230e4459e855d034e04421f8c2230723179c15785e506ae20141a542cd8dea197212dc07701b209d401e808a824f03dc09342578532039416d42538bce236a111c005143d079e1068de483bb06b406841c5891212f20b9c05b009201ca018c0cd006102ce32480b281df3abc75840ad81e6104c06840a581e6019620a80d0801b243c047400b89262df2002c5e50bce0014032800b05720d2c1a682ff001a0294742863d04a6106c07740a5801a0b34005400d801600142f285e705720bdc1a588d50bda17a400680ad06d23a4474580a501563b5452140a5801602b40528005001a020415c805f1c9a179c2f2834b0bd217b417b836903ba034421182ff00ca2a540d48b66815b003400580050bca179c15c82ff06960d3446a8e8501de096c12984230445003600582ff11aa019473e825703cd002e00285e50bce0034042800b154e05cc01583f1019e106c1a58ecd069a094a005c00d010a19c403280a7015a002c00285e50bce2ad455c81c5156e0ad41a5826b069a00b431483f0838b19c40058ab9156a08fc0068e2907b215cc2cf8597038a088c2998ec710b6211c38f8e8a838b179415e87d6801b00142f381c5010205cc0148e970bce0714040800502e6005c0148aa70ce2002c2b9800d044612dc12d8e911d1602ac10c8a4284b7019400585730c4e1574391400d800a2a9c2f285e7057a0d2c766834d001a094e2f38081000a05cc07a8e4d02ea2a9c0328253141606a45724253950e068c55541c58ce2019405380ad0016001402985e50bce2ad455c823f038a020c42082b504d609b41a581eb150507162f28a6303cd0196032825b038a094c166c65f0149094e032825b038a00142f285e705720bfc1a5834d11aa021474282cd1c9a05cc32180ef02ea) (q (ReplayFast.packedGroup 6 0x8fc61a80610e6a1ac426a4735877e184c307873917f61cd261ac06100ba134467a44d59b9613546964bfb8df63b62390ca3b0f0a32d402e805b09a6056c1d580c9016e1c8421b4bcd865205aa5e2cc55075a313a390ca3b173e1e1465a872100c2016c5168a25075a2882390ce0307e6134c2688d8f0756031c05b806100ba016c028801f0e4231445f58bfb181a312c0d080431c0a17ec664856707fe315c16b8265178a101461a8cc701ae2f340064e0580b6303402f8c1d018e38347038c348e43380c6c780c700c2016c7028c090e4237d47058c311c1b0d7c47b4e0b80be018402d8c191c0f08e4397472180b60184604805f1832031c05b801f0ace0ffc16b8265178230c45e682390e41381602e805b075a118c5f24b8584722e12701c4d11b1e03240108013003e1ab4511878d112e28026c7c0c9018a3a72663c05f00b60a8414f8c10979b09c413a8c008f0b28ec5cf805b179a13340a48c408ef3031c05b82d68017032402f805b0042225c00586048edf1dbc3bc83850f092f3651d8b9f198e2f32664c0c9016e0fec21b4cc7876201842668cc6979b28ec5cf84cd17992c1e5838e12998f05246d54bd59182363a5e6c1491b452f2e21b85630ab52e7e02d8061173e332402e8bcb14752e7e1d58b91173e0ec4663805d00b62f2e26684d302a907d606480b7086d07ce0fa81f30b192e7e02d805d17922f345cf8bcb029e118c5e94b9f80b62f5402e81bf02aa133402d8b9f17a938062648a3a986f30dc6104dff8ab61564272850499f7031c05b855b0aca0b5a365c0790d9514c671c82f48a5b14c42cc852c9477032405b8a3a844f05fc1134c85990a33ec0be8c8a990b05fc0bb8c849bfb16cc2ff4df986e20f826f9c6eb177738e41774b0d961a174a430c861177605f45f8486182fe05dc5dc4227811a2184089400f801e000c11346578b7e195a6f6c03900d237ae1c68de78c4618c259bc5c3060e2cda6eac5650bf5285e1b68a169aab018402f805b183234ce69982451aa9366611c823b1869365634c82ee8d1f1a3c1644baf86122eba6c5c8f71b3133de47b8d94996b018402e805b18b62fb42318c52975f2ebc65a8db500c236ac02e846319cd32d606480c5196a18342624cb5819203142ef85bf098932ce2bf853099631a843814c37847230da546c331151932be1208c02992b031c05b82da990f08fc11d8d3c975f12345c84bab80c2017c5d1c4e50a5d2e7e06480c5097d2e6e030805b187608ec6a24b97847e36025c8c0c9016e10ea574c5f715d12e16150817a8c3b187411440b1873202c41144b7d80360084013802d1ba211621d1ce1707452dde21083a296e70a8c06c8eaa96db0cac2fd437b86f616aa117c2a5045d2dae070807296cf0cc45b0c197033603fc7234b5f80be08dc01280d096b7179c19385fa96af185c70f46ef8dde0f5a5a9c5c30aaa176a279c4e109e52d361c2854109e52d1e0d78ab08af70af42bd4b2389ca2c8a5a1c3310ace027414b4b3d982a356c1d88d5c967735446af855d1acd2cde30a85dc9663185424285de965735ec65282711b0d2c9e24585de9647153427f47598eb2043c38e4b1b84ea325258bc20b09f50da60f28368962732d4658817918dd2c363758e391c252c1e34d86f30ba12c0e03f8083052e0a442b28adc95ff11ec71f46998d0a1a62577c32f00fe020457747a78e66150c3d347518dd638e45c047298ea2082410787288ea31c9c105875095e7138427a4ae581062b94579817902fa32ca579cae500fe020c6358177190d2bbe0f0819695d70054012821895d3288c14c4ae580fe020c0408c8119ee05fc6574ae1852e2b7e06080b505b52b7600a8025043d1bb631283688cb700cc03486ed0cb52b6603f808115ab076c0cb4ad3818202d416b4ad1856607fc11b4865855a2b32101c87910d60e1443242018402080c2d54acd83ee08da565ca6b06620282563c4c5158b02e421c461b80ae07b430d4ac384963592560c1b5064205aa300c5b90c012af60d780d0957710841d34ab985560b5a55bc1f904c52ad62a0896c8ef714f429b89688df71bec37444f989c213e23b9cab101a20204711476f8ee61dbc1c3877a8ee70e241c187729567124c1f046638aba0f8a0b2c6630c82023207dc1a501f6059237cc0410df12ac604182b501a12abe1ff84389557041c7234aa784e207c42c84aa389d62a862e485aa953b0a7c0f7826f04b12a66206850b07312a5606780bd046e00640394a7b883229ea548c32104d10b7607280a285ab0b7405d82d4951b02740cd4a8b89ba122421b4a878c2a17ea542ca671c7d2a0e073843894f70dcc1d14a77814a0da2535c0e70145125625a849494cf169427f4a6389d2139c0174a5f865217ea0efc5b70ba23b9c1a841d383be074c068431785c20c5a52cc1f904c9295603e807b14a713842b04a519d5600241144a4d80fa102432c4a49802e0862003c19f01f6124c0034a43809e087a467c0f1119d28d61258371076e089e1cc822700d528c620f81ab0c52077c25f4a2b836203c40324a2782fe022a511c5af043d287e01c80dd04960ef40354a1b81b20fdc01f800c942f00e41d88399044e01a2508ca0d1b260eec6c54a0d87620ed46c64a0b808a0282504c4170af928062b3840093ab0abc16b4899811622640e346d3879e) (ReplayFast.packedGroup 6 0x33cc6b7839b0c5e395c5c884db030e1974686461b8756032405b83bb0876018402e8ceb09a611846e1436386c632521bfc3bd170d07ce03081f31a360dfc4608d1886ff000403081f300be34541ab80c5003a0e6c150862f0cfe0dfc0ba861b19163214560816b1a2e0c34553461b80020d5c0f9806106fe05d402f8d15073618dc34982a1047e037405b80130c42027a1bfc06100ba334c07b805f1a2a0e6c317863103963b2406e803500a2044c691838306fe02345cd8c8b1a2e2434688861b00fa1c241fe8d2a88d30004086805d00b6054a1e0c0c5016e0074009818b179a027a0f9c1f30342017403081a319ea000402d810d14760c9e266815483e70eac06480b703e610ea187c23b1a7d07ce1ab800101b600d408680b700262f4c335863300ce07cc55f830f15961c5406380b700c2004c00f8a8d05ae086439a430f957e18cc06d803500c2016c2cb83ab00be01741878cdb164a03dc36d8a0d1add0c3e06d806100b6165c08683ab00ba1fcc1878a0d02a90c3e0308013003e288c58041f386ae000406d80350cd618cc03386691d920434030805f00ba016c028830f03362f24383815508d611fc24587110e3611042db85470b9a1bc4374868b0d920f04234838306fe03dc330861f03e6324a187c3570002036c01a866b0c6619a476483ab019202dc193830f0e26023239ac7351aaa1fcc69f46f580261bd25e8c36505a50c3e2fb85f900c2016c2cb80c700be3284649839b061e3272193c0c7018a02dc030805f003a05d40bf8c85192605ac1cd832706522f425e9c4c906ae036c5e481c697a30b4c64e4bc9818a05d400e806100020d5c55f816d19092afe0bb8175018a02dc00e801301420ff45e4816d00c2016c2cb83ab157e342450683bb1a192f2605b81750026027c0bb80db006a0314030805f00ba014400e8281051a0ca40b58d0b19fa340c6848d01199e0dbc3f980f7173618c2330c17f0cc12e6e03d81f10c3d198606b808c863719443304187818a00740c3831b02d522860bf88a08787004c00f878d04310d5e51d8001021a0f0c1ab848b00c2016c62a87b90a8e1cba1abc35700b629d602e81548787000402d805d14760d5c08683c302a9089e01d80d7044d0f0e29a805b00c230ec23585d907861a2c37885d30f710d5e02d806100ba2f9c26984d918a6118462841cd89fe00162d2845a800300140e6800100b6018461d805d08ca2f8a000c0050002018402d835702922f42506c4d710ba17ea1abc001000a0d5c0e6485d819202dc1ff84368edf0eac3b7400d8756017402d8571140e2f941d78bef09ae1764006435780ba016c232814917910c3e1b288f6800b0004030805f17a600146ae8149197500365e585fa800b315c01c8bd3000a00040e68061001a28ec26484d909ae28340d1830f197e2dc42fd8357003a004c23f812286af036c009801f02ea0cc442e821917350c3e030805d029232b41878a75000a0d9465a430f80c20174656835701b6031c47b830f197932d63588cbc941b018465b81491a35217642e8066801b315c1de8bd300020eac0068a0d00c2332c2ec8bca801b315c01c8bd3000207341d580c9018e02dc030805d00a2007c6718cc9195606a421b8da71a360fcc2b383ff080e036c1328ca11aee0a94006827105ae36025e5c0c9016e2f2a047c275011d32ae26c8b9098af01845e98d9f000205246614c4789ca13fa61ac6f10ba52f4e1d881cd0002119402e8ce1029232aa497c05d00b6068c0d48bd886cb0d94497435780be018465d82a1197a0d5c64a4a0d829200023c2c0c5003a391c195816c8e731ce43c28c3a8e730ed4506435f987e36a41d88da08003017439c800107620ed467681cd08ca00060e6806100be01740008d6f08c2336a000c73900c201740008cf3077633aa000c1cd06be018400084611b252f3e1388d7c80030a8439c823f01ba07340d48000973f173c71d82f08e730734030805d00b61ce4628846517d51ce639c81cc87670ecc1dc8c468e73018402e805b08be11845f3435f80c2016c1af873917a22f4c1d68bce8e730d7c39c83b1076a331239cc0c700c2017402d8cbf1bee05521afc06100b60d7c39c8c3b187e28361d68c388e73018439c8da90f0b0eec6cf473987620ed46d0435f839a0d7c1b28c948e431c846e083bf1b891c861dd83bd1b991ab65c983bb170d13461d883b7076a37221afc4ab0282137451d41cd94761e1439081cd0d5a0eac1d883b509a200145c480c9018e02dc6d088f706be10da356cb9f14761e1439081cd076a0ec402f805d0d5a34946768d6b0d622832356c4d3028236d227dc69909f507d61d581f489ab0a9475d41cd8e421e14030873914762e7c26a84d31a5a036c5c9805f1ade36a426880051c02031c00f8dc1007207343f980671a9e08fc3568a431422159470685fa839b01740308cf309a634b40d080db00be35bc06386350cda07341a688f70d62364a39cca3b0f0a1c8426a84d300ba016c0ad8721077628ec3c284d509a6134400283ab0192031c05b8061086e348c5c38739142223dc1afc35f1bc60b5a39cc06100ba33ac02f86b11ad11cd615f823f1aa913560308dcb0776370a268c0c700c2185c26a873509a233da39ac617018e0ed42688d8a89ab13541d883b509a2371a26ac06100be13542688d7089ab))) (q (q (ReplayFast.packedGroup 6 0x10b406848838b5a184c2fd47f183a20342308c6110c15160e27185b50b061fc2188ce330621218e135802d112d1d163a2870088f311e44b04861836604140b6485d840e1412409c0f108751fce6f985d28fe31bac2e747d38a9613943e947dd8a96311a3e9c5c10a511f3e2b689e08f8b15b44da47c38ada24223c2c5310dd5079e2a181e68f07006c10f477b8b5a2a1a3bcc6fb0ba11dbe10b85048e8b39e476c473b879e1cea39fc1ff056609aa39dc3c50a591cd61e385330aa51c860d581e88e37101451a400d81be003213ec0d704f91c462fa8ae88e1f01dc5b9470b81b6071a384c415158d1c1e120874486af01fc1ab408f807a023a268c4d10e411bd60738aae8dcf14dc55a46df8076289a24ac44309291afe01986be8db706dc0b6466180761982364c30b16611ab60738aca8d1706c4467466781ce1b9a093c055024d05be2f381b502dd061e0db8186844b0ad41124655808a2daa31ec2b30c791886288800e8c3f043417a461d8052005c10f461b81ba003a302c5a90605165e5c780688ae3107415b857c801f003c30e443d884606f4370422f83e208ba1e1c04f02450e6e24c839a878336cc6df855d1af50e6e25384a510250dde2e484e50a510d961c4838710c50d8e4b5877b12cd0d5e02d80e111050c660708a0a843b07e410e430f89da00ba16cc51716ed07d60ff843c830f0424723416b9a6608fc18740c986ee0d2a028c05101921f4c10687dc8193082410587f080a31f0c3e7820f0f89001e23884750f0500060008007030e017402883b5076233b2028c05d00b62fac1d68be48003000451d400d82fe0d5a000c00706c6061c00083ab001a0ec4028816b006a133426c84c900ba016c2b880c9016e28346688cef18fe036c0d18713114105ae02e8a9a80a30ec426684d900ba01440b581a319dd05ae02e8cd080a30ec426c805d19a20edc1d884cd0756017c02e805101b605ac6778cd919e231fc20586210782337c66682a1073601e4712416b81b600d426488a107e607d2006c4cd09b2017402d80070ae20d8c0c38001140e2f645f6892f001a0c7418c816b05b22eda18cc40b00ba016c05b801315960f045f283f307fa2f5c1b68be901f205dc24983e11d06059a16cc05d00b6001c0c38363001a13642668bed125e102c5ec84c900020eac01d80d702fe0b645f7831904da226218cc05b000e017402f8bdd030e143c2058a070ae20d8c06380b70dea2f6c1318bd117c10b6602d805d00be2f74028862117c20a8446f8ec906ae022c5ed826d0de900362fc800c84ff17fc6ec85d084fb00ec450426383da2e1207dc2550451002e26684be800f001c01080c9112d001e0c385970c3618140058363029e000407b80c700be016c028801f000e2fe460d8c49186606841b6804101be0a841b28e8f1d92187c5cd81ed1852302c13e8a9104c62fd4186817701f509f6136827f144e2f0a112c31904f9001e1b18225030e165c30d86050016053c00080f7016e016c028801306e2199c2f985f70d160f0456583f3000e01041e182d90caa049c32e8bf085b3017c02d80510c3e0b6435681f103de2ffa356c05f00b630440f68c0085b3031c00f828104c9001e20280c9018a017c02d8051182e2fdc6178bf30342037c150817705b2001c0e3890f18991a2e2fc814f0756032405b805b080210d4266847f0d161194626468b8bf210043c2810d00b621840c9871107061c3a333c18706c608942cb861b00020eac3338b91044a053c26684d708fe122c34585fb0756016c0fa83f30d5a0ebc3648bcb17f91b2602d846908ca2f1a356c05b17ee11a45df468b80b617d42d78a2108021dba333c3ab00b628ec2668a0d08ca28ba112c0c7018a0892302c0c900b6008403e8667112e1812333c66702d601f41d580c9016e016c34583fd1452283421d468b82d60eac06480b700b610d4384847f141a1c2c1c18a208ccf05ac03e80770756032405b805b13fe15bc5e18cc9072710ec18ec4d70bf505ae03c807700f6031c062805b003a007c1c98bb9177a0c74131833102d50e4e03c807d016e016c00983c115960ff45fa43658726237a16cc66707261962005c61b0b2e0d8c0c380010756016c31082d90756053c06480b7086e10ec3bc84d70ace002a16cca33075e2882005c00b018e031405b805b003a0d942fd82d906620a24194816b10c21c52310c00b0192031c05b85d911ee33ec21d855b05ae16bc5ab461b8c36061c1d8859706c6053c1d580c9016e119437e8d268c37061c1d880010b2e0d8c1d580c9016e0144310861b087613342328bd48c43061c1d883ab1722165c266818700be11946b6461b8342036c1cd823f054218bc3198a5d072a0e4c52845978002043402e805b02aa28ec2698597030e0ec41da84651b8d165e2cb8463030d165e000810d00ba016c0aa81870756032405b843b00b6134c2328c5a88d300ec07b81a10dbe19821b1c4690756032405b83a106c5136e6de8db10aba35e21b1c05b000204340f9c05d02b1061e1d580c9016e07cc1d0800100ba061c02d810d02b10d5e13a808a830f07cc1ab800106c6018408683ab0192031c05b801f1956284422e818710ba10dc2b1856704ca136c39f873b070e11bc6e044db80c21e1c2378bcf1951061e1b1806100b6165c1d5805f00ba053c50886ad0c36) (ReplayFast.packedGroup 6 0x310c6c3823f1ac9261e0cd819903a2391a4a7cd53190e30b23f8c1d70fe11d163a28d53048630b2188c311170125363a88ed8920303141a548fb83a603440488b66918b16dc2e747458482092c60a44678e8a37f2213c42708d6264421388fb118a119c23889b691f7109c47d890108e222e2480c4710b6e2b0443d48fb8d322316213846b03ce184c2e18bee913f11c423b894e89f713ec177488989c22d32380c20f16ed15861278560884f109c38089908ac30f642b048518b3638fa380c42708fe079a2afc4e10abd14e629c89f6889b15042a18868884f109c1a087010f26113424c89d0889b210c10785b70899210e24c88f88e03268c38089bc8f27126446145698b9214aa221c9a3093625ea1c4c3890ad1109e1728443084e210a221c3410885119e4dc849913a5110e3c98499136e12644de88b90b7612d4221885112a62224233820b10f522262dd860290a310ac0f3479383ce0cac5e88793067a0cfc0fd44878b82184c243854f0bb5210e4218499093625f2421c9a5094a261a34cc9d7093226ea2b4c3871299109e19581e70bce15a444141fb885e109c06841e783ce1a640fd81e717e11aae08e845a83cf2f1c0f389e489f32db427a41e789f221445e384e10d5616cc0f3884309f21aac2d98851041e2ddc2a08bc711122f2c4b04701896a1de2355cbc7068227aa187c4eb061d13e65e38bf488cf1bfc38086d10d562bcc23384f8911321445e3889f118a083c55a834113ce16cc5bb85431111227e2708ab510a22f1c47d85b303ce21dc24c889e91f70d045e389ae913f267c45e820f089921465e388fb178e227c5fc89010b662b044284c01896a1bea480cbc7068224025fccbc7177e23fa560c4e115811de62d98778978f125c5e3444f889e13d25e3cbf908ea2ff45fc85d18b6617445e386e897fb0d044ec4bf9892e2fe2233c3af08cd2fe65df89d69583150c5604ab5977e27a424f8bbf13751a660fd89dc8d0b1aa431d444f8d0a30d2226cab5089a113c34c4bf5977e27a255fc415097d26be55f89ae977f2efc5fa8bf7938612644d54bf390de126c43f40998132066a3e7c7cf13d51a5e107869682bf057c0ca46c98d92166c5f946978d2e229a5facbbf12e92fce08e848508b12fc624b89c897df0c242ef4beb9b2a2bca5f3c41b097d2266212889897c30d9c0884bdb9bb617425ecc0cd08690fb620883ec8c931234185864897ab0c242ee4bd389ca28362b184fe8d070c242f041fb8d0607ec4bac49f092e268a2ebc02d0bad1a0e50689748b2307bc00886830b2125fe272850292eb07ec4d5497392fe25d4250849712e525d64ba849b133d2a862d784e515412f362b1801b01321f4a506c499138526b6161834e92a302d4061843a83e7016c0f9447988f211b423a8a0c8baf00a422485d688f3254423c8bcc92a326b423b895097a302040128264979b11bc4b14a0d88e62552505c1af032923a647e84a1092e23a23bac0010ee90bb617582ed005d2286040807f03311f5e274820483f70d040fd47d394161002327c0e708751806089864f038d07ee25e81fa8baf16bc2f382eb09d216aa248c56d0c0107ee5e888a109222f343e985630802026403f87d70ac60cac3c989d7141a175c282818903f52f4624b8490978f375c5d948a1892222845e34bcd894226125e5c11d1597120c22e48a18b961f5c19986188b1710fc2c588a0892327ac24889c2941b169427484e7141a116a248c9e5179a1f4c5e5856308021f5c4f487dd0af61f3c4f084b51596124468781890baf117422d85d714cd2f3e21f8e3e979b0ccc2e586190fae2f2e24d898e979314bc29584211c392ef620d84c3837a130a557c56316451f5e2d785630bfd1f4e5c78bbd17920cf43eb849713b2125c71487d307b22abc4e64bc986660cac2f385af0c3217ec2b18bc78942125c4c24bbd971e0ccc5de48a19142116a5e1c1fd04312ef61ec8bbc977f12144c84bbd8b5e270c4f5849b131e158c2ff86190fba278425a8aca977312343294b9b89ca14d42814b918ac614125c7c9e5092e27425c2c46b13212dde76c8b739bca1bac2c48bba96db161c6ca4b6b8096027a598c4a3092e208a4c8c11d08b9262e25785b89063083c106884c904f209c4e2849d1061209e24b84a3104d23ae2d2859b11d5099671182b504c926264c58497094226224c5c9910936271a3e5c4970f9523ae119853285e723ac17946998d3213e2475c10d08b51fbe3f784a109462052415c4a90f991fbe4c584a910551fa63f488eb09521fba3f4c4a109461fa2557c56d155e39dc3004ae98b5a179c17285c30b5518ae31585ce86a70afc1a94acb955e39dc2dc4ac7893212944c046718ce21ae22ffc5e716d916e62b685b90bfd2b061058de492ff1264252849f12fd2afe24c849f138d038e071809e909f163c2c985288d2f08344274513872a14f423b85d10de21a5c28946998d320bd255ac5d10dd61b4471c84f908a60bd21a9c1bf06a50dee0f284dc86f30de41bd4aaf89c615b42af4a87809a028252fc3790212385c44b4a51882238fc22288969477179c52f4863817602f44314a35817a225a513c7850ba1283608c802e9417104444b477b865a1dea4ffc7bf09621e7a4b3c2ab04d524be06580cd10c5242615a88cf836a0d2a18bc15f062d228608682f09133)) (q (ReplayFast.packedGroup 6 0x5040cb46bd844214d429d80c3004e17cc24686bc890f088406180270f7a3874243811085a7159c6f442218442030405a87bd0e4e1cb416982db16050b4e3998727016a030416982490496005401282190e520bdc69e472d8b8614d42f98bd48e53030405a8015004a0b4c10c87248e4f14d459b47258486092c1248d2e844308843de8b270d4a1b0e2b18c1a8d4b030c05a84388a770b945e844c78106020417283248697319c2788c708443088429a87bd0b8602d400a8073091a1a0a110c2210682088426388a90696271c285850f0182009429a8657046e308c17c860917ba119460f434b8182005401285350f461ecc3ae8b370ed608dc396821f0ea608345c08bff1c7209043524221898e030405f8535044214ec1a587b28a77088429a86c30a761cdc06080bf06951b0e06080bf0f520d2e59b834a8443131c45480c1002a020c012808105ca0c9411086c30a1e1c943a08729046e2ffa392c8a90a1e00540128221098e14ec0608025046e1c9c392820f17fd1b0e00a802501060204172832504420ccc06080b50f461d4c3a1820f046e1cb41698caf17fd131e26386c3115202145dd87b51782119462c4bc1978215742328c5e9783020c5e04bbb9776030c060857e8d871b0c263cbbb098d2ede0bc81c68d871b0c5dd80c3018214d42e482ff19651b0e28488a9010a02045eb8bed17d2124c2058371176e0f843618ea707320ebc5f24bb7810a2fa403f8bb707ee2f925efc0bf09892eee5dd85350cae1ef25ddc8a90f7a0c1c29a808317760bdc17c852d17be18245e0c46518552eee06080b5002a009416d8341043e1d2603f808305221d243da82510ec922a645487bc898f030c05f84c6915301fc06080b5002a020c0128535166e087c60488a916630b6c14848a980fe2f040418c2704e622a439282471861271e3d4853b0e6d00160028b909383150c61b44b78bca12da414c8290946271a3fdc4a109521fea3b7c5650edd20b6274821517211626598882d093a270227bcbbb0b1213da679c5090aa533c633c852a90fb26cc106887c99df162417749a78b5e16b42ad405182fe0142312c5af0092087c0fc821b0bee17d432a8625052d23c62d785b1134e21dc10688f0997b0ff40738cbc99db078426e40fb8d7207b415080fa99d707b4450c2a104511e2e1e38b8a8eb304342fb85ad0b6222843ac878a897f030c25f4ce388c611845ca4ce18b6237a266fc20f09f1336e1308324986f083427c4c0f99b630dc6074cdb99b608fc11d8d4299b734dc1228d589843091c11c8c2099a707dc52147018b661c02257c4af1bf9180607b81a10c01302e0228c0a99070134535485599a6215464140d984ea03647134cd98ac6141a616c083056e30b2669c17f190518862068620999f00e41b783f71bd6333a668c3f7116d333e06a806a999b104c1d34ccb999635246c382391ac9332e6658247047a354a665cd3d048234c2664c8051913006c0394c83991205dc6414cc7875a1144404485582fa33e229bc537198e226a426c89110aa083c42649058412082c48245379992223c29b8894999314fc2a189ee978701245e14cc793e614ec4fb45458a8a27ca65dc03719753316125806e998700cc0454cbf865e065a65ec411086d32ee1228066996f272c0ad4cb586e210141cc4cb1806601a2656c0b9019a10da654c049043e0864650c56509fd2dce07683d3087619542198411080119c6762827b0409161620c8373022115d6338857489f32dcc2c284f896e72dcc2e7469585c21a52541c3fd150532762498cfe8c370a8430d45e38bc610ea5fac03501f205dc06d816717ea01a264ac0ed00b606f4032492581f2067c0b344cb87760fdc492435d8996068c3854105820a1b6a1aac35d06aa17ea649c3d101da133421a4c8b81ce10441fe80a100360faa643c4850da9317624686d493ff037403547bf8b6e2c1a2cbc5651645049e06d8127006a165a3ccc7990f7e31744ff877898bb31743ccc79f0f7e12c45d784970f313216658835098ff120c71f4c5d88ea1e7a62dcd5d08ca358a62bc05f00ba169c2cc830298ab0b842c64c539c720b842c5858c98a330542888c3a989b0afc10382391aa931262b280050a0926e629289b8801b00ec0064a01813a280261ac5670edd0d5e0de8356811f036404746df81ae1b7a2b7c5650add2c9e2e1861306122c9a02ac0551ccd0d86073836085a30b4416780d0986713ac70e4c2d81e228f2614c47f08b10cee19d833901a10dee23f837a8d1b02ec3464c1b80fe02142004ab589a2312c55a8c5c9823101c2498df8981703840514bf989ce13fa5face8f0c612f6e19781e1033515e62e4852e8adf13a410a8500815715e4055856e86270b841894bd9888a116a490cbd91242126c48d4bd9892e128448c4bd18102020c7114bc78be6066a58dcd73163634e2454c0b501820b4a420c5fb1152065a2b9c0b917b102ae42080ab04e215ca5bbc1f904d129260148a4896db139c28242598aba09625b3c47f08b9271625a84b113892d3615c8236958338d45c04ab5875e3142188c2510621279e2e482e90b55274e01a8068929f253c6028c871a6126961048b8085d30b9c1744901818e24024a7c9a5129d0ba6174802e886b105421a49b9857608da4d7c5b317b509fe2d9827e934b091411c8c14933f) (ReplayFast.packedGroup 6 0x3d607a8c7900460992037c50900ae03b45da88c118da1b8c634823f054222a4152873d00dd09a663d8c6f0da631dc13483c718e6211c22f8c7884d30c242ac4057882e31ec059832718f631bc20b805718ee0f3c2ec843b0ab2133428b8c7918e61194132c13d18c1015e63d8c6f118231b41328295176a0a8402b81dd18ca22a420b80b308d631c401c82bd14ea03441348081033e318a134c4170166034413480271cbd0a5641b815107a6006c63b813905b221e2132c41701660a541328c6883bb105c059826701e22ed40ee823f064f31a414ac2bb0a322d7a0eec37318ee22a420b81dd064e31ac317865f18d20aec14a437381e2105c20c432784ce2ed403782a5877631c20eec0f1082e02cc04182b7185a07740308c6118e60a942318c76854b0f3c65541079c8e318a07ac40b18e60f1c1b9406581e624e2013c00b004a00540138085018631d463d840518e6145c1e383a28047100c0598609098a0494193400b8056041c639800b0806149a005c51f18f2041c639889718c202cc2318c7700460194067800a8047041c639889718c2118c63b851f18f2007401180f50342319451584cf019e382207ac89718c20a9407a80550a3e31e4015807d07be31d220dc41b1c11019600e80230166034c032451f912e318408388868007000c72f41a9882a002a083c413005638740838e1b0c6a0f245da852118da22a40d2c3c711fe31ea083c89718c200ac0598a39146e271c05781a1034a14846328c6318da099c0838109176a06a4634823f0222147c0788c7d04530f1c1148c7a83530ae40d449c7912e318407a8ee08a430abc01180b3015906a6011801d0166034444b8c61005228e451b81a90342069463c8c6518c628c40838521046d145628a811091832304637489785f231ba293c405112e31d2290c5210a4e16aa152c6e318d200741548c7d0166105c15249b9878e20124cfc23f13fd24e61588a3c90ab0374034465d81b601a212cc2a704b1098e13181b918e631bc09c846318c106e642d80ed191102ce3718c69017206e45da80b318f6215411e8c670cba05ca43ccc6108c631ca42ac8550cbb06e45da83d1079231dc639845f08c6197463c485583722ed405c8173016631ec1a58cad19b2223a059c1b9176a099c63286e318d228e451b885518da0a8406f80b290ab0f4c06680b901960b5c47b843b06fa32b2059c1b9176a0f4c0de8c7906e602cc03c88548cbb06ec630437388160dcc63940b383722ed43718c6900ae06740598e1b0ebe19720dcc6e318d2015c0ce887918f606bc0dc81b5037a31946308c6318f2036c03c8939133e31cc1b98c6f118231b463882a1047e00e472f4373881e101c63e837318e9267e0de8c79037211946304939878e221e2328c7286e70dcc16c4879910e036c43c4887910e23fe57b8c70910f18bc72b88868403080413548f1878a3332454c0df01ba31941338bb4911b037465d4887837219760da865d18c121e60d78c6490ab06d463146818092087c2728ca88afb0f143134419879e0e8214ac5190af909e613c82d68453018406180d115620a7415c82af18d631a463681f1052a08a406e867b0d02221c2ae841918e901d60de8074908b03ac156893918dd0f8e1b783e28f7b0f246448dee852b030c287850d18e60a5463e476b83421daa3d7c29f04de0b220f5c05b01d6034209ac1eb0f7a1ebc09a8c6e8f7b04f4637473d8e7a08b2152c2a1054a31b45228c6a80eb105c304807483d728e451b82fd06021ecc639840d03d61ed615e8c7c8f670d9c32347af85f205723d4c73d00dd1e9e1b986468e0f31ac6338c6d052209bc123884483d7102c0f58c788dc70bdc637465d8cba318a134c07b00fa31ac63a84111561099e0a58c6e84cb090411c823f18f6319c1658bb484c731dc0a88c6e844b0ec4638400981be068c00441eb880a31d40428c948013143412081eb00f601e40048c6b18c61c1c19082b504da099a0f5c2a100ae05ec1318e6103d607c4633826d18d608945488269063e099220cc41900c214341208ab118d607c426a870714ba09bc3178c6718e2287c3718bb48f47374c44d477d8656066a3b5c2ff18c11d7e09c8c6e81230cc4048819a8ebb2154589475396122a242318b008e930db454c4745884226e4292802d02211d0e0c687408cb7035432d47418096048a394c5ad0b621d04394846d08ea23d2394c7410b5a1ca447847418b5e16b43a088f108e2277c106888c8e8316bc2d685b108da11d443e473790f211c4448473388c6117c554472d953e338c5c9472988e223fa393c3fd07d1090e1218d491aca08ec62142438e4e090c11e8c048e4f34c41248c148e4b122c2ed4719836a0c920eac1d509b91af63a2899e84a3303c35e872504a2303c35e872518051af66078247049208f4609425184822ffa0b0c48b0979030e06187a70f2e126c3be8161155e0942324c57f06ed094606187330a7e1eba0b0c7770c92030a044c251010a01fc04180810112325c64083dd02c21d7a324c5470e65121e23d845c844314ac29b40c38f7a088406180270222030c01382211c3a14d432484870a6a12042e08682890f1af42e08487018202fc05a807f0046005404180250a6a12342ed85e10be217cc16d829704321d24393898703d22b9438c472780fe008c00a80810246))))) (q (q (q (ReplayFast.packedGroup 6 0x22a62cd84811c5d229e27481f70a01225e2ae8d82910f11345bf4545994a05fc690444d8a8a11344b48547111d15164b78545113521e61378c8c8d03012434080ed00e521c60da826690cf2364161894490cb0b0c46b4845908a207242bcdd108b512c641784b110791a060fb8b4d07a61a02423c6e708b108b60ed822c8d0307dc3404845873612a44bd4839809a087a415c4a11055181e6e989e908da26ea262c60709891f3e3e789e48e631cc440c84a3131d1d4620e83ea8d1f0374125868f143d17363a885cc8d2f1a5c42b820b041a229a404c4a9094a2022400c40d142d0e8e1d189fc8f7b02742b387d28f6b0b6429947af8b6a14fc2e747ad89ca05ea148c07f05211ea61a88ee71db10566015801b02450076009801d00b605623b5c5b7173d056609181588ebf035441c4749875601aa39ac91b09461fda398c4a1095220ba38dc2e1041a2faa2d1c91f1002043c46e42018b3a16542d185a904011c1e4e289da8dcf045c08f802e8aef067c2bb43e581e20f92371c2a1154d1b860cf8bf484f700e413d46d3848a308235cc0dd1989109e27784268d6b08fc561437b8c2e0dea351c61719d90956184825481573a2c055469d80fe24b225fc0d5196102fe05f84be8cf310445414457883a115a339c17712490c9e30783268cc706cc738465f8e6a156a289c5b70a25193606e871a8c13257c25889568c0b013c351457781ae2eda2b8c271198514e60da8ab08a4f0adc52c4521875e1d2228fc59b0c0913ee27581e689eb12145f744eb8ace17fa1efc30907bd08161198204899f185c1978a7682bf04340af441b8ace28ea20cc5af1ba90f9620b806687bf153c5dc43a393ee15b44fd438f882e10ea06cc23901b10df6104820b12050dce52483c286cb083c3688e3919de13d21b1c1a1038d0d2e17084fa864f171425c85770c15008e204802285570aac101887085f7021c1388b1a85b30d9c70e420384060aac1c1886685570d9410142a58c2e2d6a14ac24909e201b46f3838e84f70eec1ae8ee30cb909e62038ab2819b03345624269832e012c0ca426781fe05b2132c04b014109761b383a482cf27144f6400f801e059c2a0853d13dd059e29c89f282cb00fc06b817902ca059a12cca630a05095624685c30bc108b619881948453013c0248158804f009c64f8c8f04de3262112c4b1137d07c64e184b113b107ae0db8be683730b9455541a58ace10da0bdc5650a09058e2cd8e2e822b045454641358be2041e36e840081670cac2f385b10bf5019e15e8abc80af037c0f54027804e35d41398d42804f09d41388d3a80470dbc331400f86c61b9c4b7400981ca09ec55c40038dc631a444b8c61000600245da80f101e631943588c6c8017133c20d40038006003c6398061082602cc02b80c30371000e033800f18e604d40138c7518fa003c6398413016601840338003156231ac2ae86e318d207c4011822d054200245da823f001613543398ebf0d820974186843707e60f940b181068007009c63a807d0006003c6398067026b14246664003804608b43718c69054200245da823f1152014c001406798fa003c6398413004608b43718c6900122ed411f80b30451009e0078e2918e5008e0078c7300c208b43718c6900122ed411f88a90166100c5588c6b0046009c63e840918e231d401c8a7b00ce0f1c3178c7b14ba143426a40278166003c6398061004631f42048c75080608b43718c69115200245da823f156231ac28484d50c4e297431781a48047008c63c800f18e6018401388ac8047003c63980610166103c2038c7d18ea0af4744400f804602bc09a800e80471b8c634802300122ed4116823f054222a411240238a22143c02b8c7c801f08b43718c69054200245da823f115202cc630817b0a12095463e8057082e003c2058c790046134c370425580122ed411686e318d23184150823f115218841d583b508ca31dc63c84cd1bf505ee11686e318d20a840048bb5047e22a4029825518fa144420687ad0007000c0bd4255845a1b8c63482a100122ed411f88a900ae143c1db869d18ea15c463587a909a908f634987ae845b230463641dd886e0df421d400f876e003a004c0ed001231f40ee8c7b0186016c0598a3d00121ed20dcc2bd01a100260ee8c7b001214242858c7301da1ef2004c00918e610340ee8c7b18e20ebc1b683990d7209540dc8c69055203b40ee8c7b045a08bc120823d18d631b463382ab04f106e612c87ad001231cc20681dd18f631c41d7836d07321aec076805904ce31945688c6b054e1dac32688a918da0ab44328237037215bc16b42598012077463d856b0186016c005852d04b201240fb802f09d6172429442598ad60774004852d18e6103463d8c71075e0db41cc8ea700b2099c6328c67108a31b445482470e621dac0f5c2a31d5506e60ee8c7b0696319c0048c73081a31c41d7836d07321ad475f80ed018602cc635870703de19e4156841118ea0b5c13682588013104c00486e318d100260dc8c79081e077463d80c304ce3194059800918da0abc0f541b9879206e2131c3cd0a3a2a541d341dd83ba0f4c0768cc883bb0f4c3af8c6104c6221c63c40f581e619e2037c2fb02b9015e02b80ed176a23046368c7b18de07743718c69047e0a8445482690a12145c639806f18ee03d4112c225001d) (q (ReplayFast.packedGroup 6 0x14f40948145159504a63d588070ba201bc29e85430d0216bc241812902c611545e18acb025a147a403c06f0a8614d429e88b10ba301bc40385d100de201c45647ab80de14f42a188af08d6201c29a88c10f561bba460c5030b4a38fa458c5030b4a31fa457c06f115e174629f89e10ba227e2457c06f115904a629a8565042e04a427f48ad913a1adc4d747ab8056006c72885650f5508de11b82ad0525229e453853f136a127c4f04523855a148a453c88b093e21ea44cc0bb019e10e229ec53d10d214fc4b6453d8a8e14f444a48778a6a139428185c90d021b965d1852b073e1b9242bcb9b0a85211e11a857e8c9313942e48bc91c3a08d4324480b89ca1724453805d08422e8a404c80b0a8501be2a184e50a6a328429a8543108e13944048aaf087202ec34680f101da1d5c1bb83c50a0621240378154908f104c20b83769017139429a84fe901314d45e984328c0b1a9c6144507802e141c29a8bf90b5e030c27f85a50b3e166430247b58232116a3d5c0c30a6a16f427f45a78b4e1ed424f84a10a7e21aa2d3c5a70f56129429f898c900f11c423a85a7935214fc43b4129818614d42d381290b791fc629a8bf9018613fc2d284e90da5169e2d387f08a0f14d428347f18b320c0c4538b4c8f730f940aa47b5893e12844bc47b1895225da3d7c017014509a613480a3197d1eae24f84a510dd1e961a380d08f3f0cf419f80d08137026c3e9479d9c7e1114353845c8f3317245e48789888a38fa296c52d0a56107c6194779852620e414b45418a8e150444946058c0a116a3bac41305b11d9e0de80d08a87172c3b3844d0a861dd43bc87d083ab0d1c0ea47758a861dd42a18787893222123bfc1e91c7d1de624e88848eeb2f2c43d4773868e030c0ea47678ece1dc641a849d13911db63ce8b808ecf030c3a38767068e172c0ea844c8ecf172c22689f513921d845e589b08ec312d423887788eb70c1424484ba83ab183c24481d503e51d5e2e4852b0af20e7c2bf4755866a03423a3cbf113b90ba617485aa8e5f1d1c397880a818f031c40489468d4712d430444cf8662065e04e819686d3185c1b444bb83c22bbc26786a283ab12ec0ea40b7816e203c3a7c49d12b51d1e24e84a912911cbe24d88068b8b171418785aa888f337466a824517c50d4e7238cbe816f0d4c05b84470d571b9c0f34447816e0d4c195844712c2125c4ad4447823a16c430781db096e11fc26e80910972069200ec10d00390d4e05b835306cb183427a4353889a0d4c4c880b686a71cbc05b846b023a25a41a986ab088e1d1c1b28963092e25721b2c5d30dd61d3c1b288b1092e22ba355c6ab016d0d4e4b084a112950076546835300391d3e472849711c51d1e198809d130d029e19880a684af095c149472f8dce02da38ac5a50b521ed2386c1b514151b9e08e8b668003000442b46d38002211a302c0010c091a9e00086e687cb00041f24539800214e2267c001099d09660008258861f0004187469580023a22032c00100c9019e00080668c5700044f345bd8002298a168c00105a10cee000833a8ad300043f842e980020ba2213c00111f50e5e000889885db0004176438980022d1a178c001127d0b6e0008ab0858b00043b941d38002074a160c001145507ee00088ac814b000405240d1800203420f9c0011bc100be000802e83d300046e841df893e25820e7c00103f5072620d8426818f129c2528806818b337c45740b792a612644ad40a78ace027414c4061929612944a9405f92aa0e244b5405d846615a202dc36d071501566d48d610a2236e2010c617065e3af2000c7750042000419b8798804300041828770803f073c05381c88027159467040018e5e007c00980010042087c0628309018e02dc02f805b05b6154c128402180020c243dc80c50f561db4397877500ba016c3d786eb0de638e435087550042081c0f440218eea1cbc3b6802105861d1c3aa870d0f5e1bcc35086eb1c72031c05b82db00c21db416082c500be017402d8351037e055408682f105ea0b8c1228c4d04722f741cb81a100a901862b280c7003e120c24487870f32129c1a0826b0e2a0cc414940218eda00842da85350c55008639781df00c2081c010406180020c243ba80610f123364252877e80430004184877500c2077c3c480c50f621d5c02d80210026007c10c8ca109be1bbc24485bd08821e641a086950ecd077e3aa876d0eea031402f805d00b6077c36987ab0f5e1bac3798e390d4207a617a8b8106a204343b081bf06820554244879883bf1db4062834f0d4e39e43d787aa818b1dd42e480c50a9a2eaa062c00106121cbc3aa87a513821ee2030c06100b6120c1eb401d866202742b3829a800f0cc42b2888280031e7c3b68001003a03142db800700ba016c0ef8153021a1d3c3cc8b0706821d6a0efc1bf000e077a062c775018a02dc02e805b090607cc0ad811d03d11dc602f805d091223043b8401d80b601743ba848902b6076c00e805f00ba230628f8e3e8ee31dd42448770800300043dc477180ba016c3b8479f8eea2304225805d00b6056c00e81db0f3d1dc63b8815a918312243cfc49f0f3d1dc60ed801c8003017c02e851f18ae2ba448086d5091a0004593879f175e12b43b845db848a3072100c2b5040107362b181cc8903154424085db0be22a1227ac5c309e9) (ReplayFast.packedGroup 6 0x7c437d437b86f61b9c22a8ed90dd61b4438e853d10e6083457989968a7b115438e84a51382126c43a445583ca150a1bdc37b08aa1a3429f445583ca1fba1bdc71d03ca11541bd84ab17f5115629e89c108a91c76476849b11f11a364e087e883cb07943d681e50ff604a4346846b13221cba346c12900ba174c3758e3910361c7423f86e708ba1fb4346873a903704a4352c6a50e2b079c39846a588fe117408e84868d1b04345864231817a1a3438a41e583ca121c5e5812883cb172c2ac81290462121c35281e48e3b2484474881b134a1c723d7c60f1412182a118c4870dce04a20fec23103f9181648e849b124d05ae0b58769181104662d2811908b5140e3d7835284d307841978268840b0b9c10241e58a0616940f2845a86a70784302835286d30c141b4481f82f60464624481b918e128445b481793b212644de47fb8a9a25fa369c4830da51cbe23b872e8f6f06dc0684395936a0e544a9423195a208c412b45038ab2140a39ac7fb0e691d2e3a5889a8183020c03f80b501822cc23d2c3490f491e6e44c88f68ed305ac60c8239186117162f285c48e9721944a142dd809a0b7238ecbf3092e1284436405f870a017a044c7b70e3a1da43a5878101121e6a3b0c4710ec1110e22184a70932209240ac91d094a247a3fac97517ed1f16237881e8eaf16f42824707937a1f144db4225844a1c1a1c2c38513660e0c1c38994870b0e141c3897c8e73184c2ef4225844a12b44e74707844a278a0b3c167095a1c1a268c75716750ece55a84d107661fd2308c4130875108621086108bd7139455085eb09fd0d7e39c835e901730641d68c1690132024286850f1b5d20266ae850b1acd176e2ed8d99181a08fc6a045db9aae176c69a46a3999a1a8c4dc48079a6232441398d508eaf201c11f8756900f35cc44b8d888ff330746b583b11add1fde1b38e1705b11a8e28d83668c131a8c30484ad12c91fd62688bc48fe311ac1dd83b5142209146a541f18fe227ac25a81f08fe312b40f846ed827e1bb2221c9a3093a2072094c129088515a6361856880030014361856317b21f4c0268001105a1b723eac7d50952126c3ec47d58faa127445a47ed8fda12a424d87f88fdb246424e87f68fd71fc43f684990fd51fc6253849d11dd1f363e6849d10fd18ae551830f861e18aa3e4c2450c41045e36180051722045c08f85bc8f331e6462447c7810601fc57047b58caa0a6a3d8c005105a1e6610b80008ee7195460a459189c21584579455f94aa157c52982a70b211d8623b89528eaf30f4622855d18491cee3fa84a911d91c963fa849d11f10bae08e832917a20bac35346ef8d8620b43ce45ed89c22f3c2c642eb85d60984711871904cd0a662b18dff19b1048614c89670535046609081190b79160e1d88c428ac3081c2b044418882160a17dc0d505f515c606a8570863f139c5064201863e08020b7ce69002e05bc2f685e7008a011c4c340d985420362310c0531cbd0a5601b82948997184c39242fb807e132a101c3f304050afe15f82fa85530aa4310461b847e186a2b0c0a70ac22802280c5630a01026e00d809a83a7074c0ca43439052125c24e8832858b0d141a182c48c931924411849b102d192624e84a9130518160f08bdb01fe32fa188c5f10be60a4a094c49902510b7614282dc84b30c4425482588ba3043456545a7895220d22d1c73b10a214aa2a1cac712ee126c4d0453d8a7a150a2b4c5a50f6a16f2112c4b50449151e1f483d68a871ec440d453f905621bc25187c68a7b129c252881488ab17442538454890f121c40c849b1049121e254849d1309106607382968623208424d881484b312744c041638b5e158c25b40c7841221a202ec0c70a86058c241805d0fe2030c5e5856303aa1cc20b1c5430a6a14f42728ca10a6a150c063853d09ca28340b1805d0b8e29247288bc90466212410c84ff009a17e422e8341130e11fc3984163818e058c2a14237866210620fecad1046d031e063805d0692030c1a38310818f150c2d7805d04b2031c24381fc8a0f168c17a41fd8b8e17940fe44878a6a159462340c780ba0d241a380c3018e0c4629e81f3114d031e02e82590a8614d42728a0d09fe25cc19385f9009e01341a380c303aa0c4406385470f5507f65248e51043211240fe439b8736211223dc04d009e066a188c5690335096602e85430a6a215c29e8cd90ee6169a0f2c119024209620b1c0c30a6a140c2d284e709d21a9c22d406f8c2e38c2030c56516ad01762a1853500de018402e853d090e11ec57f88c102c616a422286ef0d0204b40a2830280bb150c030806f08fe1394061853503ca0c445658aff023e01740f443118aca139429a8b9b0f32212422e41e5818614d45918bf90a0e192440581e90c0904a6252898480c304a429f8061136a27e429f8761139901862a188090ac6018447984a511d901862a188090aca158c2f581290a8e01bc0618857040e292472880610912079416a8757136e22e4188891f05ca1f223abc54700c212242a18877040e16dc2388a2708a636341258c4a825304a43ab88ac83cb17e42f8830503ca0da405284dc8f93112455041298a8604a440447ab90f6129c3e8475788e221ea2e8c86b09521f2222ac4a50f8d04a62b1812880bb08cc02e82bd0ead04a643984a510f501be2e887ab00de))) (q (ReplayFast.packedGroup 6 0xeac1e280691aba18c4311805a827f04fc68940b98dc233fa03bc13b19ad003606980e701da324460a8033001a01a459e80771ace03cc6a980ed182a039c648800d0ebe1ad401980d300d20eac3f7400d8c623b2431782cd01da30540788d1301ce32440798d53017602e465c817f001a1b7c2b88d3104da354455b81f9061a2a441d48cfe817318c476480771ace03b460a80e7192200cc0788d1301e6354c06980b9036a022c12d8198836b05d40bc826719fd06662b88d3104da149c6a840b588ca04c466b407780ee358405a8d63017206a205ac0f11a26068c0738c9101da305420780d301e6354c15180771ac2356c029870f0c66287c6b283cf016a2cf40cc89b90c4e357c50d826d1ca102d625f8c1480ef356c0798d53054603b460a805301ce3244019807701e2344c06983bb0cba18bc05a8d63081e068c32c40b581a603cc07680e7192203c46898d5b182a00cc1dd865d036a18c47648d53017602d467f81790ae2022c6a8826d14b102d63188ec90c5e03cc6a982a301da305402980e7192201dc0788d1301a602d432c81a119ae041433181750ae20c846a840b5817202ec05a840d081235746af83e9039e38820dac6370d2618c476486331aa60a8c60a8053129e34c4006825b04ea32e40ba8179058e33fc0e080ff0e1e1b6c2078d62833301dc60a8033129e18820cbca7f14fa17ea0bdce5114921122065c0cb0de505a60cc824f062d007617085d3161a1fcc00e86f2822b06ec6f840cb8d4226b2055c2af01a102662d78331013a02640558197022a13ac16987ad0d22032c135856e822b02ac5468331032e03fc04c8115168618b447b833d1c8d045608a85e901562a34198819701fe02042d781690a1a28041bc8323125e2aaa0b4c0ab151a0cc40cb80ff01022f342de817a822b16640bd811501562a34198819701fe28040b4892f1c8d05a60558a8d0662065c07f80810a1a0c7c2ea81150b3230d42ce859b013216bc12f816909760e5c30c85c50ab1045604c8b43055e23da055c7bd03ae07440ed8099013a0cc42d7802b063e139c500817b0d2a1044165811507ce02ac0ed83470c3104562f389870282088a055c551102502660ec8099101e0cc40cb811505962804208809d0aca07743bd81b50155077604c880f042e085408a8a01082216bc0ee842d0a760b4619a82d08a770cc40cb8539168507765008331032e297c54680ff082215640da8b430eae077429d88628eaf179c4978e48836b06d41684099901e0cc42b281d9151a065c07f80990ead045608a880f810a280208ac1d90229007610386a10039057e0df815e8e57036c39547838a320aec56647778ab6221a3b3c36f07ee09e4342808c8e9f10543b344b580f6236a23dc5bd14190d463c188a483bf086c587816382c621320e1c47b0431058e0b18905106222920b1c891120a232a063c4b5038625bc4738821122e031c1038822818f208448b81c306a225c447380b70e9e203c4b7877703ca208c0638331103e058c0ef895290472e0434d86f31189031e45980c711cd20861a8834112e10d460e1835112dd1c0e5c881e48977097c0e744b5838601744b74299840e0a621a8ced90dd2375c71e84b512b5070e4738b2712c2070c4b4882312e221a410683510666245c5608bb286a3070c4b484bb101e239c434820d104625c45938961126620840df8bb30dfe1c0c71c84a10d420bd44a589ad021a0d42410c82312e22c9c410896089772c9c251896086170c2c24584ba86a32a3445941c3964e25840e189330df620a20e1cb2712c220a44118971164e25845d987030d421ddc4348351135a070c45984e9101d20a624f89528bbb17042ee48238612321c4a98b2703bd20866428bb29037081c1bd470180ba1c02280c50103c90b0e46182c3110918ae19387a48a1b085c10a802e868b016403e84051d5500c61a2803081b307b406c8239114109062868241112914ee2f3853b0c550fe63688689162e0fe413b48198c2e1ab62d783e6851f01343568c83051e37d23f7c51715751f9645c82c312691f6614382d487671dd41d947698fe21da41d68c2e86b3033c1ac47cd817623523b4c7691a7d1ce62e187388f97014c02c8c3a8f33103c2068daa8c17220455d860a8b03105c2c045dd8a9617722b7c8f716850816130820489d313a408e8798822b0c7c08a856e82cf01740b3456f8ade00bc10b8cd889d3159427482150a091dbe2d2876f03d11dfe2d685e50c1a0b4a353c47f0efd07360e684e91419073618f86a703991f0e2a882548f5b158c42047ab85aa11342ad8d428f0722ec08787e48e770b0c451420b841639cc425420b8416083c429472f86f20fba38ec83b093a275a04cc32f03b20262200c62708011bee2428e368c570b9431545038f86242a148c08305210c4e0fc8a428133046c04c402d805a1e0a0afce1302be0c4a134c2690a06391a346c9c10f55169e3e684a30f95157e2a18497093a20ba2a1c9c30946209229fc53f092e12743ed453f917a128c3ec44ed83ca13b44c9853d83ca169c276c4ed1032127439d89c110d913b624d84a910490b8e171855e840b13b410244819152120214ac3bd052905960cf816486f70cdc1bd445599be212a1bdc05d06f5113e270844e86f711541bd871d1382227222ac37b03ca27d21bdc37b1db2) (q (ReplayFast.packedGroup 6 0x40408180ff19fe028c0778c150072046c12186350cda11840ee8d630856134c1328d130aee324208dc4130a2903be06a802b00b6191c6ae40a382060404015805b1aba356c0468d61163a2c7c1d583b901450356092805b1aba023401f8b1d163e03540778c15008e048c71f859b0b521eca077c08d00c6056a06ac0ad01aa134c6b140d5811a11846b040b5807e12fc3a08c90815f00e432e405b811a35840ec80ad015e02342258d5b1ac20eb401f84c9001a04ac4308d1319fe04b460a803901b601a431886350c4619b402d857707e60702057c03f015e324405a821d19ad02d604684631ac102be0468d6103b202346b08d5b007e04b460a845f1ac6041407740a39aca104c363408d9ab602b40a38c15015e324401980d509b213346898d63011a357c0518cff007e21c2051c1790ecd0236051808d0c4d02be00680ad007e051c60a8b1d163e2dac1328567015e34c401b84d9099a0ff418e8d131ac6357c144828101b6068c203807d1aa6354414f87c8815f02b4006803f04ca2dac2b38b1d163e0a3418e40a3815a13346b180b51ab9023624480ac809738a46ae403f9ab600fc648818d1a26062467f819f032202b40ba84c9001a2c7458f804b182a00e406d81c70cd618cc03483ab07762cf46b08413086e0ffc18e404b807e32440c880ad001a051c6b0804b08260f240968cd7086e2c7458f83ff1bea11846b1404b828e358401f8c91032202b458e8b1f1aba012c1ff80ae8097356c0a38d61007e32440c68d13031233fc0cf8191009605d4056800d163a2c7c051808d0cce02be6fa845f1ac5023613684c9001a2c7458f8d5301be071c335866f08be358c14784151bea34c421b828300860f4c6a88d65199607bc109403f9ab600fc06a80d7027e305201fc0ad015e358408d8cd7028e00fc0ba84c9001a305426c8d1306c619ac33486331d9212fc57b808d167a35941f984131d41046e09880af823a335c057819901df33fc05684c9077612fc31a866d0aee04ac68940af823a335c0ba80af1aba0eb407783f307ee0fb46af40ef807e07440cc40af8306344c040811d19ae03f401f8175015a13240068b1d163e02bc1f9808d0c8219b40e381a31ac6107c17e83010f3e046c5f08367030e0c3a057c1831a26020401f8175015a132400680ef011a18ec32086a90cda071c05781a31ac6107c1f4853903f6357c59d83e2823b11ac23184611aba358c056803f02ea132408e808d0c8219b41b181db1a25047609283f71abe1e9c269815a81df0fdc1f48d5e815b05841d58d5b015a03bc0ba81b507e60ff4648803f03a2047460a41d1897e035449141b583a202b2077c0ad001a03bc1fe826481df03bc60a8161023b0f246ae81471ac204b40ec40ef82c23244056841101de05841d580ad08220474006843907e6196c136837281df0eac64884bf0c623b240068d3108720fcc32d808f04da201c6a98a1505e102b607780ad026304c46b040ad9ab603bc0968c15007205841d581b5015a3244133865d048606346894267815a324400680ef025a30546ad8d5f06de18bc31a86a90cda099c0dd81ad0366358c6898cff06ba09e40ba83f304c9099e31780ad19220474077821d036a3594061800d01de04b4235816107ae104c068829d015a324437a8c1500a6357c6ad8b1d163e05d40c681910312344c2fd8cff01b609ec0cf8a4d1ac613146b3421d81fa1d02056c1b51aca030c077812d08d605841eb8c151ab6357c1b783ab05f612fc06a83f70c5e196c6f686a904da13bc2788d31009e04ac10e8d131aa205e4138802319fe354c6b381b3056202b20dac0ef02c20f1c6ae845f036903be0b08cd701de0f3c1e38d610287118c6ae40ef99ae357c0a180ef1ac1050e0b083c51aba10140a38c151aca356c2328d630286093e6ae80db142e01d440440ef9aca030c66b816108d611842318d631aba10541e4824f02b60b04345833901dd093e60a846b1abe356c0ba82fb192206340ad4243982a01b425f86bd04863b1464841c184ca32420b0c24f02c2050e0a18d1282c30704006824f028e305406d8d5b0072099c08e81590262335c4028d5d167a0db4034863108ca188c6b1843507e60e3427780b702c10706127800d028e305406d82cd19fe09ac0e0862f0d5237ec219843b0cf2358c2098d5f1aba0fcc60841c19ab6093c0a38c1500720704034426b9ab6093c0a38c15007205d413542cd9ab6093c0a38c15007205d40c4826b992209ac046863f0c66070425f426b801a0fcc1fb85730f9a1a546af4267849e047424741c1801a0702127cd61023a11e436a84bd1ac61b546b08d5b08be35743228c15077618220eec46110b6358a0ccc12d182904760068199023a1e3c21a8d5d1ac602d46b181d79aba117c6b0411d9ab6075c6af836f0332112c00683ab0906358408e8265192200fc1fb838b0cea18e425f8c15079204b46ae81d988c6335a0ebc19903a300342088438833306640e88d5d08261e240068b1d163e38fc2cd85a50b521dd408889b91aca168c06181d683a306643c48d6108be07446b184250ded06661f981430332344a0ebc3f10a3d07464028d5d08c6117c66b81b59ac606ec55f4199889600340a38c151ab6036c0cc81b50383184459e41b581b6066401c80690c62188c02d838b1aba0dac40241998072) (ReplayFast.packedGroup 6 0x12e0058d5f009600ec0228e1d0056356c1b7803f1972010460a80350046344c31786310d52188c1c6827909de33fc05b81ab02da076c304404b807600340564045882600ea020c0231a2605340118d1301fe358401d83c90046046c689403b8046344c6ae803b1ac2117c08e403b8046344c09b8cd71aba008c68984650239008e01181a30016357c01f8cb91ab6010401d8077008a0eac1e883c5182a357406d80690c660d12022cd5b0046068c0058d5f007e32e4022804b192212b4057404b804602046ae805b0095020604080a500ed012e01d803f1972356c02080230346002c6af804b068a18cc05140458102011403b803b0016357c6ad836f007e32e40208023080e068c0548c91014a35740258345010e18cc36083e10706028e03480a3182902960068b1d163e0292054c36f07ee198434283e0814b201400d802b082602341c985f3031605c451d809e811b0ffc0d28a6a810f00ec0058d5f0046101c0d1807d00b2012c46f4081808a01dc0058d5f1ab60dbc011803f197233fc24986730cca069c13c83f307ee0e0c64886e1182a04ec18c8c0b19ae08b405a4045807e32e46ad80410046002c6af804519fe03e40bb8493010e044a022c0771ab6008c0d1800b1abe00fc65c8b1d163e029426480af1922020406d80df182a354c0228667063a0a240464081814a01dc0408cd7027602a2057c3f704f902a6264803b0016357c0118407034601f460a80530e5605d4430408180ee029426b84c9007e32e46ad80410016357c011800d163a03dc300808102ea32442328d5d100a00ac00d81710142106c04f40a58076002c6af8d5b06de00fc65c80410046101c0d1807d001a10cc21d83f30826357402c804b1d561abc1c5805b80b62cf2046c18b140901de0058d5f1ab6008c01f8cb91ac2029467f80770152023203bc00b1abe01f46ad8023080e068c01d8077182a0f2422f8d5c815b104c38940a983662c7458f845f1aba104c40283a706ea06e455140a581f205dc24986f9010f0c6c339403b8046003401d8c15010e028c6648d5c8147016c011408787920f440eb403b81520a746ad800b1abe008c20380a3075602946ae8a1708be11946b08cd7079e00ec0438d651aa6030c0328808814b0eac00683c508260f1c6b08d6508c2030c66b808701a1028e0318d5b163a2c7c06383bd167a359420983a70a2e146c6b382d9054e08046a840878016357c0d98c9d017100ee006829f054635446b3808307e1008e6ad8d630076002c6af8023080a35742048d67010e358401f8cb90146305401a865d0c62188c201800d08a20dbc1c583f707b63244370807f19fe06dc15e80d08147358c01d800b1abe008c2028d5d0812359c0438d61007e32e41e48d5b08a2220440287ef0ca62df46b2805d12a9023601f81bf02ad021e6b083ab1ab60ee43f78d6481030fdc113407780a60eec06d8e25015d008e01d81bf007e057401f8cb9007635846ad84511ac6002c6af800d0046359c1ab81fb192202041fb822700af03e467f4023807e32e46ad80411ac606f4006841505b6354401d81bf0016357c1538023014a020403f8cff03261d74648870507ee1b2a011c00b1abe35442ae8d5b001a354c02b83d3059634c454e8687034e1c4c01140579aa20a9c0058d5f0aba35846ad8d650772015c6ae83c9018d015e290850b0ae900ee01d8d628097035c06d8773192100ee00684150dfa002c6af803b1aba10146ad83d1079e30541278d648077003420f84cd0455002e01d857d009632440058d13007e32e40bf8d5b008200ec05683f300ae305459e81d080970ff40058d13015a00ea005c03b026e335c0058d63009611946ae404b8afa00ee01d871f192100ee6b0803f1972021c01d80ef1a26035c0bf80771ac6012c67f8d5b08a2023466b8601099207aa046c0d50209012e0778d1300ee358c6b0808d0376012c32880a281df04041ec80ef023b094c6b141019c52040208dc4610207190c6b141019ac2050c07fc13319ad01de1ec80ef1ac2117c03b40ef81de357a05cc03f197206b40d980b91a2503be6b08c15001a10440778439007e32e401a800d163a2c7c1f983fd07f632446ad83bb03a205d40bf817d1a2633fc1aa872081df358460a80ef0856356c07ec3bb018d03be6b0845f07d2357206ac77d0cc502d6006878f086a316a02bc3f307fa015c6ad8c910c8219b406a8cff0f4e02d206ac03f197203e42bb849702c902d605a81b7035102d66ae805b1ac502b6208800d015a30541e88436815b00fc65c80db015a18d433680b502ea05fc6458c90816b10440068439099213340e381a31ac502b606d803f197200d4208800d00d20eac21b40a3807e32e40bb80f91ac21be46ad4057807e32e41f983fd0cc23242025c00d0d2a012c1578d528097003434a82bd1ace012c0cf807900b2103402b408d837e00fc235815680ef1e9c6ae405b88be119403b8d60807f016c6ae8d5b011a00fc58e8b1f082602b40518e3f0b3616a422287b305b226e460a83ab0072090a051c0a319ae03f46ad808d1ac204b460a83bb016902b602d8d5d082602b470e805b1aba023401f83751c7e0562056c00d007e02b42158265192218d433680a319ae13240958d130aee218467f40a380b635746ad808d1ac200fc05684c9001a2c7458f80d50056)))) (q (q (ReplayFast.packedGroup 6 0x172428483ab0a9a019402e87fb194213fc2f885dd034e2ddc08583370206002c5d1874b0fb235cc117867b0cee15241e486bc820713942a684ff00ca042c19b87fb194217c42ee805d155e08cc3a587d9043235fc0268c9b02a6040c6c1415387ee266a085c7fb09ca153465081a716ee13fc2f885dd00ca01740618aaf035208cc11a8681035a0e7c1f48525021606ac17f833501a221240f18152835b08d42a68a3f06ed06ae3a587d91afe35cc6c18d8919360fdc2ae89988353153427285c90dc9069e272854d0b920d040d382ff0dc9069e272854d0ff6172465082e5060608cc10c8229090612243fa40658a9a01940d581a9082e13942bc8ca1034e148c32b8d87066e1d2a032c54d035206ac55783e91b6614942a68aaf0756139427783c50792194c621897f194236946418ca5199e0fdc35e8781142a01920d5c1a90a9a2abc27285c90a560ddc1f483c50ca625fc6508523190607d459583c111a506a60d484e50e0615345578579194236942918c8303ea2cac6528e5107de33446d941a98a9a0f1402b8db6834f17242bc88470a5106666d285831b59064e2a981050aa9008e2fe802283232c9c3fa402393b218342df85ad000a008c47c89a3070e04a422187f50efe07244618927041e0d2c29a84ca831f0b0c49b402386ca2762002c9d9000a275c01180c6800b0cdc1a0800511f2249c2db818f1392007447c418f83ca081c5c0869b0de60202087c9850942270a00ec9c101bd00161a08005016e23e44938937031a0b8402e818f1346043c41284710039043e087876a831f23e4493842b138611d42e887be800b0d0447c8927018e0b8455789cd00ba16d45cf85cf021a1bac71c8b81040e00144e884411345063602e818b91f2230c66f89c8817702ec05e842682fb07945e685690e0503e607c827304ea2ce207ccaf104e22bd2054cb1b057e09cc69e401781da005c6dd8cc9031636b200bc0730036005c42d8dac802f19540398017008e03e40548da516fe05b46db814d192613345e3819309f606dc723416d875a031a07cccc1194a05d42a2817d036205b468340a980e6006c20a80a91c3a36b2054c073002e02a436d8d06815319546528073003200546d2804719820634690841502e603e40548db70276324c67483f308d102a62358451075a178c11380a9102106360a68db70f3a331a0c5c45f1b6e04ec2328ce883070ad40418389196d02e62e1868280fb10543db407b995a0d4a022c10d008901e60c1807b00f201f43e080b90dd61b3424a879480f701e403d818b0dd629841a083150ec5062e0c1818780ba23120c2c20901bd060e0c284a303061c5a0c2c7bb164e1e820c1c7bb164e2efa0c0c48b1c6d05de24287f482e3067c0d18d04826f04dc47e416992820a6a0b2c02f05da336a074c22301d201ca0b0c20b119105760938aac825704ac47e415791ee10620a1ca6f14e217ea09fc1f7107104ce23780c6818b1fe440583bb076a35a2025c7890002158c08f804a80ef043417a805a80af01dc5c2805680ef04cc03b889f085604a203bc49b093225ec3b0842b0265015e02b80770d1a1faa03bc057026601742db84770b9e1bac36880c5027e2bcc103807709d904fe324842b1019031623b849d018a19242158958818b127402e85b70b9e1bac3688af3040e13b423b813f08560314471413f88d616dc22e805d0b9e1bac71f84450dd217b416f84e108ee0bac09f842b11c504fe4e08c5310b1015e0998471027e12744d1849d090e015c4e4413f903a121c02b8834826704cc2af41379c2624a2099cb850fe904c63168064825b08e4603412b970224a208ec62908b1046e18382228227083406f41078da2083427b40df81be222c24b8884820b123471b4103955e0fb2020c2450081040636187b081ff1b0c0e640ef98360e5a071c1450dd9037e44280df093a1f4206fc7870dce21ea06acb8118aa081c26f87028173017476c40b590ce2272057ca33015b2e641d88b8a81530fcc29e40a7883e1082052c025002a2c0c10c40a38d2e224c4668209120d02360b18af8810f28343618118810301742e740618b5e018202dc05b108623ca03bc42b018d016e47c805b092e23f202dc6e70e49015e000856308fe047c3c486ef00971f4c04f8a35020d0116198809d02d2029a020c0dd153a00dc36b403f988a08fc6c4403b98a2311201ac03b006a00fc49d888f119216dc06585ce807f00ec01a820b007e13e4451403f806a00ec01f820b04360104470873b0f560eac46286eb0de21bcc368868907f219f43508b1704ee093434f803903020742020c0350076337a01fc45510a500ee02e80358e96086c0b187ab0e3a2f2c34c402386123172006c0bb056233c2005cd5b0096358402283ab007e32e40208c15006a00ec0118d130016357c58e8b1f06de114420983c71aca0a54698800d0c6212fc036824319221af40c7836105ba0e4437a400d807e32e40258d6108a2010460a800b1abe0dbc01d8045006a0eac1e38d65052a34c40118d13001a188c0e5838b07e60fdc6488a8702ea061402b86f8809701141e2803a808b008c68980450096040a022c0451ab6010460a80231a2600341dd83a11ac1012e01d80451c3a006c01f8cb9008230540118d13001a2c7458f804b13a612fc06e8c911aa602341b086cf01c5) (q (ReplayFast.packedGroup 6 0x242d785930b1e16b42d8802d16aa28740078b7f0ab6154c1e383cf075614245b88b79002a002c299823f0c3610145ba87a308561d4200ac00916aa03743c188011705004611f82a10e7a267a007c00916aa003612580de8013056c05385af0b5a156c004801502e604c2004c009014e031c2d785ad001a155c0078a3301d601cc5c5801b074a2e641d68ba702a22dfa006c17b0012029c2d785ad109e00342268a32801b03ac6644009815a029c0798413086e029c05689a70826333407980150b26163c00482d7142a0032004c5af015a029c402802d134e16b431385b1018e069c0d2848f089a2c3c2fa840100122d3c0f784d915ce036c2668bad03462e84203819906d6006c015841301e6014c00a85f70bde280409181970022023445f4011969e16c40488b7f027a2ab407b801100f212d414e857f176102b605380c7134e018e03181930159069e1df83bb171506965c483bd174d066601c803715f902be057819383260dfc5124193875e0edc510417b814e269a0adc0a70b5e16b422640a7814e005600a8083004a01fc3888ad2814f05ec182815b066e0bfc54b80a70b5e064c28e8b7108c611945bc81c516f5056e05383d306b6066405385af0b26163c2d680f3079e197c1f8815a83330c140bdc17b055a23da0bdc8f70562163c2c980a70b5e16b432f40a781e6029a0aec5f70bde17d45198ae714b62dfc35f814902fe065a055c52f0a6d029e0558173014e16bc2d68537109e105c055808d075617dc2f785f500ba2dfc0cc8151029e0572046c30505a202320b9c30516fd029e1d585f70bde17d4053805700ba2dfc5d3814f079605760a4813d15ce28cc0ae8196814f06940bd85af0b1e16b41cf80a702e505ee0d280f302f60b3c3aa417b8b5e164c2c785ad142a192c16b817b001a14da0d2c0f301570d6431680aa82e714dc0b9419980ae01745d340ef81de0dea046c5af0b5a086c046417b8b5e16b40ef41738b5a15ec1d18bb082bf16b429b40cb93e215b44fa40b9890a02e205dc15f0f5100c60d385af0122171c3818031042a15640f48bf905d1021e2ac8086816f0b5469e40918fea110c065833115b2075422180cb06622b6402b834900ba179430782370b96171c05b81db02e6156c0bd84b701760d1c193862b084e02441728149028a0eca05dc349068202ec0d280cf09721eba0bdc33115b2076c2f2860f046e02dc2e38ba7029205440488a33171618ac1d8860b173105ce1988ad90756171c0b983410c1e076c1a483ab066202ec5b0862b0c1619540cc41738bca183c11b855a8197061c19b817302f6032c49b417b830e126449a80cb8196037a0b9c793117102a658d80a910f2326a0abc28506f504260408558820738e45c087e8817b152c533409f876a031a040c5c90b5e139404085e705ca16ac018826d013e040c2b184e50a0a0204018826d0356027e04083330b5e172c05e856302120d0404f4109830e1bac71c805b09ca1c0c10382f5021a000405ec081006209b435240318102179c2d784e50b920b942d581090062131c026c0bd0edd00c627281090e06081c02d81870dd638e401882f5021a2d9a018c0310e2a0202018c081068200c404085e70b5e13942e482e50b56042438185630099027e2ff86e70c31013622285e70b921f4c0268219046608c4355809e82131fd408480930b92020427285d702ae0cac0ed81c31721055e0498157012622e20abc4a70fc5042604985c90102179c2d784e505ca16ac081c17b03c9024e04084c701261fd419f833d039d02f610a82048127024c0f2890d010200c4194839b06422b5421940938b92139404082e50b5e179c0d381e5042a00c42b285ab0652172c1998341064a04243fb8093017a0d640b982970f1a1864063810305ee377c40b4103863a0d7a049c329067a0ccc26381570f3d02060d6856309ca016c0c386eb1c72020442e8b80810306b40818099115602040c2805a8103016c08181ad0126061c3758e3905ea04343fa80990ac616bc040832f032a20641828afa8207024c02d81870dd638e40d481e5040e040a0d4c56309ca2174049805b030e1bac71c81039702141a049c05b09ca061c3758e390e06081c04982f5021a00040c386eb1c7206a2049c09309ca1c0c02d81870dd638e41038b810eca13a2049c1ad0d8600c402d81870dd638e42728703040e06b47288a4902062f34017861f0ac639443e9809309ca28342d7845b0b421a8c475841716ce10ea0d6c05b030e1bac71c84e50e06081c5c08604820716a416f82f28063016c27281870dd638e4557810300622f2c38181a9840e01965c087ec8063040c59185f909ca165c38180650a9a172417282f70bd638ac2958bcb006218a2081c597020613943818065155e016c0d481ab8bce0b940bd8aa08353061c3758e39040e0c145c08913094a2442081c54d09ca32840d4805b00ae0d3427287030a9a2abc08181870dd638e410382f500ba0b543fa84891b9e366c6e4845307ea1f9443541a9830e1bac71c84e50e06081c02d85d105e9069e10b8c3503c902063fa8b8105ea04340ed8081151a2052040cb8110be0bbc2c38081170224545c080cb115506560f0832f00de065434881c280f301e4362415380f21962008c0790021042e03c8e6282070fa41bb841d1ca20faa032c4e509de) (ReplayFast.packedGroup 6 0x102008c5af0b5a1dda007c5ad0b5e221a006c009001e0054008800d143228b4507806d048e00da006c011002a003c004800d16c62bd45ac8249008313c401bc5af0b5a16c439b400d801a005200dc41500fa074c21c4011802a16bc2d6844d002a003c00485f70bea0f14008801b0086010420b80370a12014c14d829301ce01ac22b80630912019a036ca0f09e22882035c5950bee0b1439f4053878a006c029863d0b5e16b4199803480cf16b40b34063801228bc5ca8b650c9a2e72029c3c50036010415d84170afe010420b8043078a0054061800f001216bc2d685b101220f9401a8163069a0cec57a8a0f16022b3c5788b0b01a6039c14f80530496068c205810b001203e45258a4104de291a020c3c5002a14d42d785930b1e16b40204043878a005429a85af0b26163c2d68075008314a429b403780ce005200dc0150a6a16bc2c9858f0b5a02aa00ac043075600541e78a33001e00245b48b0f048a03741e28b990036133403a80bf17620aa459982b905821d3c073815d04ea296a00dc3c5079e2e645d68465155a04f45bf4015802a010c21485b10fe90056021800f0b5e16b400a8ba716120f1c01b8552802b018c02183ab001e002400a801b00220104035808d010a18bc0368af5133e2bb2036c3ab0012023c58c823b00d9021600486b314ba0214044824501ba023c6758637047a2c52042c00915ea2bb4578823f09a901ae1d580a10c5e1acc52e806b07560024042808996ba2c645ac836d04760222042c3ab048a33ac0538b2106da32d422f839916522cbc206808501d62cd2020c00f0086018c00a801b0022010404182f7011a2b6c06d8b7116de285c22f840d16f603ac5c140a18012197456b808f159d0236078838880830ae41d580090bee17d414980410c5e02341d5865d001216bc2d685f5011e2b5c0d7816301de00d2047c24513fd010600485f70bea0a4c15c83ab0d6601ac0208b3f1682117c1b68cb516960e645a281bd081a02140f9843d16a101ae1d58b0115fa0db465a845f07322c14585840d010a03ac5884041801201045ae846305fe2a4a020c3ab0b5e16b412280dd053e09bc03586370d260b1c1a680348037005403180430756003c00483c716d22c3c008824501ba01ac317863114ba3b246758b33011e2d3c020874500362ec42ae8ba0811f0ae4587800916d217dc2fa81ff011e03c40738ae70536296c548825b02f22b22047c0830e9e272c015cbad08c22ab200dc009078e2da42a3872707e6023c52d401580c6010c1d5800f001217dc2f785f50a1200541e3878b16d22c3c008824501ba01ac31886350c4619b42c281111742006c1b5802b032e11441c583f307ee296c07380a114d61c3416d8292805700ac5d085b102b205d417d8a5b0e8606245738ac904f6067c5d6870b037a243a00ac04307ae142400a40638b5a16bc5198cf3008628cc1e38a25001e283c5168009143216bc2c9858f0b5a018c509865f057a02bc11c80fa815f0eac65a845f0e5228a45178431037a1a52031c2f71439010e2d785ad00c6156c5198043174d018e063800f001216bc2d685b10bea02bc029855b16d22c3c12280dd00c62e2c155820311e2306c4468509082600245b4862f0c6229747648ceb011e2ccc52d82b90a4a039c65e8bb101a22e84151819d149902be2d785ad0ab628ca056c3cf134d029e0048b5d19d62c92046c00910aa2bd2036c3ab00d900de1d5850900122e9c5168b63172600dc12280dd171201ac1b6862f0d6629741cc840d17521464596808983da02c2021c1a7018d00b62fb859517a2002414885ad0bea306c56c84ed011100562d785ad0aa500460cc8a210086283a007c00f05ee003c17c8011021a00b40618535002a164c2c7808d0a5e14ac1e287b8802300b42d785ad0a6e00b40618535002a0eac00780090b26163c2f785ad0b62029c1e280ad0a5600440a080af01e62d8a057c00f002a0eac01680a7078a02b400881410b26163c29a852b018617bc2d685b1015e28b4079c0eb09ba181a075c2bd037a07cc21e40af801e00541d5802d014e0f140568011025e164c2c785350a56030c2d780dd04961ae431b8693126202bc18980090bee17d414b8b49151e039c0fd8461169502be136829f059100462848009140629b45398a6900720042056c0090b5e14946698a810436280c5368a73054609b434740a78a6a164c2c782f70a5d0236033802c80f3143c4fb40678b5e057a016c015001e17dc2f785f5005a0f1c5198067032e00245b4812f155a16bc6698b3302821ac45734067802a00b400783c7078a2e9c08682f9155a05542308253175900b600a83ab001e17dc2f785f5005a019c1eb8149032e01e409e8aac80f3049c0a78ae680cf00542d785ad079e154c03c81250b5e086c56e800f001217dc2fa808d02aa019c0fb877905660b043968465014d019e092815501e2164c2c78533082e019a053c463174902362d7861d04362b7400485930b1e17dc2f785b10bea023203cc5ad0b5e003c2a9821b0c3a2b7400485930b1e17dc2f785b10bea01e4046ccd314860f0c0a0853302d207e45a1841701ce10e40fd8a8a80f316b40078015079e16c417c8aa5153e055439984d30c0d00b600a800f144a28cc1e78a2d08c60be45034015818e269c05785af082600b470e400f96de))) (q (q (ReplayFast.packedGroup 6 0x200c2dc87fc8013120c565811f17960084011821b085a1b74528813509ea00d41828333107e275405480088047009401184830f12159c3e9809518361e745e58acb1c7e008408f842508560ff44138483020a13d405c85f3106e00a409f81fc80530c2436a857b0b52169433881830b4e13442c4402580462f2c21583df104d008e2418789159638fc2d482eb021a00140c386eb1c7210ac24b813680431bbc02540158802104c327400f8936264a003c00303c2185c1968567001e0b4c04e84cf01361a4410f8120800b001401280150d9200940028023002a00b40188333060e0cd4014832f0c2a1ab40108353000e00aa014c029138500c60188509000a008c00a8555166d00c60028015166e14d4199803113a2272447c89270e36037a018c0050a962732016ce37023605bc729402b81ca09a200ac015126d008e00a8005020a24da00ac8f9000a2c9c012801517961fd200ac005164e0c2400a80c7000a008c4e184bd03e211cc0bb8db48053127c4d14015800a2c9c4e48025002a230c04c810e802b0054136834d004a063c06f82090eda079c4934015964e0012008c1e7124100164e880050052275c0c386e91bae124404089cc800b00a44eb8025002a004419885650f8e09b44ec80050bca02441d58119006100a602d802913ae005401280570bfa00140c386eb0db21b4402e89d11392222422784e10ac22612014c025002a0cc413689d70022061c37586d914c238e436886e900ba27642d989370f2227444e484f909c213cc1088591130a04a42c580bb07020fd4171858c802b23e4461818513ae27440c386e91bae1bac71c8b81124e00544e6849117f900564eb805d0102062a008c9d70022061c37586d100ba00541bd820715e6274200ac01513ae00440c386eb0db21b4402e80250b22274200ac9d7002213bc19b89d9002a23e2008c9c90052275c19b89d9004a017476c86eb1c7200ac47c894d040e0dec0be80110fe900ae19989268053275c19b89d900ba274476c86e91bae12444e680030aca00944eb809903ca081c47c833713b201744a689270bce01bc5918432804b00944eb8b270a8500964128025094e268a012c543004a11fc3cb879c804b00b401582e7004a13bc2a1847f00520632016c9270056061c37588f91c72044c5c0402b904a272401584a9130900ae2a185cb01fe10ac08440298f3a00a400c878905d609840b287190239006e001841b0e61005646187011391004600185631186037c15289a5124d003e001841a801b045c27640098a7e10ac3ea40038022003c0048003001a16bc2d683d30792213c29b8b9908c62ab2008c00f001a0f4c001800f001a16bc2c9858f0b5a04e45bf839d0a6d003e2d785ad134e113400680c7001216bc2d685b10bea2e2c1d6847717320e1432a8400801316bc2d680090ab60024007800d07aa04e45bc4009801e002400a8b63174e00440078015174e000c00685af0b26163c2d686810441005609d800c801f16bc2d6800f002a006c2268ba68037269c00ac00d07a6003c2d68ba70b5e14dc001800916c62e9c00685930b1e14ac34080119612091c06f400f815a003c001884f001a16bc2d681510a6e2dfa007c00f001a163c2ca83cb110205440a3801104c60c0a008c00f000600342c7852d0d02195400d400f801e17bc006815102962a945d284dd0c8a1194396400f8006005400685af0b5a003c1e883c900222e9a007c00f002b003407683d30596003400485af0bee17d432a80730536011c00d8151029600dc5848a57002a2b8a00dc5f5001217dc14d800d0b5e17bc5bc8af90286293c0a68adb002b066c0284011909e14da001c00d00060f4c00a802d001a00440a8813900562e9a00ac00d0022006c001802d029605442f784dd0d0200542d685b10a6a0f243038040805b00342fa85f7003616bc10d8049144600240b480e115ba07ea00dc011001a05440168003002a00342d785ad0b62010c029801b079a2c3c5c5845110fa23d200dc02d00a600543ac810d0006004400680090b5e17dc2f785ad0bea052c09c80710ea6058c394829b052610ac26e82b700360c62029c043000600341e98ba680870054008853500a6010c17b80408087014c01680150022003409c875300862e1c2318a9a80a7000c1e4800c808716bc2d685b108a213c44d94041965a2e9c2c9858f0b5a2e4c2978078806f00340a88036805b000c00683d3002a004400680090b5e17dc2f785ad0bea05145328a6d032e091c44884f114e5000e00680090bee17d401687b5000500b6312800c8007003432a800d002205140a8802d018e00542fb85ad0b62066c020800300862b3c5208b0902fe1f12021c0150b5e16b40b140038012299453682750005010606385ad0b6222ec1a8846f14f100b6008814b00190056008800d0296005421185b1012200242fb8041014a00b45ef4041802a0104006807103f5010600a84ab0b6202442b585af018e11dc020827f0a81010606384770022003400485af0b5a05445b18ba70aae195431285090a32295c58480d9165900de0a28a78802b003400a83d307a20f2402e8bad174e117c5cc4015802a004400685ef02a2137200ac00d01da0e3a008c00d0b5e164c2c785ad00220f4c1e48b7f0156003400883d316fe2dbc1e88b7900122d543408af9048e) (ReplayFast.packedGroup 6 0x5400e80470c8a005c260816d08be368a00bc01512a200746cf801b002e20dc00c879d00b5005600a801d199a017200ac01d006e00ac2f8801500b9007602a8037008200ac01a85f116e6005400e4055808e015425e8db480ab011c1128055008e15ea02ac05f1b52015417f846519c9017e02f8db708260f1c1d3405f8a6a001a02ec05d187603f46cf405d82da027c61c405b8266004c4d54007807a00b2002c005000d015e00280b480a700141ac404f800a18b2000c7390001013600287c6809700143cd404984aa0002023c6d50001011600288ce8087001447b40418ca6000201ec5c3000100de2e08000806b153c0004031800a0b52017c551000100b62f080008057177c000402986120002013c005016a02da012c4850001003e0c88000800b00040c080050fe9003601c8748800b1bec000c005092e003c00686e70001007661f8da1003a36a200fc77903ee0c4200ac0150865003600f800c80470eac034402187560e6200ec3b1018d006e1dc80c6802711cc06340118bfa1ada000c005093a000441d400f800227a2006c0011375001e19089088007032c4f74001800e02040028007004e000c0be8207000200340c386eb1c720042006c0270006112c000801d0026079a001c003004600041a1400380060ccc00781870dd638e40138001000e003410384a30255003e00281870dd2375c000802301be006c0078025030e1bac71c84970256082447e401b8b66061c3748dd7004e112c00080070046017400e800d00ae12c4103801b0a06173400980210ffd009e00087f4804b0ccc001400f8fc21f9c3ed898b0fbd000e2e580230002001c30c800f004a000c2b281e5040e061c375810300521cd2012c5650b9618640c386eb1c72026400281e5040e1fd40598011892e04aa007c007004a000400781870dd21bac71c85b3004e1fd422d843f0e62004406a88e8804f001c00781e5040e061c3758e3900ed003e000800f0fe900960008023000e2624001c0250fe90006016842b005a001c0008bcd000200d40248007004601742e580810ab200ac001808300fe2bac5778adf004e1d32015c035000e00b42b185cb01021564011857b000200ac024805d149214042cf803705aa02d46ce801f0e0d000e2e5805d0046001c02480350102061c02d802d0ab20c7c37986a10dd638e42b18ccd0af6000466c802f040e07dc17a810d00060b5405a8d971ab23674288834f1279000601a802d000e172c018800d001200043618081009e29242ac847a8063008c0248030806b00b40248007004602640128031937a129c41e402d8092008c029899c801f0094003c01d0ee2003c1998007001e00c402e801d00b624ac76c86eb14c238e44a680451035001e06f800f0062001c02e8ed90dd638e400e81e70059001e02e8ed90dd638e400e8007066600b60168903134a2322018c023003a27d2007c5cb006a003c00281870dd6298471c801d1206011401684990025003e002801d001d00b600e892a80470244011802d00da1b9c00e89dc804700b4036801d13ba00b42e58337006a008c3078349068200c401e80cf082e12e4064403d885e1e92018c01d04b100b60488031001a081c01681870dd638e41a0806500b500c60368091068205f41038091030e1bac71c86e7025500b601280908057172c0048046804b00242e580810ab203fa00ec01d00b5008e56e80c0803f1264002400783c2185c197830b0dce1d6c0168007003e017c1bd8369066a055c143802a803f00b43ad861706160784264826d065e05d41a6844d0ab634a45c6801f004a19ac33486331d92008c5ed8ca701ae022c01e80331a9a038c6274023971a1954011828b189e35344468d90805b1d6c2b28061013200b403d8097060a03a200dc05d08cd004e033801313621d1c0208031003611f43098b5280630ca42f380430ace220c01889f313ea0126031818680871724002899300820b942f383dd00862c9c23f89f300ba015c2ad8dce808300240298992803727bc4f981870dd2375c1a0849113e9004e009801b0b2e1f0c4dd805d012226f43838ddc8037019c00980c7003601044da84e3164e26ec04887070a25010604980491375006e009856505ca179c00d8041017a2a82020c3410af61c1c2e182e50bce0c241ca80411b5d006e4d589bb030e024c04886e9137a1c1c6eb84af0009004e0258333042e013403584c70d4e0d04026806b098e1dbc0098ae909fa02e2009c5e70c32004c00d404b866615945b684c7009a01ac3b7832901be2d34037829b009601c4369865480e30944369855880970b942f385c30902031c0208655129e09442ec804a80df1594037825f11ed01be194833d04ad01ae2b2832905ca01aa033c32905ca27c44db8565009a019c035c21504c21f5c19981fc80cf131c3b7806f02020024033810d13f6016c14c806a80df159419485e700de1204441843280df131c4fd81e5042e1a9c5c7406d892e0012035c785030d019e2428e3e809b131c17285e7009a2a82031cc010009014e24d800480a308fc06f404b818a176c0b587690fe20eb409640498aca1f72023c081010d01165c08e13040e0112001c0030329010e001872e8083000c12e4037800601ba018c003096d00b600182a48057000c4204029800628ea012c00316ad008e001878c8043)) (q (ReplayFast.packedGroup 4 0x8600a803d07a600b200fc001008e130a00cc0150036011c39140158002005200bc0170032013c029869c8033008401e802b0be617c401680010032007a010c03d005a00040104017807a0004015802d0be217cc00b802195a200d400a4017809a0a5c027805301e9004e0098047000200844f5846d137a002400b401380260086000801c80270004023801313d500660178014802f011c06f804b0866226400d8581004e008c00c800b000e0f1c1e9803f13f200ec2888b96800b012c0238709002e00143cc837107b2117c0104027805e001a011c0470436028c0134021802a006c0238709113236142c08dbd0042002c120800d1b7603741e98c40804336f46c2804715a2006456684db00ae351c281801104122342006c2410a2236ec01083d30d7631046d18639047e0032002c01700b2005400d8047006e00e43848899019a36c402486950cf21e6415180d301da03c46518c41008200cc011862f0cfe054c0d0817119ce001402282ff1af20c34371800a809315ec6de4041808e347c5de8d1c80731c246c24037802e117c00e401995a22b3401e83110055005e00a8d810092011c3848dab0036006444c85811b5e0a8c3cc83d30f9630ec6cf80dd0966005a00dc0350081006644c80470b021f3c6d740178072054c3178022802b) (ReplayFast.packedGroup 3 0x148001004a003a000c001002a011c0028003003a001c01783c707a6086c06f80091a8a118c22f8447022a351a004c37d02c100160188003808e005400d857b0016005421280030016014c00080370826002a001c00b082600040238003097a36f2001c03d0026005400d85bb0c061bfc023802d005e14d4000801d000a002400880030a061c1c106810708a214c2002c001000a0072005c00b055e010a005c03d005a005401083c7002e002c0068d8100a230ea006c0170016000400e8015003600f40168021078e006400f845f1b5636f46208da31b0a0db43cc80dd0019))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25383 : (runProg 6 (evenMask 217) (s25383,get4 s25383 0) p25383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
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
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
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
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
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
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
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
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h56 h64 h76 h84 h90 h91 h95 h98 h104 h107 h109 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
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
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s25383 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4976 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z5956,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1975 u98 98) u110 110),Z6794,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,(R (R (R Z3233 u31 31) u61 61) u64 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5167 u84 84) u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1110,Z6166,Z1110,Z1110⟩,⟨Z2282,Z6920,Z2282,Z2282⟩,Z3519⟩,⟨⟨(R u65 Z421 65),(R Z5402 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 (R u91 Z1386 91) 95),Z6374,(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨Z2608,Z7325,Z2608,Z2608⟩,Z3883⟩,⟨⟨(R u46 Z667 46),(R Z5726 u109 109),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1718,(R Z6564 u28 28),Z1718,Z1718⟩,⟨(R Z2876 u120 120),(R Z7690 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z4548⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5030 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z915 u90 90),(R Z5998 u98 98),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2022 71),Z6816,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3320⟩,⟨⟨Z295,(R (R Z5204 u90 90) u117 117),Z295,Z295⟩,⟨(R u7 Z1135 7),Z6208,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6994 u28 28),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3613⟩,⟨⟨Z484,(R Z5559 u109 109),Z484,Z484⟩,⟨(R u95 Z1487 95),(R Z6418 u98 98),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2655,(R Z7451 u28 28),Z2655,Z2655⟩,(R Z4122 u84 84)⟩,⟨⟨(R u7 Z710 7),(R Z5762 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1813 u107 107),Z6666,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2959 121),(R (R Z7744 u28 28) u98 98),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4663 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5065 u84 84) u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z977,Z6046,Z977,Z977⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6845 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3376⟩,⟨⟨(R u71 Z325 71),(R (R Z5288 u109 109) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1187,Z6268,Z1187,Z1187⟩,⟨(R (R Z2450 u107 107) u109 109),(R Z7135 u28 28),(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,Z3663⟩,⟨⟨(R u76 Z584 76),(R Z5649 u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u95 (R u91 Z1592 91) 95),Z6466,(R u95 (R u91 Z1592 91) 95),(R u95 (R u91 Z1592 91) 95)⟩,⟨Z2680,Z7518,Z2680,Z2680⟩,Z4232⟩,⟨⟨Z761,(R (R Z5819 u109 109) u117 117),Z761,Z761⟩,⟨(R Z1839 u40 40),Z6724,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u121 Z3046 121),(R Z7799 u98 98),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4727 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5114 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,Z6108,Z1054,Z1054⟩,⟨(R u43 Z2196 43),Z6884,(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3445⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),Z6328,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2512 57),(R (R Z7249 u28 28) u98 98),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3830⟩,⟨⟨Z609,(R (R Z5690 u56 56) u120 120),Z609,Z609⟩,⟨Z1646,Z6512,Z1646,Z1646⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7593 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4410 u56 56) u120 120)⟩,⟨⟨Z800,(R (R Z5844 u56 56) u120 120),Z800,Z800⟩,⟨Z1893,Z6753,Z1893,Z1893⟩,Z3121,(R Z4933 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4992,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z875,Z5964,Z875,Z875⟩,⟨(R u7 Z1993 7),Z6799,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u95 Z3257 95)⟩,⟨⟨Z267,(R (R Z5174 u84 84) u117 117),Z267,Z267⟩,⟨Z1116,Z6178,Z1116,Z1116⟩,⟨(R u76 Z2286 76),(R Z6936 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3528⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 (R u76 Z1430 76) 91),Z6386,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2613,(R Z7370 u98 98),Z2613,Z2613⟩,Z3931⟩,⟨⟨Z683,(R Z5731 u109 109),Z683,Z683⟩,⟨Z1729,(R Z6614 u98 98),Z1729,Z1729⟩,⟨(R u57 Z2946 57),(R Z7696 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4582⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5035 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,Z6006,Z940,Z940⟩,⟨(R u104 Z2061 104),Z6823,(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z3326⟩,⟨⟨(R u7 Z305 7),(R Z5231 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),Z6222,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7018,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3619⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R Z5569 u56 56) u120 120),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u126 Z1535 126),Z6426,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2660,(R Z7466 u98 98),Z2660,Z2660⟩,(R Z4168 u84 84)⟩,⟨⟨(R u7 Z723 7),Z5769,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1817 u107 107),Z6698,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2963 121),(R Z7750 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4688⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5069 u84 84) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z986,Z6056,Z986,Z986⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6857 u98 98),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3386⟩,⟨⟨(R u71 Z329 71),(R (R Z5300 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1205 u56 56),Z6286,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2454,Z7155,Z2454,Z2454⟩,Z3716⟩,⟨⟨(R u76 Z588 76),(R Z5655 u109 109),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u95 (R u91 Z1598 91) 95),Z6478,(R u95 (R u91 Z1598 91) 95),(R u95 (R u91 Z1598 91) 95)⟩,⟨Z2690,(R Z7529 u28 28),Z2690,Z2690⟩,(R (R Z4244 u56 56) u120 120)⟩,⟨⟨(R Z781 u12 12),(R (R (R Z5825 u56 56) u109 109) u120 120),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u104 Z1851 104),Z6731,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7813 u98 98),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z5135 u56 56) u84 84) u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1074 u117 117),Z6118,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u43 Z2213 43),Z6888,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3470⟩,⟨⟨(R u71 Z365 71),(R (R Z5365 u90 90) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6344,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2542 121),(R Z7255 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3858⟩,⟨⟨Z628,(R (R Z5695 u56 56) u120 120),Z628,Z628⟩,⟨Z1658,Z6526,Z1658,Z1658⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7605 u98 98),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4416⟩,⟨⟨Z808,(R (R Z5850 u56 56) u120 120),Z808,Z808⟩,⟨(R Z1919 u109 109),Z6758,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u126 Z3195 126),(R Z4941 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5000,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z884,Z5976,Z884,Z884⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6806,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u126 Z3294 126)⟩,⟨⟨Z287,(R Z5181 u84 84),Z287,Z287⟩,⟨Z1123,Z6188,Z1123,Z1123⟩,⟨(R u46 Z2304 46),(R Z6961 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3548⟩,⟨⟨(R Z461 u12 12),Z5510,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z6398,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2632,Z7404,Z2632,Z2632⟩,Z4082⟩,⟨⟨Z695,Z5737,Z695,Z695⟩,⟨Z1765,Z6632,Z1765,Z1765⟩,⟨(R u121 Z2950 121),(R Z7710 u98 98),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R (R Z4637 u56 56) u109 109) u120 120)⟩⟩,⟨⟨⟨Z35,Z5040,Z35,Z35⟩,⟨(R u91 Z954 91),Z6020,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u104 Z2074 104),Z6832,(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3352⟩,⟨⟨(R u7 Z316 7),Z5251,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),Z6236,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2407 43),(R Z7058 u28 28),(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3641⟩,⟨⟨(R u76 Z576 76),(R Z5583 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 Z1546 126),Z6440,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2664,(R Z7491 u28 28),Z2664,Z2664⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩,⟨⟨(R u71 Z740 71),(R (R Z5776 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1822,Z6710,Z1822,Z1822⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7756 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4702⟩⟩,⟨⟨⟨Z88,(R (R Z5081 u84 84) u90 90),Z88,Z88⟩,⟨Z1032,(R Z6064 u28 28),Z1032,Z1032⟩,⟨Z2151,Z6865,Z2151,Z2151⟩,Z3415⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1222,Z6296,Z1222,Z1222⟩,⟨(R u104 Z2488 104),(R Z7194 u98 98),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3776⟩,⟨⟨(R u76 Z592 76),Z5665,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z6490,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2706,(R Z7568 u28 28),Z2706,Z2706⟩,(R Z4292 u90 90)⟩,⟨⟨(R u76 Z785 76),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u104 Z1862 104),Z6741,(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z4918 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5142 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1079,(R Z6132 u28 28),Z1079,Z1079⟩,⟨(R u43 Z2245 43),(R Z6893 u98 98),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3498⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5375 u90 90),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6354,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2576,(R Z7270 u98 98),Z2576,Z2576⟩,Z3862⟩,⟨⟨(R Z650 u109 109),(R (R Z5706 u56 56) u120 120),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u1 Z1672 1),(R Z6542 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2839,Z7615,Z2839,Z2839⟩,(R Z4482 u109 109)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6764,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u126 Z3201 126),(R Z4946 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5009 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5986,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),Z6811,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z3315 u120 120)⟩,⟨⟨Z291,(R (R Z5189 u84 84) u117 117),Z291,Z291⟩,⟨Z1127,(R Z6196 u28 28),Z1127,Z1127⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6980,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3568⟩,⟨⟨Z473,(R Z5534 u109 109),Z473,Z473⟩,⟨(R u95 Z1475 95),Z6406,(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨Z2646,Z7437,Z2646,Z2646⟩,(R (R Z4112 u56 56) u120 120)⟩,⟨⟨(R Z703 u110 110),(R Z5748 u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1788,Z6646,Z1788,Z1788⟩,⟨(R u121 Z2955 121),Z7727,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4642 u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5053 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,Z6032,Z971,Z971⟩,⟨(R (R u104 Z2080 104) u120 120),(R (R Z6840 u28 28) u98 98),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,Z3359⟩,⟨⟨(R u71 Z320 71),(R (R Z5274 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z6252,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2435,(R Z7097 u28 28),Z2435,Z2435⟩,Z3649⟩,⟨⟨(R u76 Z580 76),(R Z5639 u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u95 Z1588 95),Z6450,(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨Z2669,(R Z7502 u28 28),Z2669,Z2669⟩,(R Z4186 u84 84)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z5784 u117 117),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1832,Z6715,Z1832,Z1832⟩,⟨(R u57 Z3029 57),(R Z7765 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4722 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5107 u84 84) u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,Z6092,Z1046,Z1046⟩,⟨(R Z2186 u98 98),Z6871,(R Z2186 u98 98),(R Z2186 u98 98)⟩,Z3427⟩,⟨⟨(R u7 Z337 7),(R (R Z5311 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1232 u120 120),Z6308,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u104 Z2498 104),(R Z7219 u98 98),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3803⟩,⟨⟨(R u76 Z596 76),(R (R Z5683 u109 109) u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u95 Z1638 95),(R Z6502 u98 98),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7586,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4308 u90 90)⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5836 u56 56) u109 109) u120 120),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1871,Z6749,Z1871,Z1871⟩,Z3117,(R Z4929 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5151 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z6154,Z1103,Z1103⟩,⟨Z2256,Z6898,Z2256,Z2256⟩,Z3505⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 (R u91 Z1373 91) 95),(R Z6362 u28 28),(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7297 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3875⟩,⟨⟨Z654,Z5712,Z654,Z654⟩,⟨(R u65 Z1703 65),(R Z6554 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z7649 u28 28),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,Z4514⟩,⟨⟨(R u65 Z843 65),(R (R Z5867 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u46 Z1942 46),Z6787,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u126 Z3208 126),(R Z4971 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4978,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z5958,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1977,Z6795,Z1977,Z1977⟩,(R (R (R Z3234 u31 31) u61 61) u64 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,Z6168,Z1112,Z1112⟩,⟨(R u76 Z2283 76),(R Z6922 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3521⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1391 91),Z6376,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2610 u98 98),Z7336,(R Z2610 u98 98),(R Z2610 u98 98)⟩,Z3886⟩,⟨⟨Z679,(R (R Z5728 u109 109) u117 117),Z679,Z679⟩,⟨Z1723,(R Z6566 u28 28),Z1723,Z1723⟩,⟨(R Z2877 u117 117),(R Z7691 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z4562⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5032 u109 109) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z6000 u98 98),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),Z6817,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3321⟩,⟨⟨Z296,(R (R (R Z5205 u56 56) u90 90) u120 120),Z296,Z296⟩,⟨(R u7 Z1139 7),Z6212,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6998 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3614⟩,⟨⟨(R Z491 u90 90),(R Z5561 u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1490,(R Z6420 u98 98),Z1490,Z1490⟩,⟨Z2656,(R Z7461 u98 98),Z2656,Z2656⟩,(R Z4123 u84 84)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1814,Z6672,Z1814,Z1814⟩,⟨(R u121 Z2960 121),(R (R Z7745 u28 28) u98 98),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4676⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5066 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z980,Z6048,Z980,Z980⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6846 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3382⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1193,Z6272,Z1193,Z1193⟩,⟨(R Z2451 u109 109),(R Z7145 u98 98),(R Z2451 u109 109),(R Z2451 u109 109)⟩,Z3665⟩,⟨⟨(R u76 Z585 76),(R (R Z5650 u56 56) u120 120),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u95 Z1594 95),Z6468,(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2681,Z7520,Z2681,Z2681⟩,Z4236⟩,⟨⟨Z774,(R (R (R Z5820 u56 56) u109 109) u120 120),Z774,Z774⟩,⟨(R Z1843 u40 40),Z6725,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7800 u98 98),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R Z4904 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5127 u84 84),Z141,Z141⟩,⟨Z1070,Z6112,Z1070,Z1070⟩,⟨(R u43 Z2198 43),Z6885,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3446⟩,⟨⟨(R u71 Z362 71),(R (R Z5355 u90 90) u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),Z6334,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2518 57),(R Z7250 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3833⟩,⟨⟨Z615,Z5691,Z615,Z615⟩,⟨Z1649,Z6518,Z1649,Z1649⟩,⟨(R u126 Z2815 126),(R Z7594 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4411 u56 56) u120 120)⟩,⟨⟨(R u76 Z801 76),Z5846,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1894,(R Z6754 u28 28),Z1894,Z1894⟩,Z3123,(R (R Z4934 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4994 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z877,Z5968,Z877,Z877⟩,⟨(R u7 Z1995 7),Z6800,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3258⟩,⟨⟨Z268,(R (R (R Z5175 u56 56) u84 84) u120 120),Z268,Z268⟩,⟨Z1118,Z6180,Z1118,Z1118⟩,⟨(R u76 Z2287 76),Z6939,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3545⟩,⟨⟨Z436,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z436,Z436⟩,⟨(R u76 Z1439 76),Z6390,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2619,Z7377,Z2619,Z2619⟩,Z3935⟩,⟨⟨Z686,Z5732,Z686,Z686⟩,⟨Z1734,(R Z6622 u98 98),Z1734,Z1734⟩,⟨(R u57 Z2947 57),(R Z7705 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5036,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z941 u27 27),Z6008,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u104 Z2067 104),Z6826,(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3333⟩,⟨⟨(R u7 Z308 7),(R (R Z5232 u56 56) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1158 71),Z6224,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2401,(R Z7045 u98 98),Z2401,Z2401⟩,Z3620⟩,⟨⟨(R u76 Z573 76),(R (R Z5574 u56 56) u120 120),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 Z1536 126),Z6428,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2661,Z7468,Z2661,Z2661⟩,(R Z4171 u84 84)⟩,⟨⟨(R u71 Z733 71),(R (R Z5771 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1818,Z6700,Z1818,Z1818⟩,⟨(R u121 Z2964 121),(R Z7751 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4698 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z989,Z6058,Z989,Z989⟩,⟨Z2136,(R Z6859 u98 98),Z2136,Z2136⟩,Z3388⟩,⟨⟨(R u71 Z330 71),Z5301,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1206 u56 56),Z6288,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2461,Z7156,Z2461,Z2461⟩,Z3719⟩,⟨⟨(R u76 Z589 76),(R (R Z5660 u56 56) u120 120),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u95 Z1603 95),Z6482,(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨Z2694,(R Z7539 u98 98),Z2694,Z2694⟩,Z4248⟩,⟨⟨Z782,(R (R Z5828 u109 109) u117 117),Z782,Z782⟩,⟨Z1853,Z6733,Z1853,Z1853⟩,⟨Z3071,Z7827,Z3071,Z3071⟩,(R (R Z4913 u84 84) u109 109)⟩⟩,⟨⟨⟨Z164,(R Z5138 u84 84),Z164,Z164⟩,⟨(R Z1075 u117 117),Z6124,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2242,Z6889,Z2242,Z2242⟩,Z3471⟩,⟨⟨(R u71 Z366 71),(R Z5366 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),Z6348,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2547 121),(R Z7265 u98 98),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3859⟩,⟨⟨Z646,Z5696,Z646,Z646⟩,⟨Z1659,Z6528,Z1659,Z1659⟩,⟨Z2825,(R Z7608 u98 98),Z2825,Z2825⟩,Z4452⟩,⟨⟨Z811,(R (R Z5851 u56 56) u120 120),Z811,Z811⟩,⟨(R Z1920 u117 117),Z6760,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 Z3197 126),(R Z4942 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5004 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z887,Z5978,Z887,Z887⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6807,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u126 Z3302 126)⟩,⟨⟨Z288,(R Z5182 u84 84),Z288,Z288⟩,⟨Z1124,Z6190,Z1124,Z1124⟩,⟨Z2310,Z6964,Z2310,Z2310⟩,Z3550⟩,⟨⟨(R Z462 u12 12),Z5511,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z6400,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2634,(R Z7413 u28 28),Z2634,Z2634⟩,(R Z4092 u109 109)⟩,⟨⟨(R Z700 u110 110),(R (R Z5740 u56 56) u120 120),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u43 Z1770 43),Z6638,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u121 Z2951 121),Z7714,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4638 u56 56) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5041,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z958 91),Z6022,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R u104 Z2077 104) u120 120),Z6833,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,Z3353⟩,⟨⟨(R u7 Z317 7),(R (R Z5255 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z6240,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2408 43),Z7070,(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3642⟩,⟨⟨(R u76 Z577 76),(R (R Z5595 u56 56) u120 120),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u95 (R u91 Z1580 91) 95),Z6442,(R u95 (R u91 Z1580 91) 95),(R u95 (R u91 Z1580 91) 95)⟩,⟨Z2665,Z7494,Z2665,Z2665⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨(R u71 Z742 71),Z5777,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1826,Z6712,Z1826,Z1826⟩,⟨(R u57 Z3019 57),(R Z7757 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4704⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1038,Z6076,Z1038,Z1038⟩,⟨(R u46 Z2154 46),Z6866,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3422⟩,⟨⟨Z334,(R Z5308 u117 117),Z334,Z334⟩,⟨(R Z1229 u84 84),Z6300,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u104 Z2489 104),Z7195,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3780⟩,⟨⟨(R u76 Z593 76),(R (R Z5669 u56 56) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6492,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7578 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4296 u90 90)⟩,⟨⟨Z788,(R (R Z5833 u109 109) u117 117),Z788,Z788⟩,⟨(R u104 Z1863 104),Z6744,(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1082,(R Z6138 u98 98),Z1082,Z1082⟩,⟨(R u43 Z2247 43),Z6894,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3500⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6356,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7274,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3864⟩,⟨⟨(R Z651 u109 109),(R Z5709 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u65 Z1698 65),(R Z6544 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2842,(R Z7633 u28 28),Z2842,Z2842⟩,Z4490⟩,⟨⟨(R u1 Z825 1),(R (R Z5860 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1924,(R Z6771 u98 98),Z1924,Z1924⟩,(R u126 Z3203 126),(R (R Z4948 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5015,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5988,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),Z6812,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3317⟩,⟨⟨Z292,(R (R (R Z5190 u56 56) u84 84) u120 120),Z292,Z292⟩,⟨Z1128,(R Z6202 u98 98),Z1128,Z1128⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6982 u28 28),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3570⟩,⟨⟨(R u76 Z477 76),Z5535,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u95 Z1476 95),Z6408,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨Z2647,(R Z7446 u28 28),Z2647,Z2647⟩,Z4114⟩,⟨⟨(R Z704 u110 110),(R (R Z5750 u56 56) u120 120),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1792,Z6652,Z1792,Z1792⟩,⟨(R u121 Z2956 121),Z7728,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5054 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,Z6036,Z973,Z973⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z6841 u28 28),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,Z3372⟩,⟨⟨(R u71 Z321 71),Z5275,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R Z6256 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2437,Z7100,Z2437,Z2437⟩,Z3651⟩,⟨⟨(R u76 Z581 76),(R (R Z5640 u56 56) u120 120),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u95 Z1589 95),Z6452,(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨Z2670,Z7510,Z2670,Z2670⟩,Z4214⟩,⟨⟨(R u71 Z749 71),(R (R Z5786 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1833,Z6716,Z1833,Z1833⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z7766 u28 28),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩,(R (R Z4723 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5110 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1047,Z6094,Z1047,Z1047⟩,⟨(R (R Z2187 u98 98) u110 110),Z6878,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,Z3428⟩,⟨⟨(R u7 Z339 7),(R (R Z5336 u90 90) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6310 u28 28),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u104 Z2500 104),Z7220,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3823⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5684 u56 56) u109 109) u120 120),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u95 Z1640 95),(R Z6504 u98 98),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z7589 u28 28) u98 98),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4382⟩,⟨⟨(R u76 Z797 76),(R Z5837 u109 109),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1873,Z6750,Z1873,Z1873⟩,Z3118,Z4930⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,Z6160,Z1105,Z1105⟩,⟨Z2279,Z6899,Z2279,Z2279⟩,Z3506⟩,⟨⟨(R u1 Z398 1),(R (R Z5399 u90 90) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1375 91),(R Z6364 u28 28),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7300,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3880⟩,⟨⟨(R u46 Z656 46),(R (R Z5714 u56 56) u120 120),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u65 Z1704 65),(R Z6558 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2873 u117 117) u120 120),(R Z7650 u28 28),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,Z4530⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1953 104),Z6789,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u126 (R Z3210 u110 110) 126),Z4972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4987 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,Z5960,Z859,Z859⟩,⟨(R u7 Z1990 7),(R Z6796 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z3235 u31 31) u61 61) u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,Z6172,Z1114,Z1114⟩,⟨(R u76 Z2284 76),Z6925,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3522⟩,⟨⟨(R u65 Z424 65),(R Z5406 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z6378,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R Z2611 u98 98),(R Z7359 u28 28),(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3898⟩,⟨⟨Z680,(R (R (R Z5729 u56 56) u109 109) u120 120),Z680,Z680⟩,⟨Z1724,(R Z6568 u28 28),Z1724,Z1724⟩,⟨(R u57 Z2939 57),(R Z7694 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4566⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5033 u56 56) u109 109) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,Z6002,Z917,Z917⟩,⟨(R u104 Z2057 104),(R Z6819 u28 28),(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z3322⟩,⟨⟨(R u7 Z303 7),(R Z5206 u90 90),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1141 7),Z6218,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6999 u28 28),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3615⟩,⟨⟨Z493,(R (R Z5562 u109 109) u117 117),Z493,Z493⟩,⟨Z1498,Z6422,Z1498,Z1498⟩,⟨Z2658,(R Z7464 u98 98),Z2658,Z2658⟩,(R Z4124 u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z5766 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1815 u107 107),Z6690,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2961 121),(R (R Z7746 u28 28) u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4682 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5067 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,Z6052,Z982,Z982⟩,⟨(R u121 Z2117 121),(R Z6847 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3384⟩,⟨⟨(R u71 Z327 71),(R Z5294 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1199,Z6280,Z1199,Z1199⟩,⟨(R Z2452 u107 107),(R Z7148 u98 98),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3666⟩,⟨⟨(R u76 Z586 76),(R (R Z5651 u56 56) u120 120),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u95 Z1595 95),Z6470,(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨Z2682,(R Z7524 u28 28),Z2682,Z2682⟩,(R Z4240 u117 117)⟩,⟨⟨(R Z779 u12 12),(R Z5821 u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u104 Z1849 104),Z6727,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z3055 121),(R Z7801 u98 98),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨Z160,(R Z5128 u84 84),Z160,Z160⟩,⟨(R Z1072 u117 117),Z6114,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u43 Z2207 43),Z6886,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3449⟩,⟨⟨(R u71 Z363 71),(R Z5356 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6340,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2535 121),(R Z7253 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3835⟩,⟨⟨Z620,Z5692,Z620,Z620⟩,⟨Z1650,Z6522,Z1650,Z1650⟩,⟨(R u126 Z2816 126),(R Z7595 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4412 u56 56) u120 120)⟩,⟨⟨(R u76 Z803 76),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1895,(R Z6756 u98 98),Z1895,Z1895⟩,(R u126 (R u121 Z3151 121) 126),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4998 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z879,Z5972,Z879,Z879⟩,⟨(R u7 Z1996 7),Z6802,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3291 126)⟩,⟨⟨Z269,(R Z5176 u84 84),Z269,Z269⟩,⟨Z1119,Z6184,Z1119,Z1119⟩,⟨(R u76 Z2288 76),(R Z6949 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3546⟩,⟨⟨Z440,(R (R Z5413 u90 90) u117 117),Z440,Z440⟩,⟨Z1447,Z6392,Z1447,Z1447⟩,⟨Z2620,Z7379,Z2620,Z2620⟩,(R (R Z3963 u56 56) u120 120)⟩,⟨⟨Z689,Z5733,Z689,Z689⟩,⟨Z1735,(R Z6624 u98 98),Z1735,Z1735⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7708 u98 98),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4632 u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5038 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z942 u27 27),Z6014,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u104 Z2069 104),(R Z6829 u28 28),(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3341⟩,⟨⟨(R u7 Z314 7),(R Z5243 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),Z6226,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2402 43),Z7046,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3633⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u126 Z1541 126),Z6434,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2662,Z7470,Z2662,Z2662⟩,(R Z4172 u84 84)⟩,⟨⟨(R u71 Z736 71),Z5772,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1820,Z6702,Z1820,Z1820⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7752 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4699 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5071 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z996 u28 28),Z6060,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u46 Z2147 46),(R Z6860 u98 98),(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3390⟩,⟨⟨(R u71 Z331 71),Z5302,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1207 u56 56),Z6292,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u104 Z2485 104),(R Z7180 u98 98),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3735⟩,⟨⟨(R u76 Z590 76),Z5661,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1606,Z6484,Z1606,Z1606⟩,⟨Z2695,(R Z7544 u98 98),Z2695,Z2695⟩,Z4252⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5829 u56 56) u109 109) u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1854,(R Z6738 u28 28),Z1854,Z1854⟩,⟨(R (R Z3092 u58 58) u64 64),Z7828,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5140 u84 84) u109 109),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1076,Z6126,Z1076,Z1076⟩,⟨(R u43 Z2243 43),Z6890,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3472⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 Z1280 121),Z6350,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2548 121),(R Z7268 u98 98),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3860⟩,⟨⟨(R Z647 u109 109),(R (R Z5699 u56 56) u120 120),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1663 1),Z6532,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2836,(R Z7609 u98 98),Z2836,Z2836⟩,(R (R Z4458 u56 56) u120 120)⟩,⟨⟨(R u1 Z814 1),Z5852,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6761,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u126 Z3199 126),(R (R Z4944 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5006,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,Z5980,Z897,Z897⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6808 u28 28),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u126 Z3303 126)⟩,⟨⟨Z289,(R (R (R Z5184 u56 56) u84 84) u120 120),Z289,Z289⟩,⟨Z1125,Z6192,Z1125,Z1125⟩,⟨(R Z2321 u61 61),(R Z6972 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3563⟩,⟨⟨(R u76 Z467 76),(R (R Z5518 u56 56) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z6402,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2642,Z7416,Z2642,Z2642⟩,(R (R Z4110 u56 56) u120 120)⟩,⟨⟨(R Z701 u110 110),Z5741,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u43 Z1773 43),Z6642,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u121 Z2953 121),Z7715,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4639 u56 56) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5044 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z961 91),Z6028,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u104 Z2078 104),Z6835,(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z3355⟩,⟨⟨(R u71 Z318 71),(R Z5260 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z6244,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u43 Z2413 43),(R Z7072 u28 28),(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3644⟩,⟨⟨(R u76 Z578 76),(R (R Z5614 u56 56) u120 120),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u95 (R u91 Z1585 91) 95),Z6446,(R u95 (R u91 Z1585 91) 95),(R u95 (R u91 Z1585 91) 95)⟩,⟨Z2666,Z7497,Z2666,Z2666⟩,(R Z4182 u84 84)⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z5780 u56 56) u120 120),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1827,Z6713,Z1827,Z1827⟩,⟨(R u57 Z3020 57),(R Z7763 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4712 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5086 u84 84) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1041,Z6080,Z1041,Z1041⟩,⟨(R (R Z2183 u98 98) u110 110),Z6867,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,Z3424⟩,⟨⟨(R u7 Z335 7),(R Z5309 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6304,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2490,(R Z7205 u28 28),Z2490,Z2490⟩,Z3789⟩,⟨⟨(R u76 Z594 76),Z5670,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u95 Z1635 95),(R Z6494 u28 28),(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7581,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R (R (R Z4302 u56 56) u90 90) u120 120)⟩,⟨⟨(R u76 Z791 76),(R (R Z5834 u109 109) u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1864,Z6745,Z1864,Z1864⟩,Z3102,Z4926⟩⟩,⟨⟨⟨Z194,(R (R Z5149 u84 84) u109 109),Z194,Z194⟩,⟨Z1088,Z6142,Z1088,Z1088⟩,⟨(R u43 Z2248 43),Z6895,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3501⟩,⟨⟨Z387,(R Z5380 u90 90),Z387,Z387⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6358,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7275,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3866⟩,⟨⟨Z652,Z5710,Z652,Z652⟩,⟨(R u65 Z1700 65),(R Z6546 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2848 u56 56),Z7641,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4502 u56 56) u120 120)⟩,⟨⟨(R u1 Z827 1),(R (R Z5861 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u46 Z1929 46),Z6773,(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R u126 Z3204 126),(R (R (R Z4949 u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5018 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R Z5990 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2019 71),Z6814,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3318⟩,⟨⟨Z293,(R (R (R Z5191 u56 56) u84 84) u120 120),Z293,Z293⟩,⟨Z1129,(R Z6204 u98 98),Z1129,Z1129⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6985,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3589⟩,⟨⟨(R u76 Z479 76),(R (R Z5539 u56 56) u120 120),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1481,(R Z6410 u28 28),Z1481,Z1481⟩,⟨Z2649,(R Z7447 u28 28),Z2649,Z2649⟩,Z4116⟩,⟨⟨Z705,(R (R Z5751 u56 56) u120 120),Z705,Z705⟩,⟨Z1794,Z6662,Z1794,Z1794⟩,⟨(R u121 Z2957 121),Z7732,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4648 u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5055 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z974,Z6040,Z974,Z974⟩,⟨(R (R u104 Z2082 104) u120 120),(R Z6842 u28 28),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,Z3373⟩,⟨⟨(R u71 Z322 71),(R Z5285 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z6264 u98 98),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R (R Z2448 u107 107) u109 109),Z7121,(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,Z3656⟩,⟨⟨(R u76 Z582 76),Z5646,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u95 (R u91 Z1590 91) 95),(R Z6456 u28 28),(R u95 (R u91 Z1590 91) 95),(R u95 (R u91 Z1590 91) 95)⟩,⟨Z2674,(R Z7512 u28 28),Z2674,Z2674⟩,(R Z4224 u109 109)⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z5787 u56 56) u120 120),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1834,Z6719,Z1834,Z1834⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7767 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩,(R (R Z4724 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5111 u84 84) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,Z6100,Z1049,Z1049⟩,⟨(R (R Z2188 u98 98) u110 110),Z6879,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,Z3441⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6312 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2503 u110 110),(R Z7238 u28 28),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3824⟩,⟨⟨(R u76 Z598 76),(R Z5685 u109 109),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u95 Z1642 95),Z6506,(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨Z2735,(R Z7590 u28 28),Z2735,Z2735⟩,Z4404⟩,⟨⟨Z798,(R (R Z5840 u56 56) u120 120),Z798,Z798⟩,⟨Z1879,Z6751,Z1879,Z1879⟩,Z3119,Z4931⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5155 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1107,Z6162,Z1107,Z1107⟩,⟨Z2280,Z6900,Z2280,Z2280⟩,Z3512⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 (R u91 Z1379 91) 95),(R Z6370 u98 98),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨Z2590,Z7313,Z2590,Z2590⟩,Z3881⟩,⟨⟨Z657,Z5715,Z657,Z657⟩,⟨(R Z1706 u98 98),(R Z6560 u28 28),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7669,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R (R Z4544 u56 56) u120 120)⟩,⟨⟨(R u65 Z847 65),(R (R Z5872 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1954 104),Z6791,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3211,Z4974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4991,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z864,Z5962,Z864,Z864⟩,⟨(R u7 Z1992 7),(R Z6798 u98 98),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3245⟩,⟨⟨Z247,(R (R Z5171 u84 84) u109 109),Z247,Z247⟩,⟨Z1115,Z6176,Z1115,Z1115⟩,⟨Z2285,Z6934,Z2285,Z2285⟩,Z3525⟩,⟨⟨(R u65 Z430 65),(R Z5407 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1427 91),Z6380,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2612 u98 98),(R Z7360 u28 28),(R Z2612 u98 98),(R Z2612 u98 98)⟩,Z3899⟩,⟨⟨Z681,(R Z5730 u109 109),Z681,Z681⟩,⟨Z1726,(R Z6602 u98 98),Z1726,Z1726⟩,⟨(R u57 Z2941 57),(R Z7695 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4578 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5034 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z938 u27 27),Z6004,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u104 Z2058 104),Z6822,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3324⟩,⟨⟨(R u7 Z304 7),(R Z5207 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z6220,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z7014 u98 98),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3616⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R (R Z5563 u56 56) u109 109) u120 120),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u126 Z1530 126),Z6424,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2659,(R Z7465 u98 98),Z2659,Z2659⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R u7 Z720 7),Z5768,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1816 u107 107),Z6694,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2962 121),(R Z7748 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4684 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5068 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z983,Z6054,Z983,Z983⟩,⟨(R u121 Z2119 121),(R Z6856 u98 98),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3385⟩,⟨⟨(R u71 Z328 71),(R (R Z5295 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1203,Z6284,Z1203,Z1203⟩,⟨(R (R Z2453 u107 107) u109 109),(R Z7149 u98 98),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,Z3670⟩,⟨⟨(R u76 Z587 76),Z5653,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u95 (R u91 Z1597 91) 95),Z6472,(R u95 (R u91 Z1597 91) 95),(R u95 (R u91 Z1597 91) 95)⟩,⟨Z2686,(R Z7528 u28 28),Z2686,Z2686⟩,(R (R Z4242 u56 56) u120 120)⟩,⟨⟨(R Z780 u12 12),(R Z5822 u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u104 Z1850 104),Z6728,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7812 u98 98),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩,(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5132 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1073 u117 117),Z6116,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u43 Z2210 43),Z6887,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3469⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6342,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2541 121),(R Z7254 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3854⟩,⟨⟨Z621,Z5693,Z621,Z621⟩,⟨Z1652,Z6524,Z1652,Z1652⟩,⟨(R u126 Z2818 126),(R Z7596 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4414⟩,⟨⟨Z804,(R Z5849 u117 117),Z804,Z804⟩,⟨Z1897,Z6757,Z1897,Z1897⟩,(R u126 (R u121 Z3157 121) 126),Z4936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4999 u56 56) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,Z5974,Z882,Z882⟩,⟨(R u7 Z1997 7),Z6804,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3293 126)⟩,⟨⟨Z270,(R (R (R Z5180 u56 56) u84 84) u120 120),Z270,Z270⟩,⟨Z1121,Z6186,Z1121,Z1121⟩,⟨(R Z2289 u107 107),Z6957,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3547⟩,⟨⟨Z459,(R (R Z5414 u90 90) u117 117),Z459,Z459⟩,⟨Z1464,Z6394,Z1464,Z1464⟩,⟨Z2623,Z7396,Z2623,Z2623⟩,Z4078⟩,⟨⟨Z692,(R (R Z5735 u56 56) u120 120),Z692,Z692⟩,⟨Z1736,(R Z6628 u98 98),Z1736,Z1736⟩,⟨(R u121 Z2949 121),(R Z7709 u98 98),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4636 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5039 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z943 u27 27),Z6018,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u104 Z2071 104),(R Z6831 u98 98),(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3351⟩,⟨⟨(R u7 Z315 7),(R Z5250 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z6232,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2404,Z7056,Z2404,Z2404⟩,Z3635⟩,⟨⟨(R u76 Z575 76),(R Z5582 u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u126 Z1542 126),Z6438,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2663,Z7490,Z2663,Z2663⟩,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z5773,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1821,Z6708,Z1821,Z1821⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7753 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4700 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5072 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R Z6062 u28 28),Z1023,Z1023⟩,⟨(R u46 Z2149 46),(R Z6861 u98 98),(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3413⟩,⟨⟨(R u71 Z332 71),(R (R Z5304 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1210,Z6294,Z1210,Z1210⟩,⟨Z2487,Z7181,Z2487,Z2487⟩,Z3756⟩,⟨⟨(R u76 Z591 76),(R Z5664 u109 109),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z6486,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2700,Z7548,Z2700,Z2700⟩,(R Z4274 u90 90)⟩,⟨⟨(R Z784 u12 12),(R Z5831 u109 109),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u104 Z1861 104),(R Z6740 u98 98),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7838,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5141 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1077,(R Z6130 u28 28),Z1077,Z1077⟩,⟨(R u43 Z2244 43),(R Z6891 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3491⟩,⟨⟨(R u71 Z368 71),(R (R Z5374 u90 90) u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6352,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2560,(R Z7269 u98 98),Z2560,Z2560⟩,Z3861⟩,⟨⟨(R Z649 u109 109),(R (R Z5705 u56 56) u120 120),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u1 Z1666 1),(R (R Z6538 u28 28) u98 98),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2837,Z7614,Z2837,Z2837⟩,Z4470⟩,⟨⟨(R u1 Z817 1),(R (R Z5854 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6762,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R u126 Z3200 126),(R Z4945 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5008 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z5984,Z909,Z909⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6810 u98 98),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u126 Z3306 126)⟩,⟨⟨Z290,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z290,Z290⟩,⟨Z1126,(R Z6194 u28 28),Z1126,Z1126⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6976,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3564⟩,⟨⟨(R u76 Z470 76),(R (R Z5529 u56 56) u120 120),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6404,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2645,Z7427,Z2645,Z2645⟩,(R (R Z4111 u56 56) u120 120)⟩,⟨⟨(R Z702 u110 110),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u43 Z1782 43),Z6644,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u121 Z2954 121),Z7716,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4640 u56 56) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),Z6030,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R u104 Z2079 104) u120 120),Z6837,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,Z3357⟩,⟨⟨(R u71 Z319 71),(R (R Z5265 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),Z6248,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2417,Z7075,Z2417,Z2417⟩,Z3645⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u95 (R u91 Z1586 91) 95),Z6448,(R u95 (R u91 Z1586 91) 95),(R u95 (R u91 Z1586 91) 95)⟩,⟨Z2668,Z7499,Z2668,Z2668⟩,(R Z4184 u84 84)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1828,Z6714,Z1828,Z1828⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7764 u28 28),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5087 u84 84) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,Z6086,Z1044,Z1044⟩,⟨(R Z2185 u110 110),Z6870,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3425⟩,⟨⟨(R u7 Z336 7),(R (R Z5310 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6306,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u104 Z2497 104),(R Z7217 u28 28),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3800⟩,⟨⟨(R u76 Z595 76),(R Z5680 u109 109),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u95 Z1637 95),(R Z6496 u28 28),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R Z2716 u84 84),Z7584,(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R Z4306 u90 90)⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5835 u56 56) u109 109) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1868 u98 98),Z6748,(R Z1868 u98 98),(R Z1868 u98 98)⟩,Z3114,Z4927⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5150 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6148,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u43 Z2250 43),Z6897,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3503⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 (R u91 Z1372 91) 95),Z6360,(R u95 (R u91 Z1372 91) 95),(R u95 (R u91 Z1372 91) 95)⟩,⟨(R Z2584 u58 58),Z7295,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3868⟩,⟨⟨Z653,Z5711,Z653,Z653⟩,⟨(R u65 Z1701 65),(R Z6548 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2868,(R Z7645 u28 28),Z2868,Z2868⟩,(R (R Z4504 u56 56) u120 120)⟩,⟨⟨(R u65 Z840 65),(R (R Z5866 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,(R Z6785 u98 98),Z1931,Z1931⟩,(R u126 Z3206 126),Z4968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5019,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5992 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),Z6815,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3319⟩,⟨⟨Z294,(R Z5201 u90 90),Z294,Z294⟩,⟨(R u7 Z1132 7),Z6206,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6990,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3591⟩,⟨⟨(R u76 Z481 76),(R (R Z5548 u56 56) u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u95 Z1484 95),(R Z6412 u28 28),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2651,(R Z7450 u28 28),Z2651,Z2651⟩,(R Z4121 u84 84)⟩,⟨⟨(R u7 Z707 7),(R Z5761 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1797,Z6664,Z1797,Z1797⟩,⟨(R u121 Z2958 121),(R (R Z7741 u28 28) u98 98),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4662 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5059 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z976,Z6044,Z976,Z976⟩,⟨Z2083,(R Z6844 u28 28),Z2083,Z2083⟩,Z3375⟩,⟨⟨(R u71 Z324 71),(R Z5287 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,Z6266,Z1182,Z1182⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z7130 u28 28),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3661⟩,⟨⟨(R u76 Z583 76),(R Z5648 u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u95 (R u91 Z1591 91) 95),(R Z6462 u98 98),(R u95 (R u91 Z1591 91) 95),(R u95 (R u91 Z1591 91) 95)⟩,⟨Z2675,Z7515,Z2675,Z2675⟩,Z4230⟩,⟨⟨Z758,(R Z5818 u109 109),Z758,Z758⟩,⟨Z1838,(R Z6723 u98 98),Z1838,Z1838⟩,⟨(R u121 Z3045 121),(R Z7768 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4726 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,Z6104,Z1051,Z1051⟩,⟨(R u43 Z2194 43),Z6882,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3443⟩,⟨⟨(R u7 Z342 7),(R (R Z5348 u90 90) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,Z6324,Z1235,Z1235⟩,⟨Z2507,(R Z7240 u98 98),Z2507,Z2507⟩,Z3825⟩,⟨⟨Z599,(R Z5686 u109 109),Z599,Z599⟩,⟨Z1643,Z6508,Z1643,Z1643⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7591 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4408 u117 117)⟩,⟨⟨Z799,Z5841,Z799,Z799⟩,⟨Z1885,Z6752,Z1885,Z1885⟩,Z3120,Z4932⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5165 u84 84) u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,Z6164,Z1108,Z1108⟩,⟨(R u76 Z2281 76),(R Z6909 u98 98),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3517⟩,⟨⟨(R u65 Z418 65),(R Z5401 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 (R u91 Z1384 91) 95),(R Z6372 u98 98),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨(R Z2607 u98 98),(R Z7322 u28 28),(R Z2607 u98 98),(R Z2607 u98 98)⟩,Z3882⟩,⟨⟨Z663,(R Z5725 u109 109),Z663,Z663⟩,⟨Z1714,(R Z6562 u28 28),Z1714,Z1714⟩,⟨(R (R Z2875 u117 117) u120 120),(R (R Z7689 u28 28) u98 98),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,Z4546⟩,⟨⟨(R u65 Z849 65),Z5954,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1966 104),Z6793,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R (R Z3232 u61 61) u64 64),(R Z4975 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25383 ok25383)
