import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s33372 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109961364430920) (lf 57349) (lf 57349)) (node (lf 1335331) (lf 900805693018800156) (lf 1335331) (lf 1335331)) (node (lf 7047028745) (lf 8265123239698251857992) (lf 7047028745) (lf 7047028745)) (node (lf 974899) (lf 7674611229068567592982) (lf 974899) (lf 974899))) (node (node (lf 110511187370117) (lf 126450682724363) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915460010125) (lf 1117004865827602472) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730831) (lf 936830094205911060) (lf 16040730831) (lf 16040730831)) (node (lf 1157564758855778496) (lf 8781650062872800903194) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 139277) (lf 119852807929867) (lf 139277) (lf 139277)) (node (lf 16577257623) (lf 918836583665713204) (lf 16577257623) (lf 16577257623)) (node (lf 122610379350171) (lf 7305793433487435923464) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162411) (lf 1044946176573243466) (lf 3162411) (lf 3162411))) (node (node (lf 85231410240267290920763402) (lf 900825488791502912) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1153027620231151800) (lf 102260353433658) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 108203214782563847118798918) (lf 936849886958714892) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277145))) (node (node (node (lf 1335429) (lf 1008892084880637963) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 9150566931048665137180) (lf 11611185315) (lf 11611185315)) (node (lf 50033081294923) (lf 1008918473160179788) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121147479) (lf 8560181045397803286550) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155085) (lf 105558753935371) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 1117015860944044072) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556937) (lf 936859781019861066) (lf 123709085556937) (lf 123709085556937)) (node (lf 3244301) (lf 936857579513495584) (lf 3244301) (lf 3244301))) (node (node (lf 3422740499) (lf 1035951068658057312) (lf 3422740499) (lf 3422740499)) (node (lf 11585104751532957909018) (lf 109956934729780) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1008927827197264028) (lf 828743704692031500) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3522869) (lf 8191291226307494019142) (lf 3522869) (lf 3522869))) (node (node (lf 8043618172539877081226) (lf 10201251924) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161633475) (lf 7527172407557188288576) (lf 14161633475) (lf 14161633475)) (node (lf 1908841) (lf 8781650055176219508748) (lf 1908841) (lf 1908841)) (lf 3457383))) (node (node (node (lf 1409392645) (lf 5771689995) (lf 1409392645) (lf 1409392645)) (node (lf 2751782921) (lf 112155286732840) (lf 2751782921) (lf 2751782921)) (node (lf 42336231399437) (lf 1035947767908483156) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905708339384) (lf 891797393312579610) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 7526974222789667537028) (lf 109960223162440) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 532521) (lf 8486340038001930223660) (lf 532521) (lf 532521)) (node (lf 14698569923) (lf 6051198663690790535176) (lf 14698569923) (lf 14698569923)) (node (lf 3162391) (lf 891813892429758502) (lf 3162391) (lf 3162391))) (node (node (lf 10182836931262867980292) (lf 85772108218396) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953559227) (lf 139646433132596) (lf 12953559227) (lf 12953559227)) (node (lf 140202833862815) (lf 8559964867118130970636) (lf 140202833862815) (lf 140202833862815)) (lf 3195205)) (node (node (lf 990878240020267148) (lf 1117019161626607718) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98530627489893313900199942) (lf 1035933474257272896) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1949866) (lf 882786895388737556) (lf 1949866) (lf 1949866)) (lf 3473785))) (node (node (node (lf 73735) (lf 94563771711499) (lf 73735) (lf 73735)) (node (lf 12550774955) (lf 900825483422728232) (lf 12550774955) (lf 12550774955)) (node (lf 990904631520952460) (lf 1144040757645852758) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 141304358887647) (lf 909828290133966874) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1302673) (lf 1144026463994478603) (lf 1302673) (lf 1302673)) (node (lf 1387172460461588500) (lf 9371864818334892130348) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8120967255) (lf 891787497707929608) (lf 8120967255) (lf 8120967255)) (node (lf 3522845) (lf 999900283755282474) (lf 3522845) (lf 3522845))) (node (node (lf 10268893331) (lf 981879286968041516) (lf 10268893331) (lf 10268893331)) (node (lf 12953575599) (lf 864793388674187322) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668572) (lf 747674506507845644) (lf 140752589668572) (lf 140752589668572)) (lf 3457357)) (node (node (lf 10671579287) (lf 9371720694350722990108) (lf 10671579287) (lf 10671579287)) (node (lf 57729259987013) (lf 918844280918343752) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718415) (lf 8560226080294565445652) (lf 17114718415) (lf 17114718415)) (lf 3506559)))) (node (node (node (node (lf 548869) (lf 10201653334) (lf 548869) (lf 548869)) (node (lf 3422904355) (lf 9371846795140289593372) (lf 3422904355) (lf 3422904355)) (node (lf 128107132035271) (lf 8486511190180933402696) (lf 128107132035271) (lf 128107132035271)) (node (lf 679987) (lf 1044936278686892054) (lf 679987) (lf 679987))) (node (node (lf 900799099506311300) (lf 864793387331960843) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 846771849111306380) (lf 123151745450024) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966972615) (lf 765696607303057434) (lf 14966972615) (lf 14966972615)) (node (lf 3318163) (lf 1044926379994693664) (lf 3318163) (lf 3318163))) (node (node (lf 5435957257) (lf 126450683002891) (lf 5435957257) (lf 5435957257)) (node (lf 1107986675349635222) (lf 1116994970222805044) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 120410684874907) (lf 7674737322161552801800) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326251) (lf 1044957171689521246) (lf 3326251) (lf 3326251))) (node (node (lf 102815008792731) (lf 981890282084319296) (lf 102815008792731) (lf 102815008792731)) (node (lf 140750441906360) (lf 1116994970223018042) (lf 140750441906360) (lf 140750441906360)) (node (lf 131407277777063) (lf 7674701295563557027852) (lf 131407277777063) (lf 131407277777063)) (lf 3473755))) (node (node (node (lf 1597575) (lf 94567060045864) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 94561490010152) (lf 56628003282983) (lf 56628003282983)) (node (lf 12175256455500754599946) (lf 8486484170782192386124) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114800375) (lf 8781559988681230073878) (lf 17114800375) (lf 17114800375))) (node (node (lf 81000833945388945089052676) (lf 105562445103168) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 864785690750517292) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322191048) (lf 1071978764957499486) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3162383) (lf 999913472794427424) (lf 3162383) (lf 3162383))) (node (node (lf 12013707411) (lf 1117015860944044043) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559963) (lf 1117002666804314164) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701911) (lf 7453151215494289850380) (lf 69825498701911) (lf 69825498701911)) (node (lf 3473723) (lf 8781650087062056714310) (lf 3473723) (lf 3473723))) (node (node (lf 15944730714125) (lf 136349643374676) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 8265042170506912530496) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121032777) (lf 6125012668180596998164) (lf 8121032777) (lf 8121032777)) (lf 3375473))) (node (node (node (lf 4630683653) (lf 126450682626059) (lf 4630683653) (lf 4630683653)) (node (lf 7046766629) (lf 123151745187880) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688531337228) (lf 1117015860944044116) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1007675) (lf 7453223280784909303834) (lf 1007675) (lf 1007675))) (node (node (lf 253969) (lf 109960491614280) (lf 253969) (lf 253969)) (node (lf 3959857203) (lf 864785692227010604) (lf 3959857203) (lf 3959857203)) (node (lf 12544308434414017740820) (lf 6051207670890045292552) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293463) (lf 1044936279760633894) (lf 3293463) (lf 3293463))) (node (node (lf 702645114753925252) (lf 1144000077460652060) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953559197) (lf 136347495612468) (lf 12953559197) (lf 12953559197)) (node (lf 9371954918371161129118) (lf 6125012663782550487052) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162439)) (node (node (lf 990895282651824268) (lf 837755296490520604) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 98531217821735768159698950) (lf 1008911876090413120) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 893005) (lf 6125057704176870785044) (lf 893005) (lf 893005)) (lf 3375485))) (node (node (node (lf 1122439) (lf 1116987273641295883) (lf 1122439) (lf 1122439)) (node (lf 12550758563) (lf 981890277923356712) (lf 12550758563) (lf 12550758563)) (node (lf 5436465223) (lf 9150621008329054142554) (lf 5436465223) (lf 5436465223)) (node (lf 140203773386943) (lf 1071957876719599642) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1433739) (lf 119852807913479) (lf 1433739) (lf 1433739)) (node (lf 12819308711) (lf 1116987273641623596) (lf 12819308711) (lf 12819308711)) (node (lf 8120868937) (lf 828752500516749320) (lf 8120868937) (lf 8120868937)) (node (lf 3277089) (lf 909831590682116158) (lf 3277089) (lf 3277089))) (node (node (lf 84122774184073) (lf 112160387203124) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325103) (lf 900822185693216826) (lf 12819325103) (lf 12819325103)) (node (lf 15637979301) (lf 891789696731185164) (lf 15637979301) (lf 15637979301)) (lf 3244369)) (node (node (lf 14966579351) (lf 1144000075715215388) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453641) (lf 9371864833728054919240) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144045712428351662) (lf 7674539171474529533974) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 105562176487435)))) (node (node (node (node (lf 286731) (lf 85771235426332) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 85767679016988) (lf 11476983971) (lf 11476983971)) (node (lf 114912455598217) (lf 9372062992111659581512) (lf 114912455598217) (lf 114912455598217)) (node (lf 1728691) (lf 8781505945485701529622) (lf 1728691) (lf 1728691))) (node (node (lf 106507) (lf 981886979388424203) (lf 106507) (lf 106507)) (node (lf 385063) (lf 119852807929896) (lf 385063) (lf 385063)) (node (lf 5436465225) (lf 111058526748704) (lf 5436465225) (lf 5436465225)) (node (lf 3178761) (lf 114361557975072) (lf 3178761) (lf 3178761))) (node (node (lf 9731940489) (lf 136348770959446) (lf 9731940489) (lf 9731940489)) (node (lf 16711688377) (lf 105558753935412) (lf 16711688377) (lf 16711688377)) (node (lf 990912328639266970) (lf 8560226073697495678984) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244337) (lf 7674737355146901635140) (lf 3244337) (lf 3244337))) (node (node (lf 120409073885339) (lf 109961364013128) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033746499) (lf 1116994970223034426) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941383) (lf 7674737324360576057356) (lf 135805726941383) (lf 135805726941383)) (lf 3211615))) (node (node (node (lf 1597587) (lf 102258474024971) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 918828887084204072) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980291) (lf 9150593979034708475980) (lf 13758980291) (lf 13758980291)) (node (lf 2089207) (lf 8560289131788860375062) (lf 2089207) (lf 2089207))) (node (node (lf 95118293082253) (lf 1035933476472012864) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362461225) (lf 94563771777068) (lf 4362461225) (lf 4362461225)) (node (lf 1008921229322158224) (lf 630578716770140168) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3293455) (lf 828753601907441700) (lf 3293455) (lf 3293455))) (node (node (lf 14161207443) (lf 1117019159478976523) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276699) (lf 981896874993221684) (lf 105015911276699) (lf 105015911276699)) (node (lf 105785658228184424664186958) (lf 8781316788803793485836) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3277119) (lf 8781650092559614853200) (lf 3277119) (lf 3277119))) (node (node (lf 1279039888305586188) (lf 126454038577238) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13490495683) (lf 918839882737614912) (lf 13490495683) (lf 13490495683)) (node (lf 13282196222757367775272) (lf 7231817312605183361044) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 139646432772107) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 864793387331960872) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 1008926169741606998) (lf 121509793849541) (lf 121509793849541)) (node (lf 1810621) (lf 8560036932408750424090) (lf 1810621) (lf 1810621))) (node (node (lf 253963) (lf 1117002667811340360) (lf 253963) (lf 253963)) (node (lf 1532083) (lf 900814489111822380) (lf 1532083) (lf 1532083)) (node (lf 7986667591) (lf 8191029983444245594120) (lf 7986667591) (lf 7986667591)) (node (lf 3244315) (lf 8191246172719034187814) (lf 3244315) (lf 3244315))) (node (node (lf 85771907383428) (lf 109961363914792) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823350956091) (lf 1117012562409111604) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510338129) (lf 7231817308207136849932) (lf 6510338129) (lf 6510338129)) (lf 3293511)) (node (node (lf 4228128799) (lf 1008892084880736284) (lf 4228128799) (lf 4228128799)) (node (lf 927851487757353094) (lf 8265123235300205346880) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8523735143) (lf 1044936278552674324) (lf 8523735143) (lf 8523735143)) (lf 3473789))) (node (node (node (lf 1122313) (lf 105562444922932) (lf 1122313) (lf 1122313)) (node (lf 3020251149) (lf 109956800512040) (lf 3020251149) (lf 3020251149)) (node (lf 6375989323) (lf 9372063008604333998182) (lf 6375989323) (lf 6375989323)) (node (lf 1153061708313116862) (lf 7674737332057157451802) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1695879) (lf 123151745449995) (lf 1695879) (lf 1695879)) (node (lf 16577405095) (lf 1035922479141011500) (lf 16577405095) (lf 16577405095)) (node (lf 1549304248956256328) (lf 6272640657369000624136) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 3309861) (lf 936856486981271620) (lf 3309861) (lf 3309861))) (node (node (lf 84122707067016) (lf 126454038577204) (lf 84122707067016) (lf 84122707067016)) (node (lf 17114325167) (lf 9150485882748046737466) (lf 17114325167) (lf 17114325167)) (node (lf 1605796) (lf 1044912086343483404) (lf 1605796) (lf 1605796)) (lf 3391829)) (node (node (lf 53328528777233) (lf 9150422815860589019164) (lf 53328528777233) (lf 53328528777233)) (node (lf 5436416069) (lf 1035937872303784008) (lf 5436416069) (lf 5436416069)) (node (lf 909393) (lf 936831191234117654) (lf 909393) (lf 909393)) (lf 10201653288)))) (node (node (node (node (lf 548899) (lf 864776894657298443) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 1035913683047989276) (lf 1351717) (lf 1351717)) (node (lf 1044945627757707400) (lf 1035940071327039564) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 958517) (lf 8781532967083465801750) (lf 958517) (lf 958517))) (node (node (lf 1155211) (lf 900825487650652224) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 139646433148968) (lf 4228243499) (lf 4228243499)) (node (lf 101553310987325458780586000) (lf 101166210834470) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293449) (lf 891820483057057824) (lf 3293449) (lf 3293449))) (node (node (lf 1204243) (lf 1008926169741606923) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 1116998268757737524) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 666609712812425228) (lf 14832853149) (lf 14832853149)) (node (lf 3391797) (lf 8560226106682844512324) (lf 3391797) (lf 3391797))) (node (node (lf 6862900449933387776138) (lf 1117002668952191048) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624713411) (lf 9371927876426256826426) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365787996326) (lf 8191264172823892541452) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3408225))) (node (node (node (lf 872488965) (lf 109960223064104) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 1008900880973791272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 126450683002964) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 141303956185273) (lf 765696601867157530) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 112710479093893) (lf 1144019867529101376) (lf 112710479093893) (lf 112710479093893)) (node (lf 368681) (lf 7379535393577343860780) (lf 368681) (lf 368681)) (node (lf 6107603027) (lf 7305541231908302716936) (lf 6107603027) (lf 6107603027)) (node (lf 3195157) (lf 1044936279626416164) (lf 3195157) (lf 3195157))) (node (node (lf 1220629) (lf 85772107841564) (lf 1220629) (lf 1220629)) (node (lf 855787295844221082) (lf 5772050484) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025195727) (lf 7231799293808627335180) (lf 123710025195727) (lf 123710025195727)) (lf 3506497)) (node (node (lf 121506572230797) (lf 1117012564556841050) (lf 121506572230797) (lf 121506572230797)) (node (lf 13758931077) (lf 9371864829330008408128) (lf 13758931077) (lf 13758931077)) (node (lf 16712016073) (lf 738671705165398036) (lf 16712016073) (lf 16712016073)) (lf 3375481))) (node (node (node (lf 11074183301) (lf 864785690750451723) (lf 11074183301) (lf 11074183301)) (node (lf 10994520702000933650442) (lf 981886979388424232) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121510062301325) (lf 1035951066443415638) (lf 121510062301325) (lf 121510062301325)) (node (lf 14093884496544902529118) (lf 7453250302382673575962) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 647215) (lf 981896874993221643) (lf 647215) (lf 647215)) (node (lf 12550824083) (lf 9150485875051465343020) (lf 12550824083) (lf 12550824083)) (node (lf 6510272597) (lf 8191047997842755108872) (lf 6510272597) (lf 6510272597)) (node (lf 3391773) (lf 8560289140584953397286) (lf 3391773) (lf 3391773))) (node (node (lf 10256777031044682629126) (lf 136349643374632) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953575611) (lf 1117019159478976564) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401457250336) (lf 8191048000041778364428) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244363)) (node (node (lf 6375596059) (lf 7084324429206577840156) (lf 6375596059) (lf 6375596059)) (node (lf 1035941177349128326) (lf 9371954901322555981888) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503584176538181550126) (lf 8560181044298291658772) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3383707))) (node (node (node (lf 79791760605864921497911300) (lf 5637570571) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532857727317475340) (lf 1117002666804314152) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449862223) (lf 666609718919331852) (lf 7449862223) (lf 7449862223)) (node (lf 17249067201) (lf 8191264180520473935898) (lf 17249067201) (lf 17249067201))) (node (node (lf 7600842271574581133446) (lf 136347495596043) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12013854871) (lf 9150566939844758159404) (lf 12013854871) (lf 12013854871)) (node (lf 12765696389844703002650) (lf 882806691161735176) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260711) (lf 936857586492899398) (lf 3260711) (lf 3260711))) (node (node (lf 101165338624136) (lf 102264782618682) (lf 101165338624136) (lf 101165338624136)) (node (lf 4362592289) (lf 8043699252721969889338) (lf 4362592289) (lf 4362592289)) (node (lf 61029942616103) (lf 8191102043237306908684) (lf 61029942616103) (lf 61029942616103)) (lf 3408215)) (node (node (lf 10625756967207516225564) (lf 8043645193033766928412) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 57729259970569) (lf 1008916274136924232) (lf 57729259970569) (lf 57729259970569)) (node (lf 958515) (lf 7305649325995941199894) (lf 958515) (lf 958515)) (lf 102264783036474))))) (node (node (node (node (node (lf 90117) (lf 112160387686476) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 900805693153017884) (lf 2617548835) (lf 2617548835)) (node (lf 114912455614661) (lf 8486484168583169130568) (lf 114912455614661) (lf 114912455614661)) (node (lf 1007699) (lf 8560054944608236683286) (lf 1007699) (lf 1007699))) (node (node (lf 110511187435657) (lf 136347495333899) (lf 110511187435657) (lf 110511187435657)) (node (lf 103365704237220) (lf 1144026463994478632) (lf 103365704237220) (lf 103365704237220)) (node (lf 13893198023) (lf 909809595953266710) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 747687700647411744) (lf 3187075) (lf 3187075))) (node (node (lf 5435957261) (lf 123154362794070) (lf 5435957261) (lf 5435957261)) (node (lf 855785096216887446) (lf 102260219002932) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122610245066955) (lf 7674728314962298044424) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195179) (lf 999913478834339920) (lf 3195179) (lf 3195179))) (node (node (lf 85232590831888008332066826) (lf 918839887301017664) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1153027620231151800) (lf 981886979388637242) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 108203214782563847118798886) (lf 1044936278015803404) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342681))) (node (node (node (lf 1597573) (lf 1035913683047514123) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 9150593952646429409308) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 1035940071327055948) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523800679) (lf 8781541974282720559126) (lf 8523800679) (lf 8523800679))) (node (node (lf 42333143932933) (lf 105562445086784) (lf 42333143932933) (lf 42333143932933)) (node (lf 11745452199) (lf 1144037459110920232) (lf 11745452199) (lf 11745452199)) (node (lf 114912724066449) (lf 999910175803162698) (lf 114912724066449) (lf 114912724066449)) (node (lf 3260685) (lf 1044943972181000224) (lf 3260685) (lf 3260685))) (node (node (lf 82814444134824463330082835) (lf 1035951066443415563) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11585104751532957843482) (lf 981894675969933364) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1826911) (lf 7010429357724455305228) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 8560226107782356140102) (lf 3359035) (lf 3359035))) (node (node (lf 1286173) (lf 119856968712276) (lf 1286173) (lf 1286173)) (node (lf 945866985711370435) (lf 900825484228100160) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 8121032807) (lf 7674521155976508391444) (lf 8121032807) (lf 8121032807)) (lf 3309929))) (node (node (node (lf 2483134469) (lf 123154362794024) (lf 2483134469) (lf 2483134469)) (node (lf 7046766631) (lf 5637570600) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 1117012562409111636) (lf 44535388872717) (lf 44535388872717)) (node (lf 140754200363192) (lf 909811792090497050) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 7527046280383705464964) (lf 109956934729735) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 335889) (lf 9150422824656682041388) (lf 335889) (lf 335889)) (node (lf 14698569875) (lf 6124985639985762959368) (lf 14698569875) (lf 14698569875)) (node (lf 3211543) (lf 909828290939273254) (lf 3211543) (lf 3211543))) (node (node (lf 10182981046450943836164) (lf 1008892088639291420) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685107373) (lf 119852807929908) (lf 12685107373) (lf 12685107373)) (node (lf 1144037465621479630) (lf 8781325796003048243212) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3227973)) (node (node (lf 990895282651873428) (lf 1144050654995529848) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 98531217785703672605851654) (lf 1116998268757901376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15973564586) (lf 891794094777696276) (lf 15973564586) (lf 15973564586)) (lf 3539321))) (node (node (node (lf 188423) (lf 981879282806915083) (lf 188423) (lf 188423)) (node (lf 102816082649251) (lf 918839882200645672) (lf 102816082649251) (lf 102816082649251)) (node (lf 990906280989720716) (lf 1144050653250650198) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 141304358887615) (lf 936849887898239002) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1433745) (lf 9060401236) (lf 1433745) (lf 1433745)) (node (lf 12819308723) (lf 94563772039212) (lf 12819308723) (lf 12819308723)) (node (lf 8120885321) (lf 936823494652723208) (lf 8120885321) (lf 8120885321)) (node (lf 3178785) (lf 1044936280029069354) (lf 3178785) (lf 3178785))) (node (node (lf 10671562903) (lf 1008900884732313644) (lf 10671562903) (lf 10671562903)) (node (lf 12953575583) (lf 864793388808405050) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942032) (lf 101164465258508) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3490125)) (node (node (lf 12819095707) (lf 918820090991247388) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 8043699260418551283784) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718383) (lf 693636808134836246) (lf 17114718383) (lf 17114718383)) (lf 3539327)))) (node (node (node (node (lf 155655) (lf 123155503964256) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 918820091528314908) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614601) (lf 9150593976835685220424) (lf 114912455614601) (lf 114912455614601)) (node (lf 111830139851395718072385586) (lf 7305766419586253045782) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 900803497552822404) (lf 918836583665713163) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103365704188044) (lf 126450682986536) (lf 103365704188044) (lf 103365704188044)) (node (lf 16040714439) (lf 909811794976522266) (lf 16040714439) (lf 16040714439)) (node (lf 3449251) (lf 101166478606368) (lf 3449251) (lf 3449251))) (node (node (lf 270353) (lf 126453166162006) (lf 270353) (lf 270353)) (node (lf 1107989974287171734) (lf 1144016568389681204) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 999920078253867210) (lf 8191246156226359771144) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3391789) (lf 7674737351848366751806) (lf 3391789) (lf 3391789))) (node (node (lf 120407194837147) (lf 1008911879848591424) (lf 120407194837147) (lf 120407194837147)) (node (lf 1597507) (lf 1144016568389894202) (lf 1597507) (lf 1597507)) (node (lf 135805324288199) (lf 8191210129628363997196) (lf 135805324288199) (lf 135805324288199)) (lf 3490139))) (node (node (node (lf 1204363) (lf 94560953106443) (lf 1204363) (lf 1204363)) (node (lf 10846892702916925472774) (lf 837764092583575592) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 120410416455883) (lf 9150566957436944203852) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712130791) (lf 8191291199919214952470) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017446539126980612) (lf 981890277923356683) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 900814488306352172) (lf 16040452263) (lf 16040452263)) (node (lf 8265082710607389065360) (lf 5460866824533992112136) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3211535) (lf 1044949469739221024) (lf 3211535) (lf 3211535))) (node (node (lf 14161191059) (lf 1117015862219309152) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648939) (lf 1144024264971190324) (lf 103916399648939) (lf 103916399648939)) (node (lf 69825364451415) (lf 7674512144379207122956) (lf 69825364451415) (lf 69825364451415)) (node (lf 3506491) (lf 8781695123058330501190) (lf 3506491) (lf 3506491))) (node (node (lf 18143888187405) (lf 139648178307156) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953832472922519257092) (lf 8486403099391829803072) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8121032745) (lf 6272586620770541846548) (lf 8121032745) (lf 8121032745)) (lf 3408241))) (node (node (node (lf 9463472261) (lf 136348502523944) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 126450682724392) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082885) (lf 1144037459110920276) (lf 114912724082885) (lf 114912724082885)) (node (lf 208915397509228) (lf 6272640667264605274138) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 385041) (lf 1008916276754251848) (lf 385041) (lf 385041)) (node (lf 3557187603) (lf 8043645201829859950636) (lf 3557187603) (lf 3557187603)) (node (lf 5839151175) (lf 6124994647185017716744) (lf 5839151175) (lf 5839151175)) (node (lf 3326231) (lf 1071957877524906022) (lf 3326231) (lf 3326231))) (node (node (lf 702645114753925252) (lf 94568200896552) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12684992669) (lf 139646433148980) (lf 12684992669) (lf 12684992669)) (node (lf 1144037465621381278) (lf 6272586616372495335436) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3211591)) (node (node (lf 1302559) (lf 918820090991149084) (lf 1302559) (lf 1302559)) (node (lf 113812943986883) (lf 1035933474257289280) (lf 113812943986883) (lf 113812943986883)) (node (lf 892973) (lf 828753600833699860) (lf 892973) (lf 892973)) (lf 3391869))) (node (node (node (lf 1237127) (lf 1144008871808172043) (lf 1237127) (lf 1237127)) (node (lf 6862972516324592599178) (lf 1008911876090232872) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6376005711) (lf 9372063002007264231514) (lf 6376005711) (lf 6376005711)) (node (lf 1153061708850118878) (lf 7453340374375221149722) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1695883) (lf 119852807913483) (lf 1695883) (lf 1695883)) (node (lf 12819308695) (lf 1144008871808499756) (lf 12819308695) (lf 12819308695)) (node (lf 8120967241) (lf 7305649318299359805448) (lf 8120967241) (lf 8120967241)) (node (lf 3326241) (lf 999903583229689918) (lf 3326241) (lf 3326241))) (node (node (lf 101715094462601) (lf 10201235508) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819325087) (lf 900822185827434554) (lf 12819325087) (lf 12819325087)) (node (lf 1900740) (lf 909804095509102604) (lf 1900740) (lf 1900740)) (lf 3260753)) (node (node (lf 14966841503) (lf 7527109337371195686940) (lf 14966841503) (lf 14966841503)) (node (lf 7047028807) (lf 109956934828104) (lf 7047028807) (lf 7047028807)) (node (lf 909421) (lf 8559982887014198624278) (lf 909421) (lf 909421)) (lf 126452897726475)))) (node (node (node (node (lf 548875) (lf 774704900767711243) (lf 548875) (lf 548875)) (node (lf 12013854883) (lf 1008892084881096732) (lf 12013854883) (lf 12013854883)) (node (lf 128106595131529) (lf 112155958083660) (lf 128106595131529) (lf 128106595131529)) (node (lf 16510501042) (lf 7305793441184017317910) (lf 16510501042) (lf 16510501042))) (node (node (lf 221195) (lf 1035930175722176523) (lf 221195) (lf 221195)) (node (lf 516143) (lf 123151745466408) (lf 516143) (lf 516143)) (node (lf 5436448841) (lf 114357061681184) (lf 5436448841) (lf 5436448841)) (node (lf 3211529) (lf 122058139484192) (lf 3211529) (lf 3211529))) (node (node (lf 14026940557) (lf 139647037456470) (lf 14026940557) (lf 14026940557)) (node (lf 16711622809) (lf 105558888153140) (lf 16711622809) (lf 16711622809)) (node (lf 999919527894007962) (lf 8560289124092278980616) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260721) (lf 8191246189211708604484) (lf 3260721) (lf 3260721))) (node (node (lf 120407194820755) (lf 109961364029512) (lf 120407194820755) (lf 120407194820755)) (node (lf 5570617411) (lf 1144016568389910586) (lf 5570617411) (lf 5570617411)) (node (lf 135805726941351) (lf 8191246158425383026700) (lf 135805726941351) (lf 135805726941351)) (lf 3277151))) (node (node (node (lf 1597603) (lf 102263909990440) (lf 1597603) (lf 1597603)) (node (lf 11745419427) (lf 94563637493800) (lf 11745419427) (lf 11745419427)) (node (lf 14698520779) (lf 9150621000632472748108) (lf 14698520779) (lf 14698520779)) (node (lf 2023655) (lf 8781695096670051434518) (lf 2023655) (lf 2023655))) (node (node (lf 112710479126669) (lf 1035933474257109003) (lf 112710479126669) (lf 112710479126669)) (node (lf 385065) (lf 981879282806980652) (lf 385065) (lf 385065)) (node (lf 1008921229187940496) (lf 6051162634893771505672) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3326223) (lf 7305658340891777351716) (lf 3326223) (lf 3326223))) (node (node (lf 12013756563) (lf 1144040757645852683) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 1035940071326974004) (lf 105015911211163) (lf 105015911211163)) (node (lf 105784551419033653416149022) (lf 6051207673089068548108) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309887) (lf 8781695136252470034526) (lf 3309887) (lf 3309887))) (node (node (lf 86322065875085) (lf 136349643374678) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758931139) (lf 918839882871832640) (lf 13758931139) (lf 13758931139)) (node (lf 16712016103) (lf 7305604288900155785236) (lf 16712016103) (lf 16712016103)) (lf 3506545))) (node (node (node (lf 10000375941) (lf 94561490010123) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 918836583665713192) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 1035947767908483158) (lf 112713566560397) (lf 112713566560397)) (node (lf 17181671612) (lf 828755800259641370) (lf 17181671612) (lf 17181671612))) (node (node (lf 385035) (lf 1117002668079775816) (lf 385035) (lf 385035)) (node (lf 1466531) (lf 900814489246040108) (lf 1466531) (lf 1466531)) (node (lf 5839052823) (lf 693629111553441800) (lf 5839052823) (lf 5839052823)) (node (lf 3277083) (lf 8560181054193896308774) (lf 3277083) (lf 3277083))) (node (node (lf 85772108734596) (lf 10201235496) (lf 85772108734596) (lf 85772108734596)) (node (lf 69823216705567) (lf 1144034160575987764) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510338081) (lf 7305604284502109274124) (lf 6510338081) (lf 6510338081)) (lf 3342663)) (node (node (lf 6375612447) (lf 1035913683047612444) (lf 6375612447) (lf 6375612447)) (node (lf 8486430125394151096454) (lf 9150566950839874437184) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927727) (lf 8560145015501272629268) (lf 7449927727) (lf 7449927727)) (lf 3506557))) (node (node (node (lf 40134926016521) (lf 109960223064116) (lf 40134926016521) (lf 40134926016521)) (node (lf 7315234859) (lf 109956934729768) (lf 7315234859) (lf 7315234859)) (node (lf 7449731147) (lf 891787500862357512) (lf 7449731147) (lf 7449731147)) (node (lf 1148553160883421374) (lf 8191246166121964421146) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1433759) (lf 123154631229524) (lf 1433759) (lf 1433759)) (node (lf 16577405079) (lf 1116987273641639980) (lf 16577405079) (lf 16577405079)) (node (lf 1794139) (lf 828753600028393480) (lf 1794139) (lf 1794139)) (node (lf 3162407) (lf 999906881764573252) (lf 3162407) (lf 3162407))) (node (node (lf 101165338640532) (lf 136349643374644) (lf 101165338640532) (lf 101165338640532)) (node (lf 17114325151) (lf 9371846811632964010042) (lf 17114325151) (lf 17114325151)) (node (lf 15570862244) (lf 1071933684510359564) (lf 15570862244) (lf 15570862244)) (lf 3424597)) (node (node (lf 53330676293661) (lf 9371783744745506291740) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120437257) (lf 1117002666804412488) (lf 44535120437257) (lf 44535120437257)) (node (lf 860241) (lf 1044917583901622294) (lf 860241) (lf 860241)) (lf 94568201642028)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85767544340491) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 1116978477548617756) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044949476249747592) (lf 1117004865827668044) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2023543) (lf 7453376400973216923670) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 918839882200645643) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 1008926169741606952) (lf 7449468971) (lf 7449468971)) (node (lf 114912858317001) (lf 114361558327376) (lf 114912858317001) (lf 114912858317001)) (node (lf 3326217) (lf 936856480001851424) (lf 3326217) (lf 3326217))) (node (node (lf 1543675923) (lf 1035947767908483083) (lf 1543675923) (lf 1543675923)) (node (lf 34638576115739) (lf 1144019866924613684) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305037) (lf 6051198665889813790732) (lf 15101305037) (lf 15101305037)) (node (lf 3424565) (lf 8781587035567761784900) (lf 3424565) (lf 3424565))) (node (node (lf 8043492070650799079562) (lf 1144024266716463176) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161584323) (lf 9150593969139103825978) (lf 14161584323) (lf 14161584323)) (node (lf 1071984270166769830) (lf 8781559983183671934988) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3490145))) (node (node (node (lf 1409359877) (lf 9060384808) (lf 1409359877) (lf 1409359877)) (node (lf 2751782949) (lf 1116987273641295912) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 136347495612500) (lf 1679437) (lf 1679437)) (node (lf 140754200477928) (lf 101165404782618) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 112711552835717) (lf 1144019866924613643) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362444817) (lf 7527109346167288709164) (lf 4362444817) (lf 4362444817)) (node (lf 6107619411) (lf 7453115184498247565320) (lf 6107619411) (lf 6107619411)) (node (lf 3227925) (lf 828755801064947750) (lf 3227925) (lf 3227925))) (node (node (lf 29139004465171) (lf 864776900563173404) (lf 29139004465171) (lf 29139004465171)) (node (lf 855787295844155546) (lf 123151745450036) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 140202833862875) (lf 7453160222693544607756) (lf 140202833862875) (lf 140202833862875)) (lf 3522881)) (node (node (lf 103914386137229) (lf 1144034162321113178) (lf 103914386137229) (lf 103914386137229)) (node (lf 918844288368394372) (lf 105558888316992) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136355080093896) (lf 747678904554356756) (lf 136355080093896) (lf 136355080093896)) (lf 3408249))) (node (node (node (lf 13221666949) (lf 918828887084204043) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 1035930175722176552) (lf 11745468587) (lf 11745468587)) (node (lf 990906280989769924) (lf 1117015860944044118) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 14093884496544902529086) (lf 7674611231267590848538) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 81605370723245044590002182) (lf 1008918473160097803) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387172460461703204) (lf 918828887621337132) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 5839167561) (lf 8559982879317617229832) (lf 5839167561) (lf 5839167561)) (node (lf 3440925) (lf 8781650069469870669862) (lf 3440925) (lf 3440925))) (node (node (lf 1252047976952643590) (lf 864785696656195628) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 106115691405487) (lf 1144040757645852724) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025212113) (lf 8559982881516640485388) (lf 123710025212113) (lf 123710025212113)) (lf 3342667)) (node (node (lf 4228112407) (lf 774704903586414620) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 9150620994035402981440) (lf 1646665) (lf 1646665)) (node (lf 17114718439) (lf 8781541973183208931348) (lf 17114718439) (lf 17114718439)) (lf 3408255))) (node (node (node (lf 9740205152082650513412) (lf 5771788299) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915460059301) (lf 112155823800360) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448523) (lf 936825696159399948) (lf 14027448523) (lf 14027448523)) (node (lf 17249018081) (lf 8191291202118238208026) (lf 17249018081) (lf 17249018081))) (node (node (lf 1187857) (lf 136348770959444) (lf 1187857) (lf 1187857)) (node (lf 12819161239) (lf 9150593961442522431532) (lf 12819161239) (lf 12819161239)) (node (lf 12765696389844702937114) (lf 891813890416492552) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3309863) (lf 999907981276201030) (lf 3309863) (lf 3309863))) (node (node (lf 1269787) (lf 102264782635066) (lf 1269787) (lf 1269787)) (node (lf 175926223028256) (lf 8265060181606887161914) (lf 175926223028256) (lf 175926223028256)) (node (lf 57731273252903) (lf 828755799320117260) (lf 57731273252903) (lf 57731273252903)) (lf 3178841)) (node (node (lf 87046201075363972919820304) (lf 8265006121918684200988) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7047094345) (lf 1035937872303800392) (lf 7047094345) (lf 7047094345)) (node (lf 1007735) (lf 828753600967917590) (lf 1007735) (lf 1007735)) (lf 102264782405643))))) (node (node (node (node (node (lf 155653) (lf 10201653332) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 8043681221830785957916) (lf 2885984291) (lf 2885984291)) (node (lf 128106595147973) (lf 9150566955237920948296) (lf 128106595147973) (lf 128106595147973)) (node (lf 1007667) (lf 936849887629803542) (lf 1007667) (lf 1007667))) (node (node (lf 684626317392527492) (lf 136348770959412) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95119165653132) (lf 5772050472) (lf 95119165653132) (lf 95119165653132)) (node (lf 14966972619) (lf 936831193717538838) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 101166210138144) (lf 3195139) (lf 3195139))) (node (node (lf 2214731785) (lf 123151745466379) (lf 2214731785) (lf 2214731785)) (node (lf 1107989974287270054) (lf 102260353220660) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122610245066907) (lf 8191237149027105013768) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244331) (lf 1044949475108126800) (lf 3244331) (lf 3244331))) (node (node (lf 85232590957989897410068490) (lf 105563317502016) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140750441922748) (lf 1008908577555513402) (lf 140750441922748) (lf 140750441922748)) (node (lf 135805726957799) (lf 7305766414088694906892) (lf 135805726957799) (lf 135805726957799)) (lf 3359067))) (node (node (node (lf 1204359) (lf 1116978477548142603) (lf 1204359) (lf 1204359)) (node (lf 94569074278532) (lf 9150620974244193681436) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175202411205714526218) (lf 1117004865827684428) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8523800663) (lf 7674755344256643710998) (lf 8523800663) (lf 8523800663))) (node (node (lf 42334217805837) (lf 105562176667712) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226795) (lf 1117019159478976552) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556881) (lf 999913474338046032) (lf 123709085556881) (lf 123709085556881)) (node (lf 3293453) (lf 1071965570347876384) (lf 3293453) (lf 3293453))) (node (node (lf 10134659219) (lf 1117015860944044039) (lf 10134659219) (lf 10134659219)) (node (lf 11585104749883086422042) (lf 1008916274136809524) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690034775) (lf 7231790286609372577804) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391803) (lf 8781587036667273412678) (lf 3391803) (lf 3391803))) (node (node (lf 18143888236565) (lf 123155503644756) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 900825484362317888) (lf 1613893) (lf 1613893)) (node (lf 7047274569) (lf 8559964871516177481748) (lf 7047274569) (lf 7047274569)) (lf 3162479))) (node (node (node (lf 4630618117) (lf 123151745089547) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241161) (lf 5771788328) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124497688531386436) (lf 1144034160575987796) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1040507) (lf 936833390257373210) (lf 1040507) (lf 1040507))) (node (node (lf 7527046286980775231620) (lf 109960223178824) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11215908652483279650832) (lf 7379562415175108132908) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 119860928987282) (lf 7231790284410349322248) (lf 119860928987282) (lf 119860928987282)) (node (lf 3227927) (lf 936849888703545382) (lf 3227927) (lf 3227927))) (node (node (lf 86321931657363) (lf 1035913686403563548) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685107357) (lf 123151745466420) (lf 12685107357) (lf 12685107357)) (node (lf 1008928926708908190) (lf 693631310576697356) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260741)) (node (node (lf 990895282651873420) (lf 774704900767809564) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 98531217821732469624815622) (lf 1144019866924777536) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1654954) (lf 936830091722489876) (lf 1654954) (lf 1654954)) (lf 3187075))) (node (node (node (lf 319495) (lf 1008900880973791243) (lf 319495) (lf 319495)) (node (lf 11745452195) (lf 105558753935400) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 8486511200076538052698) (lf 1695823) (lf 1695823)) (node (lf 140204310388959) (lf 999900282681540634) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1695889) (lf 5772050443) (lf 1695889) (lf 1695889)) (node (lf 12416606375) (lf 981879282807242796) (lf 12416606375) (lf 12416606375)) (node (lf 6510256201) (lf 1044909887320227848) (lf 6510256201) (lf 6510256201)) (node (lf 3211553) (lf 8560181056392919564330) (lf 3211553) (lf 3211553))) (node (node (lf 10671546515) (lf 1116987275789402156) (lf 10671546515) (lf 10671546515)) (node (lf 17114341567) (lf 8043645209526441345082) (lf 17114341567) (lf 17114341567)) (node (lf 140752589668560) (lf 855760899175350284) (lf 140752589668560) (lf 140752589668560)) (lf 3178833)) (node (node (lf 14966579355) (lf 981870486713958428) (lf 14966579355) (lf 14966579355)) (node (lf 5436416071) (lf 8486421118188385828936) (lf 5436416071) (lf 5436416071)) (node (lf 140203773452495) (lf 6272586621870053474326) (lf 140203773452495) (lf 140203773452495)) (lf 9060024331)))) (node (node (node (node (lf 548871) (lf 136349643497592) (lf 548871) (lf 548871)) (node (lf 11476967587) (lf 918820091662532636) (lf 11476967587) (lf 11476967587)) (node (lf 128106595147913) (lf 9371954905720602493000) (lf 128106595147913) (lf 128106595147913)) (node (lf 2023635) (lf 7674701301061115166742) (lf 2023635) (lf 2023635))) (node (node (lf 900803498022609030) (lf 102260219002891) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1433647) (lf 136347495596072) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 909811795379175450) (lf 16040845519) (lf 16040845519)) (node (lf 3482023) (lf 108863999754272) (lf 3482023) (lf 3482023))) (node (node (lf 5436088337) (lf 136348502523990) (lf 5436088337) (lf 5436088337)) (node (lf 1107989973884518550) (lf 900825483422728244) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 999920078253867162) (lf 8560181037701221892104) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3457325) (lf 8560181067388035842110) (lf 3457325) (lf 3457325))) (node (node (lf 102814874558611) (lf 1116998270905679936) (lf 102814874558611) (lf 102814874558611)) (node (lf 4765294659) (lf 981886979388653626) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288167) (lf 8560145011103226118156) (lf 135805324288167) (lf 135805324288167)) (lf 3539291))) (node (node (node (lf 1335435) (lf 3489988619) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 864785690750451752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893214411) (lf 9371927886321861476428) (lf 13893214411) (lf 13893214411)) (node (lf 2040055) (lf 8560226081394077073430) (lf 2040055) (lf 2040055))) (node (node (lf 81000834017453136398098442) (lf 1008911878707740736) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040583343) (lf 918828887084269612) (lf 16040583343) (lf 16040583343)) (node (lf 941365585509941392) (lf 5534653800828964536328) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3244303) (lf 1071971067906097184) (lf 3244303) (lf 3244303))) (node (node (lf 10403111059) (lf 1144037459715145824) (lf 10403111059) (lf 10403111059)) (node (lf 103916399648923) (lf 112155823800372) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364451407) (lf 8191020978444014092300) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522875) (lf 8560226109981379395658) (lf 3522875) (lf 3522875))) (node (node (lf 1279039888305635340) (lf 119856968712278) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11953868501719538221060) (lf 9150485886046581620800) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7047028777) (lf 828747003763834900) (lf 7047028777) (lf 7047028777)) (lf 3441009))) (node (node (node (lf 10000343173) (lf 136347495235595) (lf 10000343173) (lf 10000343173)) (node (lf 7046766601) (lf 136347495333928) (lf 7046766601) (lf 7046766601)) (node (lf 121510062301387) (lf 1117019159478976596) (lf 121510062301387) (lf 121510062301387)) (node (lf 2105565) (lf 828753601236353050) (lf 2105565) (lf 2105565))) (node (node (lf 647185) (lf 1008916274136809483) (lf 647185) (lf 647185)) (node (lf 3959840803) (lf 9150449846254446313516) (lf 3959840803) (lf 3959840803)) (node (lf 6376054855) (lf 7305586267904576503816) (lf 6376054855) (lf 6376054855)) (node (lf 3162395) (lf 7305793449980110340134) (lf 3162395) (lf 3162395))) (node (node (lf 85772108734610) (lf 10200973352) (lf 85772108734610) (lf 85772108734610)) (node (lf 864795044787617948) (lf 1008926169741606964) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1144036915530023070) (lf 828747003226963980) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3227975)) (node (node (lf 2214846491) (lf 85767678656540) (lf 2214846491) (lf 2214846491)) (node (lf 127007083520195) (lf 1116998268757917760) (lf 127007083520195) (lf 127007083520195)) (node (lf 7315497005) (lf 891813891221798932) (lf 7315497005) (lf 7315497005)) (lf 3416479))) (node (node (node (lf 1368199) (lf 102258474123275) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 1035933474257109032) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 9150621011627589025888) (lf 7449747535) (lf 7449747535)) (node (lf 1153061708850118846) (lf 7674701303260138422298) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1302663) (lf 119856096297044) (lf 1302663) (lf 1302663)) (node (lf 16577454265) (lf 981879282807259180) (lf 16577454265) (lf 16577454265)) (node (lf 1549291054145634376) (lf 7453223270889304653832) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3195173) (lf 1071961177267748926) (lf 3195173) (lf 3195173))) (node (node (lf 101715094446217) (lf 10201251892) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325179) (lf 8043681238323460374586) (lf 17114325179) (lf 17114325179)) (node (lf 1900708) (lf 936825693675978764) (lf 1900708) (lf 1900708)) (lf 3342673)) (node (node (lf 35736342749213) (lf 837755298369716252) (lf 35736342749213) (lf 35736342749213)) (node (lf 4899528713) (lf 981894675970031688) (lf 4899528713) (lf 4899528713)) (node (lf 7449944145) (lf 855766396733489174) (lf 7449944145) (lf 7449944145)) (lf 85772108619804)))) (node (node (node (node (lf 286739) (lf 85765396856843) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 1116978477548601372) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035209) (lf 981896874993287244) (lf 128107132035209) (lf 128107132035209)) (node (lf 991349) (lf 7453367393773962166294) (lf 991349) (lf 991349))) (node (node (lf 352267) (lf 1116994970222805003) (lf 352267) (lf 352267)) (node (lf 909359) (lf 126450683002920) (lf 909359) (lf 909359)) (node (lf 6510223437) (lf 122053643190304) (lf 6510223437) (lf 6510223437)) (node (lf 3227913) (lf 127555697704992) (lf 3227913) (lf 3227913))) (node (node (lf 14026940553) (lf 139646433148939) (lf 14026940553) (lf 14026940553)) (node (lf 136902151184537) (lf 981890277923356724) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101305051) (lf 5534689831825006821388) (lf 15101305051) (lf 15101305051)) (node (lf 3309873) (lf 8781541999571487998020) (lf 3309873) (lf 3309873))) (node (node (lf 120409073901723) (lf 981894680130830408) (lf 120409073901723) (lf 120409073901723)) (node (lf 6644359235) (lf 8486484160886587736122) (lf 6644359235) (lf 6644359235)) (node (lf 131407143297191) (lf 8560181039900245147660) (lf 131407143297191) (lf 131407143297191)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 105562176487464) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 94563771711528) (lf 15503515811) (lf 15503515811)) (node (lf 13893198019) (lf 119852807929940) (lf 13893198019) (lf 13893198019)) (node (lf 2039929) (lf 738675003700281370) (lf 2039929) (lf 2039929))) (node (node (lf 112711552868493) (lf 1116998269764829248) (lf 112711552868493) (lf 112711552868493)) (node (lf 532527) (lf 1116987273641361452) (lf 532527) (lf 532527)) (node (lf 1728595) (lf 6124949611188743929864) (lf 1728595) (lf 1728595)) (node (lf 3424531) (lf 828755800930730020) (lf 3424531) (lf 3424531))) (node (node (lf 14161240211) (lf 1144050653854679160) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 1117004865827602484) (lf 102816351084699) (lf 102816351084699)) (node (lf 105785658228184424664121374) (lf 6272568601973985820684) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3350935)) (node (node (lf 103914386186389) (lf 139648178307158) (lf 103914386186389) (lf 103914386186389)) (node (lf 13758963909) (lf 8265060184905422045248) (lf 13758963909) (lf 13758963909)) (node (lf 15638257865) (lf 7674539170375017906196) (lf 15638257865) (lf 15638257865)) (lf 3359091))) (node (node (node (lf 11074117765) (lf 837764092583575563) (lf 11074117765) (lf 11074117765)) (node (lf 10994466657705893576714) (lf 102260219002920) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121510062301381) (lf 1117012562409111638) (lf 121510062301381) (lf 121510062301381)) (node (lf 2089087) (lf 7010528444612839030810) (lf 2089087) (lf 2089087))) (node (node (lf 385055) (lf 112155823800331) (lf 385055) (lf 385055)) (node (lf 1466515) (lf 8043681230626878980140) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 6272586614173472079880) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293467) (lf 8191291208715307974694) (lf 3293467) (lf 3293467))) (node (node (lf 1237015) (lf 10201251880) (lf 1237015) (lf 1237015)) (node (lf 11732417495893935505438) (lf 1117015860944044084) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332689952801) (lf 7453178237092054122508) (lf 53332689952801) (lf 53332689952801)) (lf 3162443)) (node (node (lf 2080595991) (lf 1116978477548240924) (lf 2080595991) (lf 2080595991)) (node (lf 1035937878814244998) (lf 8486511185782886891584) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523735119) (lf 7305793440084505690132) (lf 8523735119) (lf 8523735119)) (lf 3539325))) (node (node (node (lf 9740061023700435124228) (lf 109955995041803) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 24741897609229) (lf 981894675969933352) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 999873891919446024) (lf 6375989319) (lf 6375989319)) (node (lf 17249067257) (lf 8560181047596826542106) (lf 17249067257) (lf 17249067257))) (node (node (lf 1695903) (lf 126450682986507) (lf 1695903) (lf 1695903)) (node (lf 12819259559) (lf 1144008871808516140) (lf 12819259559) (lf 12819259559)) (node (lf 52232909840411) (lf 7305658325498614562824) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 1044942878038360132) (lf 3211559) (lf 3211559))) (node (node (lf 828746454143238280) (lf 139648178307124) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9371810785588751483038) (lf 918836584202731578) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1892455) (lf 6272640659568023879692) (lf 1892455) (lf 1892455)) (lf 3490133)) (node (node (lf 10625612834976808796176) (lf 7379562406379015110684) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7047028805) (lf 1144024264971288648) (lf 7047028805) (lf 7047028805)) (node (lf 1657385143260479568) (lf 6125057705276382412822) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 94568200896523)))) (node (node (node (node (lf 1106053) (lf 85767678558219) (lf 1106053) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 1144000075715493916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1044949476249731208) (lf 1144026463994544204) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8523817079) (lf 7674737329858134196246) (lf 8523817079) (lf 8523817079))) (node (node (lf 1400971) (lf 105558753935367) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 1035947767908483112) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573325) (lf 936857581996605510) (lf 123709085573325) (lf 123709085573325)) (node (lf 3178765) (lf 999906875724562464) (lf 3178765) (lf 3178765))) (node (node (lf 1812111379) (lf 1117012562409111563) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 918844280247222324) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304989) (lf 6124985642184786214924) (lf 15101304989) (lf 15101304989)) (node (lf 3473717) (lf 7674755370644922777670) (lf 3473717) (lf 3473717))) (node (node (lf 8043618172539944263818) (lf 112160387268684) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13624729795) (lf 9150620990736868098106) (lf 13624729795) (lf 13624729795)) (node (lf 1108013067185733798) (lf 8191291194421656813580) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3514795))) (node (node (node (lf 2483101701) (lf 5637472267) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 1144008871808172072) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 139646433149012) (lf 44535388921925) (lf 44535388921925)) (node (lf 1153058410315186360) (lf 855768595756744730) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 112711552966797) (lf 918844280247222279) (lf 112711552966797) (lf 112711552966797)) (node (lf 532525) (lf 837764094328520748) (lf 532525) (lf 532525)) (node (lf 5839151171) (lf 5682263782215928414216) (lf 5839151171) (lf 5839151171)) (node (lf 3277077) (lf 855785095410728998) (lf 3277077) (lf 3277077))) (node (node (lf 46732801187861) (lf 900805697582202908) (lf 46732801187861) (lf 46732801187861)) (node (lf 846779546229620890) (lf 126450682986548) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025195679) (lf 7674521151578461880332) (lf 123710025195679) (lf 123710025195679)) (lf 3547567)) (node (node (lf 121506572181645) (lf 1117015863091724384) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 981890277923520576) (lf 1630279) (lf 1630279)) (node (lf 16040681643) (lf 101165002129428) (lf 16040681643) (lf 16040681643)) (lf 3424633))) (node (node (node (lf 13221798021) (lf 94563637493771) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 1116994970222805032) (lf 102815948431523) (lf 102815948431523)) (node (lf 936861435992506508) (lf 1144037459110920278) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 14093884496544902398014) (lf 8191120065332397817882) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1187979) (lf 1035940071326973963) (lf 1187979) (lf 1187979)) (node (lf 1387172460461703188) (lf 918828887755554860) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8120885333) (lf 738665108095631368) (lf 8120885333) (lf 8120885333)) (node (lf 3473693) (lf 909828291207708714) (lf 3473693) (lf 3473693))) (node (node (lf 1252047977422446598) (lf 94568201224236) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 106115691405471) (lf 1144050653250650164) (lf 106115691405471) (lf 106115691405471)) (node (lf 141302345490641) (lf 8781343810401557757964) (lf 141302345490641) (lf 141302345490641)) (lf 3375437)) (node (node (lf 6375596055) (lf 8043555121041219354652) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453701) (lf 9372062987713613070400) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911055) (lf 7674755343157132083220) (lf 16040911055) (lf 16040911055)) (lf 3441023))) (node (node (node (lf 9740205152083120300038) (lf 119852807651339) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 95119232770189) (lf 981896874993221672) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 999876090942701580) (lf 14027448519) (lf 14027448519)) (node (lf 17249018049) (lf 8560226083593100328986) (lf 17249018049) (lf 17249018049))) (node (node (lf 1140957193) (lf 139647037456468) (lf 1140957193) (lf 1140957193)) (node (lf 16577454247) (lf 9372062976718496792620) (lf 16577454247) (lf 16577454247)) (node (lf 12765696388194831515674) (lf 936849886690279432) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326247) (lf 1044943977549987910) (lf 3326247) (lf 3326247))) (node (node (lf 50031738724379) (lf 1008908581313708090) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691421881) (lf 9150503897146556252218) (lf 106115691421881) (lf 106115691421881)) (node (lf 65428391780423) (lf 7453250294686092181516) (lf 65428391780423) (lf 65428391780423)) (lf 3211609)) (node (node (lf 10625756967207516225552) (lf 9150449837458353291292) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5436416009) (lf 1117002666804428872) (lf 5436416009) (lf 5436416009)) (node (lf 974947) (lf 7305658333195195957270) (lf 974947) (lf 974947)) (lf 105563317338123))))) (node (node (node (node (node (lf 286725) (lf 10201235467) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 9150485866255372320796) (lf 2886000675) (lf 2886000675)) (node (lf 110514274869385) (lf 9371927884122838220872) (lf 110514274869385) (lf 110514274869385)) (node (lf 811059) (lf 999900282413105174) (lf 811059) (lf 811059))) (node (node (lf 7379382255801213173892) (lf 139646432870411) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103365704237196) (lf 119852807913512) (lf 103365704237196) (lf 103365704237196)) (node (lf 16040714443) (lf 765696606900404250) (lf 16040714443) (lf 16040714443)) (node (lf 3252619) (lf 936839987327189024) (lf 3252619) (lf 3252619))) (node (node (lf 139273) (lf 123154631229526) (lf 139273) (lf 139273)) (node (lf 1107989974287270038) (lf 981886979388424244) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122610245001371) (lf 8560172030501967134728) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309867) (lf 1071971072872398928) (lf 3309867) (lf 3309867))) (node (node (lf 87421711769747) (lf 105563317518400) (lf 87421711769747) (lf 87421711769747)) (node (lf 140750441922744) (lf 1035930175722389562) (lf 140750441922744) (lf 140750441922744)) (node (lf 131407277777095) (lf 7453340366678639755276) (lf 131407277777095) (lf 131407277777095)) (lf 3391835))) (node (node (node (lf 1335431) (lf 1144000075715018763) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 9372062967922403770396) (lf 1368103) (lf 1368103)) (node (lf 12175256455500821782538) (lf 1144026463994560588) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7986798679) (lf 8560199059796312801302) (lf 7986798679) (lf 7986798679))) (node (node (lf 80999653353768227677749252) (lf 105558888153099) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 1144050653250650152) (lf 16040452267) (lf 16040452267)) (node (lf 123709085524113) (lf 1071971068376105040) (lf 123709085524113) (lf 123709085524113)) (node (lf 3326221) (lf 936859778536783904) (lf 3326221) (lf 3326221))) (node (node (lf 10403094675) (lf 1117015861950873696) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559979) (lf 1035937872303685684) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701915) (lf 7305577262904345001996) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440955) (lf 8560289158177139441734) (lf 3440955) (lf 3440955))) (node (node (lf 18143888236557) (lf 126454038577236) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734412161093) (lf 8043681241621995257920) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274537) (lf 6051225691885624573972) (lf 7047274537) (lf 7047274537)) (lf 3285391))) (node (node (node (lf 2483200005) (lf 123154631229480) (lf 2483200005) (lf 2483200005)) (node (lf 2751766537) (lf 119852807651368) (lf 2751766537) (lf 2751766537)) (node (lf 12249124497688531386380) (lf 1035951066443415636) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1007707) (lf 1044919782924877850) (lf 1007707) (lf 1007707))) (node (node (lf 139275) (lf 109956934729739) (lf 139275) (lf 139275)) (node (lf 1466419) (lf 864785692092792876) (lf 1466419) (lf 1466419)) (node (lf 5704818709) (lf 7305577260705321746440) (lf 5704818709) (lf 5704818709)) (node (lf 3277079) (lf 999900283486847014) (lf 3277079) (lf 3277079))) (node (node (lf 86321931657349) (lf 1116978479696379932) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953559213) (lf 126450683002932) (lf 12953559213) (lf 12953559213)) (node (lf 1144037465621479582) (lf 6051225687487578062860) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3342661)) (node (node (lf 8117414155484147122316) (lf 85765396955164) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821735768226848774) (lf 981890277923536960) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15973564586) (lf 999880487445200916) (lf 15973564586) (lf 15973564586)) (lf 3219847))) (node (node (node (lf 581639) (lf 1035922479140667403) (lf 581639) (lf 581639)) (node (lf 12550791339) (lf 105558888153128) (lf 12550791339) (lf 12550791339)) (node (lf 5436465227) (lf 9150593986731289870426) (lf 5436465227) (lf 5436465227)) (node (lf 140204310388927) (lf 1044936278955327514) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1302667) (lf 9328836692) (lf 1302667) (lf 1302667)) (node (lf 12416606359) (lf 1008900880974118956) (lf 12416606359) (lf 12416606359)) (node (lf 8120967253) (lf 6272631650169745866760) (lf 8120967253) (lf 8120967253)) (node (lf 3244321) (lf 8191291210914331230250) (lf 3244321) (lf 3244321))) (node (node (lf 711652314142883974) (lf 109961363914804) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 140200686117039) (lf 9150449853951027707962) (lf 140200686117039) (lf 140200686117039)) (node (lf 140752589652176) (lf 882782497342226444) (lf 140752589652176) (lf 140752589652176)) (lf 3211601)) (node (node (lf 12819095703) (lf 1116978477548339228) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874311) (lf 9150503904843137646664) (lf 57729796874311) (lf 57729796874311)) (node (lf 140203773452463) (lf 7010456384819777716246) (lf 140203773452463) (lf 140203773452463)) (lf 94567060045835)))) (node (node (node (node (lf 155659) (lf 139648178380926) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 9150503880653881835548) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035269) (lf 9150620998433449492552) (lf 128107132035269) (lf 128107132035269)) (node (lf 2023603) (lf 8560145016600784257046) (lf 2023603) (lf 2023603))) (node (node (lf 1138699) (lf 102260353220619) (lf 1138699) (lf 1138699)) (node (lf 385067) (lf 139646433132584) (lf 385067) (lf 385067)) (node (lf 1712209) (lf 936833392740794394) (lf 1712209) (lf 1712209)) (node (lf 3383707) (lf 111063023042592) (lf 3383707) (lf 3383707))) (node (node (lf 663569) (lf 136347495612427) (lf 663569) (lf 663569)) (node (lf 12953526425) (lf 918839882200645684) (lf 12953526425) (lf 12953526425)) (node (lf 999920078253801626) (lf 8191291192222633558024) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178801) (lf 7674755366246876266558) (lf 3178801) (lf 3178801))) (node (node (lf 120407060603027) (lf 1144019868669952064) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033730115) (lf 1008908577555529786) (lf 5033730115) (lf 5033730115)) (node (lf 128108608413863) (lf 7453376395475658784780) (lf 128108608413863) (lf 128108608413863)) (lf 3162463))) (node (node (node (lf 1335443) (lf 9328558120) (lf 1335443) (lf 1335443)) (node (lf 10847144907794660253702) (lf 900814488306286632) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 120410282221763) (lf 8486511192379956658252) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114783975) (lf 8781587010278994346006) (lf 17114783975) (lf 17114783975))) (node (node (lf 86321394720901) (lf 1008911876090232843) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362461229) (lf 94563637559340) (lf 4362461229) (lf 4362461229)) (node (lf 1008921229322190992) (lf 5682227753418909384712) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3260687) (lf 1071984262045827104) (lf 3260687) (lf 3260687))) (node (node (lf 12013723795) (lf 1144037459110920203) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 112155958018100) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364418591) (lf 8559955859918876213260) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244351) (lf 8560289163674697580624) (lf 3244351) (lf 3244351))) (node (node (lf 1279038238836817932) (lf 123155503644758) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 112713432342723) (lf 9371846814931498893376) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500509225) (lf 7010456383720266088468) (lf 66527500509225) (lf 66527500509225)) (lf 3457393))) (node (node (node (lf 11074084997) (lf 139647037456424) (lf 11074084997) (lf 11074084997)) (node (lf 10920940888539839889416) (lf 139646432870440) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 114912724082829) (lf 1144050653250650196) (lf 114912724082829) (lf 114912724082829)) (node (lf 2105533) (lf 7453232287984164061210) (lf 2105533) (lf 2105533))) (node (node (lf 90119) (lf 1035937872303685643) (lf 90119) (lf 90119)) (node (lf 3959840787) (lf 7527172396562072010796) (lf 3959840787) (lf 3959840787)) (node (lf 6376054807) (lf 7674521149379438624776) (lf 6376054807) (lf 6376054807)) (node (lf 3195163) (lf 7674737338654227218470) (lf 3195163) (lf 3195163))) (node (node (lf 83572884127876) (lf 105563317338152) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564735) (lf 1035947767908483124) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 7010456379322219577356) (lf 1843297) (lf 1843297)) (lf 3260743)) (node (node (lf 2214846487) (lf 981870486713860124) (lf 2214846487) (lf 2214846487)) (node (lf 127007486189767) (lf 1144019866924793920) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 936849887495585812) (lf 1957999) (lf 1957999)) (lf 3441021))) (node (node (node (lf 1630343) (lf 105557411659787) (lf 1630343) (lf 1630343)) (node (lf 3020251173) (lf 1116998268757737512) (lf 3020251173) (lf 3020251173)) (node (lf 5302214727) (lf 9372063005305799114848) (lf 5302214727) (lf 5302214727)) (node (lf 1153061708849987774) (lf 7453376403172240179226) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1433735) (lf 123154362794068) (lf 1433735) (lf 1433735)) (node (lf 12416508055) (lf 1008900880974135340) (lf 12416508055) (lf 12416508055)) (node (lf 1549304248956272712) (lf 7674584199774221926408) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3227941) (lf 891820490707484740) (lf 3227941) (lf 3227941))) (node (node (lf 828746454143238280) (lf 123155503644724) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140200551866527) (lf 8265042167208377647162) (lf 140200551866527) (lf 140200551866527)) (node (lf 15570862244) (lf 999876089398689804) (lf 15570862244) (lf 15570862244)) (lf 3375445)) (node (node (lf 53328528793629) (lf 8043618171436002656284) (lf 53328528793629) (lf 53328528793629)) (node (lf 57729259986953) (lf 1008916274136907848) (lf 57729259986953) (lf 57729259986953)) (node (lf 909417) (lf 891795194289324054) (lf 909417) (lf 909417)) (lf 85772107743243)))) (node (node (node (node (lf 548883) (lf 837755296490422283) (lf 548883) (lf 548883)) (node (lf 801734203301724323) (lf 1008892084881113116) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 936859236700815496) (lf 1008918473160163404) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 958549) (lf 7674728322658879438870) (lf 958549) (lf 958549))) (node (node (lf 614411) (lf 1144016568389681163) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 136347495612456) (lf 3154468903) (lf 3154468903)) (node (lf 6510223433) (lf 101166210785318) (lf 6510223433) (lf 6510223433)) (node (lf 3260681) (lf 936853181466918944) (lf 3260681) (lf 3260681))) (node (node (lf 114358941221000) (lf 139647305891926) (lf 114358941221000) (lf 114358941221000)) (node (lf 136352328261784) (lf 1008911876090232884) (lf 136352328261784) (lf 136352328261784)) (node (lf 14832853197) (lf 5682263784414951669772) (lf 14832853197) (lf 14832853197)) (node (lf 3375413) (lf 8191291225207982391364) (lf 3375413) (lf 3375413))) (node (node (lf 120409073868947) (lf 1008916277895102536) (lf 120409073868947) (lf 120409073868947)) (node (lf 13356277955) (lf 9150566947541339553850) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365787996358) (lf 8781541968785162420236) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3342687))) (node (node (node (lf 1089541) (lf 105557411561483) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 981879282806915112) (lf 15503581351) (lf 15503581351)) (node (lf 14698504387) (lf 123151745466452) (lf 14698504387) (lf 14698504387)) (node (lf 1693419988264583272) (lf 747682203089240090) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 95118293049477) (lf 1116998268757737483) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362444841) (lf 1144008871808237612) (lf 4362444841) (lf 4362444841)) (node (lf 5839167571) (lf 6272523563778688778248) (lf 5839167571) (lf 5839167571)) (node (lf 3178773) (lf 936849888569327652) (lf 3178773) (lf 3178773))) (node (node (lf 7748434236364146507923) (lf 1144050653250650123) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855787295844221098) (lf 1144026463994478644) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 105785658228184424395685918) (lf 7010438364923710062604) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3440961)) (node (node (lf 103914386186381) (lf 1008926173499752538) (lf 103914386186381) (lf 103914386186381)) (node (lf 13490495621) (lf 9150503900445091135552) (lf 13490495621) (lf 13490495621)) (node (lf 136904835915977) (lf 8559982885914686996500) (lf 136904835915977) (lf 136904835915977)) (lf 3252619))) (node (node (node (lf 13221601413) (lf 864785695515344940) (lf 13221601413) (lf 13221601413)) (node (lf 10994520702001000833034) (lf 102260353220648) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 114912724033677) (lf 1144034160575987798) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438225983) (lf 7231889373497756303386) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 647199) (lf 112155958018059) (lf 647199) (lf 647199)) (node (lf 12550824099) (lf 8265042159511796252716) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038389123694614) (lf 7453178234893030866952) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3375389) (lf 8560226090190170095654) (lf 3375389) (lf 3375389))) (node (node (lf 1252017190627065862) (lf 123155503644712) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11732696719620923834398) (lf 1144037459110920244) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6510223393) (lf 7674539165976971395084) (lf 6510223393) (lf 6510223393)) (lf 3195211)) (node (node (lf 4228112411) (lf 1144000075715117084) (lf 4228112411) (lf 4228112411)) (node (lf 1035941177416278150) (lf 9150593972437638709312) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8523735087) (lf 7674737328758622568468) (lf 8523735087) (lf 8523735087)) (lf 3359103))) (node (node (node (lf 9740205138888510980100) (lf 112155286732811) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3020201997) (lf 1008916274136809512) (lf 3020201997) (lf 3020201997)) (node (lf 7449731143) (lf 666609718516678668) (lf 7449731143) (lf 7449731143)) (node (lf 17249067233) (lf 7674755346455666966554) (lf 17249067233) (lf 17249067233))) (node (node (lf 1695919) (lf 136348502523988) (lf 1695919) (lf 1695919)) (node (lf 12819259543) (lf 8265123224305089069100) (lf 12819259543) (lf 12819259543)) (node (lf 12765696389844703002698) (lf 7674593206973476683784) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227943) (lf 1071964475802632260) (lf 3227943) (lf 3227943))) (node (node (lf 101165338640520) (lf 900822190256619578) (lf 101165338640520) (lf 101165338640520)) (node (lf 1581121) (lf 918836584336949306) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 828753600296828940) (lf 61029942616135) (lf 61029942616135)) (lf 3539285)) (node (node (lf 10625756950164884652048) (lf 864776896133988380) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4899512329) (lf 981894675970048072) (lf 4899512329) (lf 4899512329)) (node (lf 958547) (lf 6272631657866327261206) (lf 958547) (lf 958547)) (lf 10201653300)))) (node (node (node (node (lf 1204357) (lf 981870486713761803) (lf 1204357) (lf 1204357)) (node (lf 10773096719422698307588) (lf 8265123215508996046876) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1663051) (lf 981896874993303628) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 8191246163922941165590) (lf 8121147495) (lf 8121147495))) (node (node (lf 1663115) (lf 105562176651328) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 1117012562409111592) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573321) (lf 999907976779907142) (lf 123709085573321) (lf 123709085573321)) (node (lf 3195149) (lf 1071964470836232224) (lf 3195149) (lf 3195149))) (node (node (lf 1812127763) (lf 1144034160575987723) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957909034) (lf 109956800512052) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832738461) (lf 6272559594774731063308) (lf 14832738461) (lf 14832738461)) (node (lf 3506485) (lf 8560199086184591867974) (lf 3506485) (lf 3506485))) (node (node (lf 8043618171440365453450) (lf 1117004867975446604) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161600707) (lf 9372062984415078187066) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720617126) (lf 8560289126291302236172) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359079))) (node (node (node (lf 4630585349) (lf 9060401192) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 105557411659816) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921869) (lf 1008926169741606996) (lf 44535388921869) (lf 44535388921869)) (node (lf 140754200477880) (lf 882790193923620890) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 6346382602072256233604) (lf 109956800512007) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 368657) (lf 8043618180232095678508) (lf 368657) (lf 368657)) (node (lf 5839151123) (lf 666607513789169672) (lf 5839151123) (lf 5839151123)) (node (lf 3326229) (lf 882806693175001126) (lf 3326229) (lf 3326229))) (node (node (lf 46732801122309) (lf 85772108202012) (lf 46732801122309) (lf 46732801122309)) (node (lf 855786745484361882) (lf 136347495596084) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202833862863) (lf 8191029985643268849676) (lf 140202833862863) (lf 140202833862863)) (lf 3178821)) (node (node (lf 846763051944411276) (lf 1144037460855996512) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56630687899719) (lf 1008911876090396736) (lf 56630687899719) (lf 56630687899719)) (node (lf 1949898) (lf 855765297221861396) (lf 1949898) (lf 1949898)) (lf 3449251))) (node (node (node (lf 1105927) (lf 94567060389932) (lf 1105927) (lf 1105927)) (node (lf 11611234467) (lf 1144016568389681192) (lf 11611234467) (lf 11611234467)) (node (lf 990906280989769868) (lf 1117019159478976598) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 14093884496544365527102) (lf 8560054946807259938842) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1187975) (lf 1117004865827602443) (lf 1187975) (lf 1187975)) (node (lf 11363716796102272647188) (lf 9150503889449974857772) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510272585) (lf 747672307484590088) (lf 6510272585) (lf 6510272585)) (node (lf 3490077) (lf 936849888971980842) (lf 3490077) (lf 3490077))) (node (node (lf 10256777031044682629126) (lf 94568201240620) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 140200686117051) (lf 7379562422871689527354) (lf 140200686117051) (lf 140200686117051)) (node (lf 123709958095056) (lf 738667307118886924) (lf 123709958095056) (lf 123709958095056)) (lf 3391821)) (node (node (lf 6375858207) (lf 9150359765465805717532) (lf 6375858207) (lf 6375858207)) (node (lf 4899528773) (lf 918844280784126024) (lf 4899528773) (lf 4899528773)) (node (lf 16040911023) (lf 8191291198819703324692) (lf 16040911023) (lf 16040911023)) (lf 3473791))) (node (node (node (lf 84122371432581) (lf 119856096297012) (lf 84122371432581) (lf 84122371432581)) (node (lf 103915460059277) (lf 1008918473160097832) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966989007) (lf 909808496441638932) (lf 14966989007) (lf 14966989007)) (node (lf 17248821441) (lf 8781587012478017601562) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214731789) (lf 139646433132555) (lf 2214731789) (lf 2214731789)) (node (lf 16577454231) (lf 900822184887795764) (lf 16577454231) (lf 16577454231)) (node (lf 122610379350219) (lf 1044936277747367944) (lf 122610379350219) (lf 122610379350219)) (node (lf 3457321) (lf 1071965575314260038) (lf 3457321) (lf 3457321))) (node (node (lf 50031738740763) (lf 1116994972370796602) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115624304824) (lf 9371864826031473524794) (lf 106115624304824) (lf 106115624304824)) (node (lf 61029808136231) (lf 909828289194442764) (lf 61029808136231) (lf 61029808136231)) (lf 3227993)) (node (node (lf 10625756967207516209168) (lf 7527172387765978988572) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 57729796874249) (lf 1144024264971305032) (lf 57729796874249) (lf 57729796874249)) (node (lf 974931) (lf 8191102048734865047574) (lf 974931) (lf 974931)) (lf 105563317952576))))))
set_option maxRecDepth 524288 in
private def p33372 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x410c03a508f84da0892386c093023a06940c041c18f621c320dfc1c10ca206fa846c29302160de4162508b8cfe0d1c7a1503d83ae019481e508980a605221ecc06f07b11cce7fe83878f2a1cca1bfc3870c9e0dfa809c1db0df51d6e39a875a810b013404246cd8f8a1b327efc091020209dc02180a68d53042c04b90130aae3f7c35441578236055a843c0e101ca1532381c70304b13d560288f548d5f01a4027808881b71abc06d501388ce404a842c47f01f102160b480848d7b1e9c35e508386f207d2516ca2d14560d4451e5081812a057a83fc7490d2141f603684090b1e0f5a83dc43b095941e681981fca0ef0e442144fc9852e3f2283ac43b095d41ce3a587578f8e1d5a3a6c06101b61aa43e2869100f2001c82c46ad81b61aa435687c50f6e1a443a6807700120f02379c6910f8a1bcc7e4507187e61262837d01503f941b61bc89f4a0d712342a65069807202aa7f9cff301b54176083846f20b9419e03083e90785419606d86ad0d2a01e2359c6b301b5418e0308158a0c304940a8505f8d2a1da282ec24d07de1a1e03086868e63036c35787a70e620d5282dc6a901b541667e5822ca0af018411e803d00e94156082824105221bea7ebc061007e0fe403b46fb80c23ff43ca86fb045600540038fd69ffb018434c86c91ff93fce7f9822ea0a71e9c3984fd981b63f640fe50518d8a1b427f0c01b01b63f8434247078f2a1c1a827c125209b01ac0f48166a093075c04990488e871edc3a1504b841a0a1a3a9c7350ea541261aa81810e661e5436a504780aa09f4822c20d04491aae35580daa08740540fa504180c203f40538077207f1a54350503d823e055a129c31d04a540ee25d852509f140e604a82528dff1bfc3e050278c2a409a81bc7db0e4b1f34392503580c204140e781f502ae40ce36286e6a0631db439a86a687a301bc23e839707a140be02c814ea05b1ef439b502b8c6e40a632587bb0f9a1f2a37fc7b10dfd409e30e8636a04b1f6c3c3c7cd0f0d1ef63df87bc8d631ac406d47718f9a1dc2811c61905920b7232ec6250a521972810c2c905b51f5e3ec87d71f751ae635c87c70d25407e08f815ea03b120407c501b891a1522344c1110d1140661058224a02318641649010a02f0954381c0db1fc21c0a380c7c50e011bde3db86f6a02b1b9c34ac7b70d294036032824120193fd6031815682bf018c06d8ff502bd404e08780daa0230b6c7d783208e471f64391500f8c320b6c7dc8636a01b00ec03a469f8f8e1a7a805c68f0cb9400e3e387029fe73fcc37b4fef80ca400a344c099009602fa341c6f30df61a0c34486910ea23fba804c6ad01b51a1e06d86a90d5a1a0c34386910e9a3fbe7f78078a00f036c1e186ad200b1edc3a65003840e08b2800c39109aa0f227ffc11f1fe13ff603a800502ad3fee0278f649ff3027c23d80f89fef3fd406d4ff19fe2036a362c7b70d893fd63628ff38f6e1ab27f8c6af1efe055a38ac6890e293fbe00483c29fdb015411246c18f8a1b027f5c0750f5f036c3d786908da71e9c3694fe98e921b8a7e9cfd30de53f9e0ea81569fcb1f143794fe380d20212367c7c70d9d1d263e287489fc31f1c3554fdf8d063f7637181f69fb7036c7ecc7af0dc5067604d819c8d8f1b1c3d386f89faf055c03a8fd58d823f4e3e286909fa31b947e7c7c70d713f3634486fa9f971bec06d86890d61068604d81a09f93081c11541a1825a0682387c2c501b61c3c3d7c7c50d51022e034808a8d1b1a343d74fc780de0e5c1ea4fc5804600cc1124f5980a23d627e1c65b0d1f1f5c34787c98f92192a7e0c09b03413cf630e8f3c9f7f03d41ba4faf9f5e1c8a109c2130c253ef605984629f77187438d4fa39f461c8a7dcc7bb0e331f3438c4fb781ee152a3ccc64b0ab21e643e54fb58c5a19f4188863e9f673ddc01a47998f9a1e6238dc6450cb91a2e38d837b0d161cda7d8c7d71f5f1f6438b4fad85ba3de63258f790e351dce3df87728f0b1e143ec86d69f5718a43364fa98f161e743954fa78fb21e127d2c7851f471f643dc4fa18f7e1c6a7cfc3490ca53e76152826a8f53145c219845a8967191432c85f50fae1f643d444a9895203942594f9b803e00c41dd4f99841e083419e4f5d873a3d727cbc67b0c853e567c38d1107d634227c9c34306793e4607080e50a893e3e7b986409f1b12240f485449f1719e47c4c3470ca53e1e1fd83e51a193e1603783d09f070024002800108d20f9426983c102b23e063a78f7f8f4e1b1a7bec3d31ef7162c3094f798f7e1f3a7bbc20f0c253dd6037848307a13dce31485429ee3123407c4f6f8a36117a7b6c67d0c853dae31586409ed300c40a8478f8f8a1e3a7b3c51b08c53d96034841501113d8e314863e9ec311fc2584f5f80d2104c0444f5d813e120c21c4f5b8aba156c3294f53813e0e647a9454788fa01bc201839707a5150e2a380f50a853d3e23e8f4e9eb301a408a841101113d5e034847d08160f4a7aac069022a10440434f53889611ec21c4f5188fa102c1e84f4f881612c27a6c34b0ca53d2e28f86529e9313dc7a3c64b0f0a1f643e44f45842209aa7a1c51b0ca53d06308860d03c2078c183449f893e129c07c4f3f8c2a1874322859d0b3e16842e78f3d8c6e196c3dc8f3b8fb21f5a79cc13503353cde3238525097613da79ac5c90889) (ReplayFast.packedGroup 6 0x224a89ad12311e9323613083368bf317e489b88228bf317e44598093012e449436e86d70dc21d847d391351236191c27e85f70c9517e63188093012e17e4449835f0cde148c89c891b0a2e140427f88dd191a322c7ca9128a273024c04b864709f61e2c89887caa26f024c04b85190a3e23d448d88dd224644a4899c7610f1117e632486310126025c04a913306460c941a785f90cde1ad43e485230ec23e9c27d891b226b44a428b88dca2671cb432591318c2e23d2897c341225b224c440912b85920c92894c097012212542235125812602448925127812602441a28823224b07cc0d65123897213f23a8c0650ea240147e69009002208b2890c09708e61e7288fc01f0449447628b8510a18b07d486280a6a237015c06051198d3e1d2a88bc3c320fe01e23e8c06309aa1f447c08158a22b010403180ff2222055c889c6c10d3944460d580a6a21f0a4c1bc8354a21b00fc083824d07f201e2398c29306f21cc2885c1010882011405551098a3a0722883c03f07c60f0c882d07f00ed440e28a851b0336007c06051018096030287fc1e1025a066287ec5051e7115962b2864d0abd43ee05390c503ed3d7e0288f5ea1f306640ce81350a1543de029814ea1eb13cc2a250f388fe152a878c031025204ac1ec90ef8b22184a876c6310cd543ae1cf86128e07025414c831d0e0543a67e9822ca1cf41541dd50e5899e0562871c4b909ed41de2a784b0a0af080c83b9056a1c310141e950df88d61e7286ec06b03ce03e2833c05920ce1e9a86dc03907e6110c86cc07721af40fc05450d58bc219aa7eec6c11fb9426e026909aa19f0dd41a290cea1a70a6c80450d1863a0a6436687010302005412c4181863a075c0c050cf85a20cf21aec35d01f143360f58f708e0b081412a8705043d432e2ab8498a1930e341e0500d83ce01ac80650c780623e12862c69f0dc942ce24690b2a1870bfc17b8612a18312241ec4f71855a3dc285fc48907ad42f635d86a0a177079c18550b987fa155c03e901503ed42de1cb90b589123e12859c669213d416e34a86bb0d8a416c03b50b185920c7a857c44301513d9608a8f64a15b11f47c250ab8aae07da854c47d0955429e3628fe6a14b0a043294459822606f422c80c08f630e5c7c241418f620502819c553099e07dc8198158a14713540ac50a18f3a3f7284fc2ad0bd1427626381429f333e64112509b82da3f8a828c15920a2060a84cc39707b1425e0138224a0831bdc82050778d223f941155071871a0f0a331c2ad0cc60dd2834c7650931419e0178150a0c7047c0e686a10d8a3fd282ec11308ae030a82dc14309b6056282cc64b0e760dea82ac39b0c2541060ec846b201140460ec879ca01701d47ea8fe69ec719d47b147058dde1c12347c68f0cb140060268fe29fe710343574f958ec61f2a185c12502cd0c0e181860f06153da60118f689f0f019482c4f7d80ca3fca79ec64520153cd60378f7c8fb3025c82e468380ce1a0a129c09504a51f5608490708fa7025c83b47d188e240023e7c09120811f363228f3c8f8f16847ca4157839e055a3e2c1cf20c51efe0e790548f6f11a483347b5812241a23d8c64920211e9e02c82248f4b0ff47c3407980c201e203ac06100e901ee030807a80ef018403b407d80c201f227dc64709f513de32384f68303024c0c0422b80ca08aa055c0910155095604a82548307024c0c14185812606121e2c06707890f0e03383c2814f02440534425812e10921e0c06707810f2603383c8878f019c1e3423180ca08c2116c065045908be032822e82b3018c0ac415b80c6056a0aec06302b9108e04b8422884f025c21340a9812202a2056c09101591e8e24a8f3485bf186416f42dd8c320b72170c61905c1132630b84c885b7186416d4259812a0962214c097085118de30a86368cb3191432c431f8c920c7a27ec64709f913e632384f8864b192419243238c920c8a190c6490641196e322865a8cbf191432f4257812a095a042c06b0109048e3df81228f431f343da475f8f9a1d7a385c7cd0e151b663e686d88eff1edc3bf46ef8f6e1bba35dc7b70d751e763e2905a8eab1f143d2473d8f8a1d5239dc73d0e751cb639e872c8e431cf439046e18e7a1b823cdc79d0f351e2e3ce878a8eeb1e743ba47638f3a1d8a36fc79d0dbd1e7e3d887a08ec31ec43b0460b8fb2182a3cbc7d90f3d1cd639a87968f071cd43c1476d8e6a1db23a3c7350e8d1e563ca87a28de31e5437847938f4e1e4a3c0c7a70f011ba63d386e880371f1c00d47418f8e1d02376c7c70dd9192e3ea864a8f971f4c32547b58f96192a35ac7d10c951a163e7864a8c171ed430541238d6a048a00dc6850035410e08280612085425618e81d705320d527e4c0651f913f9e08f80631fcd1c360e6870ca12704440258fe2a0fb11f483e50218c32408281dc64720751976322865c9f3b02747ce509180ba3d7a7a8c06f1ea13d3e08a8f4e8873027c21c40c581320312061c099018508e6036823884d702741354f45813a3d121e9c06f07a5021e0348086811b01a404640c18132030205fc099017d059e0358166811301a40444f3981363ce20cdc09b0335066604d8198833f026c0cf43d580de0f521ebc06f07ad3dd61ce8f749ff704547fd501d8cee194a806c2ad20391bce120810b05220194379900ca087)) (q (ReplayFast.packedGroup 6 0x90474451e588a6478e1cc8438a3c318c433651df852a040480451dd8a0a3f028edc0bf018647661a28f4aa3af075408f8158a3ab037c06e839900b600d28e9c5071eb9474614b8230a39f075408f81a520a147360888088a3970d2c0e29109024e3f023f5c3410fd547263f68805027a1fda016c06d047200b407c41ad8f0a06b28e3c62f0cd53e2633f8f88a38b14742b151958c620d948ca51c3886611828e0c56d0ad601748a751bf84b6170235ac6b50ec211228dec52709ed3e567ca87a2a3770d2c05e8286a3730ec41db8034a36f015c06251b58c323de28d9ccf31d7e0f8c76051b18cfa18f28d7c6851f420b6a874d0e900f146b677182711b0546ae2da856aa353124c2fa4d39a35234f421e8d38a35310fc2208e169fc30e447f051a7874e3bc28d2c4a10acd468e3dd8dbd8b961e826d6cdbd1b5a069c69051a19b72069c68d5157a2ae192a7bccf792041467e3dd8719204146763e1919aa0531854814919b8b5618da8ccc5a10ad9465e3908776a32b19e4337518d8d6a1a342fa4dbf813e02742e24daf8c921e826b2cdaf231a36fc0d48d649b5f36bc71e518f8e42463a8c9c4b108bd40fe1648fac8f6b00e403b903f0f69464604c809b0a3a07126abc1ab034a355a8c7c7c30c6d36be6d781ab1a9d46360d281a71a45462e1518211047146267ea8ff4a30f015c0615185842a184a8c1c095051e1ac28c0c20b047145fe8a9834b018145f62a5917b81c212ba8bcc46f07220f248398428a1c30e5c870517788e60e442bf83c8a2eb15fc1e35173812e11c43ce5171849a3b228b7c29d03be40228b6c101021632c28b5c5530aae343a8b4c5510a6d3a762a885571d39459e0f1833303314596311865aa2c7122c1eb516188fa12b28afc20d04d545766c180411ba11f5e3eb87b8a2b312e427c514d887e10f469251418d1a1f02882d1050781409681284f8a25300e484ec43f01513fde27a84229aeb0a3c1488d74926740fc053493180924272491c09d054a03e235cc3f7098e1ae403b491b8236047c68b46b98d72050a484c1331f8109d602e8034840b081413a903891eb19dc33548dd8c66184a467c28f040a09bc12a48b388ee15dc1e1489381ee039411c802101112206241915890cf073c7fb815c90470ccc7ce47379f421cda3f5c35905a20cda223c51f017a07220a9c67d0ca505360a9801f029907060e086df0122111c4118093110107060e089330c8a23d430b87cb119e1fac2e4886690930ed42b547eba28216e44984447888e248c8a089310cf6233c3c4c5b90c5a18ea223c8cf088e246c8a08931038224cc049809709f61e243b085b90ad60e941da87a311b9111e8a089310a322124329867d1166111c3f548678ad60ed446e44478a3221243298867088e224a433d141126219f4459867b124607044998093012a0d44191872d0fc6197448444478322450449885191092194c33d8923088e024c048809522ba09846a544478a32194c0e48519228224c40e089330126025433d867d124622cc8af8867017a23742e491290eba1c8c22381912299457e8a089310cfa0af4459515d8a3206cc223c1c10126025c04a84470866143c72c85bf054e12342f44447838224cc2a786450126025c04888dd0b92125422387630f96323c645847b22b7044c2575159873a0f4a8abc6e1035d455630c86b4a2a7044c061515180ae114c8a7c3990775449e3ba87ca919f233c89388f4a29b224c8a5c351064545262e48684a28f172489451458a2e1874219850b0b7e173c2918658a28715b42b5805d07360eea8a0c8f509ba2422393c7271f42408a89dc2611f2544d628b913489f7149c27d512f8c120c92896c2a506e90ca624a83278b92111a0e0c1c10cee248c48484d911e907060e089230652246c28a8326865344b432383290f160704491851b11ba23d42e486170f9544b6194878d0e5a024c04a8653225a219c15e912f116544b60498095068644b289bc3430ca5449e26d890890930d241a588b30fd70af443343298382248c424912712360c9e29d88f50c2e1fac46e83290a16183433785c90382248c2e28653064e224c324913a86531fac46e85c911ea185c0e089230a7644dc337866b0b7a194c194913a991304f40d74329812602543248329191144ee04b80910f961d8c223848f0ac544de314890909ba24c23f5c1c1124614ec3f591358866142a3f5c4330382248c29d87eb011e143c306866f03c619ac15685e101f212942b143298652224a893c093012e44d2424c093012e145489d41c18126025c0e08849224e1cac3c59140a24f21240e091371046147c8935137909207040498097226e22cc89286d71f4e45062e488dd0a2e44ee89a891aa26f21240e086310126025c89b866f0a4644ec36b8fa709f6246c28b9126a277024c0488881835e220409e88f4a24f172446e48499092224c89388230126025489d88671f16220445982c9224a0c9489fc7230dad44ee2e581c0909307043298343109144c613085c0a24f0704329834b1093172c43345f98f1613f20e0c5f9227622cc89888930ca6024404a912706861b744338881038209e410d8848a26344c43248093012a44fa89dc093012a44ec44986491102186489e513f910244f63e482c90e460c9289dc5f922730d043295137812602541a7832306be) (ReplayFast.packedGroup 6 0x1c84170405f80be0f6c014801d08aa146c28e83bb004a00740a8806f00d2124466383f71ba912461f683df198911561ed806b00d211540b8920688ab017c1ed845501e2037c91284aa88ab115429185650abe12441ed806f00d637fc1fe8e1d099e238a2afc5230aca0f6c6ff84cd11c5017e22a805f1052213c291806907ca13342af87e91205213e03780690a4601ac6848ccd0aa2133c2af8902905301bc03583ed1c0e0ff470e84cf10bd017e42b83ed08aa215c8fb852307b603c406f806f00da01ac02f8dfd07ee100426788291d9a213c769405f88aa215c1ed80f101be01bc035805f19660fdc200810704820a447098e210ad212b46fc8def089600f40e98e1b00ea45cc348484f909e12b2659c29110ae0904083845503ba1bea656c6371f720b72639c10704820a443ce815f0d22001403a485f848220fa42bd1f708aa148c414806f00d601a442f8ccd099e215a42fc5231052133442bc6530cfe4822427c56908ae0a2c42f86530cfe0af445248298c9e15823f4c55319c51e9e26a89028923148c037806b00d233848b58ccd099e240a22ac49107da1152352c2071f0d115691884910d4a0f6c037845507ee0ff43d38f108fcf0a5c7f744558922100403784551d4601ac0378e2100da1efc76947d7847a415a22ac49107ee01bc22a8e9900de01ac709806d0f7e3b3222ad231245a124422a855b0d4a15a432987d70fce1fa41a58829057a20d23f4d22d004a00740a847e784823cca3ebc025003a0d240a844558d4a0f6c03783f707fa3c4c79084550ac11a961f6806f00da1a94768855d1c0d1a9614882410d4a041c20090130cf619dc42787d710951a96037806b1c3e0ff42ae8e1c892348c41ed806f00d601a435287c70fce381c6848ccd1a1a0fc4680856919d6080c3d3867f0cee19ec670810d0476215c24887e890af01a40378c73109e212c2f887cc8fd30a440e7805f06f208ac3f48fca8fcf01bc03487c707b601b403583e507be33dc6678d111a06134c2b48cef0f4e19fc33b867b19c608ec427884b0216017c30e90270f723cec32c871b08ee0de43f4921c8faf1f5c81347a78ace00a400e851b07751a961ed80f101be12b4918922d1a0a1a942b88025003a009c3d387e71eb51a96918922d1a0a3d6c3528025003a009c3d387e786960542352c6a50ad91c3e314863a8d4b115c225843b246234142ae855b217a15a442b913906ee1a941a3828a8d4b339c034916d01de01bc035805f004e09ac3f3870f195a1a946758cc919ba33b40e78cb108de3f6a352c06d00d601a402180ab0d461a943748715058a08ec66f8ccb1963073c0fe4cad80da01a4148828f19e11c3e034916d00de01b4035805f197232c46598cbb196a32b46ba81cf047611bc3874ce781de01a4013826d04d632de6738cb304de32da42bc56908ae48c4682806f00d601a47ad92350686215c689920d04ee48de67584d31991215e42b82c1105148d691692311a0a112c7ad80ef004e009400e8151069648ce13585c4a41b01bc03580691972134c6564ce784e209dc6734d13914a0af442f4d0587b603c406f806f00d2342c90683e507d60f7c6878d131a0a15a422a85610c9e19fc45284ad08ae0af4145885e88ab00a400e8455077548c685e8801124e13a44774ecf8c020b72703c06f00da381c767522f87fa1004791522d80d201ac0b888092457136c40251f787b647da914c6330b3d489e3a790051efe40240078158a17b153c85e5225804a007428f8150a4470a7437d521b8e320b8285ec8012435390600983c89ad306ac85e4d539aa639040d48d689aa706ac0d28d52a443187432c521f886616fa90ec29d10cd486e27584df12193eee1a88fbaa4330d141ba52178722108a80fc1d5203d334e3dd871905b532be6578cbf195632f60d38cbc995f32bc65881a919a532be0d581a5195d42f605490bd0285485600c8007222d48061a29200a42300fc03b920b87561d043495119a23202a28d8c62d062246c21f3c3e907ce344a400c801241e482c903520f80d601a41898176a417123c03780690b72106a6fac4d31be9441e1c691069e6701bc036806919ea3ace1238eb29c0f01bc036806907ca0ff467a4dff9bfe232c26d89029bff136427288c49003381c1898dff1e66482c33a863b1016201427285b91001482e07880ed0a95481e405880109be2022799c0f101da3cca6ffd207241a483c905806b00da37fc90685b91c620914908521390161364402520fa40e134c906920f2423210c26c883aa41f01b403782411da14836037806b00d233442698d0aa40f381c18988089c0f481c703520b80d601bc07880df096238ac79083ed09a62312703c62d00de3bec0358e0709a618fc33e9209914a0b0441f520781e203b490386750a95481e07880ed0c7e3cce314854a9db708c436381589db33ccc76c8ed10aee3b6a799cf331e4e15e47944f338af615fc79952058ba21962901c73b0fc5111e1a58446a40314640c881c2a3ff090c66f51fd86be0d041c251fb8a32194a8fcc06f00da16728fbc0f101be12c28fac06d00d60d9418151f38d2e1d3c1f483c1001201da8f8c5bd0b2d443e0e8910e8d071a0c11651ef826604a40e151ed871a0f7c1e051eb80960444043475988ce10f421183a90e861d628f4c48b07a5479e2c791809d13))) (q (q (ReplayFast.packedGroup 6 0x2d6e30f8b5aa3272c942748b3a81d7026404f80dd01d6464a921d2ad2486499c98452e7805e1314973530ba5e20cda979d2ad24864bcc4d452ada61e4ab4985530f986e31242718beea61b1a048ec530b9816136c62d53099876137c5f9530782ce0c0a982c495092e2c72981c4e116414c062708b42a5ff121424392a696a74bf45a9852516954bf6294852716854bee4b784e112d94be61a281c2a5ef0ce419d809d25e14bd604d809d06754bce27084eb13254bc616b82d900694bbe14e87d6a5db0b044ac4fad8c323eb2975c1431fa207da974c67906be19ba973c2d70c253ffe0318ffea5cb16cc32052e384360b6a8e8d1d10be94b862959220a5bf17442d185f4a5bb16742cc92db89163e1296cc52b0cb14a2e25d928aa5af064496ac2d106da0ce295cc2d106da0cda953c675254d49261a092490cf24ae236dc6190db61b847d0864b0c0a0b72969c52b0a4e316a968c61d0c42315a967c61f0c423182966cf750b354b2e1688369066d4b2616892c78c5a184a962c4df15c54b0e25d8ae2a5830b4419f52bf897630ea7dec51f1f794af630b87a0a5771c8430082daa5730d7c90352b78a5219623cbc7970f714ad62708b38a5670b44958c63306114abe26c8bfea55b13742748bf8a557142430952a9868a194a953c6290cd54a961d0861288ab115432552a386820b441ac8338a54301540604a1189c2284294fc4e118254a7626e8b44a5371364612529984320b6a94bc4c3032e143294ac71f0e421dd4325860309914a4e1b686310cdd4a4609e9157a2ae1322947c2d111b9334e6699026a40f481c3374a1789ba285a946cf93066e078c0cd40bb81760a1a945c52b09ed4a26312852b1e793e967d284fca50f0d1c0a952858cea491a468c05f11a14a0e02f8898a5030a9493fc1e306e949f608a8088a4f705ec8955279805e3f0293bc67b0ca549d63c587e10cb140fe3248619207d3e8e1a890271f4642c27dcd0231f72409a939c62f0b3d49662d192050fbb49643ee5271876a46aa937c1e1025a066a924c35f2491495632292549d9f1e8434287bb1f423b3c31b52698b6649a20d8c1f3036149b609e82e0a4d716cc2b55127a24e1322902c623240949a63158596986b149c2948c34a4cf13842758beaa437486c3dd5263897246f2925c4b9237a187493147c7a496136c5a247a58f8e1e92932c13d1275498e7d28636a49319e49244fafa2563ebc81052619e76459292fc5b70b3149761da8570a4b70ee41118570a4b31ef481352578c2a185c59f51658ba24592231c3b908c549563d087bb204d219e0318866a4a704f44a1487380be21ca928c61d2051493e27384d91219493627284d91749492e27284d9164149262de8670a48f18a43375245824e0542921c4e509ce13645fe524189ca13644c9523f89c2268291dd0370cb5455e30482dca27b192489e4f178c2e04f48ab4dc79e2e15442ab8e9d098e371a78bd23b1e2e154c74d523d89ce13645a4523b898e377c2a98dc4a39714748e550fb81fe43ea819c1d3206542e608490b88e07075c3814cbb821632ea2afc6230abd47ce08491f28eb30e3c3ac4e89849a3a228efc09123bd45be032916ea47304140fb517d88fe45f28b4c46b22d11f460ee87d0a1e3122c8784f3381323cca2c0c0430b01470e28b91c2a2eb11dc8ba50af820642ba881c51d220544460209110a1b7040c86d42538532094a91ac47308511f4e23787d28f9f00e43e747cd8c2a1f327c7cf971f1d48b628c922c9d33119c74c4dfd83ca37f2918c1e519e1217e020885ea2ff044c8bf415780c6055a8b6c67922d93dc60f28f708e1f19d438751cd8096473287ec1e521f9116602984589f5719d47d54f4585463d12917c57f0d0548b60c8850ea4571434308833ca44b024c04a912aa42b123415380f8a41b1914323891ea40f183c19b51f782720b8231ec5b30c7a0ba42cc51dd85a20c128e8c7630f65460e1af866ca2db0d948f046ad8d5a000c0099104a2d710e42e251018c220c22876c69100ed43167ea8076a033013c80c50bd871a0f1284bc26f21191a0e90a8682a0b712340f586690a91415e10391d0a02719dc3374fef80b20542638c6270c4218946384fcb8c66165a3e3cfcb0f8d1e967e587a51a213f2e1f6922e926700e44994f71826a4772799c06902223dc2789c04b082a4732768c203053a08aa766c11122013ace026812502d2052a74cc38f087a108a70dc58723d124ce07e893300e9384e09a85091f81381e1208eb29bff43b41ba4dfd890a141c2a44df9886216fa5ebcdf9177e13745eb4df989b213845e14dd584c20a0a6bac3491ad319e41c14d1380ae02fa481c08d011603940118f8491df240c47784e111c5240e27384dd1205341640584d9101133de28f81c8997706ac65d46ef8d421bbc10f4cf18a0e066a677c1cf0216057a676d0390e0e460a673c1ab19c703fc8624ce19f020f22667c6911fca08ba666c60d0c220c32664c44b0959331e0ee90a2998b112c1dd4cbb84ee029a3f8c06b02e21fc265cc51708bd32d634f80a690af046c82d4829803a425a02fc05f1052215a42fc1ab10bd32ce13e80be90bf03fc054485780d201ac09c81711011213e35d86d09053017c034806b027205c491547e9808203fc6b4458184ee02aa2afc5d10b0112461a2819a88ab) (ReplayFast.packedGroup 6 0x13745224c2f86a20c7c81b865e985b2e042958b82983f18b44394c198a3a49da5ecc5c916e929468108a5096f704a40958612963716cc315859c90e70b5418247c78a3e118238ec5190a151c0e18983048de7467c813455d8de615b4110856b00ba17141cc855d013e0d2c38e851926ce194c34087030a3218ac8fc861323de00d2381c55d0b8a1bcc2b5856d00ba088438e851907324d9c243809f0bd203bc0798035031e1c0a38ec399090e46ec21c46f3a6d615742b486f324d646ac92146f38b8a121c2f48223044215742e28487013e173c07780e301e60aac15686f30a3210dc01a818f09861c0e2a5850c8de746ec25785c5219e10e42a4803107423f042e291bb1eba0d2c14380a10ad2088c10c85a1083e433c439862d0b72184c04482c70de61c0c0de87c716361c745bd82db0e2e3cec7d38bb924c62f561608a7c97732dd45ad8c1896f7371c5d84b1b8c8a0b1c58d8bb516f630bc810835124c21c5a58dc6190b9246ba3e3c5a10f8e1c745dc82c115051c7624a85c923a20ca2381c6530c721c7458d87030a4e14a461a8be3183e469c5fb47039dd63bec7818ec71cca3b840338469021e081c3814b1b8c8a186458d82db0e2e1c8479d864b0b922dec6178b5b86a2459258dcba917a22f545e4852b077e3bea38ec7c705b61c7438b87611f4e0ca46138f3718591f1e5ec82c115451bce3e381bd16362d6c5bf8baf260a149c6878ed51d52377c3798ee6975f0b045244b7f8582291a5adcb17161a13945884b1b949e0b0458d47c78ca618e45ad87c725fa4c1478147c78f8e2cea5adcb57165613945a0487384321a0485281bd10e618645ad937116fe40845cd8dc717112dfe32287170e423e9c32585c9186230ac9318c1a96b718645ad86050c020b2431b87bb16fe1e843ee85c916ee14ac5bc4b7f94be40a45bf4b5b85b61c843e192ce90e74db45ad88730f760b043c38a49148e293c9318a4290e72c5c58d8b1524962c422aec5c5090e027c1a5851d0ca64dac1108223237621cc2b583990872157431985df23f22eba2aec56b0732121c21c93670a3a027c2f480ef01c600d40c7850d0aba0f640e191c1028a3f8c20d48738b8a121c9b591bb0446088410c85cf0b4215a47bc85e9235621ca44cc06b01da0dd418148738696147493b809f10e622644688cd3086e2eba669c43907422374163861926de334c16082db153e2a0439086470b92192a669cbb7175a2f74249862522812ebe28e834b006a2ebc0c780b103892a6607c80b1239522661a5809f050e02c454c8437175e017c44c82c110712ebe28e937701f12a6621c83a111ba0b1c5d782c105b61c843e18637204e188454c4baf99a62eba193c493064d21ce1a5851d24ee4db4439851d013e0d2c14380b101f2486c21b9377831614f401a93738986143290dd21b058229145239373149d486e58d921b0fb93de62e2848706961474329936b0ad2433c8dd8223044249dc2e780ef01c603cc2ef85bb26ee3de290dcb150a562c4a7bcc34b0b4208647bc5141976e4de45e94f79887200c47e0854d0aca123c8a0921b26de3de463882c1153e2a0455393798a561724259521ba59e14740e1813924354b3e31b9027259d4dd630f8c60a2834db45ad914126e94dde28e809f086e00d40c784c30a1a15741ec81c3082e05147f14b5b8c6e409c5ad53758a9a159424785f50b922cc45978b3726e714ac3ee536b86960a0a7bcc619176e2f745b385c90c8a3de29b3c487013e1834261803501de47e42f4522b8486093467950298b9240a2867c34b04c217041ae936703221464915833b055a19a40f590ce97c7125c24a8be2a6cf09842e085c5090e4dac21c83a126cd4dc65ee82c1154d4dbe5e682c1152d4db658c82c114994dae13091ba8fbb1f7491053698e021b8a9b3c26106960b4495c88dd213e0cda1aec2610fd50d6e1ad835ca6cb14747c45363930a260426d8986a6c3261426e8986975f2ebc2718bcea6b34d644d4535f894215929aec4e91341257e4ae84dd12bd2b8e57184e909ba2b4a571cae309c62b429adcba309c62eea9acc99909b626ca9abc27712654d563198598a6a712e425b8bc6a6474c8c3e453518eae1d9a9a7c62b0cf616dc31d50258c4a14ac25d90250cb14d3633d91a4a6971f6c32d436f868a0dbc0c48338a58712e496152bf89724afa9a4c4a5093a03e2824c11d20914d1e30484f8a68b13842738ae2a68740c424c4ced851e33b25ebcbd717914d0626e89aea32f465c264533fa6461c5a99ec625097614ac812871a817302e467b533b8b6e1c3a99cc17b03854cde35587571d314cd6293852913594cce01784c4a6630c4c31f47378e6e0b72997c4850a894c8687583d8a63f070c87b81c4964b4c7c4c847c78f8e2c924cbd321132d4b5e1a292d6a65b16e4387532b8c5e19b2994c2bd05722992993c2c1158929a615e82b914d14c967e7874aa6473e9c27c532189b626ba98fc4df13413db607f869f22210c5618a8f6c946f14a49024795858228da2d8c7950b614c768dc856aa6370b1c94c531985d20cda98bc62317f54c56017803309894b9e3068510857700cc97342af85760abc06d5313967e48f45aa531181ca152a987c5230cdd308626e8c209e8f3d1c8ac5309804200cc1dd52ad8c0a0b6a933c3b30ae1118e28f80b908c5)) (q (ReplayFast.packedGroup 6 0x16fa9c1c1e5270550be31785db0b3138c60ea81d91c6150b62aa81faa8570184083828f01b550a62939220a5d7046c0e792eaa84f145428e819aa84b194414353a180964e82955d2ab067938ee130833b066e04cc91885c49ac7509471d8d62803309dc00c80090dea1bb410f54258356358a6a4c1ab034a3522a11c29d045d3b563068ed49cbf02540498e5ea45f11dc917542189a64eea905c03f071e1104905941f81fa01e271fc1d1021a1aca6b3c47d07ad35466a881a9034a359a6a8cd51035638fa6d9cdb31a4d50766d48d1ca83742b4a0cc023011136ee6d881a71b8136ce6e181a71b6536a66d481a71b75358e6b181a51a9938ee0d48e3a8ddf010c13b86ef0b014ff601e93fca82f093403e5415807a01da389c6e90e25504e01c80a6a8232dec0a4540f823e060aa06c349038946168c2826aa817121428391e2a81312148f1540789a62502a02c2110b1208e2a01c533023213cc0cd540184e20a3c16253ffa30a3e727ecc2931fb1379e0e88de6a7fb091c03a53fb88060f429fcc39108de0f0a9fbc03900ed4fd62698992a7e707940cc53f185f60bbc1bf53ef812a024c6a55079839e41e47fa53ed8e8e1a9a9f5c34b183142ae08690aaa7d316cc2b6537d825a4df29f3c483073a0f629f2c40b01114f8e3a883c327c3004c00c8f86a7bf14a44c3c98703e625024a4c98f137e07cc4a450cb87ca432a2ecc4790bb14f76219911c92c7121421c495d92c6139c4ae53db92be25929ecc53303061b3c3c84381869e0e029ebc36306fd1f7e3cf87dea7ab10dc28553d3861e0dfa92ac61524a94f4602e9376a2b7113c8ad53cf8cf618ea9e6c4f51c994f2e0d9819aa0cb018483253c98b1e43829e3c03b023a06940828183273a01da9b8c1dd099e4dc29e2c47523d94f0e23484d323d9421608a806903d64212987c46f07220f02914c403216d484e08e81cd030543661fb844121b1483e2a981d32471444e09692308d7300ec35c4d0583aa0562486c38d07be23f626383a891ef217c889815691df044c23d844f0182008c21c48cb861e47d2456d213101120061a7930e8f4f1e9c0358069115a23bc0ba88f7101a232c40048f780d601a40ba84e1101123be47787a711fa243429484d9100223da486c90d11c60c4c6824f958b923e52456c8ad11fb23f43d348ad8f4e22b42948801278522b6012801d029e1e9c471922909ce483c456524f80d601a40bb52298f4e20049274fb19f62408a901d20326c132361a28338963705f481d4935a492142a496c2c90641249e08281f51243405403b48cb901e14a440448ad926a14a4486484381da009489c8653069206623d3c7a71085202e1a18c8c8f4f4f143d3806f00da2c6a3d3c8ad0f4e03c407785e9101647d23d3c05f119648a449393c71242169c4008523254e24b402f88cb278e24842e8806f00d616e471987a71e554f1e037806d0b6e166a914c8ad245224849e3916d12594f1e30f919b0f723cec036806b22ca0d3c181880b861e202a914c06f00da48a2456c2c111594f164778926a78723bc47b84d9124d4f062ca91409977010465d51f388d247ca3e3c0bd0f8d4d3628d934ca77f19fc8e24f3383d63cca6eac3431ba916060808580a22303fc88852478cea491a9b9c51926e52e663228b98a77b18b433d9330a43b019490e4ff180c63fc2398c1d10e61489e03192268c7b18ac31e53bb839e4dc29dcc3f3007e01da882c6f90d2e01d4003822c8f8b47cc1f48f7f0f8a005c0029104a76f024c80f53b5809e3eca2b1c6770a2a158a923c6290cd60ab492345e78c5e179c33653b3897605f427c53b18b921e829d7c13d20454eb602d83ba8ac714ec2b147378e6e4d829d5c0b105154ea6028808aa74f17047a2859ea74b026404f8460a747026c04f8510a7430444061538581c24e129cfc35115fd4e763678692a737164c3095399897213229cbc1eb06e94e56319859ca72744b40f181c4a72308842b6538f83920714093902ea6eb00d40c692f698e331c49ba538d85e6184a9add35b09ba13a45d2538b85924e029c4c64916152e66323864917314e1e12890b0a4f349e413553859f8207129bbc09f26ed15262a48dfd270707ac19c538186a20c829bfd0f30a1d4dce0c79372a6fb07840b351ef8ada47bc9bdc05d0ad542be02290aea6f3078c7e0511f805e447a9bbc39900694dc608d8158a6df0e8421c468b8d160b6a92bc61924ad412614c9048a6d70aa411c5367836605e2824c31d20914d861a8837aa66b10dc2df53058316143296ec60d25b94bf631991af0c2529465288a3ea4c3086c7d74913922633a41208eb0a497086c8105241861248ee0988612a437038c07083749e5f46bc1824f279e4e0f9c79751f995ae139c56851ef8b8a41142b651af85a646ba44cc06d01de22628e8c71d1f81417602b905ca3972b6457d84e515d147060f48176a37705840b8455d8aba17028d7c2d50069469e23f84aaa33f017c41c5141855608e2639c06518e540de1a8871b206e0c8a89ec1e706e9244e123823b19e523f647e84d912253de69b0898c9df733fc1208ec89dd7058c0b84ee7971640845a04ed58c220c12732c35124760c8a6efc6192279371e2748b6a863f0d4418f4cd3a66a26dc29589ae964b49045924c359376291629289b48d5b019c3564a439486) (q (ReplayFast.packedGroup 6 0x1ab2a70c1e903d61ab668a86ad1a31537e07982390b1234bc9e08d270aea072c1f594df02c63454269815d0d963dfc3a98697078a42f41e380091a4a11a403d8d2b1eb232aaa6fd3c11a4e03cc11c85891a5e0fac2ba80e129be538469681e91a2a346435684d328ee3f8c36580510ea642f469254e1a782349c2668954a9bf079c0f58d151a5a133c4aa54db9956072c1058d1b007a536ca6f8d2303ce078c0f58d191a2a246c6968105099e01d47ea8158a9bf34641088d1f1956082ca6d8d1b007a041403a86990e2a425a29bc4cd278a14dc3c9874ea9bb13541e354cd99565334a6dc2471a3553660e582a108ee535c26a8d2d03ca345c48d80931fe1535e9138867012a53560098d1f079215d48c554cd8d5a34bc655810501e6479c8c08d270aea16246988477220e5332a69cfe71a2d1ab62f78d311956041469181cb01ea03cc149824d0e663ff432a83870e2a443c846831904da3d142f48d1f0b2a0c746938d170d5a079469653fda7fa346a399c10506f2093439983568d5b04140e583ef09aa11d414986aca89b15dc1f7944d078d53462ca8f92a99f528c69154cd8ad23492a65c2f90c26415409884c4a993119c842c38f0849338615481151a32073c6df8f590112421469280211a5a0e3411c84d50aea33840ae54c787220f0a7abc40b28323d5a7e4cfc90dfa1d4c26990bca92b102c6954edba92a12b2008c1db00c60044804815f0dee00541184011801e004476d54c5839e5312a61d4c31a2948ee097923aa98b34540e894c385f6348aa60c5ed1a5d52fe3a78f7f02b90f4e206858f11260f4aa5cc319292f068c0cc542383a20a4c3ce4f2f812a0a648044a61a84602060408d2b14c2348c17b82ff1e5e349c23b9497055a34c2797d0eb1ea102060b5806b08d2119c2368d271a5234c404f839d27ce3dd4a5c86330b2a0204797542388ca32ac0bc82ef05e60b9c1758d1d1a46508c53082451a5634bc234846d1a4e34c42c39320a84732ac066846502f20bcc17382eb1a462984695846907fa349c03e93210d2215d4a114a619a32058c03594bf01ba038c08a8cab02f20de4177830f062634741208a6f14ce13842718a6b093e2982a5fc16300d603342329489195605e417782f305ce3474a5f8d27264243ac2ba90ad080610246928d2f1fae091434894239fca508aa5fc0cd01b211941f6846f08ee34a4698809f01f20a9c68f8207048252f61158fd39fa601f2a5dc39d1ea152e6232809f08d211ac2368d271a5a34c41ce8f8501064332a5bc23d296b34841778d1c84eb415413a403780da4ff403a8d1b006e082c01f803520aa3492a53d4a71a4152ce2f98d2ea96343d474c5405851a0a3c14882951a3e3474a028d30a95f00cc11a83d8a92f11d4a4b8d2ca95b47b47ac8d24a95717c469854a98be234aa03cc10900f1529e1778d14a94b0bbc69054a385d23482a50c40709fd1a9604a86a4a93f04b48b3544f845e3df47f28003289d52762f78d2ea937090c11d82411a5e346c65585f11ff634aaa4cc10f053e09041f4922ea8b707ac23f8069022a248ca2d90cca92f11bc2348d291a56027c8425495889634923a6c5790e9a43a6001801121d1524e2f98d2aa9231bec68a548f868a33daa46cd2102d60fb4655548b811a52260b58d20a90f15fc1c6847707915216393892c8b0b16143095483880a386aa40c34b01620722745c5551d1536b66b18daca8ff04140fa4efb86863bea699c26f04e234ca4fdc4e7027a27eaa3ecbc313fa04f458c495d92ba2592982c519260951ee28f845aa8f351e46ee84411a5551e6221843d1a5151de0e784d302b951d608d8ff0a74b02549d247b581fa1ed2a39c05302a151c63b38757084947fe02d81508e9b0a7c122874c9f27122c1ec4ce982be489c125c017078108fe11f8eb91d9208f467f423f8496091411f8ce884973ac41258cf29df73e4c0f183369d1348ac77d4ce59d1247fc672493992ae253c0f98938a8df04cc0cc493d927a51b649f84db128151ae2e68278a8d319143248b72a62f189498b5467a14e1a8227fc0510111114622884ff2811519668783ef1e41241e201856a91cf239c26e84e7120d239e47384e111e5518e09e8faca8c3147480e545f8a4646529d2c2991fe1468626292c89fc33ea427e4e35813e02742e34db9814a112239bc2c90e6d369e8d08da69abf357c71a81a91b7136ce2378fe081d703ac1da93a49ac3027404d82d11f25354e0d48d60997f0d3c9604cbd997a32fa495cd531b65244604e809b06da4b0247dc9111256136447d545d834e07daa1ec09d01360d0c19d52f78c5e50f212ec031098244749f9850a832f0d0c0cb825d2615065e01a819725ed10ae21585390a150b66018826105b244c42e28f93090e065c21c545b813e1712a2cc487213d515e08d815aa8ab1d243bd507fa0fe4c3aa29c2910459514634f885ea89f1a4403a544da0fe01eaa25c7490e7d512622b911aa233040c987843f2231511e08493b899a7288c09e8c48934325b44a0813d13412436024890c986b334c61a89bea88b049c918544396f600d299dd33b1349510630982f50b3d4cee4cb9341267626f2a1fc25d1f2550f62ed8596a877014c06254398bb645b2a1bc6470d0918f633a863d1f5550d62e7916ca867176c953522d886648b2a18c48d090a) (ReplayFast.packedGroup 6 0x34c415582a71a3a347c142823b04910fe691383c0853f039c6938d2507be501468c810b022a025c2378d21011a34540e784d319d109261378a2e81cf42d401180e71a5e3d94118d4051a32042c1ce8d29012e0e5c692839f006234ac22e947908ce155c1f88499117a1d9c3b287570f3a508c74c81cd1a4613cc68b90bf251e4de2073d493216a0454a0c407381ce32ac03983db049234ac07084ff07e23492073c07304920ff46954073849234ac039846b1a5a07ac69181e91a2a34640f2891b048a155c1bc907880e70924695824500e634740e58c7901ce34641fc82311a46079c0f181eb1a2a246c6968555099e057c0ac829f0d961db43c18735093213bc27691690b924af430e934a84630924695824501ce0fe468c80731a3a01940e5829d01b61ba41188d1503d234b42aa8d0586f207f2363c023010d08c60398d1d00ca0924695824507f2072c14e90090dee08c400a8ff087f30924695824500e6347404980d31a2e07840f181e51a2a348c69684cf002109160868d1881cf15d41fc8d27049234ac0738cab1a3209142038d250aae0fe469393e7049234ac6949479071e51c424c424587f2349c07a83d681cf09140398d1d053a08a469190a301cd09162ba83f91a4e01cc68e80f50d8e34948708d2f048a34140018eda8d8f092469580731a3a01940e593b90d221b043ce8093001e345c7fa81e11a290fe636383f89da30f7486443f9849234ac1fc8d151a3207a469685550aca0f942668bf88d8f0924695846907f234540f08d170126072c0398d1d00ca346408681e71a460a7406d8793201240140f48d2d01ea03cc1ed84cd22d20f1c8ba86550aea17a469843f99a32134c1248d2b07ca11a40398d1d00ca072c08694770d961b143a983c100260a4480443c58e9e3dfca3b424987f234bc1248cab1a3201cc68e81cb04860a4408586c707b6102c2088d271a4a15ec1c693e3294a11d437e8d2d0ea607a41e28c7389a63452363c24919560384357856d07f334640398d1d0522042c1248cab082a3b446968feb18e6024c0078d1703c2078c68a86c707f13b4676881e91a293b460f28d1703d6348c0398d1d207a1b1e3638ed09fd711d48058d269da3348c0398d1d049232ac7fd8d1b04763b42639c249195610540398d1d00ca072c06d8f7f1fd634546398d2d03d60794691903d1a2d3fae070948a811b05ac0464c739a3201cc68e83f91236078c69184cf24390fe60e590e4849301cc68e80650396092469783f91a46079c0f181eb1a32345468b891b1a5a041404990c518e6349c80583d11a4a0a44120803f1fd5402e23c84711a62402c6944c7387f2348c0f18d17012607ac69681e71a2a01cc68e81cb08ea135463950c587b6103c2048d251a4e00fc8628cc6a0170e7470d43f987f2345468c810503d234b40398d1d039609041bc900b0aa607f2805c3f91a2a346408281e11a2e024c0f48d2d00e6347414e806503961b8c374879d220a11d42ba900b1a4d1d3684685cb23190fe60398d1d048201cc68e81cb020e488a124c249020a3462124c3f900e6347412281cb0e9a349c2bd83ef27c60a74691824921473f5403e474d8e9a34a404b83f91a0b01cc68e8245294e34b4200807d0d221a54360916f1a46079c0f18d151a2e133c48d8d048e9b01cc68e824507f2072c7ba83db0806349401f874d1a623b6c14b85bd1a3d3b6e0398d1d00ca072c7f580931a2e0784a48474d848a0a7c3a643f980e6347412280f501c20334a538d2d08e234a485183db07f23b6a851c0cd294e34b423a8d2721461a4403e54a780e634740e581e903d634549118d22a94b03640398d1d0af608ba851cfe501b201cc68e90a30aea08ba851c0cd00e634740e590a31a46402c69681e924463452851c1eb1a5a402e23893e71a5133860858d188493072c0f381e303d6345448d90a31a59039e0f381e329a63452039d4a500e6039c69782490d5b17bc69840e7849234c468a80e101e6338469386ad0aea08e4010803301ce0222670c0f501e652bc1e9c58f047101ce68a8073039603cc6558d19020a0f4c0ae8f7f0d2e01f403a840107da00f46978d2723ce346a124c07329be038401094db04923f8a1e9ccab00e603cc26784d31a5a349c0f294e11a2e3464697810523ce402c01e8d1a849301cc07a817305ca0bc412494af21d6537c1e98a57a93a34c2124c1731a2a34640398d2709a651dc3658753049234b423a8553295a159454942499a4e0bc417282e900e60924108918b29be15d469886ad0b2d09260f28d171a46347c19f831d14ad01cea53824900e516363658753078d092612485750b1a16242c78d311a4e1ab623b80e11ebe349468c86ad1a5610546708d2302165362356c477071a04341ee94d90786348c3a781e303d63dfc48d8cc71a591636697856b1eb2524a124c0e101e6460411c8d1b004200cc04480e7049234ba073cd191ebe0f4c20a8d251a4e34aca3b8f81278501ce0798cab00e6460468d94b71a2a348417494cc80e71ab46978cab0aea16242c7858d1a62349c23b80731a2a346408291071a4a03b40738235296e0be40b282751a3501ce3568d2f0b1234c42c78d2708ee32ac0398d2d03d65336a668d1880e7349c26a8d310aea072c0ae86cb0ea653741e480730026005c7f882a1299d1ab669082ef05d2))))) (q (q (q (ReplayFast.packedGroup 6 0x76ca48424988ee0a5467083ed0492347c04a82731a3a526c917427387da0ba469182ef1a2a134c0ed8ce884930a5467082492316526c68e424987da48bc124408d85fa34bc2ba808d022a32ac2408d2104e63474120829119c21bf4667807c85fb023408a8cab1a5e120469082731a3a09040718d1919c2173c2478c7718f217a432a86fd00fa1a6438a83570812103c6938d250e9a348c8598d2d05fa074c2a9853686af16ec189895084e7038c2c485e905de0d5c68a408d9a5e34843a8808d195634646708481091e1bf403e86990e2a09cc3f8848100e61f4e6df80f884e7173c63b8c79055a0a9c6918d1f211a09cc8c647d183a23412046cf65082a3d7c011808d1a4a386c68a8d2707be134c5394751890201cc3a88d1d0482295c65547518556162401646fd87ee0fb46928d270b0e438236ac397290519967e08d168793074c8b942fd88ea349c2048fea830b346465581851b7e0bf20c2c06d03090bf668c8cab05fa033406b846500e603e43df8d1d0792348c1bc83570cca153c83c81fd0bd2001437385950d2a349c1f688bc8ccb1194039854a8793346465587bf1a3a119403982fd0cd2152c655815500e6127c0b890b30b2a349c1f693f485fb0aac0c2c7bf1a390046039802b004a00c483b8d150daa349c0c28d17026604d4008846508ee11d423784691a6234b46948d2b0a0e10e430986651bfa34649a484a10556347407387bf1955004668c8011079234c480f82fd1a5a4ee463990771a2a1f4408c81cf02bd0f2636a8d270ea234742bf82fd1a5a00449dc8c7320ee34543e8949b212a0f22008cc730ea2347436a8d2720ee34543e887d319c24204698857f0022348c1528d1f293617c43f38d2b0dfa1d4c8bb94871a523d4c692508198e641dc68a87d102320ab41538d231a3e076c84047d398e60bf469681851a2e41dc68a87d10232141c69480970fa645e469882ad1a46076c0af5179830a345c17e8d2d0a0e34a42798c730ea2347436a8d270afe45e23e9cc7305fa34b483b8d15023203240ac86c30eae061468b86d51a4e13cc28387d31a511d4683b8d150daa349c26993c919c241dc68a82a91a46076c1518d1f012a1f443a84c738daa349c83b8c72a793061468b81350062007c012802b005e4bf411c53b9804a00ac03980fb048a03e423f8d2a85fb4ee468e93c9030a345c09a813305fa184a9e4cd230daa349c08c90771a2a331c36587530d8a4ee468e81dd09aa018c3e88ce102be3cbca6a53b9a0ee34540ee86d51a4e13543e8811919c24ee4698901f02bd4ee667090771a2a077436a8d2709aa1f442bf949b0791407e04a80971a3e16f469447518232057a1e4c75127c20f227e6d0b31a5906160c28ce12772347480f86d51a4e41dc68a8025005601cc232846901f234ac08a825399561efc68c418599c23f3469893b91a3a41dc68a81d50daa349c3e8811900e603dc15682a71a46347c18e8253203e061423a84f31a5a178c2a64fcd99c21b547e68d26a77333840bd901f0daa349c83b8d15004a00ac039846508ee11d42348d311a5a34ac15580f905aa045409b8cab09860d5c843538d8cd2421a7e6c4771f99407e36a8d271f9b41dc68a809303aa04643e884d302bd3b6e0728f848d5b165435646d5a0ee34543e881190daa1194244848308fa34b46948d2b03ba025c12284cf02bd1b560188f8507b61b547bf86971db632ac7e68d1d19c23f5c6958ce12772505c69293c91a5d3f5e20484031a5e3f5c6924fcd9db632ac36a8f7f0d2e1b247e683db0fa2439276dc6d50d961db41ed840b080e34646958d250aae407c76d50e5848243949a5c00704551b5683b8d150daa42560e78d188dab41dc68a81191fe9094e36a83870e0e1b4437b820704a608ac15b9094a57b0fb491752239a5215d49f3516f8cca184a3e8d2bd1a62488c693916f023201cc16a934b0aea176c2ee939b0262130c68a854d1a5a1f4469485bd051e347a9a5d16f051a00bc11c52bd8542487690e8d22a44745bca67916f00620a84a688d30a43b528c8b7517582b23e04987516f852234728b4c75b0851199e3338612a08700cc1ec93e71f260f5469490431a6145360ee81df2985410e2448d2d08ca53042068405195634948a68551071e51c43ea4733881242b21abc6551a32073c07d82ab1a420ba4691829306f21ccc1ab8d2f0e5e162434a918127f9246e0e78119000a246ca4b9042a20b348c0e88d18a1cb090403d50c5a3161702851c13125f9407e3a98d2507b6155c122901f1a4e019c234838d23da17c41e184cd1a6215d469685bd2166347c691809503a23f661bc8fd8a0ef348481ec2d502624e3280fc5f30be234bc698900b8b0e4f9a76dc245091e34a4a3c846709311aa668c84cf00ca025c0e9846b0aae091403982910d521acc80f815f03461cd4a018d1694af08ec1218d1b1ff634ba517c38d08ee0f7c2ba83c30ea61a6c01f8d19117b041403b478383a63462125c24b198d1be609888dc853f3dc4a20429b85360952124d18b1a39039e08a847f01ce349c68c806900e609246978dbf01f2042c52b945b05560a9c6918d1d1a3e07441bc82430af61f9c37c86e920ee07f2124cf591ff6045423f80e71a4e01a40398d25071a0f7c14f8d29013e03e469094051a32042c68d808d1a2a073c26983f908ee) (ReplayFast.packedGroup 6 0x1ec20bfc08d1a5609240738d27005a3474148808119560904670817f1a4a00fc1f9906521d2025c911417f840e347c04e824901ce349c037802d1a3a0a440408cab048233840308073072e05fc80480971a52120c07c82a71a6209642ba90e904e70f6c7ba425981ce349c04b8d29090600b468e90e1038215e4697417f81ce349c0bf8f85011a34ac0738d27091652aa103c08d1a5609240738d27005a34741488081195609046708061012a1a9480485750d2a01e4692839702fe47a4a55417f810232ac0168d1d07b60bf203cc03f07e601e2046c24901ce349c037802d1a3a0a440408cab04823384030807308fa05fc0468dbf01f20a9c68f8095040e402435286950aea44342a38d24840f05fc0738d2700de11f40398dbf01f20ab4882417f87c2039c693853704e634a40738d2708fa01cc03783e107f244144918d1f005a3474103824905220204655824100221f9c37a90030eae096418c84ad0876109c279817f0cc90fe61398d29012e0fe40738d2707c214de2ba8d6687f309240168d1d05220204655824119c23df21f0cd3101ce349c204949c84e734c40738d27073a17bc3998d2e8493039c693806f005a3474148808119560904670807308ca09241398d231246347c1f08d2b07f214dc698854708e63494694803f110201d420486911a5e3f942bc87e687c30f84696802d1a3a0a4467080811956090412482731a46039c693806f08da119c6988d29013e433229bc07301ce349c03783f91a6211cc6948465005a34741488ce1010232ac120824904e6348c4918d1f0aea1f9c7ba8fe50d223f5a1fcc3e11a5a00b468e829119c202046558241049209cc69180e71a4e01bc6df90cc87c300b468e829119c202046558241049209cc69180e71a4e01bc039846b08f211c46958d311a520ab47fc4249802201cc1f040e7802201cc12480d701ce0f86530816687a711ec1f04249805a34741248d2b054602046558241052233841f68682854715fc2bd808d1a61039e1248d2b005a34741488081195609046708d15054615d41e98d31011a039c23a8185830a34b21e9c081195600b468e82910482338495e42a3805a347414880811956090467082a31a6215fc23b81c11ef90a8e1248d2b005a3474148808119560904670808d0af60fbc3ec8d290b7a347c7e987e684930ef40168d1d05220204655824119c201cca4c872f07d211a469886830aea092468f809d054e03e40358d1505461f94030900920ca1bdc9a542a383b6348c0ee8fcc849300b468e8207010232ac1f4802d1a3a0a441208ce1297900b601682ab1a6252a401682ab1a625274124907d1a4d09260408cab054600b41558d3104923482151c02d055634c423b82a301ee33840408cab0aea0fe469483e11a4a00fc1c683e307a6445a1fcc41f0b8d0f4e0408cab048e346c2b48a2f1a4900b60368ce1010232ac0308073005a34ac7fc8d29012e0fe469383d308de0e441268247011a346c6908d3123020ba417782950aea348c68a81db201240141f683c287f300b4695806d00e611f43e943d3805a34ac036807307a634b423f87d287a7020465583ed08de025c0168d2b00da33840408cab07a602346988295229a1a1c8328575007a460468d43d3810232ac0398dbf01f212046988577052a1e0c3ec402da96600b42c494aa805b0f4c69380730be208e429b802c87a7163c1e943e1881e332218ec3e900f1091624783f328f20e3c03c86910e7a1092116c569082d087e24385c4842708f4101803d00f2087c378869882d7084c11c40e787de1a0a040c3f902d615d41168d27048a34c40738d2f1b7e3464034801100e6338418e8d2b09023d6407c8d25051a0aac15382ad07c2347468f8d230486025410381d11f0e3f240408d14863b039ca59416b81ce34bc18e822d1a4e039c69786a91a3a15ec1228d311b7e3464034801100e617cc1218d2b09023d6407c8d25054e0ab41f08d1f1a460de45368fc906fe34540b581668d53091469880e71a5e36fc034807305560fe407c848129250fe6073831d1a5d08b60738d2f045a0c7608a9492845b0914698848b01ce34bc6df8d1900d201cc07c828d05560a9c1568d1d1a3e348c1218207063a15d411686f70e22425c68d85f3292a1aba18ec0e71a5e524c08a8f56848b039ca4e4231863a0662040c08102cd039e0738d2b0ea234544198d31048a349c20685871c36220401982311a524f0469686a91a390916a0280e71a56091468c87511a2a004e23481cf07ca134c1fc801319d120ce07394a887f30f941fc47f1881a163c44983d681cf039c20a81152835039ea028ce10b42023469884150ea2345468c80e71a5a11e40e78d271eca135402892271a4a521ca6b8d1c8ea30044039948902cd0fe60e784d307f11d3623483dd20e11cbe6938d1d0522019c12284650be234c4243848d1a5234b404b839107ca1e0c80486fda00a13341e045379a62121c694848d1a5a025c033824508ca082c1088d1b1a3e0a3c8a686b10e0e233a1e9d04307a50d5e24483d900664504a55431d8632443a01bd4c519c2004403994a31a460de418e83571a420bbc17882e51a2a00dc48d9188863b348c68f809b1a2e4b0418e883286af5314670801106320b44887872f070e1a547fe80370602345217ec2910d2a1bdc87242739a2a)) (q (ReplayFast.packedGroup 6 0x185476751e98b6a15b28f3c4870871470e04c8284a34b0ab41ba518985822752816c37b205a409a57fcb0309d22bfa4f9c9f305c145ee2ef85bea2f34e4498e49078812241a8b9c17d22e545de2e49462a2e74cfc8115171a2e21b9a4f9cb0b13e604f45c5471382160b1438981fca2e31b148eb515b9f3647fa8a6c9a9128e04f44b9511786a219143e48f3d0e4618049c0510f81fe02aa725c5d10d9137960f9936099ab0b5498e47bf9c72392c6f287bf19a90a762b884050ad90a6614e82991d753ec67d88fbaa21b06949b05105999e14427c3c1cd1f0d1aa616a86a8a20307349e349b3807e26ca874c47529b9004e0868012885f189495b425d885e0972872c101280138ee1a18e3aa1bf0254a155099820e505a84bc349275542561209170a11b11bc90b5081887a532283ec4a70ac91a9618986a49da311a4768442b8a2a10aa83bc0fd27ed41c601c941ea0cb11ec8ad5051899a4f12821c1a5242540d618793d698e318d463845e58cee1792815c09127dd06860f081a0a03f044ca24501780d24ed22a4c4850a913ff61a293749fef0b549204feb8c2e4a527f2c4c125b931c630e8c709faf34849ac4fd38a3646927e8c51925513f365fb8c070a5230021e8cf7507a2117a7e4c6150c322d421f9c50707e53ece02c8fb29f0f03fca2e4f7d84720a347f84f6788e210f42aa8e9926a21f527b0c51b08b53d5e13894129e8f018c0ed86b0999311ec6644e8380d6026c0f0849e9c2b078c4914df78c1a4402680cd0107da0f941ef8d029a0334041fb83f11a11340678883fd1a0136ce28d84a1076a116a69acd1f064932e60db8cb89a671b9c36281569a6317448c640bb866a02ec9784d2f9ec211fc070854a8d9317243644d2da77a059a695c67f1a530d241c44d278a36407237ac17d26451bb609c9338859717443e6421d8b96495209dc5cb0d09006e2d991b0803308ec101806504ee010c04886f500321a7c376801b1fbe160410e82cb0b9204ec7d64d258bb616fa691c5c50b7e0a9c2f44d219a42138c9ae4d21932213744c94997964a265c4d24d1f812a405a63bcc771a6634d23efc5d122ca1f7c2c14d1d84d2085a68dc2c905bd346628e85669a2b0c1c18482a902d534166828d151a3213642dc8ad29a33345468285b915a134569a28d149a2f18548154d1595d213645794d0589ca4b12674c04507524fb40544cdf86a2197266ec2ad03d619a466e8cdf19d20d2424683591ee208c433f90b30c66184c171838899d30ab40f5866919ba337c2468375032215323e2c4690f8933860e781f699bf0714a06921899bb146428e905a840f087c2b891c300aa09f410345e58c5e14fc2f2866a86431c943c393470641333e0cc819f03ca142a655c473210931e669c8e1498ef028469982771bed25c68758f84928b25144d3813d12e131ce33f9138819b13b43bd877f0e921b9c1e080d7019a07da536c4750aa613341e0945509d929867ae841714af11ec21c4a2f88e2154c29949b387ee246e90790151179224e8558fd1126120ce08e86b88fd711c47fb47e781ea45ea3f2c1c500a6070a3ecc05900aa071a3e9c0971b651e0e1a1826105b2433c9464751824e066a398c05301811cbe2e28289090e4792388c03304d60a9c6fc46ff8dfe091c11d8cde8dff33741208e828df70ccc7b846f7809e022a378c26106860a22364c4950be91ab62e492548d534a8c3f58359025a462c18646a58c5a1902127c5ab23361bfc12745c78c4231442c7d2d10b1e188430d86770cda0d945e382c10b8d1a1e1a581c28b1f163c96846838b924632248c491066d1996310861f18a5171e3108a908b1f188430f85db18a5151e0188023029114de2508f66884f0d041c1435786ae26f41fcc9a909b226ca1f9c1e5265d0f86168890886af0bf49a089a485fb139c91f42e7a2821702151c06d02fd09662e785c084a7172c325424984d24c72122c11f20a108c60f5854a845f09842e2421f88661712103c0bf02261ea20c2c6470c2e3d1a046c46b03be1e72040c127279501ce08690de806f015c9bb402d843e17a2008c01105264872008c011005a34740468d150102094a016c0731a4e0204655802d1a3606146958d19048e00dc108907d1a5e17bc9e08d30830b01cc693846b08da34b4698859506ad00b601680e300e6349c8f38d2f04161ab411c4073811a3454040846908ee11d469581851a6100460398d1d29460042039c073011a345401680fb010232ac68c81cf0df501ce04082411955004669182070126345c007808d1a2a076c0408cab002201cc68c83791fea40d436481a3070e08c2103c08d1a2a076c01680fb010232ac030879d20121b8c362808d1a2a076c01680fb010232ac030801100e634647f383790e62345ca5c947e82ff082c13a408da96a0234693802d010205fc151811682ff0a440408cab04820234693801100e6059c530802d01f6523434140e786263d8a046c01100e6059c530802d01f603940408cab1a3205e417782eb05e60b9c68e8d232642090414881d10aea513a03cc4e109ce2eea016c0e71a4e05fc01684890f0634b2016c08d1a5609240738d27005a347414880811956090403c86911fca08ac11780070aea4f9c84c8d29048a349203cc08d1a56039c6938081195600b468e824119c201e403e8d2507b6) (ReplayFast.packedGroup 6 0x46402784071f9608dc1d883b51ae215d40ad8f5907b6072c0eb816d05d20f140568de3020206020ebc20b1b7e0ec4319815b251a05ca0c0cdd71bba11bc0c041cb882617cc01541a99416283c26e8a0c830316347fa415f89ba139c54940ad82b63d640568da282b736fc105806902c246e2056c15b02be3d6402783b51bd238346f18df1015a04740d2837902164e8413e81f51c021b94367818082bf3d6417d81d68203057c0ad84071eb2013c0348e451d423a5c6b684d302020a4c9db846f05e23a9a0afc40702b63d646f1815f037e355c0d48d33021607d41738379277627346c486c3056e3db20d4cf5902b6013c056415f9eb2056c1da93a11d9a09f40d1815f1bd2383470083792091057e1ed8f59080e15d40ad810b1bc634cc0fa82e706f24eec7368f0b0d96473c3a984f3261e0f1c787846523c9055e0ad8dbf080e3d640278fe3212603ec0df815f039602b41558de30352055c6ab86c50dce07d44a082e786f2043a0d4ce451d4235b40d4940685570f6c203815b02be013c7ac90931b7e072c056811b037e3f8c07d863305d23dac2cb82e7055639147508ea705fb07548ba42ab839e055c36286e71aae251c17e81f6815b082c6f48d3d1be2073405683791c1a075e1748e04839718cc03482f90df205fa0afd093037e3d646da8dc50022069c0af8da305de373a0afd4071bad056e1058069009e0f14154410f9c1a134c78540e994760af4537402b9eb2056c0158e2d1eb20bbc78240ad834a01048478ce2805703a4155820b228215d42c98db707b6101c056815b02be11a4027806907620ed4015809d19aa4c741e294cb1b4a389c6f594c7021e1d2c34f81cb1a8209f49d041cb808206a484e402b8762082c07491410aea36dc1ed8407015a056c0af84690396026c04c802b1b4a389c7018deb1a82531c087804104e206a465a874a805700ac10591410aea0bec17782f9273613142798ee3021e0a3c7808099011e026c2348067298e1d2c80287572012423421f8d8d03ae356a0e5c3b101d2082c8a08db7080e056c0af804f00d233548dc90a3076245042ba82ab08d2019c1ed8e271c064c741e28097298e043c1478deb200a40240e58e3103ae12342a686691c1d03a60ad804f041601a4723823901d2038c7f191b902c217c47194db785ce391c86242e78732013c034820b26ee027c8d783b525b9057e71082ef1df9056e05684071eb20f6c027820b00d2056c6f08f2309a6515c36583b50ea64c3c796809f26ee33540af415b8416056c154d18b05cd056e1ed85750552056c36587531be5056e056804f041601a46ca815b078a36da0adc11b09a6056a6cac4d323ad0aa615484071d4535c604f84870872335498e43c58762026c8dc813525f90aa6056840707b6073c6b882a9231615d41e281570d961b143a986e71ba642ac0d181ab1b2a09f43444dd38aea37ca1e2cdd908d20f122c6c4d30b190aa680c83db1eb2101c6b882a9230218cc2ba810d039e0554056804f00d2397c7f1817305d2374c08d81570d961d4c1788df31dca3c3478f8467274937ce2348df29cbf09b40888083050e193c1a3863b062e360c88a8dd09c8f101c7e542a9880e35c414682ab055204340e780630aae004c7728f0d1e5602541bc846d1fb632c26b8cf5907b6101c79184d3015a3784a1086cb0ea64c3c796804f00d20bc6105937705aa0ed40afd1f125ba1702056cf59015a057c178816d1e090bc609582d5009e3f8c07188dd2301057e05681270232057c17881cf080e0f6c7fa86c50dce35c473a855721563e1c0d18d9502220ed43984d718232073c7fa86cb0ea60434093820b08d235c42ba8df29ae3462c72f8f7c815b01a410593d105e2057c2038f5907b635c48dc80e9230215d40568f231e5a11bc1e240ad815a426c178815f080e004c77e40ad81d246042ba809901360bc40af84071eb20f6c06c83c51e4602b41369018878b0f146f9c4d3078d02b60658d951e3e39d421f81a720c602b26b8c20b00d203748dc430182562372178c06905e2021409282f9060203740bf42f180d2382484d82f105ca03745bd817e82bf057c0b68e9482bf101c7518f591d5611a4027820b00d23f8c84980dd01c603ec6b89181012246e408c82d5024a049c0958df31c8e4e6c26981d51d5e0a540af517589a645d26e9cdd31bc237641498012a6bb16e44245359a2f6348a9a5c6770ac14d1e7f791ff0ae14d06117848722614cfe3228649173d4ce602387049c7b410c9ce922e9bdb19842a54de784be17026f1cde303aa073c0ed8e3c9bc7378c0e681d71bd9378e6f38de2a6470d0c13082868923186409e8454867f124419f531d80da00d411c84c311b94b76243914123c6130c9cd52d18b6a3f2a8f8d18b0c6647c209bc4c3026d485604e9214a023024c80852c5899e475a95ec1e3066251ba95bc0e101ea12c25abcb570a562d12954c5270a4a2ffa94ac30d061e413256bc4e909ce2b5a946c069009a510a920c145037d48fe5a584dd16813e067c091d6a45f00ec0828074a0e7025414790089a274234839930e8b33183c2cc445f88be344c22d522786960d1c8c489fca4470864810521d890e478a4b8c5c90f91167e4b8859ea433097c10b52178ada0ed42dd52138c8e19245834fa99f5213ea13fc27f050215c48a885c49d9f))) (q (q (ReplayFast.packedGroup 6 0xed420d80df01e212bc31693ce8c7b18f431a889f062d20ee425883b09ba20fa44fc89f0c7a0c4c425883b09ba482244fc2c10b1922662e7913090cf0d2c05e828a906b19dc99548099faa475a31ec63d249e20123a6c1d303ed18f631e924f09ba202231ec63d00d601a40bb880c8e971d2c27484e311c51d2e46284dd118118f6036806b1bee4b247b188988b1b4a0c31e88b50b1a4cb445c45938bb649ca2c6c58d0c7a164c45a463d914a137444f4593914a195494180f101de4d3c45885e90b26169c41a45938ba201bc03585b91e56134c719458d8caa1e9a2b1c61102fe09a419e43a185a244ea17dc613066a461217cc5bf0b8a0a9c8c242e78bb618f2172cfeb05ba1814304912685bf17248d4420b841615b214fd34515de1374573424f809a0222113cda71abe06ac0d28d4683b72d4c5ab8b4c82db360c0d58e9482af0294008410f9eea16fa056c397080e3b6a015c04f0056022407280ad0fe21ec42b540d98c9217248da40ad8056013c0448115015a038c8c085890b9e082c31980dd0dee473410c822700e201a4112856b01b205b40bf81cb25fa4a3c16382e505ea0b541cc8f6b02e60dfc8ff924302721c7428e834b0ac6148c288828702f609440ed8157049e043c27184e905822a12087c10f139a318a087c4db021e2e241a88c4e849f4d6c5e684db1785055e31981cb05ca055c1fd8efc83b7076c12787db2442282c32c424f8e321c9416f832515fe2ca20edcc11049e2ffa0abc17f0c6603640e582e51ed6490c2b1817302720bd41bf928f0aea0f940ab84d31a722ff45d28b6b16423ec45ff416d80d2013c105802b0112037437b80e3230218cc056811501ca16242b580d9044a03840b69055251a05cc18992430aca4bdc843416d85ca0b4416a8f6b02e63fbc54c924282af11a41f2863301b215d4279817f25fa0e2c1cc83c30e961d5c21485f31c4d036617c81cb299502b6105804f0056022407191810c6615d437b811501f6039407080dd239a01a47e580ad0ad235540ab80d902da17c46a182fb1c3105b623483e50026134c69c83c7200a1da40b684990be22d120b6c20b0a9e05b46b782fb1d39036606e86330aea03ec07280e1053e37c474d8d6d1d5a134c1c683df012211dc69c83ad276e3aa40ed8e4502da51049de80d91ee10a7e06e86330aea03ec07280e107420b9c0b693bd01b20a7c26994770d961d4c2c684771c82219a2c6cf1b07be164a14fc5751c5e34f470b809107be0aac0e881cd1c1a0a7c6f442e78aca0b9c266847517f224141ef88671c2d0e862a7855302da0b9e7158f311b3a134c23b809110cd055e034804f041600ac04480dd01c64604319811501ca03841d08ea102ae153c2a98f2102db15142a581cb24860b947b14157809e00ac044811507423c9475080e323023f2c6aa8e1d0c6603ec07280e102da11e42398f211e3a055c785815b06f2141c83c811f1ce105b6034804f0056022407191810dee082c7e58d55022a0e8470e8ea1039e47346c8809100c602b431980fb10ce1e747f88cb50dc6046c73881f71962375c0d182e702da0bd450743a1805647341d085f11b2d0e86027802b0112038c8c08fcb1aaa0e842f88e2287430e842f88ea48743013c01591cd0dee022407191811f9615a405680fb074217c46ed816d1dfd0e860e78091023623dc7f8846d185d0bee221804507ba0e343a6944b075502b601580ad009e0224071918100d203741058fcb0b4218cc08a80e501c208641d085b301b216fc0ab82fb235e10dc0ad85650ce60a54792858d1e510e86027802b0112038c8c08fcb0b6600ac056804f0112038c8c0806901ba082c319811501ca03842df815705f60be471182a11c150bee0e58d4082af082c027802b0112038c8c086330dee0bec17482f5074205ca06cc0e501c2037416881cb24861594843836d02b502b680c804f0056022407191811f9615d408a80ad052a036406a84d302ba1b2c3a983c723da0f942b48f1a815b0a5413680d9052602b417d82ef1dd902b6027802b0112038c8c086f701ba082c3198575022a03ec8e68e2f1a8638441f282e905ea51040b9928d07420e2c1cd8e2902ae02b48858e189aab013c015808901c646041058633022a039407080dd00d20bec17c81cb0b6635060ad85652485283e50794409a73077426a94bf21d134ce6c88f1d08823c420edc1cf03b63a5a671c091012e355265ac0931ffd0e8604f861307424a3263cc61318bb140c242936e985f3c542218d96968b3a7c2218d72867f0cfc7e04a0f81363d040e58750941718043128bcd139b30bc5c846f982fa4cf22cbc477078d164e79290bd1e3516362678551168a316c5c786f318b90f16233843f093240c4055424f8c42093c26e8a8e85570e341d6402b855600ac2b543ad80ce11dc80342f189762ef2155c20b0b6a0aa20adc15b0a8908de26380490759075e33b85e68397184c0bfc4c302fd060628e868682ff130401a41579a7231e469d84431c4902b635086a7200a1db41e184990aae37ba015c069009e082c6df80ad03023f8c07191810c6605fc5bd804f082600ac0568fe301c646042f9815683030b548dc40ad841602b4154415b8a9a19dc33640ad8826101c105804f00d208dc7e583b1076a35c411280ad020309f42e240ad841601a42098dbf2372) (ReplayFast.packedGroup 6 0x3f470a4e0d81fa3d5a705c10d1c19338e0868e0a8f8b04143e2406983c601a212ec51704b926c633b89b08e5f024c67146f58c921bd2196c72f0b8102ee19680ba8fa7019c3e94e1788ee513270ac04521b138460ec93d890af00ec42b4249813a0922517c1d3145d383e085942280e7074c0394e0d88d2432a705c1d32859381632491b495af285c8e54197a87a065a460d2f511810f7677a8efd07ba3c1250bd1f915ae13ac5734a11942e139c5084c3d92f213744bd453b8c1a14ea37fc6ff09c613a461e42f185e22eea701c4bb0a561bd24e9c5a30b56274a700c67f1fa5292652484e7256937ce273929c9be305e40928176832b06546f8850f0c224e0a6f8c1950a21354e495857b1a9350746a48d531c6d35c66b882828cb7187432d4def89c62a126f5c5152209378e310861f168d37867c990c10cd537761d9856a9bb717042e285e10871375e8c582829ba7184c3f685bf21661592140c3b51a4e0a0429b4dc5a23e3f1411284c51eed36d63188305252a46526d3c3470709051602a8059039104de0b08145026d31de28e867f1f3d167638e90fe805b00b42e043018b560c042d18a8b09ba2a52180c30112a613746da43019b7e31dc8d583b12332017445685a10b3a23dc3198d89060246ea2ced19918ee35046df91ab0762017445692710c661684112820b0052369c2ce91ef080643bc21c85030ac931de2d48c769b6f038c07b84ae9b6b16ac4aa4d418b56057e0af8d409b5318d49214da78c66082c014848b0b3930862738c209b4b36fc2d0884b0ad50dae11c9141237d058e0b1836b060536465c084e1170936360a291ba9b13101c015859c9aeb01e45e484dd177d285e50b8a129ae7078c8d24d71a5420a1a4d8c63106e6150433749a79362269a6b7c139240126c626e89b09adb14543294d5fa31646041414d5b82e605dc026927c9aaf05cc0bb81470111355607093109a8f05c417581789a832a142708a889a730dc407c4cd586d20dac07c4cbd860a0c241b490dc996f0e5c96d49ed93da14ac4f74c7794e6137453849b592d613744b649ab936a13744d54c2f83d603e25fcd195091a45b2076c30f01d92d5e25d917292ef19dc4bb849f0acd109e1ac842696a71724a1b4b4d87220eb25a2c6770a3a158c4bb849e95ff4df41864235846a4e5209bc18f026d24d61b2893495df19147e1436386c603e254cc127029529d625c91972045283e28d856694173f34293852b17f1273605e851f03890e2633f8388933717742ef80f892ef15042b041ad835a13f249ec36527a524d61878d68901f0b0453941d786e2075a401c4331a491aa61a588028b3f4df40e1453b8c22167a078c0f10c624a8c8ca86a90a82066a078c53b01e1158e28e880e803b00742b14923803a48520e5c01d039505fe00e817e924300747d948f7803a45e247ac01d19a9238e00e8e148177007405d4249803a0922468c01d1ff100de00e803684eb007413a48cb803a4f420cbc01d032d231600e92fc9183007498548b9803a3ff245ac01d26ed0d6e00e835a916300749a448ad803a46ba452c01d1531227e00e92f0909700748dc4843803a248a41fc01d219903e600e80f8893f007424f4035803a00d241dc93d027a259a414c34304c24ae2407c6770acd203687c850e900b147c059938482a70d2428f8152900702f414447f9814206fa3fbd2f71eba34923f9c17d014a06ba3f6c60d26de317486a47a7868e0e223a5c5e1254d031606291b700aa15c2036c64500da1d2c322806d0f4e30449de899a8f4f191403686fe8e9730349578bf48dff2ffc26e8bf4865712342a5406d80da037c37f86290cea18fc189899683f300747e88dbf03f20cac10346ff80da037c921432b843e0ee4134832b0395163600e817f27aa00d206fc51501bd0e0e59084dd163d0df62ed9130847b14ec47a41f98a2e194a036c64700da2e9c1608a7480db01b40b3c67923f9052660084e117ed03c6974860d0a2a24d2077c5db238d03b61b28d7481bf14ec9a5406d8c9225dc324946900da039c5b8406d8c922da432484dd16d501ae3238f4880d30ccc0ce405f8c660f62014c23526a9009e91d8166803b00747da805e804b19fc1c1401d90760074468874b003b007402f802511961e9a012c8ad003b017c012801d061e009c01482b90fe500a67c4805e803b017c33f801d068e194c9278025004f14743f6401d80da01a400e8027044a244a012c06b0052017c18780ef003a00940d1814900be03b406f806d00d23e248e494270a3603040fc801081df01ac02f830f004a00a407682191f12509c28d92a30ff21fdc40288030c921724248406b80be01b4035924f01de08648fa830306b220343fc880f0b561bcc3fb40ef834601a4036823f0b42493c02f806b23ea0c0c1ac880d0ff21fdc40791c91f7100a603680691052244c036806901de037c414801d034602fc02f867f0a9e0f6c03580270052194c89c884306fa09ac37f8de301e2017c1bb806b00d232dc63b810520f207f4002892081e3017c18787f2805303bc02f80f101da00a401280270a2a509c28d8439254648ca0ffc6471a2d07e665e8da9047a089a064c1ff019207e202fc58d0582017a41cc11f00dd18f623483c080df13cc0c1405f8c7a017c03788390b72212a037c63d1096467c03780690832)) (q (ReplayFast.packedGroup 6 0xa7a10bd0b318ba16fa0afc21701e235d4160815e85db16fc62e8672842f15c46df856d1c5e0edc1d8840f115a085c17686310cee037c6e942178c6a38bc0788217062e36fc2b883b7076222b417686311362009c18342ed8602427410bcdbf0ae238bc1db83b1115a03c42b6840f10e6031408b82ed069a0bbc10b863106e6390433b8f930c261fb42df42178ae2085c6e080f71f7d085e6df8571076e0ec445685150c1a085c0e542ef818a38bc439856d0ae2103c08b8dbf19d60bb42b883a5060231c41778b990c6e1eec3018d170e32179c5568f7d1462137409e89da85df38bc2b8856d05da0314439840f022e0c046578217805e4d1c6df8571076e0ec4456856d081e21cc83c81710aca3bac1778539063a085a657cc711b7e0e9442586370f76180c09c91ba93b7492c4ed46038ee21c6430a83690f424954324860309922e2a1b4c5e722ae2ab2176ce2f10e615c46df83b7076222b431a8caf06da0da4016918b1e5205846f8817105da2dea657c0c51c5e21cc2b68571081e045c6df8caf19d726c433b8f9323c132be2b88e2f076e15b46df83b1115a21cc6578d1d04d208ca657c3b71b7e0ec4456884b195e0ce432786511db532be92291ba9337381c7d88cea90e715c4209856c8bbb2dec9a34227844e359465792ef1a910996439904d060503c62b8863501e236c4132856d0826057c1ab830f02ee4fc448942658ae215b497993091f3616ec18793d313360d6413285dc9b6303c42b8856d0c6a490c1ab830f20f1266e84b83470ae236fc14591510b7e4f5c4cd42658ada09949e98db11f3a051c7544db18ada09942b8837f02f23e740288ea884cb18cc16883592546477430985890a1216fa078c67f01e21e9c078863518ee15c46df856d1faa099484785b522b617746d8805102f23f5a847c67f0c6a269e76d85ba84cb03c4328838881e315c42b6830f211e47a420780f11ad226ac4d392590a461592078c56d0ae2423c84d83b123d231dc851863101e209946ed50a3861e0c0484ec6151356257c32291a3204d426e33f85151db5423e1878d209fab19fc2134d698cfe0d946d345df86ca35a22eec5bb26123f542ee85df23c648ca527d255149d3fe67fc85928f471f0434687bb0ebe1e8a6f7cdef14e1421e92a86fe9d9f04f47675079882605e46f891fe847b17942ed862f1a4a08f48f150638b9236ba556c5c90b962ab2824c64914bd40c68c984eb26052036219921f0a2e08bc691848d01ea203280cc433243e087c12f803502fe447489a813322dd1c4e14983790e2536c67cd9309077605fc6d850078ca20a2a378c0570de138be717856c95bb13a40364acf8b96172456e8ace9fff10cc90f8d231a16120422f47a38f461b247fac41f1fe93ff612f855c9ff3161c7ae85be9e17266c7854ff58b9e16fa7f5c64920513ca62b68d1d1e513f8e8c59318846708cc0164fdb8cfe35b27eac5c10b7e09ac07b91e29efb172c2e48aba82cb18c40b2432d84be0cb2074cf7d01d13f363f685c49f87176c2e04fb386e634e20b2c37302ca0c327d8ce07047633d27bec2c11ef93e7e5cd8b8909b22e427c9c5e30bc203e256dc3950759179e2e585c915b50d9e33c83670bcd3df615c8acc9edb09447abc41f0b893d265748af309b22bea132cf0f04ca4ccc8c24f418b6a3a92798d29b18613cb621985170a1e198490f4f2ba42e15c2794c84b0b753c964ab84e112a92a5e0af8aa1152e13645464f239446285426c8a1a9e43172c2e48ade9463172c2e48a3098f318bc0778c791a493c7e4588f6e9e3b4a942304f1b98aa13646334f199876310c58d8c489ceb0efc73a450d855a1432776cd0515f518363068eed0a190e8e1d1803498db317c62684d918d93c562e285bf0bc6457a788c631060e41343374dbb9bb60e642e24d519aa236ec0084f0f84d63e7407980f70bc6056c3394f0d833a078c0f2866e863b099407c403d807a0c721d1c17f0745143693f93970a193c2e2e0809d266a00d26ffc0f51bfd3bfe31a8f79057a4f6a776c2ad054a1702772c48d1a4536466c884dd09ce2e3a76dc40f0acd3abe0bf850c8e231c446834d0b81c603942f4468f8c8a1a3a1f3d46507fe0f9c68543a3886e0e8a1e5c39d0796348a756c5c5054e16fa755c67b0c7d37ae2c485c091f7191c3248b9691cf239c47d4dc384d600b26d8c4371bd5341e21885c49a0711fc2564cc39a0e10041fa83fb1a0524ae1fb8cae87c724ac65783e31aa2004466181a71b6137068f18d229a2311d42358d08998737041f18dc29983330411d8cc29a0f341c1fb83f11a21341e68383fd1e313a9e8b486b28af73dd48b185be8af33a9c67945778aee15e42bd8efe8aef3b042bb8eca9d5315c445a85c49d4f3b041f48ec49d4b3dd42c385be854f0a9c1354a0b94163f349548c0c9d4704140fe4ea1a17e458c9534e9fa6d60c223cbc7970c6d3a768c39153210e159274dcbdf16a62fb274bd38b221a408a72fc5cb1a2d391e04e8099050d390628a901c970347346794b3995d6137457a4add89c62b721c1c38309d2138c59c4b6996d2138c5c04e37a53e305a719d271076a36cc250853727ce1a2420b4e2f8c6a16ea716d1cd051537ce6f98b3909c22cea178d35305e138a642585709c4f0ae45644e23a4ca2612710c0b101f1386608692ea9c2b) (q (ReplayFast.packedGroup 6 0x2b4c798c2b914e522d60878bfd14e616ac8988b6b0b7e379c59088b504321bcc5ff94391e470b045d248b59642043c5fe88c90ae202bc1d283b9116a0e6490f8453118a2fac5fb813514ea04f44c992411405043e08792689d2f1cec390872d1d2d3b4e595902116e5374e9cf8b0c9a1b088c110803499eb18b418b429194223c8a121cf31183508ae1158d0d048633d2115c24d04823b4a101c10500f90066101823b00320a441154db18406006411d9452943b19cc8d545939ba6164a3e3ca1d08661f1c6d84cb38a2e20347ff4ae18fc6337a0cac3450a3210cc91681951eb62b8224dc5c509c6457a22ec3b50ae249c469185c50b7e039424d892d08ba01546594f6f9eea359c7e3845a9e5b19fc7a14f298432381222ac61908a93c9e23a93511d313a1e02a917f1eb5257e3dd87b90f0e3cec4af42a98b0e458a119d18b04660aa223ac467087a1f52198c3311211092e360874909aa11d41254e07807e01dca2381051d0d37d698a8f76889b1134329495b85720b044ad4ccb9bea48dc11d8fb109a6332a6face07048e09046fa4de1a1d637824c3c987135d3c469428fab0a823e4a51ace27146a0af45334e278582389a77fd2a508713bae08a85668d8f0f5c1ea80e50d8d3aae3168eaa9dcb12042f44edb9d8211d4763494f86021f321e5d12d050d0e8e1e583a29297252c15e894e9d9f4dac8a08faa9d534e4401a82230ad93a962dc91b09d3b08842b84e9b8a2e4a1a607ce9b181d1f7e31187de9d37136c6264e41874a38da0afc5a502bd38de10c85709b6315c42198f148d131a246d84e2f8b962ad26fbc5030a890f9e1f38f26996b125c65a4def8b721a926f5c6170c322c7a6ebc62d005e0aa47fb4cb58b4a32d26e9cf451bd505ae11c931502d5371e1d983b91159370613e84609b6b10dc5678a0c9b6350ec0bc4d8d827a2a326c4cae9027a277a6bac4d909ca29ca2efc3470bbd359632290489a93173c90f4bf9805e0b4c788459f8616167a2ccc17d16a112765fc85452329117e072842d093a117a286d2b325620c0c6fb850d0b3134e6312852b0d1d34c621887c69a3b0d2405c4ceb85a2202a65ac6451a6132be31385d10a521a3a5b4c63116d1308689a8433159d30766108e369827138451a4bb99bde13742748a728f5310cc3d4849b1a452e6612f8a0c971b3d3c22e442b8a364e8c21580f896d30db48ee4b39813a470a57fc25f0d512b867b785bf0b8a02cc4914acf9dca16fa52fc43100690cae50e83450655287628f83450ca606447964a0d8a324dcc2c644a389463ef2496c42d090251ea1e5c3cd079502e60a380b88657147c219921f245a065419546eda0461bb449649db917209a446049ab82fe05ec9ee49a78e7a41a24afd4291fea46f2485c433045d23d63dd87c30e321c9439d8e968cd719dc33548738cee25dc071866b936218c47c9866b23c214fc69c47ed8c8a1a12378c1150959059616a81648ce7104c6c4460386ca36d22c6c0f10b1914e60ea8cb489c703dc9ac442785a623d205dc09b01750f161308e3b240d0e6e2e68e04863b176c41a42df861e109a0afc5d105bd03c604d809f0a1d02be057863501e247a42b8823d248503c618e80af02be47a4078826d06021bfc1c1935b204e1eec38c83692042408c7d1828f05824ce21b4cb6909ba371a19cc34b23f50c76057815f0ae247a431982d10de2439a176c34525710a7e2e48ae082bf02bc8f4856d0c660c04752815f0bb64e9c168836d05da23720afcacf210d02be2b8831d076e0ec431a80af02be0a7c1a5856d1b7e104c4568dd72432212c6c68356853f02bc078829e863b02bc6d443079f22248a177c2d115fe0ce2108c103078902be0af86350ada02bc2dd85710ada103c2b140af8c6a057c05780f10602084477f855d04a23de461e89ab1f4626d2108c63502be02bc07890cf1ef20af44af40af8ae215b40af851d0c6a02bc33b89a6815f03c431a815f060215c463886370f761c646df856d0c2a02bc843841307620edc6c6803504223ff43d092550c92181459c8b0b25c6297a108c5711b7e0b4410840af81e2057c180857118e218dc3dd87710e3236fc2b680af063a3ff417780af074a0c1c1c181390b92408c8ab8b74863b03c431a83010ae231c431b87b91e761eec38c856d0bce2ab47be85bb09ba103c18e8a310aca492c2918fbb167102be1d28345219e0da409c92012212461c0578e9c860f3e6c1a5851d2212070c05b9151077616fc691839b01ea12348e842119e52084411942ef8826363442542178c42187c485415f8a72057c1838dd50602085c17786470c92364406f8b82842f14e40af83070602185430184e10c42138c31b87bd042e18362e48c16842f15c46df856d0c62037c6dd8e9b04be0ec41db840f109622b415485650c2604c410b830c8c0717246094539860e057c18085711baa0e9426e853905de191c3248b8d01be364229cc5390f7618dc30f85c9184514e638c87710b922cbc9488a0c860f14e4638830101e218dc3dc8f3b0f76057c30a8dd5060e2e2c8318c1c860f0c1c92a4539860203c40af84dd1baa31c431b87b91e761eec38c8539143a2d2c9d78b928a731914177831d0b92308c5ad8b76863b17245d94307860e17245dc43078b922ec2177cd170c42187c5a38a191d9e30e214fcd75057a) (ReplayFast.packedGroup 6 0x1a7c34a8cf300c210647a985bd1d7641cc7068edb034e141c7264683822635dc08a8cf303da3b2c16288b1192e32643418e8912711a0e24785a10d0524e60898d77022a33cc349869f058a11e434a80611d0a03ec4a88df112723aec8398e0d1db6068c0d392311c9924e60f685bd1d9522c63da871584e216462de8eba88f33dd434c87150d261a7c348870103da3b2c08a8cf31d0a044c6bb80e10812129c74485bd1d760a3c706827121ca068c0d3825706ee24e472683191be20662162c11519e6044c6bb8ec308f23b04162840908063a249058ebe858b3b0c23c82c51d8111e6348874903da3b2c08a8cf300c2044c6bb80911d0a11bc98793f91c1e13342ba8ebd21663b1a162cec30d2e1ba4349869f03da3b2c08a8cf31d0a044c6bb82c508f2153c75182bd22164fec75f42c5a12a1b541628ebe88f307b476591630552054c2c8864114ee138453c42c58572442a0f6cd291d7e0a5408a8cf300c2044c6bb803901223a1407d83f7117a1a440f68ec708f2074c3ce41ed81f604540898d771d0a34a475f8cf300720fdc45e81ed0d2e1ba4349869f0d2a018407280e3058a39340d381cd1c2a383405480a703ea477c7618ebb087609b41bc847718ba457c75e8ec1065e0e744838f350ad50b16349869f0d2234a475f8295022a33cc03081131aee00e40488e8501f60b14707879d1d7a073c6fd812d015611047618507222606840d18e0d06663aea055c0ab015209c40d191671d750b1607080e301ba11dc2398ec11d86474c28388b11f2107b634c87150d261a7c34a829519e601844898eb1197616047ef82771b9611040d181a7058a3b0c72681ed024e477c91884791d8d34a614a811519e601840898d770072024474280fb27f63b0423b83ed117a1a4434986991c1e1e7434f87151d7a074c0e681cf1d8e39346fd8d071d623f7c13b81ed12260b12683c12d01ba0bdc17f82751eee141498a4cb98dc6041c2ab82c103f92b3e219921f159e348c28784811972194a636cfc5223e1312381cc690ad90c363189285061a1c0c826420b8b66082a634c4330935317e0e3825124f51c0e316870297333a749c885b9261116361a5828b050602dc5cc43b9a52e081c10f826907721632626c17f118930ce103821f04be45141dc817e841718b493592710772371c30981cb04163f92617c62b0c7520ee41d899095ff1374274815282b7210c491815a939b0d2c22389cd024e30bc92d8dbf1a1a2bfc01a4c2f876634c2607c6310c251eb686787ac97b74ebc38b8fa70e46448c7b6912a973b0b945acce4109212a960c883a08b87416c2a485c28ddb186432485c912e2192c39186ec804b00945ed82c115490c86293817d06410b9630b82e48ddb1c8437640bb868e202c1308d0701760cea512c34704c244c41178e3b249227066858d7086b3149c9318ff50d1d0096012867f18d900964e08025061e34a2012ca25186617240128b9d06b22d62512c025173a2d6462f8a25076a303a512ca250ae2081c10c8c69204205f425d87171f5e3e9c60cc2511eae13f21acca250c920b24a318c4c804b009418789c0804b0d041ac802518d92ffe08290a097fb2fb4591813d14092fde2668bf697f73c148ae8f010422360a5fbc3df20a21d3c3c084ee92c7141c4b142af8d4611c404b80ff22220abc0fa4beb88fe30ba4b7c4d912dd2f8604a90d2974b3ccc66e4b6b8dca1b3c08f8183164313cc2a14ad3834e360a53acd89156929ce0a28224870b0e141ac93d2870b0e141a08fb50ca619fc1ab438586820d6432683849407499c0574993a27e3222464c3490cf23d2a463c62b25c922e61a2836d2572231c13488b8918f0ee42b848b9a4ce22e245ac64b2576345a407c4dd02a51eb692d834312160984898822f1a0e230444f945922763bec79c88c48bbf13640a94589a406337a0a9cb21101e2e940a9830f1325054e539880f174a054c2ef82b915a50f1686783c482a716245ff9317101e2e9430c8bfb0ba21eb445a815315a6172c463867d069247ec505868e918f203c5d283491831054e45a87ad27d6203c5d288b50cfa1eb419c858917f62ffc30c8a0b240a1f6c0a98be10b9236bc8678b6a916b1eb45ff880f174a16245fd8bfd24b2148c45a8ad30b764e442b5856d26ca01745068a0a916b16245fd85a304391eb65f58a0317fe04f453982b915a61eb45fe880f1f6a2e923d6c58917f6169c4078ba51f720d745b542ef85a23f8c17745f5869e33aa2c4c633116a23245908a750b4216242d982a914e62ff415c8ad30bea17245f0925b0bb62ffc8138f3f0f760d3c38c8ceb16d6408410c85711b8e0ecc1868305243240f401a45f5916a29d42d085b317fa17d43d687bd204e176c5ff48c38c3236ba2fac8b50b9e29d42d08a730b662ff459082b915a63c8c15485890c6615d446388c30bea0b0415982c3174a0d1c5fb8bff1e7e1f740ef846b0d6240241c3900506aa0f1c81082191c5a3ec25fbca7305722b4c1608bf69e471c843e1902705822ffc5fbcba5068e0d9433c838494eb22d42ed8b210c6623245ff8f3115a615b49c8856b14e6086411183a51e462f846ee8dc71d522fac0e58bf714ea2dac4628135227529d653a8139027a111c5014f2388763eec5fe801b1e453eee31983010de62dac16890e69ef30c0492a48b5916a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3af417b8dfa808704446bb801d0c1e184406e804300823ac46e58129202d00de742801d0c1e02ac76280e501c201c4030812f1bf6073c0bb85570a0a3b041cb8f85080a19040fd86910d2e1a6c374876d247217cc76186631aee00dc2298e89041e02bc4ac466383561eda2f9c0ab1d8a03ec04b84670e1a1e72282c4d30f8900de00e868301ca00dc8f28129026613cc6e582d3a2023932097c071003a04bc8268179003a04bc16982f71d7a3a140558ec523aa3b0c04b84670a0a068c8ff450583a202ac76285052171161600e80e301ba09b413b82711d623aec107805d113e09aa162c4f3058908c600e860f0c22038c136827104610b1674c8ec284630bec75d41fb99e61a0c7448202807b155c83788bc803b02ac76286fd01563b146788ec108d20b146bb89a71d7e015c0fd8cf31d0a00f43418231117a080c00190950a0a007475e450580c207447078cb8846302ac76282c51aee269c75f80571d0a155c01e80fb0d2e1ba42f98ec9003a1f4475e401d81ca038406e8669271a08c484f85150ace1614327867f0cc6141400e4cf1934e3afc0558ec501ca0e5c64ccf85181f101405649a783f633cc1628d771d0a02ac7628557007a1a0c1d281ed1c0e1a6c3b685f108ea3b2c761839d1eea43042c3841c88f3119c76142c59d0a07ec6798039007a1a0c0558ec50aae22f434986970d361a7c374876d1f0e393423c8ebf058a10ec21f8c0e858b1a0c0558ec501f6038442f80a90932372c23382c488f307ec67980390d0622f434d876d0d261a7c0558ec50aae00f40708443215e11d442f84788f6f24e46e5430b9d8613cc23389a71d3107ee0558ec503f63b042f885f31d963b2420682a883f704446bb80911d0a00f40558ec501f6326475f830b087610fc76183992812258c2798e4d034e07340fd90430306372c08c811f1bf605a482641fb88d2019c2ab86d30d9a036c37182b503f50c2e0558ec508d23a140888d77007a1a0c0708e0b0ed21d9c80287570d3e217c6e587b700120f042698dfb02d20c2a3dbc1111aee3a1442f8dcb01f6038405487b7034633760d384f319771d447264c999d0a04446bb80ab1d8a03ec22180451c161da43b390050e861a7c9e1890d015237ec6e581a31d65325e7268c0fa8163b0a3dbc0fb01c2217c054908d08f107b6742811119e602ac7628ec108d2019c34180fb007e441c03b85750d221a5439e85f11d9642cc75e81d11e5e42046078eba807b02ac7628ec70aa200f2056c5f31d9100f676380ad1d8200f46bb8e850f6e024403380ab1d8a11ac34180fb03a6325c03986ab0eca400c24c843f08863b0c75f85f303da3b2264bc7b701563b14235868305260a3c75e8ebb192e1da43b390050eae16f47618391087e4c3c3f5842309aa39342798dfb0666068264bc68301563b1407d8499087e303e2de8ec28f6f1edc765482389e6478a3dbc0ab0b2317c4762403d815a3b04763859100791bf62f88eca807b3b0c0888cf301563b1476383c9007a3afa1e4c4750ece1d5c840403d9d860e4474281d300ce02ac762846b0d0603ec01e8ebb0dfa41ca01ecec31d0a04440558ec5079200f413e856923dd00f66798913007a3ac21e4c1d300ce03ec348869707921ba43c9c2b503f9164674281d300ce02ac762846b01f61e4c34a90730be216423c9ce8503a6019c0558ec508d603ec41185f11d9616f475d90730f6e40143c947b79d0a04446798683001222f23c9c68301563b142f88ecb08d603ec24c843b1d0a074c0888cf301ca1edc2ba85bd1a163aec32a90df0f2614d4279936f181d208e742811119e602ac762868301f6325c45840ad9d8e208c0568ec3192f0a5414785918b223b2a492c1a71c9902b60558ec508d61c343b487670d2a1d5c34f868301563b141498295051e3af47658ebb124a35dc64c8ebf0daa325c0568cf299333a6485784f309ea068c0348e4c992f425483849258d060444679892521323b22492cecb01563b1436a90811d7d1c3634180ab1d8a03ec24c843d1d7e0a54386482381563b14763800d1aee044467989250be217cc4118ecb1d923b0c36a84751d7d24966798e8501563b1434180fb116301843b487650d2a01cc0018076904702ac76285f10be63b2c8058ec8801b0034742470d8be63b2c36a8ec8801b02440558ec51d8e11ac386873d00e600344118ec3087e1092411c06119e602ac7ba93e7081a15947648f6b06022492386c68301563b1407d86910eca1264221843f1d7e3b0c7ba840727ee33ca341c0ab1d8a03941ed83f107ca3afc3d88ec088f3372c162c9391d8508160d58fdd277507b62de8ebb0ad2233c75840ab81f6044c08a8d7719e600e40f68ecb0156035403b40ab83da3b2c08a8cf3015603561fb840107da3afc76486d51d8102ae349869f0d221c040f68ecb022a33cc0898d7700723a1407d82c501aa074c0e881cd039e3b1c75e8e4d1bf6337487f949f025a444c18c8ebb01563b0c10284411d62341c75f42c58d2e1ba4349869f0d221b3408a8cf31d0a044c6bb80fb01c60b146e581ab197644440fa8e0d1d6209b41bc8ebb22be083475e831910461c3472642c58d261a7c348874903da3b2c08a8cf3022635dc74280fb01c20b1423c8ec10d0622c42078ebf20a23b1c49c8e0d0b2124e60d181a71c9a049c67848b18d26) (ReplayFast.packedGroup 6 0x40cd8ec70aa211ac742800d1bf60214679944713661a6c0d1876d04621f52006c1d3021a11ac2a884cf001a393408f92c520661b2c0d1876d04621262006c00d046212643b486c502b900360d181b3001a35da0cdce85074a3b1407580010aae066c6fd81e9010a33cc20b841d288e3e3424486910d2e13cc2a5873d0dd23c9c7b186631d86239c726839d27ce140c7c38f7b1aee014c456419b9d8a155c08680eb07b61b5411883031c9a049c0f292310616066a181c6ef1d8a155c7c38d77021a1b5411880eb0d0633cc0aa83db214e1da424c846d1d963ccc18146ef9d8a03ac3418cf30dce40149e18ec1081a02b236ac1cf1d8a068c85586e70dca1b1434f90af1aee06cc7f38e4c8d07073c0aa8ec50aae043407583db00e200fc01e81770582255a331c48907e60794a588ec28b233e04768424f821a155412586e319c108c6000843b08861cc46bb40eba48603ac75f80011ec608c44cb85911d8a093c2a184f319e6511c348873d1d323b0c24291c10a9508c61188ec689a3093c67942319ec618d474280eb1d7e00042a98bf71d823dd4761838f08e208c4679803f07ee041403b8a0b0d2213cc39e8f6708463b1421d90a88463265c0758ebf02d23d3c6fd8ec5099e0fc40a940eb8002016c0758ec109a23b1c266823089a3490c7b1899701d63b041d281390a46164476283e502a614d426984d1099633cc6fd810903d23a142a58557090a12345f788cd181a3b0c76584c907221dbc79d85d10bae1c6c0e883ac8b233d8c87981e91ab5162e9228e4c8803115c2258d77041e3b0a1eacfe9261d08c60a983ed046103ae07591ff1f8e2dec315924281d7016c1cb83bb0a3e03ac02d839707762734200911f072e2dec2b6858b07a9100602d83970776000401a8089080215b436a8ecb04023ac421d89130dde35dc22b8590880300042b48ec909fe33cc2008e890be729c46ba8a76829f016c09385f31aae053a2f9c05b029613fc0bb4475899e42d47634335a88e1a6c3b684750669161600083f107fa3afc679805b011114d6269853502d237ea29ac4cd09a63b1c8278dfa86ff155c74243359eea3b0a197c40b19e50b16000826b88f612ba118c08919e508460b48f54841f0fb40f641fba3ae39320f6d07f20ed0376269815281574fec760408d8bda3b2a00ec44319d1001e21f8498800302346bb811119e601840008ec71d0a074c0558ec50aaa001c235801d0d0603ec07081ed1d760374136827d1226080c38986910d2e3af4374833103fa393415a901083db01840e9855508d6437c83986e90d2a07f4160820281bb02346bb811119e601840008ec71d0a074c0558ec50aaa11ac00e860f0c2203ec071821504d60bec1978e4d1d7a024c7ec408d80023b1c74281d301563b142aa846b0d0603ec04684990ed61ba40fb80dd1b963a1400380e10346069c65d408d81563b14221808d1d7d03760558ec500023b1c742855508d61a0c07d80410356003475f808d268602a2046c00701563b14072843b087e478c761400789e6001c0468e4d01ba35dc097c1a71d09037600e84f3011a393400381a31d0a06946e5812928e5023600381a3003a038409982d10331001e74280ab1d8a0004763846b003a03ec2aa81d3000e3af417b8dfb011a14cc39a86eb03ed023600084cf1d8d00362219343215d001e0008ec703a602ac7628555000e35dc07d81f700023b1c0e980ab1d8a1554048846b0d0603ec37186eb0f1e1db429a84990cae10fc7658ec30b7a0a64006879d006f019c760400781563b140008ec7003a03ec0888cf31d0a01842aa800705ee3af41bf83790526338c371808d0aca22ba003c0ab1d8a00047638e850aaa0444679868301f603946fd8ce10dce1b8c34a824b1c0e07ec76085f11d7e43842c38eca8003007434180ab01f63a1406e80011d7e001c6798e07007e1a4434b86cd0dd2083c7268037025e249a01bc1ed1aee3a141078e4d034a372c00e8129006e51ca107c0011d7e1a0c055800719e6381c348873d006e007476280e10266066c91882c483db000475f86830156001c6798e070d221cf401b8e85003a3b1407081a70cc639347618133033613cc74c4007806e3a1400e81111aee001c0d381ab1c9a372c0998043809a0542003c0011d7e02ac76281111aee00dc00e8e8501ba42bc34e86cd0be23b2c00382f7257a4e346fd88391c99001e01b801d0c1e1a0c003808304c900de0008ebf003a3a1406e80ab1d8a03ec0d18037008639340d180011d7e007474280dd0d0602ac07d8cf31c0e00fc3488697124e1b34374812f83ee153c1bc8f911d7a13cc17b8183023e37ea021c1a300023afc00e8e8501ba183c308868301563b1407d80e3008633cc0308e0721b61a546bb81ed016202cc17d91d31d763b0c23390728087068c0008ebf003a3a1406e80ab1d8a03ec01bc1111aee42bc35186e90be23b2c5d290831d79001e7428ebd06fe41b2000c03719e604446bb801d1d0a037434180ab1d8a03ec07085570086068c0d386631c9a3b0c118946f08ce084418c83350002001c6768eba808700dc67981111aee007474280dd01563b1485586eb0eda04bc021839707323b04761843f1c1504be0558ec51d0a007406e90ab0dca1a7c2ab803719e604446bb80fb21f602a42c2843f07323b0a06ec1d1039e)) (q (ReplayFast.packedGroup 6 0x1b8c0e78063000202442698159000a02a421d93ad07323b0c256846f09021e740a5c2951d9503ae207800101d637ec0a5819b047f3934003854f07ee41dc34b86e9036b3e1c742414b81d637ec09281a3000207840da8e8502963b041ef823f088611047628ec311a2021467989b31d8e141c7e0824584ce4b2a11fc045000210040cdc08519e5052e742809b01d637ec02281a3000e153c000814b087602a435186e903ee074c0e88ec71d7a122485d82f705fe33540a3932121d63dc4462414b9d0a01140d180070a9e052c054869d0d461cf437481f701ae074c76391d3210a3b0a0a5c44308823b1411f8ec281d701140d180070a9e03ac26984cf1d823b1c0a58e8519c21b9434f80a9087611048e98ec2829701140d180070a9e066c21d80a902961a8a0cdce4d000e01140d1819b28ce02a20cdc1551a56147422184411d8a3b0c1ce8f5d27ce037c399850c81d7001c02281a303361d3c35180eb215e02a47608ec5087611047618f5d09e608fc72681d5048908fe23e81a30002474c7638e8513660cbc256419b8346001c2a7814b8dd2338474240eb871a0f7c022854f07824c3c06b84771d863b2c742871521f5001e00080eb07b6001c0a58ebf033608fc0d182c50876113c6bb8045080233cc20a840b010a3b247608dfb071a134c21280a90d421a7480286c5049622cc8eb8ec71d9639340da8dfd0cc21132212c007058a066c2278d77081f03fc7424401a0ee03f486b42c5800e0b140cd43d99d122a5a1eacdf3262508fe0cd8007000208fc2278730847f08fc67980eb000e10540a5856a86af1b8c135c2b103f908fe0758d77000e066c23d823f01d60f6c003819b08f60004257843b0f6a09b4833423f87b635dc83b86930d3e000475884af087616020cdc14b1d7e00040cd808519e600fc07583db047e0d5c6bb800103360214679814b1d7e3b0c1c786910d2e1cf4374826b03d207847638e851c9a483c3f581a308761cc2135c69106ae35dc0cd837f04d636fc0008007033602140a580eb083211f407c828d06ae35dc22c8cf300c23b0c75f81a3037606cc74286531c9a04144d981cd22423b1c6f68eca86ff0494a3943578002066c042814b01d633cc75f8ec3071e0f6c07e8441242109ae000819b010a33cc0a58ebf1d860e3c00380eb07b61024760846f04d635dc83b844103da1a44266873d1d8e108c23f81e921e909ae76180eb000e1024760846f02963afc000819b010a33cc01f8061012e0f6c04c826b034606cc7428e4d020a22f44d981cd0d223b1c3ce847f03d20c2e14680f884d7014c830819b9d86052c75f800701d60f6c6fd819b081210547608cf309a600fc98787530d3608fe45e8e8483373b0c0a58ebf01d60f6c0cd8053009a01646bb8cf3047e482a0cdcdfb000e03ac0cd84cf09a63b1c760847f081609ac0bb854706ae3dac1ec426b99e63b0c0a58ebf000e068c70a8d7708b206cc0bb83571f1e4b9c320419b9bf63b0c0cd80eb07b6001c2058ec1261e1d3c7bf94771d09066e6fd8ec302963afc07583db19e600fc0cd807b0d221b048eb858a80f733cc744807a8337052c75f803f01d60f6c0d18e151aee06cc7428e4d101222f20a5c00701d60f6c208840319e63b040a58dfb09a6066c76181ed261e35dc3a7901f1efe06cc0fd419b99e63b046fd84d308020b120a5c0070002052c225826a8297000407580071d0a100c760841119e60f6c761814b03c20c2c0d181b3033635dc763907708fe1a442a2873d09e641d4846430b83c2407c87f8d7703da13347638b6921e5052e0758007081e3a14092805b1c9a0c2c80f814b1aee069c35282908617000407580071b7e3a142018ec11d86104467983db0346066c763847f03d203e42a2854b06e2146476a8510833713341ea920e800f3b141bf8006801b10fc6bb4007801a3afc76280eb000e057620980ac807b1d2436083c1002e0562003cec51d0a043401e8ec7001a3afc02d80eb07b633cc0cd83031aee057483b81dd02ee1a6c0f4876d12723b0c23380068607043400087310876114c761846709321da43b386950eae22f4127c0090849066e6798ec51d0a043401e8ec7001a3afc07583db034607746bb81b31c9a073485586e90d2e5054758819b1bf605dc2828b6b1d824cec1cb90c083bb043401c90770d261a5c34f86e9015244a47c3843b192d066e0d18cf3007a3b1c0068ebf1d8a03ac1ed81b31c9a073485586e70dca1a5436788bd000a060c2798f8d0ad2106a01ec00d1d7e3b140758001007a068c0cd8dfb010a33cc74281d3217207742668ec1080a3a220eec55107b6074c90790b90dce1ba43bf91f309de3b042d5830a833700f40d18ec5001a3afc07583db03ba133c1278cf303361b040ac8e85000a246a127c03d03463b140068ebf01d60f6c2038ec1049e3a1201ec03d1d09066e26783db0606066c760830b880a3b220cdc1090aa21a443bd819b00f90c0e08481dd1f06092c876403d9d8a15440068ebf01d600f46fd84cf135e37ec267855107b605dc20384131d823b241258a930ef6066e2d584ee82bb2a644928942807b074c762810d08d615440068ebf01d60f6c000808519e601840ae84990876446c6bb8091007241dc01e8691056a01ca0aec1d3021a1da43b588b10d2a1ba403e82b11d45003676280eb07b6) (ReplayFast.packedGroup 6 0x214760800d1d7e0f6c1f883f500a5010e0068ebf0002010c1ed83f709a1010e0aa800501ba39340a8804319e50546742800d1d7e0014003854f00e2021c0bb86970dd23e1c8448d76825f001483b811fa8e635da06ec0dd02aa02147608005000e00042b2811f02ee053208fc04d27c9037604d815500c60214760800d1d7e0014000848903ca48c43a880f91d8613cc1468097029a3a140bb81cf009a02242058ec508ce043499b4087807e22f2042c005010a35dc043837f1bf5021e06e8005000e146c0068ebf07be134c0a984a11d8a116c2c88e4d024e48c42b2408581ba003475f83df000e021476284a1010e0374003800d0142146c08f846081bb003475f83df000a00043988d7701ba3b0c220812f1bf63acc6798e1520ee083c34884cd0e7a3b1c8468e8503d23372097c0dd1d8611bc00080050e6235dc0068ebf08820f7c26990c903da344c3a78cf309e63dfc80091d71c9a049c3a88163033d037600080050e6235dc1de80070a9e047c6fd84d301ba3b6c742812f288a3932097d1711f0d047e0068ebf07be00147598cf320ee1a443a490511d8e444c11f40dd800a003475f83df000e153c26990c90e9e3dfc3c091d709de393405781271fdd02160068ebf07be0014003854f000211a41188103007212646798769010a40149e18dfa810f03746fd400d801a3b140438ec11eb233cc1f6800d1d8a3d646798005203e35dc0438ec100b641dc34886c102a204940938dfb1b2a3932006c0871d820014000846907ca00343b487650d2a047c761812f1aee41dc67980851bf63a1426981cf007904be2298730801b021c760800d07ca11a424780070a9e07746798109025e056424c8d771d8610ec83b93ad0d2e106c37487810ad202bc27784cd1d8e258c0da41dd810e3b041f28469000e153c00080851bf63a142698013039e043401e86e303ab0ad4658400d87ca11a4002800107323b0c08f876902b233cc27f83af1d0a446c0068e0a82b3001c2a78109025e003424c411f87ca0014003854f200a1a54987853519e641dc74283031aed021e02d8001072e047c6798407010e05a46fd847502b23b142c2815282b3047c67983971ea1047e08f93fb1d89047e0ac8d77023e0e5c0dd843f1d86120c64c41bb87fa41dc34d876d0d2e1ba407e8005000e153c24c846b08ce3b1c7619231036b06d47264159800a0004398901f08a610ec7628ec308ce0564679810907fa04bc3b487670d2a1d5c127807682b3016c00084070111047e1cb8005000e153c0008119024a049c6fd8e4d03aa047c6bb8731203e3b1403e847502b21b2c3b6812f09fe33ca097c005203e3b140008731000e153c08483fd01d501f61ed8407080a33cc764810901d61da434a922b00f9047e0928dfb024e39341cb811f080e10142018cf31d923b14097824a823f04946fd81271c9a075408c80070a9e11d40ac86c50dce06d2029cec51d9211f479a4039800a001c2a78231288e417c3ea4005800e00146bb81bb00723afc0298ec51d0a06cc72681cd0a9e068c08681f70dce1a54a238cf30dd61db480286e307e215940ee811f1d8214d4768411f823e3d7424c843d1d85077601c8ebf00a63b140028d771d0a06cc72681cd000e153c0d1810d03ee1b9c34a944719e61b94367800109e6503c0fd411f88da119c765811f1d8506ee01c8ebf00a63b140028d771d0a06cc72681cd000e153c0d1810d03ee1b9c34a944719e61bac3b686e3087615947b083f1093211b4765811f9e6616f475e90d11d75014e01c8ebf000a35dc74281b31c9a073400381a30a9e014c679803f020a07dc373869507ee01da029c0051aee06cc72681bb00a6068c003800103ba11f4205808702d237ec256811f0a9e113c7618f5b1d8e13d426784711c21077676080391d7e00146bb8e85036639340e681bb0346001c2a7810b03ee1b9c80290511eb63b1a01cc0051aee3a140d98e4d039a068c003803927f60774101cf5919e50776760854f020a07dc37386e90d2a077475883ed2829077682e845704fa3a1c75d8edb21bd00e60028d771d0a06cc72681cd0126068c003854f1d8a04340fb86e70d2a00e4760806708d242840ee8cf30af20acc10141dd9d8a00e476084691d0a001c2a781a3021a00041f282108073000401c94a119e500e60028d771d0a06cc72681cd000e153c0d18ec5021a07dc373869500e200e410194151d6215a474440eb8876114c23c849880730ff47624005800e14740d1854f014203ac75f800519e63a1401c8ec503ba0f6c2bc839707a24eb20eec0fd20ee077434b8ec70dd21d3201cc0391c9a3a140028cf301d63afc00380fd0346153c00093fb1d820fb483b86930d2e1a7c37481f7241e07447638ebd08fe238c7068eba80733a140028cf3007203f405080070a3a068c2a7800102f63e1c0e286e70dca193c34a869f20ee02a41ed843b1a32340c2b0424b83aa00e41ff840120ee10ec21f86911d861b34a0784f3243a0232002ce85000a3b1400380eb1d7e103c00081a30a9e15940a78ec107ca11a4108c19b03f702146fd419b839e3384269803d0dc5053e20390b6800b001c0758ebf081e00040d1854f082208446fd8e8519c21b9c36280051d820e5c0a7847503f500160758ebf042237ec0d180070a9e103c2088e8519c21b9434f86e70d8a))) (q (q (ReplayFast.packedGroup 6 0x2140d18106810b02142848001008635dc0378ec7089e03f49828ecd203e3a1467989b31d7d03f600080431aee01bc763844f083e234407e81079d9a040e6798107001903f60428001008635dc0378ec7089e027c20f93731d0a074c06180cd19e6041400640cd851a012c9d0803504da096c1008de71d7609549b480dc8187154c0028dcb07160e641ce8ebf1d82131c1ef84cd0199021600080431aee01bc763844f08f600146e591e51eba10e475f8ec107163a1426383df14d901be227809f0a0e07944b188ef0062008c0db8fc1018644c47ad8f932035010e0028dcb000202840208e8501fe06ac02180171d8e01bc726850703ca3d4c4688ebf098e02146fd92eb0a9e0fca042c507222604ac0d08345221236da037ce8500863b1c0028dcb0356005c08e81cd00a607a405386bb1262021475f86e51ea61b3c03740a78dce047a021c41f014e00146e580ff03a606ac2a9801703ee02343738ebf200a414402140a799e603f4006cec3013e00146e58cf300760184000800d1d8a0ff42a8846b00ee1a4434b869b0e921b043aa87810eda4dc424c8dfb087602a40538ebf098e41442768ec11eba0cd49f384f3083a15d42c380751d9603e414685d90a5e001c478879c81531e3c3a4846b0aa23b0c24184871d823b2c26685ed0b2e15f42e8863d09de174c31b8531072640447d240a7801a3b142a88cf307fa11ac0028dcb007601dc34d876d093210ec34886c126e237ec34b8781013e018400091e309e601d407c828d2022393409680a726123dd44658ec1015e133427740a799e63b141fe80051b9600ec03b86910f1e1d242a8846b181e3b0420d84cd0b4218f41e385330a620e540ef87de80eb00146e581e105a63a12006ccf3000211ec00684af000a372c01d843b089e112c6bb8ebf07ee10040d58e84801b153c0028dcb19e600ec05380750d221a5c3a486c10f1e1e049b88dfb01523afc1fb84c720a213c4760839d0e660032054c54f19e63d4c2798523013e00146e5803b00020f4c6648ec908063b0476d84cd1c2e14cc76581df201a3af2053ccf30002029c1e98e88814f153c0028dcb00763afc1fb84c700ee1a4434b87490f0241442788ec1073a1ccc2d58ec880bb00146e5803b08f611f47618ec107da133483f8076803b09dc7584017803a005c02e80a719e602a4744893304da0572054c01d0ad2005a053c01d002e3b1400090910159005e75882771d8a040c0028dcb0082029c350900502a23b2400e812f00a202a408e8e4d0136005c000808907b6101c7428ec10aae43ec23483c303a2074c2bb8ebd107e3b1a0a8c12f003a00047af40a99d8a00740a88155015233cc3e7826d025e01740aec271208a3aea054c01d000252847628151003a0e64054843b00a205741dd40a99d8a3b0408180051b96010405486a70eda05667058e8482ab0f941398ec082a300747628103000a372c02080011d8610fc05486a10d76050c0a88cf302aa0f6c27f4155803a00146e580411d8a3b0c21f815119e6040c05486a70eda119c000849909b24464a508ec082a30ff4200401d9d8a3afc1f88ec51d7e00146e590af0d421aec08184c71262005c00e412f99e63ac44899356825749bca4781a0824f073c0028dcb00c606ac07f80012776081436186c51efe153c34f86e710be10ec2208ebf0822469c1578ec6810b00146e581a5023a02144988cf3011a3afa08fc0051b9604740e686d1030613cc08581f70a9e11ec2a985451d8d0376156803f1d7902361cc805108223312042c0051b9607348558ec5020a483c4198ec71d7e48a47a98ec109e60fb48804053839a00146e5811d1bf6014c679810510ae20cc3688ebf030601ee2798f5280a700140b98dfb1b9604747aa8ebf12621adc3609421008752ec760403f8216420a01cd051264a24c2003c007072e00e47c284890ac900e66078ec4801b0c047644007800a372c75f80491d8a000426383f1000e37ec08d8e850aca073c2448893035606946bb8e4d03ca440c2b386770019001e75f8ec507e200146e584c70092159424481e9000e14742b3864f0cee070c006c54d09e6141c3ac8ec2800f15947428ebf1d8a0fc40028dcb098e001c0bc800d140210347648f9706022852006c1e9000a372c00081ab034a35dc726804b0182440c889845a800f00146e5937d127e06947264005800a003475f80391bf604940038ec504623acc67981bb023d001e00380391bf604940068ebf000a3acc67983f7025d001e0428ec108fa001c7c280051ed1001e3498741010a3b040068ebf000a001c00083db081612846798731007e35dc021838b073a3b0c22083aa8087021476084091b7e00e46fd8125001a010c308860f124215ba021c0851d820004002800709421cc46bb8dbf0d2e1ba423e80391bf6153c7428f871c9a43fc02190c10c6632f2021c0391bf6001c741812503c2509c00290ff0ac2193c1224039810a3b040068ebf000a001c2a78001008600c4094812b024e3934029808d19e600fc01c8ec501ba01ec34886970d821ba48eb847509421cc47428f871aed037623e84091e6900e60468cf300860214760800d1d7e00e423690f11d95023602180851d8203747628151081a3b24878808c82a3021476080070aca122486340dd808600c40428f511d81014e09581290062) (ReplayFast.packedGroup 6 0xfd4760803f85523b22005c0431d7a07440038ec3012e00146e5800b19e600ec0828293006d002e00e8ecb00863af476380071d8600146e580010216002c01f8299124607940f48e4d02e604740d280411eaa3afc1c78931046e1d1c35f4041800a372c763801d1d9600040218ebd0216002c01f82991246079472681a5023a07a46fd81d11d8a155c449819b1d7e053c760400b9d8e001c76180051b96018c00580671bf63b040208ec5029e3afc263843d010901060338ec1000a372c914840b1d7e131c45f403f80863af40e880071d86025c0028dcb000240243ce87430dc601046bb804b007e068c060843b06f207f42a7855701123b147a784111d82243475f403f83a2001c76180970f3a1b8c01f404183a200146e581ab007d00760218ebd03a2001c7618097000a372c150805f1d7e021c6bb804101fe005c00e8203006f0184053401d80be3afc76383db003a33cc1f68036803b021c6bb8017000a372c07f805f1d7e010c75e82a103a23b1c0038ec3012e48a4760806707d61aac764869f1ff60074888408780be3afc7638001010e0f6c01c8ec508fe417480f84570119021e0218ebd054207440038ec3012e00146e5808719e6018401d8105014f1ebc45e408780be3afc0218ebd05423b1c000814f1d82019c0438ec508fe417480f8457082202361a58f5b0955021e0e880071d86025c000810d0aae38fc850876d00df068c075911a80bf010c75e82a103a2001c7618097000a372c263805319e6017c031800b00ce37ec76080731aee01bc042843d1d8a102c45f4085800e3b0c1c780051b9601241d4873f0e8a1cf435e8423028613cc0d181a524de3932039c4410fd1017e0038ec3012e010c75e81d10542014c67980051b96017c0378d7701fe1104a2886aa80df0f6c8e6405f80863af408580071d86025c0e882a100a633cc1c780051b96131c024900922421d0c37183a9087611046bb8ecd034600fa029c06107ee04143d7808680873b1c0038ec3000a372c00081eb008611fc4218ebb00a63afc02484c7071e017c679806107ee041404386910d261a5439e8741075211046bb8099107e3b2c5f09235039a073c2798e4d1bf633540d0405f800a372c0298ebf098e3b1c0038ec30002017c7658f33107e35dc04d84410fd20474726405f80a63b1c0f58001008611fc42180071d863aec75f800100be10547fd8eb1119e1c243ad907b1955017e2f78ec880a7010c101804300a60fb40554053800a372c01d8ec703d60004021847f10863aec45e86930d3e014c6bb81ab1c19014e3498fcf0d221c0434a8105000a372c01d806103d6000423f88431d760d3c04c905d203e20fc5f5826d03463b2c146829b17c2095c4678015039a0502021c0171aee3b147638001013220fc37e403987b60fc41f28ebf006f42dc7604017800a372c0d58016801b331c26a86cb0ea64322003c0431aee014c0258039000e3afc2298407229d001e00381a300720e74241800d1c9a00dc76381d9000a372c08e80431aee24c435b86cd030613cc21c844f1d8a224c74240078072010c6bb8053009600dc763800d1c9a00146e580010182113c2298ec51d7e0fc42a884c700de13c431a800700be0a42037c0051b9604743be8fcf00be24c201cc0431aee014c02580371d8e00146e580011d82133401c80c10876113c2298ec51d7e3b44a25890c807300dc7638ec1099a3b6c02980051b960034726811d008635dc0d180391d7e114c0468ec502aa15440a98e11082613cc764921d0aee166c2b28c5880a700dc763841f020500de0028dcb001a393408e80431aee00dc22784531d8a3afc0298cf302121ae402fc1a51d09014e01b80431aee114c75f844f1d8a10ec0028dcb00a63b0448687430ed20562029c037008635dc229844f073a014c7628573081a386c37e4053806e010c6bb844f1d8a00047f980ac806f00146e580371d7e12140068e4d008635dc0298023009610e467984f307ee44047424053806e3afc0218d77000203040d18e85000a372c0068e4d023a24c435d81cd11263b1405381e900a500de00680431aee0014000918708a21a1c88d400d808635dc04f8001001a3b1c242850703ca03e401b81a32462067400f8133017e202c41f91be806f01bc76280431aee003476384850a0e479475f80051b96131c02480371bf63a142ab8e18806f003476381e50a0e12140218d77013e0004889812d034200dc9b38cd5260d00de0218d77001a3b1c8898e85036e141c0d0848523ca3afc0f28001013e03e40378ec5009600dc21d805f04ce276c41f85c080bf0fc40028dcb098e01241c5839d07523b043a187691c1500de0218d77001a3b1c28381a103ca027c00093a122623e4c835400d80de3b140218d77083e00146e58551001a017c74281d3018604340fb86e70dc61b143bf93711bf6078409680731d7e114c0aa8085090600dc0544085813e000406680f880e704342a881d303ee1b9c3bf86bb0dc6027c20f80051b9600041f889310016003c054830b00e5017e0218d77083e01bc762800d00961544235809f000a372c00081a31d9a10ec2298ebf0092131c1f8808509321da480286c50e8641449b883a91d8237ec1c5848321fe017c4568cbc810b01bc762810d1d0900366798109001901be0218d77083e0004227806f1d8e)) (q (ReplayFast.packedGroup 6 0x17e964836d05a23334098830c80bb26d44b985b900bd012602f805d01ae16e402480fd279d01767da894d00ba25a42e489750c8a49444b9405d81ae25ac024934d00b903fe5678cb281fb33d47cb40ef8b6618ac9e740eb8b6630ba06ec6470f41035e4da897281ab15b40608dc4819b2ad45748a7505c9032e09e82e4818720ec4a283bf134103069bd856c817f399c5698e94815b188c3138c628157462c96040a98b9a1a12053cfc5208a45aa04ec17d17b5023613192ca809719e42ed836701de18bc02540898c6a3cac0574087a4ba02ba042c22f0442088c16c8437006901f63e3820680ef12e44af4075955a4952039c4a51f7901c629584bb25c23fd427b406f847a15aa02fc96b00bb25b426d896680973f0c9d394311e8a46148af829d0a7501264b5896f12d9010e28f834b017a317c354403f8c3e1e5c2c140398a3649da00bca89002e0b045df40179f6a003659d8c490602005c5df8039170a192400685cf007e312c2ed8c470c3e345c2e48c170c6e1eec38c8041a0420864795403f86a2253a006cc49002e2efc01c8b85007e312c59d8631001a02bc3068f28801b16fc20f85c104a2003457388f3139a487c6fc925b142630fc456817d0c2644ac25a8fe0807f0c0401c8b8506a2495401dc5eb129d00e60068ae7105233ac625801d869e22644a74017801a2b9c00b835d1709005e3248c490602005c623861f0c6e345c3dd85c90e32305c79592231675005e0068ae7068e312418088f3002e172460b9439139a496c6258b3b204e1bcc7dc87b9043204e479d857114062694619832d006a0c3c0b08172802f19241808d170c4230da006c2bd177e0e145c285cb1676381410d8a88801710147e340078a3602ba002c67923050006742800d002e35dc00e800100c22e02000c00b001a3b142aa810d000e3b0c23881d3012e00146e5803b20121aac85086c52006068c0d28e4d007e00e475f800b000a372c1cb800126e237ea000c001001a005c6bb80391d7e015c05f826d013204b493790ff006a065c18c8333040240e475d403b80723afc00e803b007e32dc0a5403f801a3b1476083e5000e3b0c1c89005001a3b14021863c807700340058ec50aaa04340e986e70f2500e600e800d002e35dc0058ec50aaa001c76183c917010076005800d1d8a155408680071d8611c40028dcb07b6007475f8049071e10f424c87690e8623f200ec0391d820f6c00680171aee002c762855503a600146e58001080e33cc01d807d003900e61ed800d002e35dc0058ec50aaa04340e980071d8600041c880391d7e133431e874f200a1ba43b4806f215500e60038ec30722002c0068ec50aaa0434238843d09321da402190050c7900760d1911a801b00340038ec3003a3afc005847103a6025c0028dcb00a633cc01f8e4d009600e402e815307be3b047a7801d1d7e001c76180051b96002c01f8e4d0096025c23881d3001a014c679803900ba0104279926f0342054c1fa8ec9068a3c4c884404b800e3b0c04b801d1d7e002c23881d3001a014c67980051b96131c1c783db081629b47604041800e3b0c04b801d1d7e002c23881d3001a014c67980051b96131c2a9804b0ef6017c1ed804109d9017e025877b000a372c0038ec30016007475f803f1c9a025c23881d3001a014c67984c70aa60e3c000803900ba28bc276879107be1d5c760842308fa41ea02ec1e10a46001c2668ec108fa42b41eb839f11ba4a3c2ce83e08097001c7618097003a3afc005847103a600340298cf3071e00043a4873d0f1e41442118a2f1d8210ec0209160807f04740d284f51262213c821400d80160004006803f19e60104021941b1d81010e266800a8083102c025403f801a0a34005803f0082010c025c4cd1d81010e1ed80051b96000423e93711b7e37ec02180f88083007403880408087001c76181e1279a01d2020ccf31d7e00146e58179098e0fdc4c8400d801a37ec0008293051e0a5475e8ebb1d960274806400d800e3b0c00e8ebf000a372c00593bb007e33cc0938d77239a00146e5811b000e3b0c23883db08160034760403f9efe1a5c36286e7019600146e5801d1d7e012400581d3000201c403b922f23660f6c23e84b10a9e09aa00ec00b03a600146e5801d007e37ec02093bb0d8a3dfc37386970086032c0fa8f5919e60ac49174043801600fc6fd8041000a372c08d80071d8611c404b8cee80831354055403f803a3d64679803f1c9a026c0f0810500c2001c761800b08e2074c04b80010aa601741858bfe807f33cc08280051b96018400e80071d86002c23881d3012e13d471e90430da61b3406d86e3056207d201dc03b117a405491c401d800a372c0d181ab203e35da005c0071d863b1c005846f08ce3b04762801d24523afa00ecec7000e3b0c005846f1d8211cc765801d000a372c01f8cf3007622f434b86e90d261d04348870101ae119400084c7071e0ea421d8441084235dc88080991c9a079449180f91d7603740d188cf25423ac201fcec7000e3b0c005846f1d82119c76284731d9600740028dcb081642dc75f84c7217e0aa47b58ec906022fca01cc0051b96131c0038ec31bf605cc08d91eb00e635da00ec3db216e3afc1fa803e80173b1c005801d00723b1200ec01d1d96002c06a8cf300823d6475f4041803a3b2c00583db07be) (q (ReplayFast.packedGroup 6 0x24c04b8091123e2454194913320750a561478675052a09f42ae4295816e02f42b8856d073216e41dd428f83723d32135d3eb04d509ce6bc8da10afe364a135c23d04d509c643582bd117509ae9de82638ffa096e15e87f484ab086c41e423d9f6a08f2122c09301223224024423d910609544128093012208f41a08895244a1cac36f8244847b0954412823d0126025c0488fdb123a23e412bd1230f0a322212acc770479093e89188f8849b4894441424b8e4e4892123c093012e448c79b88e4847f242c083423d847a3ed411f4245991223e211fc90f09b223e211ecfb5125108de10d8844846315fc6d8421186c20d8a107c5171f1507c62e8812080c3018402541ef8b322c220f4d04b051506be019825f0349069e01a889f287d027e04f8a5e834b17048f385c48333192c7d6872105920b8452e821b1585060e8a68fac829f257415c8f24829734fc2698d92825b24ac6a841238f4a3f1c661412187022bba07fccd71cee0fa473740a38c620d0c96a836d25724a4c0f283070cd9018681180fc80a7330412382411b9100de0ae82b9264d006e81080fc802b14a431286550c8a153c00d843b0b92125407f85d10baa175c03081831e7a36bc3e487cb0f32136426f83530ef21c8c36f876303e2451c096801502f60c6c0d38539029e0ca425a84bd083e00dc21440158a52006c2e484950a9e189421d80ff0baa175c32280611e7a1e641a987c90e461f2c3b181f1228e19542e884df0dbe04b40908daf0ef213640c181a3063200541948449035e107c02982ab071e51d426b8199085212d487f80378eb6144c47486b2802b14a400d85c9092a153c312843b01fe17542eb864500c23cf43cc83530f921c8c3e5876303e2451c32a85d109be1b7c09681211b5e1de41a8868503460c6405180a519ce00dc00a81230296053c265819921fe33647a78e728333387c7a78cd0829f135c56d860a8297191429484df0bae17443128609059a135c15587d31f29048e25f82cf024504860d18319029602940d38e7b21fe38ac00acf471fe21c1c00a812104aa0c920a5c43b089236740298ecd1a1d04b621d81a3063245f46aa812d0a961214244814b034e11241d28053055634cc7668d088297052c0a790ff1cee2d34738414f9c4a2d3470e414b89a63fc47388119033104b621d81e503d204b46f4806328ea3fc40d780150242029469a412d834606940d385391b461cc469e4061803610ec2e4849501fe175c2ea854f0caa01842a1917d09e604b40f881ef0296152c0f281e9191e14e4642414b890a12246508c9d012e019c1c88ea6825b19542a78061003610ec8be84951925018600d843b0b92125407f85d70baa17442948ca5192a153c25483db03e207bc030847d08f6327c6518391012e0eb2030c4a907b612bc08a811318ea31f403090770d2a477a07fc4e10a52189432a854f085e1a3c25987e109be1e6c2ac80ff195232946db84810bd212bc2ba811518ea426412685b10d3103fe0d1917d1aaa329c246854b03ca323c0d281a719021cc463d401b825a006c9ae812d003649c41da84e10caa153c0128a370fb61e1c26c87a91e31006e26f812d02960d4427081a3063214a431286550a9e03fc3ed8a370cb2173c00d814f021e2eaa00dc5cf243e17042df82511eea006c0be8b1b0f1a1cb48958b2924d22c9a00dcc050036300a07fc12d02960d4427087190f0e2c6c07f88c3275e172c5d18bed17e63a6c56840ff8f0e2c6c096814b09c20c6432a8dd306322ca4591867d0a2e3a6c07f414b8cba1f8c39d87db0642138426c84df1bca2e8c58f8bed17e6230c74d85cb15a104b60a58211034604b410784df1741083e00d820e825b084426c82310cba1f8c39d812d1bca2ec2118c3511d4a2ec2108c4e109b2306a096c12d1339083e10784df17ca28dc3ed8719163a4ebc5ef420f89be27fa104c9c10b8108164bd81fb041203f20fdc1fb1f6a08140fd867b0b7218ec67a864281ff1c0c2d980fe840b0814055420989b225e2102c97b09b625e2101c9cd1865080630081fd860218da0fdcc3d12fd07de41487ac81572644055880f133107d67d087bd05b618048cd41dd84363812055cfb503b9017e327834525260db4964805f21fa02aa0f6c2c1037507760ee81ba83c31864702864b04321cb49c3828283bb0b044c041d980b650420e8c5f506f5073628e8f4c837725540dd895909ba254a0ddc1b50cf625544a984db0f1205720dac95712a613644aa41418cf20502083cdbf020d06ae50e91e8833f146c22f412982523fba056c61f015906560ca832a8337078c1984197882638b20c1c6471c0505de7fc942e82c717346dc4161827a12e40be9173100252120aec5f302a24ef44a841598b920552042c2d1010a1e0a0aac615116905465dc8a78829f302c6088b71140e2eb40a5c1f30b11050e1809026825b16e418a404b825a012a05dc0bb144904b67da812c82830d1c1af83c4825f05f47f0914a825b2ebc58b412b858e184a025cdf316a900162ed862f000a012a093c3b12355047e49a92fa823b097480c411b8c8e192c39691172702452c29682091a3d043630c85cb0f95041e0428dd4820b256c4a541039bba3aa207ecd91173603f46f7897c81fb005c5b784db171d035e09e801680bb0c5c74f4049936a25cc02e870f0091) (ReplayFast.packedGroup 6 0xadc418400f80b6000c1388095001e02dc06887fb02230c4c77040d18006016c05b809501a2024c0888625206e03fa0c3c21b106d0446453805b000602dc07ac2bd01a3024c04a885910aa21ac81b862510c102de02d800304e202dc432852910c102de001805b04e202dc07e8529111d02de00180d10006016c05b82710a4e024c04a83230e521d8415e88ab0866451c44d40b780b6000c05b80f50a52034207bce8b1dbd03d6435889701260254443926110a1003e07a80030b7a3d1400780f701a2061c0c5819b022207049f38ed883374b340e088811db1062e0db81b90ca618e474985571e05061e2de800f01ee02446d085f11b3903de00785bd01ea11ec83280911b42000c7a281870bde367c0c584a901ee12c20c5c0910222102413981c0830f1f9c9ae92b6822318ac92f40f781c6487c93c400f8006016c06882710a52003a07ac0f50b7a024c04880f71ab23a0483285f11cf503de08880f68297113c8a94111812602448328d450aa6044207bc09301ee04442a98e448223000c06840f78006016c068849501ee0af445d889b0a4e487c45540f790b621ac90f852710c503d60018093012a40ac72e90651cb61544068c8af057a219202dc05b25fe034407a9285254e491c2de8373011e03e404980952056394c08882eb05d21efa07ac0d100b6000c049809501ea03dc71c8095012639541bc814790b20ae441b40ff90de172c6ef40f780b6000c07a86690b8103d697f86290b7a3eac0f58df727fd034602d8629000603442de92a71f561bec9ff40d180b603d41f986290122025494281e31c2635ec171861280b719d4001805b01a216fc04b8093012a396400180f71f3a08347248f451c9e19a473c8e430476154c42240f78006024c04b80951f5603dc72c8e6b1e8a0a9c727820d1c92390c11d8379106d03de001805b01eb19d4068c1b70372194a02dc6290e5e016c9428f7105f1016e33a86290122025c04a8d7d0e5e3e749ff82150df63664a198d7f1bc20bac6c78d3b09aa003e71388408007000c00790cf01a2016c39780f5250a4a9c9bc819b026a199a07ac0f50006016c3978091012e02546be90cf01ee361c90d88e281ef025c02d8091000603dc6cd800f219e034407f8d9881ef000c048809700b6433c3978d731b0e003c0d08d3b01a2366426780b681eb003c867800300b603443a58091012e03dc39781a11a76366493f8d8701ea122c0c38d8e81eb025c0488d9901fe366a02dd0cf001e016c07b80f525fe121c1ba81471212384c963405b80b6052a0c3c4d5016d052e001834b050d016e31680d1219e003c2de92a700b644b40a389091c26184a0a3c0d1254e433c0078003012602446ac8d5d01fe353a02dc0d1219e16f495380030696024c04881470a3e4e4c0a58d591aba071c6a786570272016a0a5c34b1bf2379c001808f030e33dc01a805910cd051e06892a7219e003c00180911eba10e477f8031028e06849bc818b016e052c05b809101fe365c26a8d42831702446c58d851a6e135448289150a4e24020a3c0d1254e433c0078003012602446ac8d5d01fe353c1718d4c81ff195c05b892f0a4a247a068c00f0006024c048809501a207940f5872f1a9616f47d5854281a3003c8678003265e3dcc39789091ee2184a007caa5001d016e44b824b110d003e1a5800f0cea47ea007c51900060d2c0e2800f1aaa14640c78003011e034438e843701fe051c12f80350316016402d857083171464a40414786960a2481781c881ff14641a581c9028e07a450640d18696000c0c583cb0a32023c04b8091012a14246be8d871b32097c0bf80b701fe03442cf40ff812e02442678d3a816f229c48a8351111d003e04780030a3202dc1a5800f01a3051c0e440b7831e0d2c05b81e9006902de0c7818b00663c2c6da400f831e1464001834b039240bc1454003869602dc33a91fb016e19d400180bd069609b40d18093012e2e647a681bd05ce0dac007827d0ae215b42dc8197095245447e38cd701fe39dc72782131c91003e00780d1012602542e28dbb1c7236ac8328e571126396a08dd225110d033e444922510dd02de05e826d018e033c06880d30126025c04a80b7051e06cc14a88af11b6246407e85c92296046c39585f70bf10a5604980970122025414e875d06520a8444d428f925e0a6447041b380060e820d3c52b120902de00180bd0a3202dc0d980bd0126025455281a7051e0a5472d8e6d04fa0a949cb858c852b024c04a849511c2222c8a5872d0fc6337c46b428f817a0a3c24a88e106a2222a147c34b0126025c04a8e771cb616f48fd8e7f0bde398c31c8e7c836741943f3937e834f024c04a889b111217246ef886e816f000c05b80bd11b617245528519125e069c32288af011e024c04a80fd22961cb43f18b5b038210dc6268093012a097c643864a834f22bc0478093012e322c288850f0986130429181a7222e03f2001c2950006062c05880b70b7e171412f89231419000e14a828f0cea06cc05e826d0346024c04b8091012a0a6c0d08003053a1d74194889b11c20a8644588d91f52452a14ec093012a1c8c14e88ab123e452c448429d8e463e9c0498097012a13ec27e912f112d000e0638003019e03440698093012e22bc46d892f123203f42e4811b0c2e324464192eb18fd0a6e14a822e8533))))) (q (q (q (ReplayFast.packedGroup 6 0xe2051d123112100e604980970071020613081f70411016e644881680af185456e87a0803b003c00e882d00ae0ae4429405780060d1c02b88871ad2047a02bc7bb0f723cec3c3875f0006023c04980970122015c025832909f621dc101887c80af0d1c00183010cfe3d0c3568876803b1eec1c28725244a20c400e82b910a9007639292250ebe1b640498091003a205c644888c803b273463b888b228e03f2007c86f003a21642e58091012a003c3dd870b030e09e200ec057000620a4675801d1175015e00787bb0e4a033a007c003060218dc31088a6800708f400187fd047a000c00793bd115e228426c88a68007000c15e82c1105500e643e912310f1000e02d8057000608f40498097012200e443e886f102a012c43c84b903e606b201cc0a300b6003c01c8057047a020405e813d016e092c44840bd91d6005c45082470f0a449205bc093012e024412b40a38072016c00780570006024c04b881f1036448c3c6872d244a205c040c6750145016e049809701021b5c7d3872300b600e402b887d244a20a44484081800602043f78245100d02069de800e80b7448c27e84bb11c900e602b80030126025c0488039123e209c47f91230f1a1b8407b403980b600e40408057002e246404980970122448c3c686e11912012a01cc08100ae08f40498097012200e445580b722461e343708c8910dd02de11e88a08073003c0408057241a031c05e88e5001e031c05e8093012e025430b912309721e347d3812f0dc202dc4b88038818f003c33d80570126024447580c70a3623642e48f1710f9031e02b9137112221f409e824a817b024c04b84bb012a04bc81285cf226202f201cc00f0126024401c80c7191221da063c00f0072235205bc343111d0206001805b1042000c00793bd0fdd016e02b800f0006024c04b80950a9e016c413881f01a613ec293878d0e5a02dc16882611016170c08887ee80b708f402b8093012e024402d891f117607cc0d684bb1229016e02b823d00b6449436b86df0e720a740f981d080b7015c11e8093012e024443788ab09f61e3437080c680af015c068805b125e23fc26c891480b7020402b88970686016c00740d18102037c068882901f9034604080f5001e19d41a1913725aa1404949408180ae000c040882701be208440d800309b22072040c0810126024406880df0096043c00b40d180ae024c04888ff01a21cac36f80f79912221a068c0570235020604091250dae1c8c912887909b221ea040c003047a024c04880d11031015e001823d010203dc40c80571216222400a88a680af03dc11e80810c8a226c8a385c90ec2015a087c993244903de0498095010203dc89286d70e46452c36e87610caa003c001808f012e024419480ff0416203207fc107111503de11f800301fe0202069c0030686034c07b80ff902e02dc40e872d15c103de0498095224a1b5c391914b01eb223c26c888c81a7000c11e80930122034c40c4081801e000c11e80930122020440c88af0cf6145489b80d39112034643792250e561b7c063cc891141020611f800f010203f405ed3bd03f502060018093012202548a5872b0dbe020405e88211912005a05ec093012a452c39687e316b607040078003269e02f440e86251cca173c08740bd812602548a5872b0dbe003c0488c89277a201a040c093012a452c39687e316b607043948761001e02f49a7887b10ea18940408e651a9221da05ec2c1108902de001823d0126025440b914b1031020604b8091064d016e28a927680af4554437400f847a22dc160884c8007000c02b800f10d1015e867800300ae08f445b809701222254126872b0f16016c48e80df126e0d4404088df017a10cc90f8d871ae61cba040c003049a1c8c32488f90c2e25c202dc0030126025c1274057800624a4441805b123a02043c6872d00ae489444a40578006015c86788688103024c81d890e80b7000c02b886900b62a9444a405b8006220c30c805710d21924912824b0e4604e4223897111bd015e001800f847a22dc15b884c800708f413580b7001e18b4168808100064a948d0400380ae003c063833300b6025c04880ff00ae003c063833300b6000c1a280970372194c06880f51dd1034631c91ee818f015c00782d1018e034c0498097191a03443978e6106260ba482390931c9e39243eb8cd681a3020400782d10c5a4a9405b91a081030204007805705a218b405b8003068a024c04b8091003e063496a80d1062639846a685bd029639a42f88e6281a3150c0c68093012e4be4326851f01a23bfc61a8e7881a3063400f80e523b606fa040c00f00ae02dc0688081062618b402d8097012203dc397833301ff361c1bc8d6a81ef2dec87b40818126025c0488e611afe062404040d1801e0b4431680b7254a4b245bd84c480af003c00180b700ae0c4c131405785a20d1417680970122025476e8d7b0a923b8406880f700ae15c207bc0951d6a025c76e80911af6052c07b8865046e012a068c095012e3b740488d7b00aa052c07b892f034e246205bc00f0c5a0b441a2808f0a32064419e82690fca072a02dc003028d003e068800f00b6000c05b80ff0626096a07fc093012e02547308edd25023ba41a88270816f000c05b885481eb0de4747400f80b6003c291800301ea034600188591112024c04a80fe816f) (ReplayFast.packedGroup 6 0xab407c91ef18ba41f41ec402b80ca16d4015856c80cb000c09885b50c6615d41e6859500023fdc0328dbf0ada241c06081ab1a1a23148228f0519fe03548f78ee30212140c284829720ae3c248208e66826316d47e58029079a16d49388dbf0b7e0304462817f1eb904660988b7b02ea024a015c5b5272a00ac77e823524e20f6c3198419083636fc1d883b7084e231442581cb023204c409a8a571c12399c17e8f00828710746df85bf076e109c0e58f5c82832aac76986f3157104be6858ee5090233249ac40f78a7e056a07ac7231f4e05f460c912a81770af4579406f88621172021c1151eb21abc2b84007802603dc05d8829008602fc00389cd00de0522003c0bf000e01fc07a8ba702570b040a840f5815e086407a81fd0f761c648108b65023f0b0452c40f5823e1992037c0f500de1994938811f8b6a1fda07ac5ab01e901be04382190235010e03f80bf0b1e19dc4148043039a021c14082190b1e046c2d085ab0b4601bc54e411b8c6e1eec38c902113de00f45c1404396da054416485ab233632b43dd81390e321c9416d8219015e010c5fe410f81c603944524007800e0e1408780fd0223139c5c1410f817e001c08780870432408470287210b921f0c07a919b0b8e199427392711829043e0a48007870a0d1c05f858f02222db47c58f2d000e086408741118b1e0d1c63b8f2d010e08640878a5913de2e0c2d5803c821f381481085c90e42467453e40bb81ee004c05d810e817b0e145cb40bb80fe02fc05e8c04812b0d7c04a837d017502f67e4814111f602f48f48f2b1856028c6b48c66817b310c05e82811e3502f60a08b97043202f2087c01300fe2f4c086c2c1153d03fe2b5884923c503de0228013017e01fc069806d180a2b542e5838516da0b2407b8a0528c62fb207bc8c91e5202ba069c0d3002503d654d84e7150d034e1c280c901a6296415c8abe81a7034c24e9035029d034e2c781fd0f761c6481080d18432021a064caf905722a7a05fca47017e0b0458a40bf927a012203fd32d17da26549de815309b23002031c6750c5219bc5fc8ecf04c9011653487951595004e0228c6b0026301c6f789ba808b311426e8c56807b04f427382e10b8e463a009cc4509b6315a004d1cd1b06034407080e501f604547828013007a01fc064816901a6000c74a8e09039e018c2ab8d83008a068c05f87511eea13cc7808467087e002437281d50d5500263ab869f084600248874045839e43ec02287b11de90326068803d00fe004c74a8115239a374407a816d1b06374488886a30dd23c142ab90ab03a63c2485b8f751dea0fc45fd403d9206004e06881151dfa004c9d483dd0155004e06881151e0a11a474a80fb239a01fc2ab83e502ba03240b48e0909a6004c0e7803d06ad032674a85571b06374407a816d22221a8c37482c1019103d66c180d384da09dc8d690451d71034635784ff0ae5033e2b68e290b75031e11685ba817b036461540b79b1a2932058c2190111029631685b9279d025e1d293988127012404b82050126029410c914d1a361c841fc89bd016e025c10280490c9218641298964814b02944de80b10126012404b8205059219240c140b7a5da263433f8093128e025c1028049068e35b44d4809d137102c6976898d0b92172c4cf908b12c902960248097040a192430c854f0146267c92e92f28127012404b82050c924bb44c6861918ee26f4052899f139a23244b289c30b9604343c589a9016215b492e85a10156125c8c685cf012502c60248097040a02944cf89cd12ca172c976898d119218644e187ed1f42488a052d2ed131a31dc4de8049012e081416486490c3217243428fa12532028e24a85c90ae215b41d285a11f2a3fd48c64097a5da0e144c6409586be0d2433c932304c2481c89880b1067607947c94093a43e16fc4dc841f24c5024609c804280730e942b8401d8c2e192a007cb3513ce029455a4003800600743dd800f03fa18841608840803b00e400e8003012220a40a1809303f9024600e8725000607f4310887b244a223a01cc00f012a00e442e825510f100e610c8003015e00e40484095857a007438c800310a6080416d40938c422452047c42d125a16fa02dc1070f050076392801d012a016c46a80b7111a242c02d801d012a23ac43c87870e32024c04b808f04320b6c30484fc80b71ee479d801d00b5023e6ea80a280b7025c0498787224602543928003011e031c4e6925b017a3754051805b023a080c44340c790ee236491280fe817b27341108223011e07dc051825d203205fc1038dc711ba308204ac0bd0072025205ec00f10ba0adc41e409590b60246429809701261e1c89188630e4a1b640489225191221540ca881280730af4007401d800610ec05e8039015e025c049878722461c9438c870b0db2024410c801d10c6214c9128c8905c221546b78812807310ec04a8219007102560578002807310ec06387870e4a003c0478093012a00e41118221010a05fc436914b110e0c94318812a818f000c180871905b618140ac40bd88761c943858003011e02bc10c801d10ba21e4912808511190076048809528d5003e001801d03fa000c30f81c10c3a18840079439122902de912887880b71c9436c80930122489402d40a38f0e1c940498097007202dc91280a2816f1e1c392888d244a)) (q (ReplayFast.packedGroup 6 0x50c3dd87190c2a1e840878bd92042054610c80ae821f172459640dd89ce006a02ec05d01ba0d2c8c888291362037c087866a81bb017433b80df02861eec3c380dd25260d1496a852302f605440bd81430f761e1c06f8005057a0bc427c8a6882a319540a8800715ca136c5764151a58613e206ec1430f76017406f861502a2484c3d080dd1559054602e808301bb36fc33584a50ac50176002805d02861eec06f861502de054403280dd057a2b920a8c15115fd05be0a8805d0b962b8a0a8c00500ba19dc0a88f43069a037c3188087076a14dc15d8fec82a305bc02e81430f7a037c0028615155a1a14323815082df0174057863102de0b4406f8c6d0c2505be02e8083832a02bc10c86150e320b6c0d586050f41017633b80df0c6a18c4180814313621eec38c8829036602bc10c8dbf0cd6039402e80e30cde0c7429181af05b640840b782c706d2127c0419321018e106a0d7c0af04321e1c08485c913c62c0459793b3166101766df805c82df02bc10c8719204230f202ec1b3015e08640a187bb0e3219ac02e84a702de04e4170838282df06cc335805d094e348407286f11a8d017633580e5036602bc10c81430f761c6433b80df0c620174766827d0b8a3f342ee90c31dfe0b1c17182db02de012202ec66b036602bc10c80df0c6a06bc00288290cee18c478681430f761c644d8830101aa17740db8027062e01746d682c705b604242e489e2836f0dc441480050c6a06dc2b585bb0106351a0dbc67701be02fc3348564836736fc33584a50cee283a084c6150f420424909405b83ee016a0a8cb15057a2aca05fc5bf2812478c6ff867080fb3074121400586ca19e46d381b300fa18d4002830102860e148ca916d0f76148c2f18f2b0e321e1c10c8f15223e460420f81510c060b1c16d9213017e345c27b85cb258506ce1c2807d0c6202bc6fa8f0f1f8a376a0d6d0551e3906ae55690211ef901f60d5863500fa02bc04388030b7501f606f81ab043215a403e85a11be630742e481088357037c31a8df3248615b42b583b5043230742e48d41021103c60788eae834f38145b141a182a614a4608401b8036012a0cdd02113e506563dd81428317292c8108a5a830f12440324159897603d20a5c14b17960b0454a414b9f6a00945a3818715e20d1c0a58c591fb6314c3238a950b56422c057821902b2308a0a5c14b0049061e2e5811904362a520bbc2d100b501960588bc300ca03545e040b180ca2f040ca85b70d4a2612032c0650b9e17445e28b1101622b1c0bb8bc31f560db4532816d16c105de0588ac70b96019458885cf0602187c09880af243e07fc5de40b180ca17445e28b110aea20a45b081771786050c3dd8719016240820bbc0650ba2062c5e240658aea228c0328bc302ee061c6eb819b0b7223da0cdc065178606565d18195002e137c5dd4195a77a26120c3c06517860c4c4c24149868a49da032c187178a22740a4894f0f820d3c346819506320b44032880b158d019692c81df0b964b7c14982bf08d601941aa4195830e2d845e2830116221bcc10c85750111061e0c58bc3030e181c0a187bb0e322c442ba92990111062e073932d26c5061e180803f02ee050c3dd87191622299411d902110522d820c1c34513b505de9948ac682eb19d4998416d8b9607720aac0e71309054630082db1bc5049e060904481ab049c16880d50c6636fc0a88ae3068609849a0822f03ee4aac77f415181aa049c1c282bd26b5049e06a812702861eec38c8155015e08640a8415581aa049c31a815524862ee410d8ae321160b049ad415581aa049c0a187bb0e320546810836881ab050c3dd86150e32021c10c812705b618143d080d5204249c46df80850b922dd426e8b7681ab050c3dd8719010e086409382db058e181430a88dd0f4216d40608633024e050c3dd8719010e08648109271060247bc06a90450a123f0c2e081511efa173c65f87cc824f049c6f941518b960a7a093c155247e05440938aad1ef1049e093815502a2051e0a187bb0f0e1ee479d814702d3050c3dd83010c2a1e8492a86470025051e2e48b2f166201c459b412782a214547c4812710e20b044174127815e08840a38633039622b4093838282b7411c23041558bca037c3198155063905469388382828707f430d86210c3e05240a88b470bb6050c41a80df0bca05561c1927102b505460a8814902aa17942ed8e351362075c07c867702d2146c252856682d305540a48151063a179406f81fd0c36056e2ed85bf02ee0bd477f41558292054433b81fd0c3e188430085fb042e19ac0718c3909d2054c5a28fd3143245dc611415183fa187c310814318b2052e2738c38828705242ed81fd0c3618d47e1924325a2021c93885b5035646ac9fd820d0285052618081fd0c42409c5a581490602409c37f81fd0c3e18846308917010e49c410c8c27010a17247028b9282930c0481386ff03fa188457a81351695051e111925b015d04d6098808680cb0e1c03241318432172c08cc301021305542fd8605201d000e00190a081b7000c06d406580061ac2015cef10ad23ada014c5b50ad616d47b5863300560c048f486731b7e16d401483b1076e22b446e823502323692014c63323d219cc1d8802b1b7e0edc45688dd060216d493883cf1ed604644258d0d054600a4958830503ce) (ReplayFast.packedGroup 6 0x1400986f301a708640438da88193029c00389cd015e08640028013219e31dc06490270f821a3406986f316f203f436487a30ba20e945ca91ab09d600da069c7c10d1a001c4e6801300962cc424a87a30b924b7c1d28b4f235640c2064c007219e029c4e680af043216ac53e8a4701b22962053c0c9000e433c54f8b51172e23ec064800701a630ac04a8c6726ca0b045e940238b8a06941cc84350046029c2b8407380e60d141688cd5066e3234133818901f1034e00389cd0191016e2498036807b2d64065400d8c8a061a003c05b007a001c00680d3277a2f4a069c0d3007a0432069c05b277a001a02dc00d03da262201ec03d0236050c02b801300b62774088834f06a233ac4f7405b800e0c0402b80130c8a153c2e38e5e807b046c0a187bd01a6015c00986450c2a23d401e88ed17060b4402d813b15c900f618080d3007a13a410c8087006d046e006806509ba2f1a088c6450c2a1eec3dc87a11e7617ac32d40d3801a2c5443f8057002605a42e5803b0b922acc1a88b3103ee2c1a031c2190b920462003c121001a001c031801300ae2f4c0aa84d9178d018e0908007001a034c5b289f9002a2f1a003c12101a6018c4f28b071686005426f800680c7034c090811b00c6001c26f82c11521018e0f98063023e04445cb411f85920d4439b868b04324664816815280c707cc03185c9023e0b241a8812b0e6e1a2c09e821927d2310208fcb7926ba00dc2728b8280c7186432281f300c6047a090c04b001a034c07e8bd1143e048400989b70c6205d402b8c66824304ac47a8c65028626dc3198c6706264b9208dc2c1139d034e16880a9001a011205ec4eb15ed02a66b0805a801b3ed47e480bd000a050c00987bd0c8a034c00680a902762bda054c11b001a3ed405e8005002619140a187bd06023f2409080af04321bcc1c28b7901522afa090c51b18e6048408dc00d1f6a02f40a18005002619143de8fc902762aca006c385001a3ed405e8005002619140a187bd1f92422c08d91491661046e7da80bd001a422c0578219000a004c30e8301023500360698fb5017a050c3dd87190096287c1c280fd275e0032069c38501a604867da80bd000a004c30e83010236086405780d51e55034e7da9301017b04845a880d3172e0b2447d80bd1442310ca3185c9211630aa090cc6701a62e5c05e8a210242004c00a8c5482430d1c49a809281a70d7405ecb51017a004c00380d328720484012919518aa42fc2dd83bf1dfa0c3c04940bd953e2be42e58fc90fda3e845a8924b0179054e09e8c428293191481441458f9a3ee437985d7008e09bc38241418b460b2a05cc2ed117202e482240118bba0042090c5a50b520092055c01724a6012a051c3f1006d01e6263903e80db0f7c01b406386a2416202ec51d029100de02e80ab006d017602e80370b661a944cb405d80ba30242ef8bf080bf4ef4314836d00c6017c177405d80ba05142ba8079006e02045b9806d1656028c5f4809501563032051c08116e627346598a09000e02745fa405d80f2028c2e4815d00ba04844e682c11741048603c815d00ba15d40a2808102420b0401b8ba901574ef4055412185822d7c09089f4810336fc1a190cf0101028e01b8fb50145048600a81528147048430c80a3195e054a090c14102b9028e051814500f215d401b815d02424fac0a88141006e4ef41608e23207e2d7a0a8cdbf06860202090c15d01460b045d440a3806e01e41a3867d0ba2188c6f58311024101e6051805d00f22b120a2c03701ce02aa0a0c2c1161904ae5ad8e970fc501767da803780ba00dc0a187bb0c2a01b46de403780ba00dc10c810381aa022201bc05d020604ac0a187bb0e320c040a08385006d04ae02b805c820704ac02e8dbf00ae050c3dd871901aa02242dd82190ad640840818f9b0f5a0da2081cdbf020602141b4412b80ba2aac02b8b2b01aa01740a1812b161a0d1c3dc8f3b164e054c2e88a3725c2012c7ed8b2280bb01745d680a38582057204ac6190145017602e8ad900f30ae40ae405d80ba0e145b8405d80ba302c5948079140e18640368bf3275e3e848a4908b17cd0176594861911a601b402e8c11012a2dc40a28be70147172479480a2828b234c02e8c11012a2dc433c8b2900f2281c1078c050c6205845f9405d8caa01e45038b290c32054c0d08625002a2dc402e88990d1d01e663b924280bb234c2e481f717cd015e02b81430f761c6406a86310112086403c902102320b6c1638613028a01740a888290bce31b428b921f03f219841dc41518582295202ec1430f761c6406a8089043201e402b82e1027a0174508414580f203540448219000a015c02e806502861eec38c800513f60b8203cc05d000a012c03c805d05822922093c635011216ec09340b98a3e0d140a240b3809642c407e405780ae0bb413392d710520d1496a863105f602cc63680ae81670bb4134834525aa0634168836f12220db4318851f117209d404780f9016606b49c780b90305015e02e81430f7605444e6819502de021c02b85cb142d05be0a881430f76017410c89cd02de0656002806500ba005c0a187bb0e3218540ca86490f42172c5579021043234142b64195857a2af20b7c71901b9054602e81430f761c640a880af043203720a8c1430f761c640b786490c0a2c0c0a882da82df))) (q (q (ReplayFast.packedGroup 6 0x1eec044821905721c640428aa9158e49b44ec40858582001a041c613268208bc9b78343045e0984955406382861eec38c80af043206ac1808083018501067e28a028077139c5c54007800e139c01d8057151d00ee01d8041047e010401d8007000a149c8989341045e173c3ee85a109d603fc01b40458a3206440464041800e3de42e58c128077001c2738a4314aa0c0402b800709ce2a3c275803701a21bca003ca4302861eec38c80070076035431a8045139201040314045808a050c3dd871900761dc417090230432295401cc03922ad011601d80571aca050c3dd8719000e021430a87bd02760c0409e914914aa2a3c5198a7b008a422c03240858096274406b80608077001c0a187bd0c2a015c01d80631022275c3f685cb0f5a2712031c007138e02bc03189ca8077015c18080a5015e36fc0428a310076293a052c057070a36fc3d68103014a00ee0a187bb0e32086409882e1027a28ca003c0b918ee00ec867803b139a0d2c05c851d203a050c3de83010c2a001c0028b5314822a0c531804514a5001e01d834b0172147480e89cd015e088c1108e471772001c686884b0745001e19c834b0a3a407416a818f026e157400381c28077035401d40a5947e0af4514403b817200ec51880af01a602bc10c8a3102861eec38c818b01d6037c0528a5081d7050c3dd83010211034e05c851d02861ef430a808d032203aa046c3450fb23e6201dc0b90c6a015c01d8345177249c425084631e560894822808d005900ee6b2861502861ef434285cb147a28b401d40b9860218d4025884701a629ac07b80f9017203f402b8045154502e605c930c81f303dc51c804b015e29fc10c80f881ef050c3dd8719139a02bc10c90cf0035034e02581430f761c641c280fd01a64082052c1430f723cec0528b5b057a28aa078c2c1151503be12f821e81d750dc00240e793d22c2c58d8b4a8103007c219817f01023c7c05a842a81c3142c00240c98cee4782061c6150f4249549c440bf87de0fa41208ed680d339441208cda80bf0e9c01b405d89b600da029c6190f91009e7b183131f6a041433d802700ba014c04c805f2149014e029802700ba4a9c2ad867b0ca609ec2e0405380ba014c0138f630e1e3ed406f86290cf61204034855b0cd203ac99681cd0ad2194c6b38037226e09ec78685c51b7e3c442528eff02520c4c1f181ed127501a633d85610e1e3d8c3149013284a147406f8069004e014c9968569006e1774096831328d9017602e867b01d64cb4750405d80a6017401385690e1d01766808417006d014e013932d277a1bda013c62900a60a1480380272696037c2a080f6804f014c803867b1dd64ef459c80e501c2038c06f8829114a030c2538053050a401c07180e11ec64d2c02e8fb50192359c414918b01f6037c314867b1e1a02fc2b8802703b206ec1138ccb128102fe06f8669017e15c2064c67b18f20b8c18e40c380a6045a02ec053094a045a029c9b10c52014c91d8d2c80a70174328851b0a3a0a0c76680ef0192462c0b881bb00a64cb42bd80c3133503269de814c80bf18a4089855b20264a9c2408fb280bb2ce433d8567022619aa006cb1300be27dc00688a900ba07dc5b1864900ca04f4078405f801a273402ecac90572299a006c0e70f56003402e821913ee2c4c5d985c9146a433c0d3405d81922ecc0838bcf0ada16e42b889f700ca4c24086862927d6037c02e8f0f1b75003607387ab162603245d9800d0ada041c2dc805f179d003610c800d179e2c4c064932d00bf0194064867500be04369268bc8801b2ecc58985c90019041e9f4856d029616e40af803681cf2c4c0838bc901ce18649d88bb2820f18643af871901922ecc2e4849511861e845b186450c8e18145e7800505b619d408382191fa22b242b889f7074a058a048d0212046086404840c9979a032402b8bce8193299c589810d023227dc064806482330ae45648bcd0c3a19144e69029176504367bc8bcc81f3173408c405f80ae18c406f8bcd000a05845b180eb00bd03c60648b9c81cf19143238bcf01b3037c00240c9915217242e58bb3159207dc92d8b63013a4ebc0028717043e1c8c128825f135644aa05ec04b13ce2c2458d8b4881633d042bd40a78a2e0012052c2bd1479020629e819301e1001e327864d208e07140a64005800a3ed4003800501022f449de89888103020401b8005000e13940584081800a3a940028007178e02c404084d917a102060528004800f001c5bf40138b4a00da003c005057a004c9de8961002600149f5800680ff0d440f04013857a01fc05e801305822a6a009c0a7006e001c4e684a917c600140098313058206d2009c007139a004c3228005019216cc04080d9185202545ca40d98026186465a85c917a9032678285ad150e136c54840a7800a37bc05389a2817b2bdc57284d915d901fe002807f017a005c26d8c50817b001403f83db164a039c00240a789b226b2022c351028a3e8a002c007008a029c0a187bb0e32273486780af043202f40028b1520422d9205ec0a702861eec38c8007139a02bc10c82c1148e408452c4045808a001606c8005070a2c1a002c0bd014e04d400240bd819203641c28abe800b001c63b80c9014e00dc05e80a7000a00dc00985a90439036606480d9148e0ae455940d9814e0c040038c77014e) (ReplayFast.packedGroup 6 0x1454002412d9b7e07da094c8290191047691e80c6819303241ea85151f120432064d257000a01d432280810f961e2c06485cf0b7e107c94580fa8193001404092571a7203ea040c109028a068c09485c901d607dc92d80c900ea05040a180810095032607d8631028a068c2ee80c70192176c01285c901d604a408481f724b6047409685e3247a012c4d88d270a3621cc0ce827f1ede00dc2dd816b1aa639d2064c5c901d604a408481f701a2051490f85c1028604b41288075028e1e343968323069e03241ea41478b9203ac094810903ee051490f85bf083e04b400284fd097603ea0a2c055025217244e680ea8287001406885c9025203ac0a089cd0096015484580d306a21be407d40818a3610cc659825d22f602020a0c129021207dc06889cd00aa005407d413b8436030a077c4d901cd02060778081006901fe03f80708247048c01b40038006334a05ec003017904de0018f48826b000c776400f8006003a05dc003017502de00180b68127000c049413180060662096c00303dd033600180cc8257000c53a402580060092094c0031c5d049e0018d888243000c7cf411f80063c8208dc003267d03a600180e88233000c8c4411780064532089c003244d0446001947c821f000c95f410d80064db2085c00325a504260018884820f000c61d410380062e4207fc00318b503ee0018b4881f3000c5b340f78006306a078c00315bd03ae0018b3481cf000c61240df80062eda06ec0031861036e00189d481af000c51140d58006277a069c003163103460018b08818f000c59f40c380062a82060c003154d02fe0018ae88173000c57d40af80062b32052c00315f9027e0018bdc8123000c5cf408f8006318a046c00318dd02260018c4e810f000c5be408580062b0a03bc003171101d60018b5c80e7000c4fe4071800627c2037c00314b901a60018a2680cf000c540406380062bca02cc0031569015e0018a3a80ab000c4f3404f80062932020c00314dd00fe0018a1a8077000c546402380062852010c6850f923e843918090800f4dcc00240038006001c02b80211682008c0a187b91e761f0434680d5167a0c04581803b139a2cb408785d124b22d6c96f86c90a46019424793bf0095001e01f80210076000c4e680af0432008c00383010de6010407e8c77008b0b040324041807e015c06a8301259e1f043468021004600ec00189cd015e08643798b751c962e1a01fc021000600ec4e680af0432015c01180d5000e16ac96787bb0e323b9a010c03b0006273405782190046050c3dd871901ba050c3dc8f3b0f760c04001803b139a015c01180d518ee01d40a187bb0e3200ec00189cd015e086463b80570aba09f428e834b23ee0722001c057004600ec06a8dbf0112126c01f851f18d210b488f80030692008481781c9208e00b40798fc1038500861a4880504224f4a001c0d50112447c02b8023007e31a401d80030042016402a8dc301e63f040df400380460354044911f00ae00fc6348005093610b4388841f043208cc6df81430f723cec3dd87870e320c0401d80070c6a027c45690450b8200b42e78d0b055a03cc146833f0a9a4f9c6fa800300363cdca14800d057a2bd2001c1a30a9e4d7c01b85bb0d5e15ac74480690456339422582f31c62019c05f810b07ce3444001403f80ae018c011c057007600fc0438041068a14748678045009e008c1348a72809f36fc1da808f00e5010601f86350076433c6df804123b201bc1da808f09461a041ad81831a3a053a020c041007e021c31a803b219e36fc06a802304d2099c7e2911f208a212c124804f14c216fc6918ee50916031a020c03f010e00ec8678044807f00ec1a280d50c6a433c02081270b7600b42e080c1055a230201dc03f01aa015c0a8803b015e0864038800718e201dc4e992cf0f761c64810819b029227aa03bc05701aa31c401f8151007601c40038057015e086430a919b03ea1eec38c902103360b84322813d22922dd201dcdbf00e200fc06a8085010e21241da82190b4207dc02b8207000a023496787bb0e32408407e803b00ee149c92c8b86811b0214043803f1b7e015c1da820703ee21242d0821900e2035429b827d259e17043dd85cf0e3240840cd82e10fba30b409e89ec810b035431a85bb000e00dc2d78071007e03542b6821900ae36a4845815119664b3c3dd84e90e3201948108ee701e230b492c407180e20e1402b80d5000e378c042808d16163fac59b408d810a01c401f834700ae051c7ed804b01aa378c003864509c240a45974085807e01c41c2805702861eec3c380d51966422c00281db0096039c03b9259167901c602b81430f723cec3dd8301007e03540a880751966001491f87b91e761eec3c38071001a2c141a8811080eb01d42e480c280eb2ccc59b8b0116b62c3a01fc057007e01d404680070b56035496787b91e761eec3c38cb3000a0ae40388ab0807f01d4046808506ee001c2d580d5259e1f043cf87bb0e3202246598219000a1bcc15c82db0c0e00fc1c28ac0807f16ac0a092590ba2157c0ef852d007e019c114835520a60b0c06d4075811a18743228085000e16ac057821900ea1bcc15c9029014901d6003808d0b5601d2052c3851575023600385ab01aa4b3c3dd87190112086415c89e1156e0b8409e8aea810b001c2d580d5259e)) (q (ReplayFast.packedGroup 6 0x5140a480e11e3e02d44914053a4b64ebc04e8717029a1c8c2e2825104be44ac0bd8005825600140a280348097003c318812d0096146c80e811300a6026406c867702c2015602e810280a70a0492e404b801e04b46df801701fe000c06b805301fa12dc38f809d0eea05342648d250b8a0e9412f804b028a051c05b405380060182025c0a7029a15c4075810108c1007e007851b0cee44e2008c0d502da036a007c00f0a9e01f400f8649001e025408e800f8022030c33b800f039a02b4007801100de044c00f80d90c9201e408780f500a500460078347126a024a007c057001e02cc00f831901b2010c81187170e3e1b7c63b91950a46004402a87f30572036a008c1a902b2039a007c04b008631dc007801080af015c084804b003e0c64037834d0cd6038c03d808312ee16ec0588592816702e409d801f00f2381203dc0d90cee15b42b58f15104601ec29f91c480af007c02b808d015305b4020408d857a015a037c6770106194a008c631018a004200fc01f00de059c074406f803e021415c806e810f051447b9142803f20a40b28d69003e05947c580ed02a100c6160806e803f036403c8dbf0152021c06880fd00de125430c801f006600c40a58d250b7e009406785cf0b4e086436487ab0e324ab48c6401f9b7e02342e28d2504be007c05b408d8152036407e8dbf0166007e00f8145011902ce20f8087092a01bc6df80791a1a15c42b683a50b4211143b187b305821b24a1a80f8815336fc054822f06fa0b6416b814b016d01e62e480f700f2036407780dc80f302042e48111035205040598078828320a408f4111823e0d2ca3080fb8b9201f2076c0ed012503762e480dc81e3029c7c540df825a05da035c15f19f5017e02c83d50cee01ac29192570c6219bc1a7805f18ee0af4069406b87aa0364087863124ae0c64388806b083e3ab417c802f029d01ae06c808100d5025ea3083d48107050407d8097021e020a04bc01b0c621774039811101be03e40bb80c502ae02ba041c17301f618c40a0808901e2191c92b801b0c961c8404b8083030701c409e80768107020c98d8dd4812f495c32386850ee6192c3908fad05c20b1c10c80830ae2025c03b40f182e603ec044801b24ae18c42ee80f1057a1934949808481e3006c06281410ca2148c7ad806b083e0af407880d5017e049ca3c80ca82e7495c00d817281f7495c00d80fb02e7060c06940fb803603ec08cc11900e5042e15e80d481f70504323925701121f2408780f48167027407b408d8c6222b4309401b8036147c044c5c9022d01e62e48086803714740a1864724ae1f240bf8079011212e400d809f01a603e45eb82c91c0a05cc305821902a6188c07d401b8286147492b801b021601e40bf80b30242191c1a8808d012a01d2059c6470ca202cc048807501820adc0f080a48113495c00d817f028601dc032808906a202ca03cc0790133019401dc2c1007501e60a1810b021a026492b801b02fe01e2061cbd70582030a03cc18502f6191c03c816580de0b0407c4079a07e01e409c87f90d69026628e81430c8e495c3e48fa70036042c0c390e3083e03a421e8d250b7e36fc2f185e10d0a1dcc9cc8139030a05ec32881bf0132357c2e2816504be09f40674187892a005a085c51f022d03ee8f480248167191c3e48f3b1e7a17fc0c3401b821614740a1851f0036037429280e68037172432685230c6219bc1a792570a3a050c323817f0ca2006c059852501fa078402540b38286191c0bf865101f60784081401b8c8e192c39087c90e4602ec29280b3003609bc05c410b8a3a042c0a1418780d63fd432f417fa19e0e1407441738c8e1f2c3c58172817702ec006417da19e0e1402bc0af0582015a0b9c5fd06b104ae0a3814b0009026604c8e20811f022426c808e822f037c033c2c100cd02f633f87a7061e024a05bcd0d019d02b692b80bc80ab03540428b5700c5010e63b8fb5022e010c33f8fd31f6a015463b802302720c3c16f817302f243fc7668d6280ab31dc7da81170cfe0b7c63b80431f6a19fc08b8fd3015a01541878c77027205cc34490ff1b59015663b80431f6a02dc33f8fd3015a04ac02a81a900e2086c1cd40ad8c2e3ed463b80bd015a3ed463b908b027a06a42e481170c2e1fb449e8068815b04f430b8fa100863ed463b908b0352172408b83470cfe05f410c91e9004a24f418780ad03e201a20bec11720420b7c038404382fa04e4187867f02f20e2432880430acd02de05b80da82fb3ed463b8116818f031c05f821b0075042e085808d0a4a023a075c14d014e3ab400280e1005e4fca02fc18301a6017c8ca80fb00ea0204312928902fa2bba02fc18301a6465405e8565001e03ac247817f010201d43e486b51e76459401283a501d6031c8d5805e830702f4094417f8c8a191c06c807482fb173c0a685be82530af402c40bd821a02f406480d907a902f60648d690252034432480810f923e9c05e41758252034432480c900aa02043e48fa7021a3e2c05380c702fa517c8ac403787ca00da0b8c3ed006d05be1fb803682d70fec01b416987d600da0b1c3f5006d057e1fe803682bb0efc01b415589be00da0a9c4e5006d05462798520829f13cc26240058a2200120a6c4330009052e21b80048293064c0024147898200120a2c4c30009050e28c80048283) (q (ReplayFast.packedGroup 6 0x131c00d4019802a3d6427f8d550031002e011801d0002002c091401d802a359c254801d089604bc2df402781463bda005c027006e002c03540278146057c67c401d803a33ec0b78eee803b01b40b88cf880334ea400e85690aca00fc02881970c9e001c0138018807f005c009403d806e3a3200bc05d02aa005a013c0110115000e01380028027004c51a403ba79e000a01cc01326c500d600987fe8067004c032403180262ed2017c013130500b6009893a8057004c4c540298026263a012c6410005006631f800280230c4c001400f8b72000a006c70f000500167af80e50f6100060018f630006000400285b91e0900160018005013600042d08f970c5a1a9400f800d1092021c2138612800b000c00286a5000616e400040078c5a000a002c00505a2007c89d80058006004c00a81bb001e18b401082d5002200640068025028a001468a8f03000e3a4409293df0156373a012c00300260b54017862d04720c2489e8c1e803300a400040159ec6000a007c021001a004c010801f040a06ec748800f130e25241608013127600544c5400f8696050c98f40018006231c0158001004a33f2000c02b001e00b4000803100323ada018c02b07ae0394357402d80061fc43524019a39a360464d801880573be40b88cfd239a000c0b4817119fa01b47b18ef11b0213fc7828c9b01c6342c783802b046200048c5802c801f00c40078ef88063008c01886c719f900c6011802582de3f1c7784023918e000a007c17100da33f49d48ef0801b003c00640219d56000a00fc01302090076352800280372a1402280139f6a000a007c00f148a26fa007c52b001d0046160898e801f149c4d7400d96423c0a002c0f31f6d000e0028003009e0ae402c400580060324001800d001e3e2c92b851f02e9000e00180110026060c002801a80230e140064005801a010c0018013000a0e1403880770022032c08d83a5003900460068003001e007c700805500ed000e30c80050c920b24008864b0e420b74009800d0086000a008c011000a004c32482c9011e008426c9463007d00860118015020d00460098619000a0084291800d001e0044078854f021e1bd41484011802600440098619000a1924325872105920c640259463018d00868ca800c80270034076800d0042004c01880051c0a024c10c8139004900c6006801326ca433c0904021801a004c9b290cf0037001481f8120802705fc009800d00862a5c00d82b90109006e54b816d026d004e08d9257000a04c2006c013021a006c0398065000a003404f864500790036007800d0042191c06c84d917ad0086248802100b9004e00d810d0c3200140098031011a037c08d864b0e42012a018c0050036043401d8219006215c41d280cb00660332018c013021a006c00280df023600c4034811300fd00c60868619000a004c06f811b0c961c8401d813d0f961dd401c40138036004c018864701b20a42018c01b0026042c41480130036003c0898d2701ae043430c80050c961c8401d804b02a6008610c925c8027043401d8005027a032c36d83a50026007671b8454802704f4007864701b205340538461014206c407f801300b9006e010800f0036001400e80a502fe024403a816d0181007606f8091008201d200dc03502fa1914002801b010a02fc02c82c9003a3eb4702872d027e017a00dc047006a05f40188021001e006c064834b00ae011c1a886ec80af011c0108066808f00d40be8021001e001405780f901a6010681f813900363d34340818102f6377c128855c806b05fc15e80d3015203e2010c021006a04a40694035804200d4020809f057a0292020c057000a00d4702817f0236495c3e48723207e011c164802100be05b415e804080bf02bc15a831f05821c12010c03524ae015c00280210191015e4e6817f00ae03e201ac17f006a03e402b834b28c205fc0904057857a021201ac03500be0d2c04b4035a4ae001407480218c920082019c21b01b500962b8856d068e0c3c0cb8178802705342e280a7076a056c92e40059b7e004c2a7802500ae04b44e68033010200140909243021e0a4492e80f504321c5c0254005a4b6029c0a680050b7e17140308035028a04cc0a480e10c26248c3188d5480af004c2a780fa809740840c182e08067496c01780330442097c2e2814d029e231479540258026153c2e5811f15ae04d442440138b96004c01280b918ee03a2012c5c9139a03749b28116802736fc0098025068e02040258025002602f406e404b825a3cb40378016804b004c2e5811f0172146c63985cb010a020408f80bf01aa018c04e814d1b660172009c5cb0096047c05f801324e2017405d40138b96012c05c80250b96047c0cf8081024e02ec02b80a50c62177471980130af605742dd8dd880af189c32a85d11a46107c0a6928b0a5649d2025c0811b7e012c06f80890132015c037c0d701fa014e029809d014d015e6df80df00ae026428d811901be36fc029809100f2171412c841f027a01f4720806e80f336fc029813d097201e420f807d043215c41d284c900f61dba03ec2e10e2e01ee7d3928b020501e66df80530b7e173c03783a51b8215c2037c13d097213243b787771e761c8416e81030c024b62030c3b31b82499a02bc51b24b6053427185bf0b8a097c0028057199e051c01a40578a36) (ReplayFast.packedGroup 3 0x400280030071001616080048007003c0014005800206ea001c00103760b0400f800301be00a40248205000e00ec01a8033000a00bc4e6805300590016015864501290006008800080070004008800d001e000c4cb4001800e009400780210016004c254800102d6002400a8005007a155c02d8a7f058200c200ac00b002612a4000816b001200dc0518eef055217c401340138016473400a80190036005c01b80131a5e000200dcf751719004e8e6803700da05a40008ef51de604547fd84cd0962004c23d900708c1005e00580191dde028c0b1800100123d940268dcd002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33372 : (runProg 6 (evenMask 217) (s33372,get4 s33372 0) p33372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h24 h28 h30 h44 h46 h56 h64 h80 h84 h90 h91 h106 h107 h114 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u88 := (R u24 Z1182 24)
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33372 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4002 u12 12),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z811,(R Z4992 u106 106),Z811,Z811⟩,⟨(R u44 Z1838 44),Z5680,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u57 Z2941 57),Z7233,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z182,(R Z4295 u90 90),Z182,Z182⟩,⟨Z1119,(R Z5146 u84 84),Z1119,Z1119⟩,⟨(R u71 Z2013 71),Z6149,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3315 u120 120),Z7396,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R Z4591 u107 107),(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨(R u91 Z1387 91),(R Z5329 u90 90),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2325,Z6856,Z2325,Z2325⟩,⟨Z3517,(R Z7757 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z620,(R Z4826 u12 12),Z620,Z620⟩,⟨(R Z1654 u88 88),(R (R Z5542 u106 106) u107 107),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2634,(R Z6996 u28 28),Z2634,Z2634⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4095,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z897 114),Z5034,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1873,(R Z5718 u107 107),Z1873,Z1873⟩,⟨(R u57 Z3021 57),Z7276,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z247,(R Z4431 u106 106),Z247,Z247⟩,⟨(R u7 Z1149 7),(R Z5176 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2067,Z6653,Z2067,Z2067⟩,⟨Z3375,(R Z7469 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z401 1),Z4654,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1470 u30 30),(R (R Z5354 u90 90) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2396 u106 106),(R Z6891 u28 28),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3570,Z7824,Z3570,Z3570⟩⟩,⟨⟨Z651,(R (R (R Z4859 u12 12) u106 106) u107 107),Z651,Z651⟩,⟨(R u65 Z1703 65),Z5587,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2666,Z7035,Z2666,Z2666⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4155 u84 84) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z976 24),(R (R Z5077 u84 84) u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1931,(R Z5763 u106 106),Z1931,Z1931⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7300 u80 80),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z295,(R Z4474 u106 106),Z295,Z295⟩,⟨(R u56 (R u24 Z1200 24) 56),Z5230,(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨(R u121 Z2126 121),Z6734,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3422,(R Z7590 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4742 u12 12) u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 Z1530 126),(R (R Z5381 u90 90) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2437,Z6915,Z2437,Z2437⟩,Z3633⟩,⟨⟨(R Z700 u80 80),(R Z4896 u12 12),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1787,(R Z5612 u106 106),Z1787,Z1787⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z7074 u80 80),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4219 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1058 117),(R Z5115 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1975 u118 118),(R Z5810 u107 107),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3245,(R Z7356 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R u71 Z320 71),Z4551,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5267,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u44 Z2248 44),(R Z6786 u80 80),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3458,(R Z7649 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u91 Z522 91),(R Z4776 u12 12),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1584 91),(R Z5511 u106 106),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6933 u80 80),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3675⟩,⟨⟨(R u71 Z742 71),Z4936,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1821,(R Z5654 u107 107),Z1821,Z1821⟩,⟨(R u117 Z2865 117),Z7165,(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4014 u12 12) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z828 1),Z5001,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1850,Z5688,Z1850,Z1850⟩,⟨(R u57 Z2947 57),(R Z7255 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z190 u84 84),Z4371,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1127 u118 118),(R (R Z5150 u84 84) u106 106),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2021 71),Z6247,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3326,(R Z7421 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z341 7),(R Z4603 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1391 91),(R Z5338 u90 90),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2339,Z6864,Z2339,Z2339⟩,⟨Z3525,(R Z7766 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z628,(R Z4830 u12 12),Z628,Z628⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5549 u106 106),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2646,Z7004,Z2646,Z2646⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4122 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,(R (R Z5057 u84 84) u90 90),Z924,Z924⟩,⟨(R Z1897 u53 53),Z5727,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z3045 121),Z7282,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z269,(R Z4436 u107 107),Z269,Z269⟩,⟨(R u71 Z1172 71),(R Z5195 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2077 u120 120),Z6705,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3382,(R Z7480 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z421 65),Z4667,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1476,(R Z5361 u90 90),Z1476,Z1476⟩,⟨Z2407,Z6895,Z2407,Z2407⟩,⟨Z3594,Z7831,Z3594,Z3594⟩⟩,⟨⟨Z657,(R (R Z4866 u12 12) u106 106),Z657,Z657⟩,⟨Z1734,Z5591,Z1734,Z1734⟩,⟨(R u56 Z2683 56),Z7055,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4171 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z983 24),(R (R Z5081 u84 84) u90 90),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z1950 u46 46),(R Z5772 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7314,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4480 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),(R Z5238 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2161 u46 46),Z6750,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3428,(R Z7595 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z487 u90 90),(R Z4750 u12 12),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u126 Z1542 126),(R (R Z5388 u90 90) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2451,Z6919,Z2451,Z2451⟩,Z3642⟩,⟨⟨(R Z704 u80 80),(R Z4907 u84 84),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1791,(R Z5618 u107 107),Z1791,Z1791⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7082,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4247,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1067 117),(R Z5119 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1984 7),Z5830,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3257,(R Z7361 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z325 71),(R Z4557 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1372 91),(R Z5275 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u44 Z2256 44),(R Z6796 u28 28),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3472,(R Z7735 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z574,(R (R Z4788 u12 12) u90 90),Z574,Z574⟩,⟨(R u91 Z1590 91),(R Z5522 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u114 Z2602 114),(R Z6939 u80 80),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3691⟩,⟨⟨(R u71 Z749 71),(R Z4951 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1825,Z5662,Z1825,Z1825⟩,⟨(R Z2876 u120 120),Z7183,(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4052 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R (R Z5012 u106 106) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1857,Z5707,Z1857,Z1857⟩,⟨(R u121 Z2963 121),Z7264,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4391,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u24 (R u7 Z1135 7) 24),(R (R Z5157 u84 84) u107 107),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R u56 Z2036 56),(R Z6325 u80 80),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3351,(R (R Z7448 u28 28) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z361 71),(R Z4616 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1427 91),(R (R Z5342 u90 90) u106 106),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2346 u125 125),Z6876,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3547,Z7798,Z3547,Z3547⟩⟩,⟨⟨Z635,(R (R Z4839 u12 12) u106 106),Z635,Z635⟩,⟨(R u1 Z1672 1),(R Z5557 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2656,Z7017,Z2656,Z2656⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4135 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z943 u27 27),(R Z5062 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u117 Z1903 117),Z5736,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7290,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z287,Z4450,Z287,Z287⟩,⟨(R u24 Z1187 24),(R (R Z5199 u90 90) u107 107),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2081 u120 120),(R Z6716 u80 80),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3388,(R Z7491 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z428 65),Z4703,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1485,(R Z5365 u90 90),Z1485,Z1485⟩,⟨Z2422,Z6900,Z2422,Z2422⟩,⟨Z3610,Z7847,Z3610,Z3610⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4871 u12 12) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u114 Z1741 114),(R Z5598 u106 106),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R Z2690 u50 50),Z7060,(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4187 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R Z5102 u84 84),Z1023,Z1023⟩,⟨Z1955,(R Z5789 u107 107),Z1955,Z1955⟩,⟨(R u126 Z3209 126),Z7330,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4506,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5248 u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u44 Z2197 44),Z6761,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3445,Z7615,Z3445,Z3445⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4756 u12 12) u84 84),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1557,(R Z5395 u90 90),Z1557,Z1557⟩,⟨(R u44 Z2459 44),Z6924,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3649⟩,⟨⟨(R u7 Z713 7),(R Z4914 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1813 u107 107),Z5625,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 Z2830 56),(R Z7135 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3877⟩⟩,⟨⟨⟨Z141,(R Z4264 u90 90),Z141,Z141⟩,⟨(R u24 Z1079 24),(R (R Z5128 u84 84) u106 106),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u7 Z1992 7),Z5868,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3261 u125 125),Z7378,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4563 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1376 91),(R Z5280 u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6806,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3495,(R Z7743 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z4794 u12 12) u90 90),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u91 Z1597 91),Z5530,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z6944 u80 80),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,Z3708⟩,⟨⟨Z773,Z4977,Z773,Z773⟩,⟨(R u44 Z1829 44),(R Z5667 u106 106),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 (R u24 Z2888 24) 56),(R Z7197 u80 80),(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩,(R (R Z3978 u12 12) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4071,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,(R Z5024 u107 107),Z864,Z864⟩,⟨(R Z1868 u108 108),(R Z5712 u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7271,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4422,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5164 u84 84) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2052,(R Z6411 u28 28),Z2052,Z2052⟩,⟨Z3357,(R Z7461 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z387,Z4623,Z387,Z387⟩,⟨Z1447,(R Z5350 u90 90),Z1447,Z1447⟩,⟨(R u126 Z2384 126),(R Z6886 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3564,Z7810,Z3564,Z3564⟩⟩,⟨⟨Z646,(R Z4847 u12 12),Z646,Z646⟩,⟨(R u65 Z1692 65),Z5565,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2661 u113 113),Z7024,(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4142 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),(R Z5066 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1919,(R (R Z5756 u106 106) u107 107),Z1919,Z1919⟩,⟨Z3115,(R Z7295 u80 80),Z3115,Z3115⟩⟩,⟨⟨Z291,Z4466,Z291,Z291⟩,⟨(R u56 (R u24 Z1195 24) 56),Z5223,(R u56 (R u24 Z1195 24) 56),(R u56 (R u24 Z1195 24) 56)⟩,⟨(R u57 Z2089 57),Z6724,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3413,(R Z7529 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z440,(R (R Z4733 u12 12) u84 84),Z440,Z440⟩,⟨(R Z1496 u125 125),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2429,Z6909,Z2429,Z2429⟩,Z3618⟩,⟨⟨Z687,(R Z4881 u12 12),Z687,Z687⟩,⟨(R u114 Z1757 114),Z5607,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u114 Z2706 114),(R Z7068 u80 80),(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4203,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1049 u53 53),(R Z5107 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1965,(R Z5797 u107 107),Z1965,Z1965⟩,⟨(R Z3232 u64 64),Z7337,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4523,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1280 121),Z5256,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2243 44),Z6776,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3452,Z7630,Z3452,Z3452⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4766 u12 12) u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u91 Z1580 91),(R Z5410 u90 90),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6929,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3665⟩,⟨⟨(R u7 Z720 7),Z4924,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1817 u107 107),Z5637,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2851 u53 53),Z7156,(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3881⟩⟩,⟨⟨⟨Z164,(R (R Z4275 u90 90) u106 106),Z164,Z164⟩,⟨(R Z1101 u30 30),(R Z5136 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1997 7),Z6031,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3294 126),Z7385,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4583 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1381 91),Z5290,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2318 u46 46),(R Z6840 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3503,(R Z7749 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z4816 u12 12) u106 106),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u24 Z1614 24),Z5534,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2620,Z6968,Z2620,Z2620⟩,Z3718⟩,⟨⟨(R Z781 u12 12),Z4983,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1834,(R Z5673 u107 107),Z1834,Z1834⟩,⟨(R u57 Z2937 57),Z7208,(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z3994 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4006 u12 12),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R Z4993 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1845,Z5682,Z1845,Z1845⟩,⟨(R u57 Z2943 57),Z7236,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z185,(R Z4307 u90 90),Z185,Z185⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5147 u84 84),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u71 Z2016 71),Z6209,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,(R Z7398 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z338 7),(R Z4594 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1388 91),(R (R Z5330 u90 90) u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2332,Z6858,Z2332,Z2332⟩,⟨Z3519,(R Z7760 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z621,(R Z4827 u12 12),Z621,Z621⟩,⟨(R Z1655 u80 80),(R Z5543 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2635,(R Z6999 u28 28),Z2635,Z2635⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4103,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z909 114),Z5040,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1893,(R Z5720 u107 107),Z1893,Z1893⟩,⟨(R u57 Z3029 57),Z7277,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z265,(R Z4432 u106 106),Z265,Z265⟩,⟨(R u71 Z1167 71),(R Z5177 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2069,Z6661,Z2069,Z2069⟩,⟨Z3376,(R Z7472 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z410,Z4655,Z410,Z410⟩,⟨(R Z1471 u30 30),(R Z5355 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2401,Z6892,Z2401,Z2401⟩,⟨Z3589,Z7825,Z3589,Z3589⟩⟩,⟨⟨Z652,(R (R Z4860 u12 12) u106 106),Z652,Z652⟩,⟨(R Z1706 u113 113),(R Z5588 u106 106),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u56 Z2671 56),Z7048,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4162 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z977 24),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1937,(R Z5766 u106 106),Z1937,Z1937⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7301 u80 80),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z296,(R Z4477 u107 107),Z296,Z296⟩,⟨(R u56 (R u24 Z1201 24) 56),Z5233,(R u56 (R u24 Z1201 24) 56),(R u56 (R u24 Z1201 24) 56)⟩,⟨(R u121 Z2128 121),Z6735,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3424,(R Z7591 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z462 u12 12),(R Z4744 u12 12),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1535 126),(R (R Z5382 u90 90) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2448 u107 107),Z6916,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3635⟩,⟨⟨(R Z701 u80 80),(R Z4903 u12 12),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1788,(R Z5615 u106 106),Z1788,Z1788⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7075 u80 80),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4223,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1060,(R Z5116 u84 84),Z1060,Z1060⟩,⟨(R Z1976 u118 118),(R Z5816 u107 107),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3246,(R Z7357 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4554 u106 106) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1368 91),(R (R Z5268 u106 106) u107 107),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u44 Z2250 44),(R Z6788 u80 80),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3469,(R Z7650 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u91 Z525 91),(R Z4777 u12 12),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1585 91),(R Z5512 u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2504 u80 80),(R (R Z6936 u28 28) u80 80),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3677⟩,⟨⟨(R u71 Z745 71),(R Z4941 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,Z5655,Z1822,Z1822⟩,⟨(R u117 Z2866 117),(R Z7173 u80 80),(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4022 u12 12),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z840 65),(R Z5002 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1851,Z5691,Z1851,Z1851⟩,⟨(R u57 Z2948 57),Z7258,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z191 u84 84),Z4379,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z5152 u84 84) u106 106),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u71 Z2022 71),Z6269,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3333,(R (R Z7424 u28 28) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R Z4604 u107 107),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨(R u91 Z1392 91),(R Z5339 u90 90),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2342 u125 125),Z6866,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3528,Z7777,Z3528,Z3528⟩⟩,⟨⟨Z629,(R Z4831 u12 12),Z629,Z629⟩,⟨Z1659,(R Z5550 u106 106),Z1659,Z1659⟩,⟨Z2647,Z7006,Z2647,Z2647⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4123 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z938 u27 27),(R Z5059 u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1899,Z5730,Z1899,Z1899⟩,⟨(R u121 Z3046 121),Z7284,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z270,Z4439,Z270,Z270⟩,⟨(R u71 Z1174 71),(R Z5196 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2078,Z6713,Z2078,Z2078⟩,⟨Z3384,(R Z7481 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z422 65),Z4668,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1478,(R Z5362 u90 90),Z1478,Z1478⟩,⟨Z2413,Z6896,Z2413,Z2413⟩,⟨Z3595,Z7832,Z3595,Z3595⟩⟩,⟨⟨Z663,(R (R Z4867 u12 12) u106 106),Z663,Z663⟩,⟨(R Z1735 u50 50),Z5593,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u56 Z2684 56),Z7056,(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4182 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z986,(R (R Z5083 u84 84) u90 90),Z986,Z986⟩,⟨Z1951,(R Z5773 u106 106),Z1951,Z1951⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7320,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4486,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1245 57),Z5239,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u44 Z2191 44),Z6751,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3430,(R Z7596 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z4751 u12 12) u84 84),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u126 Z1546 126),(R (R Z5389 u90 90) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2452 u107 107),Z6920,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3644⟩,⟨⟨Z705,(R Z4910 u84 84),Z705,Z705⟩,⟨Z1792,(R Z5620 u107 107),Z1792,Z1792⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7097 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4251,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,(R Z5120 u84 84),Z1070,Z1070⟩,⟨(R u7 Z1986 7),Z5837,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3258 u125 125),Z7364,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4559 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1373 91),(R Z5276 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u44 Z2259 44),Z6799,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3475,(R Z7738 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z580,(R (R (R Z4789 u12 12) u90 90) u106 106),Z580,Z580⟩,⟨(R u91 Z1591 91),(R Z5523 u107 107),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R Z6940 u80 80),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z3692⟩,⟨⟨(R u71 Z751 71),Z4968,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u44 Z1826 44),(R (R Z5663 u106 106) u107 107),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 (R u24 Z2882 24) 56),Z7186,(R u56 (R u24 Z2882 24) 56),(R u56 (R u24 Z2882 24) 56)⟩,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4055,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R Z5014 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1860,(R (R Z5708 u106 106) u107 107),Z1860,Z1860⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z7265,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4403,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u24 (R u7 Z1137 7) 24),(R (R Z5158 u84 84) u107 107),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨(R u56 Z2042 56),(R Z6329 u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3352,(R (R Z7450 u28 28) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z364 71),(R Z4618 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1430 91),(R (R Z5343 u90 90) u107 107),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2347 u125 125),Z6881,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3548,Z7800,Z3548,Z3548⟩⟩,⟨⟨Z638,(R (R Z4840 u12 12) u107 107),Z638,Z638⟩,⟨(R u1 Z1674 1),(R Z5558 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2657,Z7019,Z2657,Z2657⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4136 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z954 91),(R (R Z5063 u84 84) u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1905 117),Z5745,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7292,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z288,Z4451,Z288,Z288⟩,⟨(R u56 (R u24 Z1189 24) 56),(R Z5200 u90 90),(R u56 (R u24 Z1189 24) 56),(R u56 (R u24 Z1189 24) 56)⟩,⟨(R Z2082 u120 120),Z6717,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3390,Z7494,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z430 65),Z4707,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1487,(R Z5368 u90 90),Z1487,Z1487⟩,⟨Z2423,Z6903,Z2423,Z2423⟩,⟨Z3611,Z7852,Z3611,Z3611⟩⟩,⟨⟨Z683,(R (R Z4874 u12 12) u107 107),Z683,Z683⟩,⟨(R u114 Z1744 114),(R Z5599 u107 107),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 Z2694 114),Z7061,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4191 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,(R Z5104 u84 84),Z1044,Z1044⟩,⟨Z1957,(R Z5791 u107 107),Z1957,Z1957⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z7333 u28 28),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4508,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5249 u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u44 Z2198 44),(R Z6764 u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3446,Z7616,Z3446,Z3446⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R (R Z4758 u12 12) u84 84) u106 106),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1569,(R Z5396 u90 90),Z1569,Z1569⟩,⟨(R u44 Z2461 44),Z6925,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3651⟩,⟨⟨(R u7 Z714 7),(R Z4916 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1814,Z5630,Z1814,Z1814⟩,⟨(R u56 Z2832 56),Z7143,(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3878⟩⟩,⟨⟨⟨Z160,(R Z4266 u90 90),Z160,Z160⟩,⟨(R u24 Z1080 24),(R (R Z5129 u84 84) u107 107),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u7 Z1993 7),Z6001,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3263 u125 125),Z7380,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4564 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1377 91),(R Z5283 u107 107),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2295,(R Z6808 u28 28),Z2295,Z2295⟩,⟨Z3498,(R Z7745 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z4797 u12 12) u90 90),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u91 Z1598 91),Z5531,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z6945 u80 80),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3710⟩,⟨⟨Z774,Z4978,Z774,Z774⟩,⟨Z1831,(R Z5670 u106 106),Z1831,Z1831⟩,⟨(R u56 (R u24 Z2897 24) 56),(R Z7200 u80 80),(R u56 (R u24 Z2897 24) 56),(R u56 (R u24 Z2897 24) 56)⟩,(R Z3982 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4083 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z875,(R Z5027 u107 107),Z875,Z875⟩,⟨(R Z1869 u108 108),(R Z5715 u106 106),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z3018,Z7272,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4427,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5165 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2057,(R Z6551 u28 28),Z2057,Z2057⟩,⟨Z3359,(R Z7463 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z389 1),Z4631,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1459,(R Z5351 u90 90),Z1459,Z1459⟩,⟨(R u126 Z2388 126),Z6887,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3566,Z7811,Z3566,Z3566⟩⟩,⟨⟨Z647,(R Z4848 u12 12),Z647,Z647⟩,⟨(R u65 Z1694 65),Z5570,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2662 u113 113),Z7026,(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4150 u84 84) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z971 24),(R Z5071 u84 84),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1924,(R (R Z5759 u106 106) u107 107),Z1924,Z1924⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7297 u28 28) u80 80),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z292,Z4467,Z292,Z292⟩,⟨(R u24 Z1196 24),Z5224,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u57 Z2095 57),Z6725,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3415,(R Z7568 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z446,(R Z4738 u12 12),Z446,Z446⟩,⟨(R Z1497 u125 125),(R (R Z5375 u90 90) u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2430,Z6911,Z2430,Z2430⟩,Z3619⟩,⟨⟨Z695,(R Z4882 u12 12),Z695,Z695⟩,⟨(R Z1760 u106 106),(R (R Z5608 u106 106) u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7069 u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4211,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1053 117),(R Z5110 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1971 u118 118),(R Z5800 u107 107),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z3233 u64 64),Z7338,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4527,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5258 u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 Z2244 44),Z6777,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3454,Z7631,Z3454,Z3454⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z4771 u12 12),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1581,(R Z5411 u90 90),Z1581,Z1581⟩,⟨Z2482,Z6930,Z2482,Z2482⟩,Z3670⟩,⟨⟨(R u7 Z722 7),(R Z4928 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,Z5645,Z1818,Z1818⟩,⟨(R u117 Z2862 117),Z7157,(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3882⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4279 u90 90) u107 107),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1107,(R (R Z5138 u84 84) u106 106),Z1107,Z1107⟩,⟨(R u71 Z2007 71),Z6081,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3302 126),Z7389,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z334,(R Z4584 u106 106),Z334,Z334⟩,⟨(R u91 Z1384 91),Z5296,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2319 u46 46),(R Z6841 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3505,(R Z7751 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z599,(R (R Z4817 u12 12) u107 107),Z599,Z599⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5535,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2623,(R Z6972 u28 28),Z2623,Z2623⟩,Z3725⟩,⟨⟨Z782,Z4984,Z782,Z782⟩,⟨(R u44 Z1835 44),(R Z5675 u107 107),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u57 Z2938 57),(R Z7217 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z3995 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4010 u12 12) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),Z4994,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1847,Z5685,Z1847,Z1847⟩,⟨(R u57 Z2944 57),(R Z7252 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4308 u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R (R Z5148 u84 84) u106 106) u107 107),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u71 Z2018 71),Z6213,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,(R (R Z7413 u28 28) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z339 7),(R Z4595 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1389 91),(R (R Z5331 u90 90) u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2334,Z6860,Z2334,Z2334⟩,⟨Z3521,(R Z7761 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z625,(R (R Z4828 u12 12) u106 106),Z625,Z625⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5544 u106 106),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2644,Z7002,Z2644,Z2644⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4115,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5049,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1894 u53 53),(R Z5723 u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z3030 57),Z7278,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z267,(R Z4434 u107 107),Z267,Z267⟩,⟨(R u71 Z1169 71),(R Z5185 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2071,Z6677,Z2071,Z2071⟩,⟨Z3378,(R Z7473 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z415 65),Z4665,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1472 u30 30),(R Z5356 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2402,Z6893,Z2402,Z2402⟩,⟨Z3591,Z7826,Z3591,Z3591⟩⟩,⟨⟨Z653,(R (R Z4861 u12 12) u106 106),Z653,Z653⟩,⟨Z1712,(R Z5589 u107 107),Z1712,Z1712⟩,⟨(R u56 Z2672 56),Z7051,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4163 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z980,(R (R (R Z5079 u84 84) u90 90) u107 107),Z980,Z980⟩,⟨(R Z1945 u46 46),(R Z5767 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7302 u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z298,(R Z4478 u107 107),Z298,Z298⟩,⟨(R u24 Z1203 24),Z5235,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6740,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3425,(R Z7592 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z467,(R Z4746 u12 12),Z467,Z467⟩,⟨(R u126 Z1536 126),(R (R Z5383 u90 90) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2449 u107 107),(R Z6917 u80 80),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3637⟩,⟨⟨(R Z702 u80 80),(R Z4904 u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1789,(R Z5616 u106 106),Z1789,Z1789⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z7077 u80 80),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4227,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1062 117),(R (R Z5117 u84 84) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1977,Z5818,Z1977,Z1977⟩,⟨Z3254,(R Z7359 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4555 u106 106) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1369 91),(R Z5269 u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u44 Z2253 44),(R Z6791 u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3470,Z7671,Z3470,Z3470⟩⟩,⟨⟨(R u91 Z531 91),(R Z4782 u12 12),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1586 91),Z5513,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z6937 u80 80),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3689⟩,⟨⟨(R u71 Z746 71),(R Z4944 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u44 Z1823 44),Z5658,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2868,Z7176,Z2868,Z2868⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4042 u12 12),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z843 65),(R Z5003 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1854,Z5692,Z1854,Z1854⟩,⟨(R u121 Z2956 121),Z7260,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4383 u106 106),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1129,(R (R Z5155 u84 84) u106 106),Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z6271,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3335,(R (R Z7446 u28 28) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z343 7),(R Z4614 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1393 91),(R Z5340 u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2344 u125 125),Z6867,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3531,Z7780,Z3531,Z3531⟩⟩,⟨⟨Z631,(R Z4836 u12 12),Z631,Z631⟩,⟨(R u1 Z1663 1),(R Z5551 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2648,Z7007,Z2648,Z2648⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4127 u84 84) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,(R Z5060 u84 84),Z940,Z940⟩,⟨(R u117 Z1900 117),Z5731,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7285,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z271,Z4442,Z271,Z271⟩,⟨(R u71 Z1175 71),(R Z5197 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2079 u120 120),Z6714,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3385,(R Z7482 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z424 65),Z4670,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1479,(R (R Z5363 u90 90) u106 106),Z1479,Z1479⟩,⟨Z2415,Z6898,Z2415,Z2415⟩,⟨Z3596,Z7835,Z3596,Z3596⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4868 u12 12) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1736 u50 50),Z5596,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u56 Z2685 56),(R Z7058 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4183 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z989 24),(R (R Z5086 u84 84) u90 90),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1952,(R Z5781 u106 106),Z1952,Z1952⟩,⟨(R u126 Z3202 126),(R Z7322 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4487,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1253 57),Z5245,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u44 Z2194 44),Z6757,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3441,Z7605,Z3441,Z3441⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R (R Z4752 u12 12) u84 84) u90 90),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R Z1547 u90 90),(R Z5390 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2453 u107 107),(R Z6922 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3645⟩,⟨⟨(R u7 Z707 7),(R (R Z4912 u84 84) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1794,(R Z5623 u107 107),Z1794,Z1794⟩,⟨(R u62 Z2792 62),(R Z7130 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4259 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R Z5122 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z5845,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3259 u125 125),Z7365,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4560 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1374 91),(R Z5277 u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6800,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3489,(R Z7740 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z586,(R (R (R Z4790 u12 12) u90 90) u107 107),Z586,Z586⟩,⟨(R u91 Z1592 91),Z5524,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z6941 u80 80),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3696⟩,⟨⟨Z761,(R Z4970 u107 107),Z761,Z761⟩,⟨(R u44 Z1827 44),(R Z5664 u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 Z2884 56),(R Z7193 u80 80),(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R Z3974 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4059 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z5019 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1863,(R Z5709 u106 106),Z1863,Z1863⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7266,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4415,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R (R Z5160 u84 84) u107 107),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨(R u56 Z2044 56),(R Z6337 u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3353,(R (R Z7451 u28 28) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z367 71),(R Z4619 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1439,(R Z5344 u90 90),Z1439,Z1439⟩,⟨(R u126 Z2377 126),Z6884,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3550,Z7802,Z3550,Z3550⟩⟩,⟨⟨Z641,(R Z4841 u12 12),Z641,Z641⟩,⟨(R u1 Z1675 1),Z5561,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2658,Z7020,Z2658,Z2658⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4138 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z958 91),(R (R Z5064 u84 84) u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1909 117),(R (R Z5753 u106 106) u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z3071,(R Z7293 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z289,Z4462,Z289,Z289⟩,⟨(R u56 (R u24 Z1191 24) 56),(R Z5206 u90 90),(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨Z2083,Z6718,Z2083,Z2083⟩,⟨Z3405,(R Z7502 u28 28),Z3405,Z3405⟩⟩,⟨⟨(R u65 Z431 65),Z4730,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1490,(R Z5371 u90 90),Z1490,Z1490⟩,⟨Z2425,Z6905,Z2425,Z2425⟩,Z3613⟩,⟨⟨Z684,(R (R Z4875 u12 12) u107 107),Z684,Z684⟩,⟨(R u114 Z1750 114),Z5601,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 Z2695 114),Z7063,(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4199,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1046 u53 53),(R (R Z5105 u84 84) u106 106),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1961,(R Z5794 u107 107),Z1961,Z1961⟩,⟨Z3211,Z7334,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z314 7),(R Z4515 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5250,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2207,Z6767,Z2207,Z2207⟩,⟨Z3447,Z7624,Z3447,Z3447⟩⟩,⟨⟨Z493,(R (R (R Z4759 u12 12) u84 84) u107 107),Z493,Z493⟩,⟨(R Z1574 u27 27),(R Z5401 u90 90),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2463,Z6926,Z2463,Z2463⟩,Z3661⟩,⟨⟨(R u7 Z716 7),(R Z4919 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1815 u107 107),Z5633,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2833 56),Z7145,(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3879⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4267 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1082,(R Z5130 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z6017,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3291 126),Z7381,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4571 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1378 91),(R Z5284 u107 107),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2310,Z6811,Z2310,Z2310⟩,⟨Z3500,(R Z7746 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4798 u12 12) u90 90),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1603,(R Z5532 u106 106),Z1603,Z1603⟩,⟨Z2613,Z6959,Z2613,Z2613⟩,Z3713⟩,⟨⟨(R Z779 u12 12),Z4979,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u44 Z1832 44),(R Z5671 u106 106),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R u56 Z2899 56) u64 64),Z7202,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,(R Z3983 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4087 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z885,(R Z5028 u107 107),Z885,Z885⟩,⟨(R Z1870 u108 108),(R Z5716 u106 106),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z3019 57),Z7273,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4429 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5167 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2058,Z6633,Z2058,Z2058⟩,⟨Z3372,(R Z7465 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z392 1),Z4643,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,(R Z5352 u90 90),Z1461,Z1461⟩,⟨(R u126 Z2390 126),Z6888,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3568,Z7818,Z3568,Z3568⟩⟩,⟨⟨Z649,(R (R Z4849 u12 12) u106 106),Z649,Z649⟩,⟨(R u65 Z1698 65),Z5579,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2663 u113 113),Z7028,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4151 u84 84) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,(R Z5072 u84 84),Z973,Z973⟩,⟨Z1925,(R (R Z5760 u106 106) u107 107),Z1925,Z1925⟩,⟨(R Z3119 u122 122),(R Z7298 u80 80),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z293,Z4469,Z293,Z293⟩,⟨(R u56 (R u24 Z1197 24) 56),(R Z5225 u106 106),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨(R u57 Z2097 57),Z6732,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3417,(R Z7588 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z459,(R Z4739 u12 12),Z459,Z459⟩,⟨(R Z1498 u125 125),(R (R Z5377 u90 90) u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2431,Z6912,Z2431,Z2431⟩,Z3620⟩,⟨⟨Z696,(R Z4887 u12 12),Z696,Z696⟩,⟨Z1765,(R Z5609 u106 106),Z1765,Z1765⟩,⟨(R u117 Z2761 117),(R (R Z7072 u28 28) u80 80),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4215 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,(R Z5113 u84 84),Z1054,Z1054⟩,⟨(R Z1973 u118 118),(R Z5801 u107 107),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z3234 u64 64),Z7340,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4535,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5259 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u44 Z2245 44),(R Z6779 u80 80),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3455,(R Z7646 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z4774 u12 12) u106 106),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1582,(R Z5417 u90 90),Z1582,Z1582⟩,⟨Z2488,Z6931,Z2488,Z2488⟩,Z3671⟩,⟨⟨(R u7 Z723 7),Z4929,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1819,Z5652,Z1819,Z1819⟩,⟨(R u117 Z2863 117),Z7158,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3883⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4283 u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1108,(R Z5140 u84 84),Z1108,Z1108⟩,⟨(R u71 Z2010 71),Z6089,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3303 126),Z7390,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4586 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1385 91),Z5312,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2320 u46 46),(R Z6843 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3506,(R Z7752 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z609,(R Z4819 u12 12),Z609,Z609⟩,⟨Z1633,Z5540,Z1633,Z1633⟩,⟨Z2630,Z6976,Z2630,Z2630⟩,Z3726⟩,⟨⟨(R Z783 u12 12),Z4989,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u44 Z1836 44),(R Z5678 u107 107),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u57 Z2939 57),Z7220,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z3999 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4011 u12 12) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z5000,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1848,Z5686,Z1848,Z1848⟩,⟨(R u57 Z2946 57),(R Z7254 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z189,(R Z4311 u90 90),Z189,Z189⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5149 u84 84) u106 106),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u71 Z2019 71),Z6245,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3322,(R Z7418 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R Z4596 u107 107),(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨(R u91 Z1390 91),(R Z5332 u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2336,Z6861,Z2336,Z2336⟩,⟨Z3524,(R Z7762 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z626,(R (R Z4829 u12 12) u107 107),Z626,Z626⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5546 u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2645,Z7003,Z2645,Z2645⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4119,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,Z5056,Z917,Z917⟩,⟨(R Z1895 u53 53),(R Z5724 u107 107),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u57 Z3032 57),Z7281,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z268,(R Z4435 u107 107),Z268,Z268⟩,⟨(R u71 Z1171 71),(R Z5192 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2074,Z6685,Z2074,Z2074⟩,⟨Z3380,(R Z7474 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z418 65),Z4666,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1475,(R Z5358 u90 90),Z1475,Z1475⟩,⟨Z2404,Z6894,Z2404,Z2404⟩,⟨Z3593,Z7830,Z3593,Z3593⟩⟩,⟨⟨Z654,(R (R Z4863 u12 12) u106 106),Z654,Z654⟩,⟨Z1723,Z5590,Z1723,Z1723⟩,⟨(R u56 Z2673 56),Z7054,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4164 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z982 24),(R (R Z5080 u84 84) u90 90),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z1948 u46 46),(R Z5769 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7305 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4479 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1235,(R Z5237 u106 106),Z1235,Z1235⟩,⟨(R u44 Z2151 44),Z6741,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3427,(R Z7594 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z477,(R Z4749 u12 12),Z477,Z477⟩,⟨(R u126 Z1541 126),(R (R Z5385 u90 90) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2450 u107 107),Z6918,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3641⟩,⟨⟨Z703,(R (R Z4905 u84 84) u90 90),Z703,Z703⟩,⟨Z1790,(R Z5617 u107 107),Z1790,Z1790⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z7079 u80 80),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4235,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1064 117),(R (R Z5118 u84 84) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1981 7),Z5821,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3255,(R Z7360 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4556 u106 106) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1370 91),(R Z5270 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u44 Z2254 44),Z6794,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3471,Z7679,Z3471,Z3471⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4787 u12 12) u90 90),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1588,Z5519,Z1588,Z1588⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z6938 u80 80),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3690⟩,⟨⟨(R u71 Z748 71),(R Z4950 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1824,Z5661,Z1824,Z1824⟩,⟨Z2869,Z7179,Z2869,Z2869⟩,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4046 u12 12),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z5010,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1856,Z5700,Z1856,Z1856⟩,⟨(R u121 Z2957 121),Z7263,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z194,(R Z4387 u107 107),Z194,Z194⟩,⟨(R u24 (R u7 Z1132 7) 24),(R (R Z5156 u84 84) u106 106),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨Z2030,Z6273,Z2030,Z2030⟩,⟨Z3341,(R (R Z7447 u28 28) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R Z4615 u107 107),(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,⟨(R u91 Z1426 91),(R Z5341 u90 90),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2345 u125 125),Z6875,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3545,Z7782,Z3545,Z3545⟩⟩,⟨⟨Z632,(R Z4837 u12 12),Z632,Z632⟩,⟨(R u1 Z1666 1),(R Z5552 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2649,Z7016,Z2649,Z2649⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4128 u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z942 u27 27),(R Z5061 u84 84),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1902,Z5733,Z1902,Z1902⟩,⟨(R u121 Z3055 121),Z7286,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z284,Z4443,Z284,Z284⟩,⟨(R u24 Z1184 24),(R (R Z5198 u90 90) u106 106),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R Z2080 u120 120),Z6715,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3386,(R Z7488 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z427 65),Z4671,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1484,(R (R Z5364 u90 90) u107 107),Z1484,Z1484⟩,⟨Z2420,Z6899,Z2420,Z2420⟩,⟨Z3609,Z7846,Z3609,Z3609⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4869 u12 12) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1739,Z5597,Z1739,Z1739⟩,⟨Z2686,Z7059,Z2686,Z2686⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4186 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z994 u28 28),(R (R Z5087 u84 84) u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1954,(R Z5788 u106 106),Z1954,Z1954⟩,⟨(R u126 Z3203 126),Z7326,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z307 7),Z4495,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u57 Z1254 57),Z5247,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u44 Z2196 44),Z6759,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3443,Z7613,Z3443,Z3443⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4755 u12 12) u84 84),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1553,(R Z5392 u90 90),Z1553,Z1553⟩,⟨Z2454,Z6923,Z2454,Z2454⟩,Z3647⟩,⟨⟨(R u7 Z710 7),(R Z4913 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1797,(R Z5624 u107 107),Z1797,Z1797⟩,⟨Z2825,(R Z7132 u28 28),Z2825,Z2825⟩,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4263 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u24 Z1077 24),(R Z5125 u84 84),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u7 Z1990 7),Z5852,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3260 u125 125),Z7377,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4562 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1375 91),(R Z5278 u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6801,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3491,(R Z7741 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z4792 u12 12) u90 90),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1595,Z5525,Z1595,Z1595⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z6943 u80 80),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3707⟩,⟨⟨Z762,Z4971,Z762,Z762⟩,⟨Z1828,(R Z5665 u106 106),Z1828,Z1828⟩,⟨(R u56 (R u24 Z2885 24) 56),(R Z7195 u80 80),(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩,(R Z3975 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4067,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z859 u113 113),(R Z5022 u107 107),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R Z1866 u108 108),(R Z5710 u106 106),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7267,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4419,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5163 u84 84) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2047 56),(R Z6409 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3355,(R Z7456 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),(R Z4620 u107 107),(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5345 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u126 Z2382 126),Z6885,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3563,Z7809,Z3563,Z3563⟩⟩,⟨⟨Z644,(R Z4842 u12 12),Z644,Z644⟩,⟨(R u65 Z1689 65),Z5564,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2660 u113 113),Z7021,(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3757⟩⟩,⟨⟨⟨Z35,(R Z4139 u84 84),Z35,Z35⟩,⟨(R u91 Z961 91),(R Z5065 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1914 117),(R (R Z5754 u106 106) u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7294 u80 80),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z290,Z4463,Z290,Z290⟩,⟨(R u24 Z1193 24),(R Z5207 u90 90),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u57 Z2086 57),Z6719,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3412,(R Z7526 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z436,Z4731,Z436,Z436⟩,⟨(R Z1495 u125 125),(R Z5372 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2426,Z6908,Z2426,Z2426⟩,Z3616⟩,⟨⟨Z686,(R Z4876 u12 12),Z686,Z686⟩,⟨(R u114 Z1754 114),Z5606,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2700,Z7066,Z2700,Z2700⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4202,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1047 u53 53),(R (R Z5106 u84 84) u107 107),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1963,(R Z5795 u107 107),Z1963,Z1963⟩,⟨Z3231,Z7335,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z315 7),(R Z4519 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1279 121),Z5251,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2215,Z6773,Z2215,Z2215⟩,⟨Z3451,Z7625,Z3451,Z3451⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z4761 u12 12) u84 84),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R Z1578 u27 27),(R Z5402 u90 90),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u44 Z2472 44),Z6927,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3663⟩,⟨⟨(R u7 Z719 7),(R Z4920 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1816 u107 107),Z5636,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 Z2834 56),Z7153,(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z3880⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4271 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u24 Z1088 24),(R Z5131 u84 84),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u7 Z1996 7),Z6029,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3293 126),Z7383,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4582 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1379 91),Z5285,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2316 u46 46),Z6813,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3501,(R Z7747 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4814 u12 12),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1606,(R Z5533 u107 107),Z1606,Z1606⟩,⟨Z2619,(R Z6961 u28 28),Z2619,Z2619⟩,Z3715⟩,⟨⟨(R Z780 u12 12),(R Z4982 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u44 Z1833 44),(R Z5672 u107 107),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u57 Z2936 57),Z7203,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z3986 u12 12) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4091,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z887 u50 50),Z5029,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1871,(R Z5717 u107 107),Z1871,Z1871⟩,⟨(R u57 Z3020 57),Z7275,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4430 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5170 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2061,Z6641,Z2061,Z2061⟩,⟨Z3373,(R Z7467 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z398 1),Z4647,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1469 u30 30),(R (R Z5353 u90 90) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2394 126),Z6889,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3569,Z7821,Z3569,Z3569⟩⟩,⟨⟨Z650,(R Z4857 u12 12),Z650,Z650⟩,⟨(R u65 Z1700 65),Z5586,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2665 u113 113),Z7034,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4154 u84 84) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z974,(R (R Z5075 u84 84) u90 90),Z974,Z974⟩,⟨Z1928,(R Z5761 u106 106),Z1928,Z1928⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7299 u80 80),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z294,(R Z4473 u106 106),Z294,Z294⟩,⟨(R u56 (R u24 Z1198 24) 56),Z5227,(R u56 (R u24 Z1198 24) 56),(R u56 (R u24 Z1198 24) 56)⟩,⟨(R u57 Z2099 57),(R Z6733 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3420,(R Z7589 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z460,(R (R Z4741 u12 12) u106 106),Z460,Z460⟩,⟨(R Z1499 u125 125),(R (R Z5380 u90 90) u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2435,Z6914,Z2435,Z2435⟩,Z3632⟩,⟨⟨(R Z699 u80 80),(R Z4888 u12 12),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1773,(R Z5610 u106 106),Z1773,Z1773⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z7073 u80 80),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,Z3861⟩⟩,⟨⟨⟨Z88,(R Z4218 u107 107),Z88,Z88⟩,⟨(R u117 Z1056 117),(R Z5114 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1974 u118 118),(R Z5809 u107 107),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z3235 u64 64),Z7341,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4547,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1312 u28 28),Z5266,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u44 Z2247 44),(R Z6780 u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3456,(R Z7647 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4775 u12 12) u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1583,Z5509,Z1583,Z1583⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z6932 u80 80),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3672⟩,⟨⟨(R u7 Z725 7),Z4935,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u44 Z1820 44),(R Z5653 u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u117 Z2864 117),Z7164,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3884⟩⟩,⟨⟨⟨Z178,(R Z4284 u90 90),Z178,Z178⟩,⟨Z1110,(R Z5141 u84 84),Z1110,Z1110⟩,⟨(R u71 Z2012 71),Z6145,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3306 126),Z7391,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4587 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1386 91),(R Z5328 u90 90),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2323,(R Z6846 u28 28),Z2323,Z2323⟩,⟨Z3512,(R Z7753 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z615,(R Z4824 u12 12),Z615,Z615⟩,⟨(R (R Z1653 u80 80) u88 88),Z5541,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2632,(R Z6995 u28 28),Z2632,Z2632⟩,Z3727⟩,⟨⟨(R Z784 u12 12),Z4991,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1837,(R Z5679 u107 107),Z1837,Z1837⟩,⟨(R u57 Z2940 57),Z7224,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4000 u12 12)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33372 ok33372)
