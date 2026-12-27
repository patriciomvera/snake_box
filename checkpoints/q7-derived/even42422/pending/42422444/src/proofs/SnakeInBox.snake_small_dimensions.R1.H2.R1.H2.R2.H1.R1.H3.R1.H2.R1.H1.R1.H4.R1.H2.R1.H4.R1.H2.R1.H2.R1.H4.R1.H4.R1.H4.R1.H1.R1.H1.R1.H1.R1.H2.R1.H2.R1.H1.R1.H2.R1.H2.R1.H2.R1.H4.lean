import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s27324 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035933476472012864) (lf 90117) (lf 90117)) (node (lf 1008894837821505680) (lf 7010429355525432049672) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933166964805) (lf 936849888569327652) (lf 48933166964805) (lf 48933166964805)) (lf 16712016073)) (node (node (lf 109960827576454) (lf 9150449837458353291292) (lf 109960827576454) (lf 109960827576454)) (node (lf 95119232770189) (lf 8560172030501967134728) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 1044946176573243466) (lf 6375989323) (lf 6375989323)) (lf 210014640652350)) (node (node (lf 11879456905) (lf 1008911881190768704) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957927) (lf 8559982885914686996500) (lf 101717107957927) (lf 101717107957927)) (lf 122059885166742) (lf 3391797)) (node (node (lf 1286173) (lf 136351656640566) (lf 1286173) (lf 1286173)) (node (lf 141300197744817) (lf 855766398478565398) (lf 141300197744817) (lf 141300197744817)) (lf 123709890896033) (lf 3408249))) (node (node (node (lf 1138823) (lf 14227767307) (lf 1138823) (lf 1138823)) (node (lf 12013854883) (lf 7231799291609604079624) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852041) (lf 855785095410728998) (lf 48933703852041) (lf 48933703852041)) (lf 860241)) (node (node (lf 95118293082253) (lf 8486511165991677591580) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 6272559594774731063308) (lf 3154468903) (lf 3154468903)) (node (lf 5436465225) (lf 8191246189211708604484) (lf 5436465225) (lf 5436465225)) (lf 3211529)) (node (node (lf 14161240211) (lf 15033794656) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 8191093040436098662420) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 52232909840411) (lf 3195205)) (node (node (lf 121506572230805) (lf 1117004871196672072) (lf 121506572230805) (lf 121506572230805)) (node (lf 4765294659) (lf 999900282681540634) (lf 4765294659) (lf 4765294659)) (lf 15637979301) (lf 9060024331))) (node (node (node (lf 2483134469) (lf 16643981319) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 828752500516749320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044949476249747652) (lf 936839987864404006) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 2023543)) (node (node (lf 81605370723245044590002182) (lf 426024) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 693631314334793740) (lf 1450033) (lf 1450033)) (node (lf 1008921229187940496) (lf 1044957166320730200) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3277079)) (node (node (lf 3691241495) (lf 116561923440692) (lf 3691241495) (lf 3691241495)) (node (lf 104466222497946) (lf 8560081965106489327636) (lf 104466222497946) (lf 104466222497946)) (lf 15101305051) (lf 3178833)) (node (node (lf 6375612447) (lf 1117009269511618644) (lf 6375612447) (lf 6375612447)) (node (lf 11953868501719538221060) (lf 8781442900588476366880) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 128108608643239) (lf 109960491499560))) (node (node (node (lf 73735) (lf 11544002588) (lf 73735) (lf 73735)) (node (lf 57727649128485) (lf 7674638242969750470664) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724082885) (lf 936845485422542896) (lf 114912724082885) (lf 114912724082885)) (lf 206716307161176)) (node (node (lf 1187857) (lf 136353133035560) (lf 1187857) (lf 1187857)) (node (lf 3557187603) (lf 7674737324360576057356) (lf 3557187603) (lf 3557187603)) (lf 1531272257522401300) (lf 3227941)) (node (node (lf 1261025489326342152) (lf 918844287360761910) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 12953575583) (lf 8781695095570539806740) (lf 12953575583) (lf 12953575583)) (lf 15101321375) (lf 3375457)) (node (node (lf 14966841503) (lf 126458467762266) (lf 14966841503) (lf 14966841503)) (node (lf 7822338331541218279556) (lf 1044923081460219936) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8781695141208057757862) (lf 116557561364532)))) (node (node (node (node (lf 155659) (lf 112163608911944) (lf 155659) (lf 155659)) (node (lf 1008911880453062800) (lf 7674512142180183867400) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 57729796874311) (lf 7674737337554715590692) (lf 57729796874311) (lf 57729796874311)) (lf 909359)) (node (node (lf 352267) (lf 8265042150715703230492) (lf 352267) (lf 352267)) (node (lf 103915728511117) (lf 8781541966586139164680) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 122058139484248) (lf 7449862223) (lf 7449862223)) (lf 17248821441)) (node (node (lf 14027202705) (lf 1035937877001551944) (lf 14027202705) (lf 14027202705)) (node (lf 135802505339063) (lf 828750302298767380) (lf 135802505339063) (lf 135802505339063)) (lf 1108007568218308758) (lf 3359031)) (node (node (lf 18143888187405) (lf 1008918479602712640) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557105825) (lf 891795195497594902) (lf 106115557105825) (lf 106115557105825)) (lf 1153045214564941984) (lf 3506553))) (node (node (node (lf 1204363) (lf 1008926169741606923) (lf 1204363) (lf 1204363)) (node (lf 8338730055520019054755) (lf 5903651732698609958920) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99135754527527676485877768) (lf 936849888703545382) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 974931)) (node (node (lf 112710479093893) (lf 136349911810076) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 7231790286609372577804) (lf 7449468967) (lf 7449468967)) (node (lf 114912858317001) (lf 8560226106682844512324) (lf 114912858317001) (lf 114912858317001)) (lf 3195149)) (node (node (lf 3557007381) (lf 900819985864507444) (lf 3557007381) (lf 3557007381)) (node (lf 12886417590) (lf 7010510426915794632724) (lf 12886417590) (lf 12886417590)) (lf 1558297154224209946) (lf 3211591)) (node (node (lf 103914654638221) (lf 9150539933640156676168) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624713411) (lf 828752502127362080) (lf 13624713411) (lf 13624713411)) (lf 15168209060) (lf 85770967089180))) (node (node (node (lf 4630814725) (lf 819740897712603164) (lf 4630814725) (lf 4630814725)) (node (lf 819750800901554310) (lf 8560027915313891016712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044949476249747592) (lf 999900283755282474) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 974951)) (node (node (lf 1433745) (lf 1008906378532012072) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681310224) (lf 7453205258689818394636) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 14698586323) (lf 3162395)) (node (node (lf 12282224791) (lf 1671220) (lf 12282224791) (lf 12282224791)) (node (lf 1548461) (lf 101165002588180) (lf 1548461) (lf 1548461)) (lf 15101305045) (lf 3391829)) (node (node (lf 4228112407) (lf 15034056800) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 1071957877122252832) (lf 117111747289283) (lf 117111747289283)) (lf 135805324288199) (lf 1138728))) (node (node (node (lf 1122439) (lf 1035913683047710748) (lf 1122439) (lf 1122439)) (node (lf 10920940892388331913224) (lf 882806691161735176) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 121509793800333) (lf 8781695110963702595632) (lf 121509793800333) (lf 121509793800333)) (lf 141303956185273)) (node (node (lf 5435957261) (lf 1117012562409111592) (lf 5435957261) (lf 5435957261)) (node (lf 1466531) (lf 999876089399148556) (lf 1466531) (lf 1466531)) (lf 120960574963860) (lf 3260711)) (node (node (lf 10404098780955983101962) (lf 8486403093894271664182) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 864796144030826654) (lf 6493992586751244533782) (lf 864796144030826654) (lf 864796144030826654)) (lf 53332690018385) (lf 3514795)) (node (node (lf 4362346525) (lf 136354877866086) (lf 4362346525) (lf 4362346525)) (node (lf 98531217785703672605851654) (lf 7305658340891777351716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1908841) (lf 425995)))) (node (node (node (node (lf 548883) (lf 1035937874518523976) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 8781316786604770230280) (lf 2886000675) (lf 2886000675)) (node (lf 57729259986953) (lf 8781695104366632828964) (lf 57729259986953) (lf 57729259986953)) (lf 16040706222)) (node (node (lf 1400971) (lf 13691486236) (lf 1400971) (lf 1400971)) (node (lf 846773498580123788) (lf 1044909887320686600) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040730831) (lf 1071984267011932264) (lf 16040730831) (lf 16040730831)) (lf 3227907)) (node (node (lf 1812127763) (lf 981901278542774356) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 8560009907512451268628) (lf 105015642841239) (lf 105015642841239)) (lf 66526426865737) (lf 3350935)) (node (node (lf 1279039888305635340) (lf 9150566950839874437184) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 141300197630113) (lf 999881586957287446) (lf 141300197630113) (lf 141300197630113)) (lf 1892579) (lf 3416479))) (node (node (node (lf 1597587) (lf 15033491552) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 828750301493461000) (lf 11611185285) (lf 11611185285)) (node (lf 110514274869385) (lf 1071957877524906022) (lf 110514274869385) (lf 110514274869385)) (lf 1666396739890462770)) (node (node (lf 7526974222789667537028) (lf 119858310889512) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 666609716570521612) (lf 12819243183) (lf 12819243183)) (node (lf 114912724066449) (lf 936857580050448454) (lf 114912724066449) (lf 114912724066449)) (lf 3326221)) (node (node (lf 117108525670547) (lf 900825483422728244) (lf 117108525670547) (lf 117108525670547)) (node (lf 16644571321) (lf 7674593213570546450452) (lf 16644571321) (lf 16644571321)) (lf 122610245066907) (lf 3342663)) (node (node (lf 8117414157133615939732) (lf 123158724870216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14161600707) (lf 747685504979615776) (lf 14161600707) (lf 14161600707)) (lf 61029942616103) (lf 954848892238331932))) (node (node (node (lf 13221568645) (lf 1008892084880736284) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 7231871349203642138632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1486230763019452426) (lf 891813893100847152) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 2040055)) (node (node (lf 1695883) (lf 12885426216) (lf 1695883) (lf 1695883)) (node (lf 105564995961004) (lf 828753600296828940) (lf 105564995961004) (lf 105564995961004)) (lf 1728707) (lf 3293467)) (node (node (lf 5972877333) (lf 14227767348) (lf 5972877333) (lf 5972877333)) (node (lf 12684992669) (lf 7674728321559367811092) (lf 12684992669) (lf 12684992669)) (lf 14832803997) (lf 3359067)) (node (node (lf 10805829783) (lf 119860995244116) (lf 10805829783) (lf 10805829783)) (node (lf 13758963909) (lf 8191237162221244547104) (lf 13758963909) (lf 13758963909)) (lf 131407143526567) (lf 105564659515403))) (node (node (node (lf 1122313) (lf 8043600157037493141532) (lf 1122313) (lf 1122313)) (node (lf 163830319898634) (lf 1044936277747367944) (lf 163830319898634) (lf 163830319898634)) (node (lf 990904631520952460) (lf 936856486981271620) (lf 990904631520952460) (lf 990904631520952460)) (lf 136905708339384)) (node (node (lf 3288604689) (lf 105564659515444) (lf 3288604689) (lf 3288604689)) (node (lf 169328347742228) (lf 6493929535256949604372) (lf 169328347742228) (lf 169328347742228)) (lf 14967005383) (lf 3457321)) (node (node (lf 120407194837147) (lf 13691699254) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926223028256) (lf 7231916392896497319958) (lf 175926223028256) (lf 175926223028256)) (lf 1585320401457315920) (lf 3285391)) (node (node (lf 6510092321) (lf 5534689829625983565832) (lf 6510092321) (lf 6510092321)) (node (lf 13490512067) (lf 6494019616045590200356) (lf 13490512067) (lf 13490512067)) (lf 66527500755017) (lf 900819990092513334)))) (node (node (node (node (lf 1138821) (lf 126457528541286) (lf 1138821) (lf 1138821)) (node (lf 11476967587) (lf 6272568599774962565128) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745221) (lf 828759099599880230) (lf 57730333745221) (lf 57730333745221)) (lf 909361)) (node (node (lf 9887580933094851559428) (lf 9150539909450900865052) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3288719403) (lf 5682263784414951669772) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 999903577189843006) (lf 14966972615) (lf 14966972615)) (lf 3449251)) (node (node (lf 14161191059) (lf 1117009267364134996) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 828752501322055700) (lf 135801968320663) (lf 135801968320663)) (lf 6510288969) (lf 3473729)) (node (node (lf 88521223397517) (lf 126456722931776) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602264933595480224) (lf 720660608680460314) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 15504007331) (lf 3441023))) (node (node (node (lf 872488965) (lf 15435874315) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 720650713075810312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035269) (lf 7674737338654227218470) (lf 128107132035269) (lf 128107132035269)) (lf 1859795)) (node (node (lf 385035) (lf 136350985551912) (lf 385035) (lf 385035)) (node (lf 16040452267) (lf 6493929530858903093260) (lf 16040452267) (lf 16040452267)) (node (lf 8265082710607389065360) (lf 1044943972181147718) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3260687)) (node (node (lf 116558232961156) (lf 954873077803057204) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819194011) (lf 8781397857995132813332) (lf 12819194011) (lf 12819194011)) (lf 999920078253867162) (lf 3195211)) (node (node (lf 1302559) (lf 981901280690258004) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 7305703374689027883040) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 108203214782563847118798886) (lf 11543052299))) (node (node (node (lf 11074183301) (lf 864785696924631068) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663433) (lf 8560036922513145774088) (lf 26940786663433) (lf 26940786663433)) (node (lf 927853687049044106) (lf 1071957878195994672) (lf 927853687049044106) (lf 927853687049044106)) (lf 2023607)) (node (node (lf 1433759) (lf 116561923440680) (lf 1433759) (lf 1433759)) (node (lf 105564995944592) (lf 936849886958714892) (lf 105564995944592) (lf 105564995944592)) (lf 48933972254741) (lf 3440925)) (node (node (lf 2214764553) (lf 15033172020) (lf 2214764553) (lf 2214764553)) (node (lf 4362592287) (lf 8191291198819703324692) (lf 4362592287) (lf 4362592287)) (lf 6510338139) (lf 3539291)) (node (node (lf 12819095707) (lf 9150593983432754987092) (lf 12819095707) (lf 12819095707)) (node (lf 13490495621) (lf 936836689329520672) (lf 13490495621) (lf 13490495621)) (lf 131407143297191) (lf 1409035))) (node (node (node (lf 79174032212100) (lf 7822284264148849655836) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452195) (lf 855758701897170952) (lf 11745452195) (lf 11745452195)) (node (lf 5436465223) (lf 108863999901766) (lf 5436465223) (lf 5436465223)) (lf 1810621)) (node (node (lf 10805715085) (lf 981884785868357686) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578662) (lf 675621313871790100) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 14966907031) (lf 3309867)) (node (node (lf 10671579283) (lf 119858981978166) (lf 10671579283) (lf 10671579283)) (node (lf 106115691389105) (lf 936849887629803542) (lf 106115691389105) (lf 106115691389105)) (lf 123710025212065) (lf 3391859)) (node (node (lf 106113677893777) (lf 6124985639985762959368) (lf 106113677893777) (lf 106113677893777)) (node (lf 15503843527) (lf 7453277329477995986980) (lf 15503843527) (lf 15503843527)) (lf 7047028777) (lf 1116992772475125814))))) (node (node (node (node (node (lf 155653) (lf 12885426187) (lf 155653) (lf 155653)) (node (lf 1008911880453079196) (lf 7231790284410349322248) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 57729259987013) (lf 101166076330020) (lf 57729259987013) (lf 57729259987013)) (lf 136355080093896)) (node (node (lf 1138699) (lf 918844285615931420) (lf 1138699) (lf 1138699)) (node (lf 103915460059277) (lf 7674737322161552801800) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731147) (lf 114361558040656) (lf 7449731147) (lf 7449731147)) (lf 210014640521278)) (node (node (lf 14026940553) (lf 1035933478955040832) (lf 14026940553) (lf 14026940553)) (node (lf 101717107957911) (lf 6051252713483388846100) (lf 101717107957911) (lf 101717107957911)) (lf 135254830104726) (lf 3424565)) (node (node (lf 18143888236565) (lf 8265042170506912530496) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197744801) (lf 7305793441184017317910) (lf 141300197744801) (lf 141300197744801)) (lf 141302345375905) (lf 3424633))) (node (node (node (lf 1204359) (lf 14228217940) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 7305586267904576503816) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874249) (lf 882806693175001126) (lf 57729796874249) (lf 57729796874249)) (lf 663601)) (node (node (lf 112710479126669) (lf 123155772080156) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 6493920523659648335884) (lf 4228243499) (lf 4228243499)) (node (lf 6510223433) (lf 8560181070686570725444) (lf 6510223433) (lf 6510223433)) (lf 3227913)) (node (node (lf 7748434236364146507923) (lf 1117015864433901664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 8781388850795878055956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 50033349713947) (lf 3227973)) (node (node (lf 88521223348365) (lf 8265096218100487585864) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 1044936278955327514) (lf 5033730115) (lf 5033730115)) (lf 15571108036) (lf 105562176487435))) (node (node (node (lf 4630618117) (lf 16643981323) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360931) (lf 7305649318299359805448) (lf 100617059360931) (lf 100617059360931)) (node (lf 936859236700815496) (lf 999890383050309670) (lf 936859236700815496) (lf 936859236700815496)) (lf 991351)) (node (node (lf 1187979) (lf 112162400288808) (lf 1187979) (lf 1187979)) (node (lf 3288719401) (lf 6051252709085342334988) (lf 3288719401) (lf 3288719401)) (node (lf 1728595) (lf 1071984262045827160) (lf 1728595) (lf 1728595)) (lf 3408153)) (node (node (lf 10256632915856606773254) (lf 119860458373172) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103366039781530) (lf 8781442893991406600212) (lf 103366039781530) (lf 103366039781530)) (lf 14832853205) (lf 3211601)) (node (node (lf 2080595991) (lf 14631403610) (lf 2080595991) (lf 2080595991)) (node (lf 1459212463588810756) (lf 936849888300892192) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 135805726957799) (lf 13691346984))) (node (node (node (lf 188423) (lf 864776894657495068) (lf 188423) (lf 188423)) (node (lf 57727112224777) (lf 792708307113869320) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 999895880608448560) (lf 112713566560397) (lf 112713566560397)) (lf 206716307046488)) (node (node (lf 1140957193) (lf 14227767336) (lf 1140957193) (lf 1140957193)) (node (lf 1499315) (lf 909804096448970764) (lf 1499315) (lf 1499315)) (lf 117112149942421) (lf 3162407)) (node (node (lf 1261056276323024916) (lf 7822320307239519846454) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 106115691372719) (lf 6493974572352735019030) (lf 106115691372719) (lf 106115691372719)) (lf 14967070927) (lf 3408225)) (node (node (lf 1318945) (lf 136354072559706) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 8781695102167609573408) (lf 1630279) (lf 1630279)) (lf 9076843046387410583718) (lf 123154362794036)))) (node (node (node (node (lf 286731) (lf 954873081225707592) (lf 286731) (lf 286731)) (node (lf 1335331) (lf 666607517547266056) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 891802892078989348) (lf 44535120453641) (lf 44535120453641)) (lf 16040902862)) (node (node (lf 614411) (lf 8486403079600620503068) (lf 614411) (lf 614411)) (node (lf 103915460010125) (lf 936823495189987336) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448523) (lf 127555697705048) (lf 14027448523) (lf 14027448523)) (lf 141303889002688)) (node (node (lf 7674638256168252833928) (lf 13423181896) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107859607) (lf 7674566191972782178324) (lf 101717107859607) (lf 101717107859607)) (lf 53332287332425) (lf 3424567)) (node (node (lf 10477894764999764770828) (lf 13691781184) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115288670369) (lf 8191246163922941165590) (lf 106115288670369) (lf 106115288670369)) (lf 1153045214564843680) (lf 3539321))) (node (node (node (lf 1335435) (lf 14630469643) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 6051252706886319079432) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485861384) (lf 101166210547750) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 974899)) (node (node (lf 112711552835717) (lf 109962706092072) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600047) (lf 7305577262904345001996) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 999906875724726340) (lf 123709085573325) (lf 123709085573325)) (lf 3244301)) (node (node (lf 5704491029) (lf 112162400288820) (lf 5704491029) (lf 5704491029)) (node (lf 136352328261814) (lf 7231871355800711905300) (lf 136352328261814) (lf 136352328261814)) (lf 1558295504352788506) (lf 3227975)) (node (node (lf 121506840682637) (lf 8486484168583169130568) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161584323) (lf 738678305724858400) (lf 14161584323) (lf 14161584323)) (lf 15570862244) (lf 85771235524636))) (node (node (node (lf 9463472261) (lf 864776894657396764) (lf 9463472261) (lf 9463472261)) (node (lf 1035923583015338118) (lf 8781388844198808289288) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044949476249731208) (lf 1044936280029069354) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 974903)) (node (node (lf 1695889) (lf 12214255656) (lf 1695889) (lf 1695889)) (node (lf 106114751783085) (lf 720652912099065868) (lf 106114751783085) (lf 106114751783085)) (lf 14295916739) (lf 3195163)) (node (node (lf 819742003734659206) (lf 981901273039798324) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548445) (lf 1044936278552674324) (lf 1548445) (lf 1548445)) (lf 15101305037) (lf 3424597)) (node (node (lf 6375596055) (lf 1117015866581385312) (lf 6375596055) (lf 6375596055)) (node (lf 13758931139) (lf 7305793446681575456800) (lf 13758931139) (lf 13758931139)) (lf 135805324288167) (lf 136348502523944))) (node (node (node (lf 1237127) (lf 10469408796) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 891813890416492552) (lf 1400875) (lf 1400875)) (node (lf 990906280989769924) (lf 104465953390654) (lf 990906280989769924) (lf 990906280989769924)) (lf 140754200477928)) (node (node (lf 2214731785) (lf 15033172008) (lf 2214731785) (lf 2214731785)) (node (lf 1466515) (lf 5903633724897170210836) (lf 1466515) (lf 1466515)) (lf 117112082825364) (lf 3309863)) (node (node (lf 85232590831888008332066826) (lf 109963377180726) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 6494001593950499291158) (lf 1581121) (lf 1581121)) (lf 53332690018337) (lf 3539297)) (node (node (lf 6509830173) (lf 5460866824533992112136) (lf 6509830173) (lf 6509830173)) (node (lf 12027736542807803314182) (lf 747687704002871332) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 8121032807) (lf 1138740)))) (node (node (node (node (lf 548899) (lf 13422362635) (lf 548899) (lf 548899)) (node (lf 3422904355) (lf 5903633718300100444168) (lf 3422904355) (lf 3422904355)) (node (lf 48933703852101) (lf 828755801064947750) (lf 48933703852101) (lf 48933703852101)) (lf 131407076245678)) (node (node (lf 1663115) (lf 8043735265026314502172) (lf 1663115) (lf 1663115)) (node (lf 846771849111306380) (lf 1071931485487562760) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13893198023) (lf 7674737351848366751806) (lf 13893198023) (lf 13893198023)) (lf 3252619)) (node (node (lf 10134659219) (lf 1008922876307046484) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 8781370836397368541204) (lf 100617327796375) (lf 100617327796375)) (lf 5973385289) (lf 3375425)) (node (node (lf 1279038238836817932) (lf 8486511185782886891584) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7121298999747529801888) (lf 1044917583902081046) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1859779) (lf 3359103))) (node (node (node (lf 1597603) (lf 15033171979) (lf 1597603) (lf 1597603)) (node (lf 94569074278532) (lf 7231844327605877866504) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035271) (lf 7305793449980110340134) (lf 128107132035271) (lf 128107132035271)) (lf 2023651)) (node (node (lf 7527046280383705464964) (lf 123156845821992) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 8191020978444014092300) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 8191291226307494019142) (lf 123709085556881) (lf 123709085556881)) (lf 3162383)) (node (node (lf 117108525670533) (lf 981890277923356724) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819341483) (lf 747678907909849108) (lf 12819341483) (lf 12819341483)) (lf 122610245001371) (lf 3424585)) (node (node (lf 8117414157133615939724) (lf 9150593976835685220424) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15235342531) (lf 8560036935707285307424) (lf 15235342531) (lf 15235342531)) (lf 57731273252903) (lf 10469212171))) (node (node (node (lf 10000375941) (lf 1035913683047612444) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 7305658325498614562824) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416455883) (lf 936849889374634032) (lf 120410416455883) (lf 120410416455883)) (lf 16712130743)) (node (node (lf 1302663) (lf 1008916274136809512) (lf 1302663) (lf 1302663)) (node (lf 97318457409680) (lf 7305658327697637818380) (lf 97318457409680) (lf 97318457409680)) (lf 1728659) (lf 3326235)) (node (node (lf 2214780937) (lf 1117009263874179124) (lf 2214780937) (lf 2214780937)) (node (lf 1564735) (lf 891794095985967124) (lf 1564735) (lf 1564735)) (lf 14832738461) (lf 3391835)) (node (node (lf 12819112095) (lf 9150566961834990714964) (lf 12819112095) (lf 12819112095)) (node (lf 112713432342661) (lf 7674737335355692335136) (lf 112713432342661) (lf 112713432342661)) (lf 127008828350631) (lf 109962706608200))) (node (node (node (lf 2751602697) (lf 8264961085922410414108) (lf 2751602697) (lf 2751602697)) (node (lf 163830118498314) (lf 1071957875511640072) (lf 163830118498314) (lf 163830118498314)) (node (lf 990906280989720716) (lf 107764488273988) (lf 990906280989720716) (lf 990906280989720716)) (lf 140754200363192)) (node (node (lf 5436088337) (lf 116559775957044) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 828744804740546580) (lf 1499191) (lf 1499191)) (lf 14967005335) (lf 3162411)) (node (node (lf 10537361555) (lf 1117004869988712502) (lf 10537361555) (lf 10537361555)) (node (lf 175926222913568) (lf 7305703369191469744150) (lf 175926222913568) (lf 175926222913568)) (lf 1585320401457315872) (lf 3457393)) (node (node (lf 87046201075363972919820304) (lf 5682263782215928414216) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13893181639) (lf 828759099465662500) (lf 13893181639) (lf 13893181639)) (lf 66527500754985) (lf 1008906381149601846)))) (node (node (node (node (lf 1204357) (lf 1671179) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 6493929528659879837704) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 7305703377987562766374) (lf 48933166948361) (lf 48933166948361)) (lf 7449944145)) (node (node (lf 1206973497100812292) (lf 8486484144393913319452) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3288719399) (lf 5903624713299868942348) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 1044939574134636606) (lf 16040714439) (lf 16040714439)) (lf 3482023)) (node (node (lf 10403111059) (lf 14631141466) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 7010501419716539875348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8120967257) (lf 3506497)) (node (node (lf 103914654638235) (lf 136352327729216) (lf 103914654638235) (lf 103914654638235)) (node (lf 9445602264933327044768) (lf 8191075029336124031002) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 15638225093) (lf 3473791))) (node (node (node (lf 2483101701) (lf 15436177510) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 8560009900915381501960) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455598217) (lf 891803991590617126) (lf 114912455598217) (lf 114912455598217)) (lf 1859763)) (node (node (lf 385031) (lf 109955995041832) (lf 385031) (lf 385031)) (node (lf 12819226791) (lf 6051225687487578062860) (lf 12819226791) (lf 12819226791)) (node (lf 941365585509941392) (lf 999913472794493008) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293455)) (node (node (lf 954848892909928580) (lf 1008916274136809524) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12013887643) (lf 8560054943508725055508) (lf 12013887643) (lf 12013887643)) (lf 999920078253801626) (lf 3244363)) (node (node (lf 2214846491) (lf 1008922878454530132) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 7674638256163890004000) (lf 1613893) (lf 1613893)) (lf 108203214755541699262988326) (lf 11543863336))) (node (node (node (lf 13221666949) (lf 954857689472204828) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128487) (lf 8781397851398063046664) (lf 57727649128487) (lf 57727649128487)) (node (lf 981897982156300426) (lf 7674737344151785357360) (lf 981897982156300426) (lf 981897982156300426)) (lf 2039929)) (node (node (lf 1695903) (lf 119860458373160) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 1044936278015803404) (lf 1466419) (lf 1466419)) (lf 1531272257522516036) (lf 3490077)) (node (node (lf 5972959253) (lf 15435874356) (lf 5972959253) (lf 5972959253)) (node (lf 11732417495893667069982) (lf 999880487445659668) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 12913153249393756454942) (lf 3162463)) (node (node (lf 14966579355) (lf 126458065109076) (lf 14966579355) (lf 14966579355)) (node (lf 14295867589) (lf 8560226086891635212320) (lf 14295867589) (lf 14295867589)) (lf 135805189808295) (lf 136350985707640))) (node (node (node (lf 900799099506311300) (lf 8043645193033766928412) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 783720904639398026) (lf 7305793433487435923464) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 1044943977549987910) (lf 6376005711) (lf 6376005711)) (lf 17181671612)) (node (node (lf 11879456909) (lf 12215222326) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 6051225691885624573972) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 16577716375) (lf 3211569)) (node (node (lf 14698143899) (lf 9150566945342316298294) (lf 14698143899) (lf 14698143899)) (node (lf 106115691389089) (lf 101165136805910) (lf 106115691389089) (lf 106115691389089)) (lf 141302345490641) (lf 3424627)) (node (node (lf 123705863938193) (lf 6272559592575707807752) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486430125394151096454) (lf 792723700276658212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16712016103) (lf 900825487650652224))))) (node (node (node (node (node (lf 286725) (lf 1116998269764829248) (lf 286725) (lf 286725)) (node (lf 8265006124671624773776) (lf 7305577260705321746440) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 40136939708425) (lf 1044936279626416164) (lf 40136939708425) (lf 40136939708425)) (lf 1957999)) (node (node (lf 106507) (lf 7822320292945868685340) (lf 106507) (lf 106507)) (node (lf 103915728511141) (lf 891787498916200456) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989319) (lf 1044949475108126800) (lf 6375989319) (lf 6375989319)) (lf 17249018081)) (node (node (lf 11879587985) (lf 12886310976) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091751) (lf 6125039689778361270292) (lf 105015777091751) (lf 105015777091751)) (lf 135254024700054) (lf 3506485)) (node (node (lf 18143888236557) (lf 8486403099391829803072) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557171377) (lf 882787996242837526) (lf 106115557171377) (lf 106115557171377)) (lf 1153045214564942032) (lf 3449251))) (node (node (node (lf 1335431) (lf 1117009264881107028) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 7674521149379438624776) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745161) (lf 891813892429758502) (lf 57730333745161) (lf 57730333745161)) (lf 7047094321)) (node (node (lf 112711552868493) (lf 9150593952646429409308) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 828743704692031500) (lf 7449468971) (lf 7449468971)) (node (lf 5436416017) (lf 936856480538820676) (lf 5436416017) (lf 5436416017)) (lf 3326217)) (node (node (lf 1220629) (lf 15436447846) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 6494001592850987663380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1558297154224275530) (lf 3342661)) (node (node (lf 103914654638229) (lf 8486457146985404858440) (lf 103914654638229) (lf 103914654638229)) (node (lf 5033746499) (lf 6125057710773940551712) (lf 5033746499) (lf 5033746499)) (lf 15571108004) (lf 136348502523915))) (node (node (node (lf 2483200005) (lf 16644137080) (lf 2483200005) (lf 2483200005)) (node (lf 127005875298467) (lf 7674584199774221926408) (lf 127005875298467) (lf 127005875298467)) (node (lf 8560226109437932765320) (lf 1071947978161979430) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8121147495)) (node (node (lf 1187975) (lf 954863182198259752) (lf 1187975) (lf 1187975)) (node (lf 4362477609) (lf 6125039685380314759180) (lf 4362477609) (lf 4362477609)) (lf 6107603027) (lf 3424537)) (node (node (lf 10671546515) (lf 123158993305652) (lf 10671546515) (lf 10671546515)) (node (lf 104465551409306) (lf 891813891221798932) (lf 104465551409306) (lf 104465551409306)) (lf 14832853197) (lf 3244369)) (node (node (lf 4228112411) (lf 1117012568046501978) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853827) (lf 101165807894560) (lf 117111478853827) (lf 117111478853827)) (lf 131407277777095) (lf 116557561364520))) (node (node (node (lf 319495) (lf 900805692213329948) (lf 319495) (lf 319495)) (node (lf 57727649128457) (lf 8560081958509419560968) (lf 57727649128457) (lf 57727649128457)) (node (lf 121510062301381) (lf 1044931877553242160) (lf 121510062301381) (lf 121510062301381)) (lf 141303956300009)) (node (node (lf 2214731789) (lf 1008926169741606952) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 8191264172823892541452) (lf 12282388643) (lf 12282388643)) (lf 121510330671253) (lf 3211559)) (node (node (lf 1261056276323008520) (lf 8043681236124437119030) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 12819292335) (lf 828750302432985110) (lf 12819292335) (lf 12819292335)) (lf 1008928926708908190) (lf 3440993)) (node (node (lf 6509830175) (lf 126458870415456) (lf 6509830175) (lf 6509830175)) (node (lf 56630151028807) (lf 6494001601647080685604) (lf 56630151028807) (lf 56630151028807)) (lf 9076870068535266164902) (lf 425991)))) (node (node (node (node (lf 548875) (lf 1008916276754251848) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 8191020976244990836744) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745223) (lf 936838888352776228) (lf 57730333745223) (lf 57730333745223)) (lf 16040902830)) (node (node (lf 1155211) (lf 109961632350236) (lf 1155211) (lf 1155211)) (node (lf 846773498580123812) (lf 8560226073697495678984) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027448519) (lf 130854232637528) (lf 14027448519) (lf 14027448519)) (lf 3187075)) (node (node (lf 1204243) (lf 119860459044954) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 720657310145576980) (lf 135802102669479) (lf 135802102669479)) (lf 66526963769429) (lf 3473719)) (node (node (lf 10477894764999764770828) (lf 116561118134336) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 141300197695665) (lf 8560181045397803286550) (lf 141300197695665) (lf 141300197695665)) (lf 1153045214430625952) (lf 3187075))) (node (node (node (lf 1597579) (lf 1117012563684425818) (lf 1597579) (lf 1597579)) (node (lf 1315073083908046852) (lf 6125039683181291503624) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 114912455614661) (lf 999900283486847014) (lf 114912455614661) (lf 114912455614661)) (lf 811059)) (node (node (lf 112711552966797) (lf 13691617320) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702699) (lf 7453151215494289850380) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573321) (lf 1044942872669519940) (lf 123709085573321) (lf 123709085573321)) (lf 3260685)) (node (node (lf 5704687637) (lf 954863182198259764) (lf 5704687637) (lf 5704687637)) (node (lf 16644513974) (lf 7305658332095684329492) (lf 16644513974) (lf 16644513974)) (lf 122610379350219) (lf 3260743)) (node (node (lf 6936696433977169445004) (lf 9150566955237920948296) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15235326147) (lf 6494001599448057430048) (lf 15235326147) (lf 15235326147)) (lf 1892455) (lf 819740903148535836))) (node (node (node (lf 10000343173) (lf 954848888546983964) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 6494001586253917896712) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 8781541985277836836906) (lf 1663051) (lf 1663051)) (lf 7986798647)) (node (node (lf 1302667) (lf 1008911876090232872) (lf 1302667) (lf 1302667)) (node (lf 106114751766673) (lf 8191075021639542636556) (lf 106114751766673) (lf 106114751766673)) (lf 14295916691) (lf 3244315)) (node (node (lf 2214780949) (lf 1008922871206674484) (lf 2214780949) (lf 2214780949)) (node (lf 12953559213) (lf 1071957876316946452) (lf 12953559213) (lf 12953559213)) (lf 15101304989) (lf 3490133)) (node (node (lf 6375858207) (lf 15436709990) (lf 6375858207) (lf 6375858207)) (node (lf 14295802051) (lf 7674728328156437577760) (lf 14295802051) (lf 14295802051)) (lf 128108608413863) (lf 136348770959400))) (node (node (node (lf 1368199) (lf 1116978477548339228) (lf 1368199) (lf 1368199)) (node (lf 1342097980609806346) (lf 936849886690279432) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 936861435992506508) (lf 1044939579503476798) (lf 936861435992506508) (lf 936861435992506508)) (lf 1153058410315186360)) (node (node (lf 3288473609) (lf 15435874344) (lf 3288473609) (lf 3288473609)) (node (lf 169328347856932) (lf 6051207677487115059220) (lf 169328347856932) (lf 169328347856932)) (lf 990909030104334484) (lf 3326247)) (node (node (lf 10404368998033136959498) (lf 981896881167351862) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356162593) (lf 828753600967917590) (lf 35738356162593) (lf 35738356162593)) (lf 53332689952801) (lf 3424615)) (node (node (lf 35736342732817) (lf 5682227753418909384712) (lf 35736342732817) (lf 35736342732817)) (node (lf 12027736546106405347334) (lf 8560036937906308562980) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 7047274569) (lf 136348502523956)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117002667811340360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6644129827) (lf 6051207670890045292552) (lf 6644129827) (lf 6644129827)) (node (lf 57729796874309) (lf 7305676356389798494246) (lf 57729796874309) (lf 57729796874309)) (lf 131407076245678)) (node (node (lf 1155085) (lf 8486457122796149047324) (lf 1155085) (lf 1155085)) (node (lf 846773498580074636) (lf 8781695088973470040072) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972619) (lf 891817185730150462) (lf 14966972619) (lf 14966972619)) (lf 3318163)) (node (node (lf 10403094675) (lf 1035944474071318612) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 6125057704176870785044) (lf 105015642742935) (lf 105015642742935)) (lf 8120901717) (lf 3408193)) (node (node (lf 1279039888305586188) (lf 123158187999296) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 9445602264933595545776) (lf 6051252716781923729434) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1859747) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 1117015861950873696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 7305631303900850290696) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 882796792335859750) (lf 114912455614601) (lf 114912455614601)) (lf 2023635)) (node (node (lf 7527046286980775231620) (lf 126455380754472) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 8559955859918876213260) (lf 11745452199) (lf 11745452199)) (node (lf 123709085524113) (lf 8560226107782356140102) (lf 123709085524113) (lf 123709085524113)) (lf 3211535)) (node (node (lf 85771907383428) (lf 12885426228) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819259563) (lf 8191102047635353419796) (lf 12819259563) (lf 12819259563)) (lf 120410684874907) (lf 3457353)) (node (node (lf 8117414155484147122316) (lf 126457259802696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161633475) (lf 8781397864592202580000) (lf 14161633475) (lf 14161633475)) (lf 61029808136231) (lf 1116978478823964700))) (node (node (node (lf 11074117765) (lf 10469310492) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 7674593206973476683784) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410282221763) (lf 101166881636400) (lf 120410282221763) (lf 120410282221763)) (lf 2023655)) (node (node (lf 1433735) (lf 1035937872303685672) (lf 1433735) (lf 1433735)) (node (lf 864788446912544912) (lf 7453232280287582666764) (lf 864788446912544912) (lf 864788446912544912)) (lf 14698569923) (lf 3375389)) (node (node (lf 5972959255) (lf 14630469684) (lf 5972959255) (lf 5972959255)) (node (lf 4362592311) (lf 8560199058696801173524) (lf 4362592311) (lf 4362592311)) (lf 8265136760400524181660) (lf 3440987)) (node (node (lf 14966595743) (lf 8486511196778003169364) (lf 14966595743) (lf 14966595743)) (node (lf 14295834821) (lf 891800693055733792) (lf 14295834821) (lf 14295834821)) (lf 135805726941383) (lf 126455381057638))) (node (node (node (lf 4899282953) (lf 100066027552796) (lf 4899282953) (lf 4899282953)) (node (lf 11745468587) (lf 7305766411889671651336) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 1044942878038360132) (lf 1695823) (lf 1695823)) (lf 2105565)) (node (node (lf 5436219409) (lf 119858310889524) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 7010438369321756573716) (lf 34638307581975) (lf 34638307581975)) (lf 14161600663) (lf 3195179)) (node (node (lf 120407060603027) (lf 8043735279319965663286) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691421873) (lf 7674638250666331865110) (lf 106115691421873) (lf 106115691421873)) (lf 1585320401054597152) (lf 3482023)) (node (node (lf 106113677910173) (lf 5903624711100845686792) (lf 106113677910173) (lf 106113677910173)) (node (lf 15503794375) (lf 7010555471708161441828) (lf 15503794375) (lf 15503794375)) (lf 8121032777) (lf 1008906378532012043)))) (node (node (node (node (lf 1335429) (lf 1671307) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 828744803935240200) (lf 15235063971) (lf 15235063971)) (node (lf 57729259970569) (lf 792724799788285990) (lf 57729259970569) (lf 57729259970569)) (lf 7449944113)) (node (node (lf 1206980094371930122) (lf 119857237147676) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 4228259887) (lf 6051198665889813790732) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 7674737355146901635140) (lf 16040845519) (lf 16040845519)) (lf 3514795)) (node (node (lf 12013723795) (lf 1117012565899018330) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 7674584206371291693076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8120901705) (lf 3522881)) (node (node (lf 121506840682651) (lf 1035940077903855688) (lf 121506840682651) (lf 121506840682651)) (node (lf 9445602263833815416992) (lf 6493992588950267789338) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 15638225061) (lf 3506559))) (node (node (node (lf 4630585349) (lf 1117019160485757030) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 6125057697579801018376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595131529) (lf 8781541983078813581350) (lf 128106595131529) (lf 128106595131529)) (lf 1728691)) (node (node (lf 647199) (lf 116553870114856) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 6125012663782550487052) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322190992) (lf 1044949469739286608) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326223)) (node (node (lf 116558702747780) (lf 1035937872303685684) (lf 116558702747780) (lf 116558702747780)) (node (lf 104466222563498) (lf 828759098391920660) (lf 104466222563498) (lf 104466222563498)) (lf 990912328639266970) (lf 3293515)) (node (node (lf 2214846487) (lf 1035944476218802260) (lf 2214846487) (lf 2214846487)) (node (lf 11953868501719538221060) (lf 792721501253402656) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 131407277777123) (lf 9328558120))) (node (node (node (lf 13221798021) (lf 981879287236476956) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241161) (lf 828759097586614280) (lf 57727112241161) (lf 57727112241161)) (node (lf 981896882577490058) (lf 891809489148756016) (lf 981896882577490058) (lf 981896882577490058)) (lf 1693419988264484952)) (node (node (lf 1695919) (lf 123158993305640) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 7453340366678639755276) (lf 3691421747) (lf 3691421747)) (lf 1531272257522515988) (lf 3522845)) (node (node (lf 5972860937) (lf 16643981364) (lf 5972860937) (lf 5972860937)) (node (lf 12953575607) (lf 1044916484390453268) (lf 12953575607) (lf 12953575607)) (lf 15101321435) (lf 3277151)) (node (node (lf 12819095703) (lf 136353669906516) (lf 12819095703) (lf 12819095703)) (node (lf 13758931077) (lf 8781587015776552484896) (lf 13758931077) (lf 13758931077)) (lf 9076870068535266394310) (lf 105557411659787))) (node (node (node (lf 900799099506311300) (lf 8486367050803601473564) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292645) (lf 7674728314962298044424) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 1071965575314260038) (lf 7449747535) (lf 7449747535)) (lf 7449862207)) (node (node (lf 14026940557) (lf 900825490133680192) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503480342) (lf 6125012668180596998164) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 16577519767) (lf 3244337)) (node (node (lf 14698111123) (lf 123157516910646) (lf 14698111123) (lf 14698111123)) (node (lf 141300197744825) (lf 1044936278686892054) (lf 141300197744825) (lf 141300197744825)) (lf 123710025113761) (lf 3252619)) (node (node (lf 123708011454621) (lf 6493920521460625080328) (lf 123708011454621) (lf 123708011454621)) (node (lf 1646665) (lf 8560081973902582349860) (lf 1646665) (lf 1646665)) (lf 15638257865) (lf 981890277923356683))))) (node (node (node (node (node (lf 548869) (lf 1116998270033264704) (lf 548869) (lf 548869)) (node (lf 1008911880453079184) (lf 7453151213295266594824) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 48933703852103) (lf 1071957877390688292) (lf 48933703852103) (lf 48933703852103)) (lf 909415)) (node (node (lf 221195) (lf 8043681221830785957916) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 8560181037701221892104) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 1071971072872398928) (lf 7449731143) (lf 7449731143)) (lf 17249018049)) (node (node (lf 14027071633) (lf 954873083708735560) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091735) (lf 6493974571253223391252) (lf 105015777091735) (lf 105015777091735)) (lf 135254830006422) (lf 3522869)) (node (node (lf 15944730714125) (lf 109964048269376) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557171361) (lf 7674737329858134196246) (lf 106115557171361) (lf 106115557171361)) (lf 1013431976714698912) (lf 3473785))) (node (node (node (lf 1597575) (lf 1117009265149542484) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 675614716802023432) (lf 15235113123) (lf 15235113123)) (node (lf 99135754527527676485877828) (lf 909828290939273254) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1657385142991847472)) (node (node (lf 95118293049477) (lf 126454307012636) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 7010429357724455305228) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502259728) (lf 8191291225207982391364) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3178765)) (node (node (lf 29139004465171) (lf 16644407416) (lf 29139004465171) (lf 29139004465171)) (node (lf 136902151184567) (lf 828753600833699860) (lf 136902151184567) (lf 136902151184567)) (lf 1558297154224275482) (lf 3162439)) (node (node (lf 121506840682645) (lf 116561655005256) (lf 121506840682645) (lf 121506840682645)) (node (lf 13356277955) (lf 6493992592248802672672) (lf 13356277955) (lf 13356277955)) (lf 127558517031076) (lf 94568470110236))) (node (node (node (lf 4630683653) (lf 85765396955164) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 738665111585325064) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044945627757707400) (lf 8781695105466144456742) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 8121147447)) (node (node (lf 1302673) (lf 981884780365135912) (lf 1302673) (lf 1302673)) (node (lf 3288670225) (lf 6493974566855176880140) (lf 3288670225) (lf 3288670225)) (lf 1745107) (lf 3490073)) (node (node (lf 12282159251) (lf 126457528238132) (lf 12282159251) (lf 12282159251)) (node (lf 1581245) (lf 936849887495585812) (lf 1581245) (lf 1581245)) (lf 14832853149) (lf 3342673)) (node (node (lf 6375596059) (lf 1035951073288568928) (lf 6375596059) (lf 6375596059)) (node (lf 13490495683) (lf 1044936279357980704) (lf 13490495683) (lf 13490495683)) (lf 131407277777063) (lf 123154362794024))) (node (node (node (lf 581639) (lf 981870486713958428) (lf 581639) (lf 581639)) (node (lf 10920940892388331929608) (lf 8781442887394336833544) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 114912724033677) (lf 1071953475720118320) (lf 114912724033677) (lf 114912724033677)) (lf 141303956299961)) (node (node (lf 3288473613) (lf 1035947767908483112) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 8781559983183671934988) (lf 12282388627) (lf 12282388627)) (lf 120960574963908) (lf 3227943)) (node (node (lf 1269787) (lf 8265042165009354391606) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 720658409657204758) (lf 12819292319) (lf 12819292319)) (lf 1843297) (lf 3490145)) (node (node (lf 2214830097) (lf 136354475212896) (lf 2214830097) (lf 2214830097)) (node (lf 12027628456416746422278) (lf 828753601907441700) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 9076870067985174806694) (lf 1105972)))) (node (node (node (node (lf 286739) (lf 1008916277022687304) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 8559955857719852957704) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964745) (lf 999889283538681892) (lf 48933166964745) (lf 48933166964745)) (lf 131407076245678)) (node (node (lf 1269899) (lf 1008918477186793500) (lf 1269899) (lf 1269899)) (node (lf 792728653582860428) (lf 8781587002582412951560) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966989007) (lf 1044957171689521246) (lf 14966989007) (lf 14966989007)) (lf 3195139)) (node (node (lf 1812111379) (lf 1671340) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841255) (lf 8191075026037589147668) (lf 105015642841255) (lf 105015642841255)) (lf 6510288981) (lf 3277119)) (node (node (lf 1279039888305635348) (lf 119859653066816) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 141300197695649) (lf 936831191771381782) (lf 141300197695649) (lf 141300197695649)) (lf 1859683) (lf 3219847))) (node (node (node (lf 1335443) (lf 1035951068658057312) (lf 1335443) (lf 1335443)) (node (lf 11611185315) (lf 6493974564656153624584) (lf 11611185315) (lf 11611185315)) (node (lf 128106595147973) (lf 1044936279760633894) (lf 128106595147973) (lf 128106595147973)) (lf 679987)) (node (node (lf 6346382602072256233604) (lf 116559775957032) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 7674512144379207122956) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556937) (lf 8781560015069509140550) (lf 123709085556937) (lf 123709085556937)) (lf 3293453)) (node (node (lf 46732801187861) (lf 12214255668) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261814) (lf 7453232284685629177876) (lf 136352328261814) (lf 136352328261814)) (lf 122610245066955) (lf 3293511)) (node (node (lf 8117288054694580748428) (lf 8486511190180933402696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13624729795) (lf 828753601639006240) (lf 13624729795) (lf 13624729795)) (lf 61029942616135) (lf 954848891969896476))) (node (node (node (lf 11074084997) (lf 981870486713860124) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981531652230) (lf 828753600028393480) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12175256455500754599946) (lf 882806693846089776) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16712130791)) (node (node (lf 1433739) (lf 1035933474257109032) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 6493992581253686394892) (lf 864788446912544912) (lf 864788446912544912)) (lf 1794259) (lf 3277083)) (node (node (lf 1543675913) (lf 1035944469373550644) (lf 1543675913) (lf 1543675913)) (node (lf 12953559197) (lf 855765298966937620) (lf 12953559197) (lf 12953559197)) (lf 14832804045) (lf 3539285)) (node (node (lf 10805829787) (lf 16644669560) (lf 10805829787) (lf 10805829787)) (node (lf 117111747322053) (lf 882793493800976416) (lf 117111747322053) (lf 117111747322053)) (lf 131407143526599) (lf 11543150603))) (node (node (node (lf 1630343) (lf 7822239228152575868956) (lf 1630343) (lf 1630343)) (node (lf 1342097980609806346) (lf 101164197281800) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 990906280989769868) (lf 891820490707484740) (lf 990906280989769868) (lf 990906280989769868)) (lf 140754200477880)) (node (node (lf 5435957257) (lf 16643981352) (lf 5435957257) (lf 5435957257)) (node (lf 169328347856916) (lf 6124994653782087483412) (lf 169328347856916) (lf 169328347856916)) (lf 120960574849172) (lf 3424553)) (node (node (lf 10671595675) (lf 1008918478931623990) (lf 10671595675) (lf 10671595675)) (node (lf 175926223028272) (lf 747680007421476886) (lf 175926223028272) (lf 175926223028272)) (lf 53332287299617) (lf 3457383)) (node (node (lf 53330676293661) (lf 5903588682303826657288) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736546106338197510) (lf 8781397866791225835556) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7047274537) (lf 136348770959412)))) (node (node (node (node (lf 1106053) (lf 1117002668079775816) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 6124994647185017716744) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 8781415882289246978086) (lf 44535120437257) (lf 44535120437257)) (lf 909393)) (node (node (lf 9887580933094851559428) (lf 116558702215196) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1433647) (lf 5534689831825006821388) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 936853182003937342) (lf 16040714443) (lf 16040714443)) (lf 3350935)) (node (node (lf 12013707411) (lf 14228488276) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 6493992585651732906004) (lf 135802505322663) (lf 135802505322663)) (lf 66526963769417) (lf 3440961)) (node (node (lf 88521223397525) (lf 9150593972437638709312) (lf 88521223397525) (lf 88521223397525)) (node (lf 9445602264933595545760) (lf 6125039693076896153626) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 15504007363) (lf 3408255))) (node (node (node (lf 1089541) (lf 1117015862219309152) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 7674566185375712411656) (lf 56628540153895) (lf 56628540153895)) (node (lf 128106595147913) (lf 7453376409769309945894) (lf 128106595147913) (lf 128106595147913)) (lf 2023603)) (node (node (lf 253969) (lf 1409064) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 8781316788803793485836) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322191048) (lf 999907975236354118) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3244303)) (node (node (lf 116558702747794) (lf 112163608395828) (lf 116558702747794) (lf 116558702747794)) (node (lf 12819259547) (lf 8560036929110215540756) (lf 12819259547) (lf 12819259547)) (lf 999920078253867210) (lf 3162443)) (node (node (lf 8117414157133615890572) (lf 136352864600136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15235375299) (lf 7231916398394055458848) (lf 15235375299) (lf 15235375299)) (lf 108203214782563847118798918) (lf 11543830568))) (node (node (node (lf 13221601413) (lf 94568469397532) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 747672310840082440) (lf 57727112241189) (lf 57727112241189)) (node (lf 8043708269824413548682) (lf 1044936280431722544) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16577781943)) (node (node (lf 1695879) (lf 13422362664) (lf 1695879) (lf 1695879)) (node (lf 105564995960976) (lf 7453250294686092181516) (lf 105564995960976) (lf 105564995960976)) (lf 14698569875) (lf 3391773)) (node (node (lf 5972877321) (lf 1117012562409111604) (lf 5972877321) (lf 5972877321)) (node (lf 4362592303) (lf 936830092259754004) (lf 4362592303) (lf 4362592303)) (lf 1826911) (lf 3490139)) (node (node (lf 10671579287) (lf 123159530176596) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853765) (lf 8560181050895361425440) (lf 117111478853765) (lf 117111478853765)) (lf 135805726941351) (lf 1409159))) (node (node (node (lf 79791760605864921497911300) (lf 7379562406379015110684) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234467) (lf 7674701293364533772296) (lf 11611234467) (lf 11611234467)) (node (lf 5436465227) (lf 936857586492899398) (lf 5436465227) (lf 5436465227)) (lf 2105533)) (node (node (lf 9731940489) (lf 1409076) (lf 9731940489) (lf 9731940489)) (node (lf 11437260579116744491030) (lf 7305586274501646270484) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16577716423) (lf 3260715)) (node (node (lf 14698127515) (lf 116560447045686) (lf 14698127515) (lf 14698127515)) (node (lf 106115691421857) (lf 792716003695263766) (lf 106115691421857) (lf 106115691421857)) (lf 123710025212113) (lf 3506545)) (node (node (lf 123705863954589) (lf 6051198663690790535176) (lf 123705863954589) (lf 123705863954589)) (node (lf 15503777987) (lf 7305703376888051138596) (lf 15503777987) (lf 15503777987)) (lf 8121032745) (lf 1116992772206690358)))) (node (node (node (node (lf 1597573) (lf 1008922873824018516) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 7010438362724686807048) (lf 11476983971) (lf 11476983971)) (node (lf 57730333810761) (lf 8560081975002093977638) (lf 57730333810761) (lf 57730333810761)) (lf 7449747505)) (node (node (lf 112709673787525) (lf 9150566931048665137180) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449485359) (lf 6124985642184786214924) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 891820484265033796) (lf 1712209) (lf 1712209)) (lf 3178761)) (node (node (lf 14161207443) (lf 1035951071141085280) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 738671708655091732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1794139) (lf 3547567)) (node (node (lf 86322065875085) (lf 13691846728) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 828753601236353050) (lf 1597507) (lf 1597507)) (lf 15235326117) (lf 3539327))) (node (node (node (lf 1409392645) (lf 1117019160754192486) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952419553286) (lf 6493992579054663139336) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 128107132035209) (lf 8781559997477323096102) (lf 128107132035209) (lf 128107132035209)) (lf 135255098540210)) (node (node (lf 647215) (lf 119852807651368) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 7453178237092054122508) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322158224) (lf 1071971067906162768) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3227927)) (node (node (lf 1237015) (lf 13422362676) (lf 1237015) (lf 1237015)) (node (lf 104466222563482) (lf 792714904183635988) (lf 104466222563482) (lf 104466222563482)) (lf 999919527894007962) (lf 3342667)) (node (node (lf 4228128799) (lf 14228750420) (lf 4228128799) (lf 4228128799)) (node (lf 1459205866317692932) (lf 8560081971703559094304) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 128108608643271) (lf 109960223064104))) (node (node (node (lf 1105927) (lf 1008900885000749084) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 7305703361494888349704) (lf 26940786647049) (lf 26940786647049)) (node (lf 981897982089117834) (lf 8191246178216592326704) (lf 981897982089117834) (lf 981897982089117834)) (lf 206716307161192)) (node (node (lf 7600842271574581133446) (lf 1671208) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3557187619) (lf 7453376395475658784780) (lf 3557187619) (lf 3557187619)) (lf 1531270608053633044) (lf 3178785)) (node (node (lf 5972959241) (lf 105565330604086) (lf 5972959241) (lf 5972959241)) (node (lf 12953575599) (lf 1071938082557329428) (lf 12953575599) (lf 12953575599)) (lf 15101321423) (lf 3318163)) (node (node (lf 14966579351) (lf 123159932829786) (lf 14966579351) (lf 14966579351)) (node (lf 14295801989) (lf 999887084515426336) (lf 14295801989) (lf 14295801989)) (lf 9076870068535266394278) (lf 116557292929076))) (node (node (node (lf 109960357789828) (lf 105563585773596) (lf 109960357789828) (lf 109960357789828)) (node (lf 97318390292621) (lf 882780299661443080) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 999910180299456586) (lf 5302214727) (lf 5302214727)) (lf 210014640652382)) (node (node (lf 10805715081) (lf 954868685662224448) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091763) (lf 693635712381304852) (lf 105015777091763) (lf 105015777091763)) (lf 135254830104774) (lf 3375413)) (node (node (lf 8043492070650799079562) (lf 126456051843126) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691323553) (lf 1071957876451164182) (lf 106115691323553) (lf 106115691323553)) (lf 141302345490593) (lf 3375481)) (node (node (lf 864779649745649808) (lf 828743704423596040) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535120453701) (lf 8781442902787499622436) (lf 44535120453701) (lf 44535120453701)) (lf 136904835915977) (lf 1008911876090232843))))))
set_option maxRecDepth 524288 in
private def p27324 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe4a370c7110e7d1b26353878d0d9108b63be86e104591dc614980fb05ad1d7603681d10616052a35cc1d101bd030606086b90ee21d742ad4d2d809e34b270ac2b90c29384e034804f00f9384635c80c09b03012c0348d809c1f013c67f4e0d886e01f2705c109091a037a704c1091c0f123c06f46e38dc6026a6b4c14b003635a2395c2b305ad1ade06086b70efa1cac6f24e058e4e1a7a701c06101161a546f34d919b2203026bac2a11ae938060848dfe8e731e3c39c4dff81220ab406f445b8126116a359c06101821acc3c6869f00ee00143bc4dfd820a08026fdc38b03fd117e049845e9bf301b415780de9bef105c2534def838a021c6f74df5819637ce06e82d29be3127415e86109bdf044417a8d8e9b2f030435b877d0e56365a6f6c039013537ae06582d69bb303b423f8dd89bcf11dc03083a51bcd37a60308de788160fa26efcddf01813796030840b07d9378e24b86109bc30ae43084ddf8d6e1a8c03b46bd8d7a03026eec0c71bb703641694dd984ca1044349c0610d25375e35980c08ef335dc11d46318f221de43184dd584320a526e9c059026937462e386149b23364411f470f8ee21c3a6c1c0c701b20b5a3afc0150182360c34746f98ebe1be2391c77d0e45373e0898d788e631c443984dcd86f20b5a6e5c1a31a491b8e37180c09b9301541408dc7843208ca35ac6b5018137166dc83729b17085c6c54dc38d461aaa6b8c06d1ae109b6044826c9b8304141c58d989b7f01a40268d689b5b01a46d64dbd820a0b5a6ddc7470e221ac2357c6f90ebe1aba6ccc2af05ad0a1e04680fb050e36626dcc7830e2d357e6af8951025621aa6afc129025a225a378c7750de11d3626285151abd1a7634e874c9ae30abc6b844c1898215ca6dbc6430cbd36d63cb87538f221d4a6d9c5fb0b4936c621984ba9b5f0b141b747838f0a1e0a35dc6bb01811d263c887489b5b040403c4795892218423c9c7950f261a0a6d5c49101bd36a624e85648d2f03dc34b4da7857e18426bcc06b03ba35e2379c78d0de5369610885b504811b9e3be86e68d471df43514d8f80c6363a354c78f0d51366602a80ae84df022403282111b3209bc37286f58f1e1bd26c8cd910dcd368e0fe839c9b1b01946cc46eb8376061406080990dc71acc3c686a68d2f023402580ae8d2b1cc406086970d791a3637186eb0d1a1a5434f872f1b19368635b80c08d27030435986b70d1a1a4c34f872b1b1b363403b4d9f874203041f486b71b3b1df43954d9b8dd61d7c3974d99842208ea6cbc5b51b2b0e941f746fb809e33ea04bc09705921aa43c786fa80f3013403c4d938126122c06f46bf8efa1afa6c8c77d0d6d363e06086b70d261afc0a14d8d800e0fa26c5c2bb00da0c1412446cf8ee21b3a6becd7d0dc5362615d83209b0f1e3437147278f1a1c9a6c2c0c10d6e1a4c39583e68d9703043658d838f1e1ad26c0c0f700f135fe089814a9afb1e3434f4d0f8126343a6bdc6950dd535e6183814a9aef1bac06086950d7535d610882389ae701b415d8d71842e092203fc06900fd1dce03682bb042e092a34dc69b0ee535be3218681199f333c32e4d6d803e35ae019823280f7014403d4d6981fe01e26b3c3d509cd33463218cd09acb12642c24d398a2e128c2fa8d38879f0f3c6b1c54f09cd358611082230c7d35061a785531a81357e26e874d0cc21a7634e87888d07190c3414d5d8f021c063c887008d331e0c34c871706dd356e3298687064e19ba6acc7670d3a1c6c1b84d57843a00d26aac64b0d051c263ca87089aa715c46a8c7490f221d8a381c70306e21a6438b4d4f8f261e5437f4d4d85ba08dc17c477b8ef618c23a5c7850e951b1e34e86c68ea31e543a84d4b83fa16326a4c6990e160bea6a3c33f06820ba413d4d458db2350e3c287029a8307e405181b29a7f0d3c33d4d3d856a09ea69dc54f07b611aa69cc65d1a6f15c4260c7830f0a1d9225bc4b70196130269ac01b00620f82699c21b04320d0a698c33f0686024410c82b704f534be27c84f1024534b6034810100f134ae33a86790a92080c10081d3072934a608b813499db0ebc6764d278126124c1d7845e9a4b044c09a4d239a462a2c2048a849a473464546840d150534861a483429a3f031c06585649a3b19443384d1b869a19ea68cc41f080e2a1a68bc06f0caa0fea68ac72d0d831dc43604d1387f617262df85c90c7d344606880d70069087610d821d0c7d140632a850100de124c1fd4d0f892a117a686c6510cd5342e24e80de9a13152c2374d078c6618e42814d058c9e19c2681c0ff1a0307441004cff81fe33f603480788eb71e343ad42098a9611ca101c209018e080a67dc069087e01f267cc57d19ef123c25f4cf580d2040403e4cf380d210f403e4cf1820a0e2c16b4cef8566184a676c0930926115a283c5070c6a1402675c5830b0219ea674c57b0aee19ea2bcc1d503fe080434485790cf5339e28185010caa339266fc0930752337a672c48d00de10b41d383fa99c707542be848f0ac93386034848d086a0fea03dc069020610ec03d4cdf88c2122c22b4cdd8aa6336e1a8867a99b3154c33d4cd78a9619ea66ac4ad096a037a669c6430bc6179c2f4860519a3197c3408ccf8efe33363ca8792999704840bf4cc98c8e1982266c4cb099a00d2663c21f056a0942662c4a31395) (q (ReplayFast.packedGroup 6 0x74c7a24f499562055c54b4f45840e1a147a24f478ca23d16194866e9e8701bc2834f41820e03e45574e0588f2102c17ece0507d90bde17b862b05f93cfe01c80989e7b14842274f3b80b204e279cc1c3022205a279bc483054a03a404c86a70de61c7c228801304d93cd604882b701bd3cce15883689e63017401a4f2f8b2e195c31f4f2d85323cae107826c9e53121c2d783e89e270374065824b003a01f216cc4931e250b4616c80c905a13c9e6a18716872f0e5c0d3867a9e4b0d74171833c9e47154c05681b69cbf397c1ce4f21893a33ba78fcccd0cfd397e72f858c9e3b1a1c33d413d8a92139a09bc13d003604da78dc6011a193c6627386390b453c5e15b83689e2b13242734f13875e0fea788c0fd01653c3e02b846307520f82786c5590ae53c2e2a184c909d13c2626484ec9e0f05dc0da4f0587b613b2781c6590a113c0632c831e9dff0f5477ec4c709d53bee1ea84ee9df31a242c24ef786aa0bea77ac6390b4a168c02e83ab07c13bce26384e89de30f6c2d44eef83fa0e5a776c353067d3bae2a381770a713ba61ea85a29dcf165401a4ee58ab214a2771c7550e961372770c6430cc13b7e2a2867a9dbb07c42ba4edb9db60bba750c5951d413b6e31586609db3127c2b84ed782ee3b5626785389da70d2433d4db99b720dc2768c1fb03ee037a767c12f03253b3610c827a9d97021c04281ef03213b263aa87830cc13b1e262852a9d8b01943978d9d1af63684005823a9d87023407c80de9d83006c1194ebf8aa635041a780df011a06ca75ec67908d53aee2a2853c9d73015c0584eb788b6117c1d482089d6b1aa43944eb3874a1044703c3e91c0b381403b4d1983aa041c7034d1580c6346468a814286b70a741b6835a9d6300f40768265083a01da757c54d036d2b7e57385b515bd3ab602580b09d57046c0d74ea98ac6133c29b45318a62332a753c0cb0b17032430845878b1619d42c34ea5820233ce0288cf29d47075c0a54ea18b2600d274fc4cf0a82157429b4e9d81d2010c04d4e9b83a20dfc1034e9983a6081a2eac10905a5173e2e785d50c7d0a26144867a9d2f154433d43b187660ec431f4e958e620f9a6becd7d04753a4e15883791d0d3a4670683e09d1f0e441c4867a9d1b12341fd4e8b827215440d94e89898e139a6fdc1051bf53a1e08482d69d0b10bc1fd4e8388f61cda740c06b03ba037a73fc57d040d39f601781349cf70e1433d4dfb83a237ea73cc1df029539de6bc8e75803633f2732c3690696399235cc06b0d7139ce06c81fe9ce30dfc737c2b11b7939b60e981fe9cd7147c0b64e698a9e19ea733c3691ccb0b8c1a14e6386f20ac416b4e6186c2037a72fc2b103c23822685c1e11a150f3e26383ce9cbb15bc2534e5b87420f9a72cc49d1c75395e179823e9a170afc6854e5581e2062401f8e2495c7056c5714cfb820633ea729c43d00fd394607c81fe85170a2c33d4e4f8b3a18fa726c5c50c25392e1d383e09c931cdc35e869f0e6201dc723c00707cd391611d8e438dda1cc41f54e419a6608ca71fc181027538f60c081349c770afc3094323838604441914e399afa35d271bc3a707f538d61d083e89c6733ac1034e3186f60ca2717c1dd1afd38b624d80de9c571d042534e29885e344a713c0fd08ce02ca712c0990d5e09b21d6c3ad0069388e38e83709c1b0eb41d5863e9c170afc1b44e0385da0be438486fe9bef013467e409781ce010404b4def8dd21b040a14ded8226374a6f4c65906491afe32c831c86471afc0a1431b863618dc1914d9b9b360fa26ecc11102851bde37b870f06b5025e04280968dc70214371477980ca1de26c8c0651b211bae07286ea9a2701bc6894dd7811637626d2c47f1c051a36033868c8a0314042814d9581de37da695c2a71bdd348e0338da49a3312046ca47918bd2348a3c7c5511a551e360378e0c8f0b01bc705477d88f237a23bdc0851bd91dd6150826e8edf0164119476d8842346203bc06100ed05a604381688473019411c409b810a026a139c08904e505ae043816a82db021c0b643eb80ce0faa1f4c06707d11146045845087cf019c1f343ef80ce0fba1f6c06707d908f6032823c84830194120423b80ca08ea11fc065047d050e0318142889f022c2274099810a026204ec085013909c6044827080f301ac03c47698f0a1dea3b3c7850ed91cce3c287328e171e1438546ef8f0a1bba362c7850d891b5e3c886d6802b1df400a47378f1a375a38fc78d0e6d1c7638f871c8e0f1c7c38346dd8e3e1b723abc7690ecd1d1e3b487568db71da436d47358eea1dba392c7750e691c4638887468e431c44392468f8f1e1a3a348c78f0e41005634880148d1f1a3c00a4d7580ca35d2710c6510cdd34f60488d3c9c3f01646944cf9820e33e222bc09308ad02d604680b481670234059424980da092222cc09308b11176049845c84a301b4128424d80da0932125c06d0495093e036824e84f7024413d43fb80de0fea0a5c06b0295020603480808163023405840af811a02ba03ec06900f9332e0478cca82ff023c0bf4cf5809e33d237dc1030df5331e0368cc69c3b07446bfc06b1afd06be03581d1029506b60d7867903590b2614e80f106da0b226b4c06b03a235a270dc689069a335a70cc0c90c25385e011803107f51cfe2b2839b899e14f21c9c39b0cee) (ReplayFast.packedGroup 6 0x27ce0368b310f8f09543e3483d8dd6103c2058b5b16ae01ac2be8af902a62c32375c06913fe283441e901f0ca21a14505866b080e10048328a090dd6280a41ec069141a1bfc03489ff20ce101c20684011412283c50190650dd6147441a46eb80d20ff402f8027002e15747c9883d0af6337c2d083e113ea281c4fb84672096022c23f89eb0dd627ca833c06914154196034806d13f2035406282a7053628046e689fc907b15f4505840714111bfe2b386ff09460ff406b80c500de01a441e84bf1505418e1a78134a0bb12fc545505b8eca1b140b2483d8dfe0ff406b80c5097e20f2547c5910b491bae02086ea94cb18e4319850494b3299452c483d8946407c06b80d500da01a452a8a8b0a2e418c41e85b50c262a3a82bc603202316442d447f78a66159237fd05b0bd2128c37f840f20ae1bfc207840520b6128c1fe901f01ae031403684bf188232942d08c0d04aa1f2a37fd01f20ca417428b850b107a209481387ed0c8219643fb8f9520221bfa82ec4a307fa4172832c4a307fa407c82e90638a2e142c41290618caa409a82ec0d7018a01bc82f505b89460ff406b80c500de416c82e842520bf12fc658505d87fa035c062806f097e32d282dc40f0822128c1fe80d7018a416625f8cbc8bcb1c0417845e18bca18cc2f050579a6e198a82ac40518e10a2623482889e0b131c2a78f04a0a7190c33f5051815a11ca827c69507dd41361d2844ea097034c0118fd302fd28a63c0870105d927be4f689f513d606144f949ed93da27bc0c38a2893db06240c189eca093411c5354e07802600147034b8d971a054c5eb50478816105c63750458d3e1c9c1f34eb59d6a0262821c653064e3ea2820c6510cd940fe09684e0a07b1c0481dc71520730b141b9503780de01b40348a5317d32fa412f8c1aa06b01bc0368069080e10845295033858a1fea818c25304aa298a406d0271019409606b80d300de01ac812502f84b2057458b502d943605444fe502b8ca2409a5d8c06d00d601a452b8b6f02a62ec2814c06d00d601a48148a1702ba2bba814c06d00d2055c0a889f8a04f01bc03584c70a09203681385130a1e2032813c81f0a32202a812c505099e1592811ce8718c540863f9882f046e1f1a80fcf4301ae034c037806b0aca19442678504a03340640358069203b29bc0aa8a1ca037053450e501980d228c2584cb0902a605645794b099612053c5b24def9bde090280bc023002e04e280ac0d3018a404e103834f04013c7e78f8760a0233334807c6070cfd40361aa8d5520170dbc804c71d0f3d29961298a649e470d447915007901a07c43fd50059a861d92801c5530401400633d85510aa60f827ffca2d04b628ba7fec0d5018a0b5a7fdc25d04ca2eb27fcc34707313fde2a3867a9feb2d044fe825d16493fce12c825517e51fc63df87f1046e20427f8c01307dd3fbe037806d1fdb16442f14feb81ae031425f435b837e0d6a7f4c29b0ef11a36346823a9fcf18e431e82289fcb0b8c364c349067d043e07481c7030e148404c86c9021d3f8e1d0840107cd3f861068fdf855208ea7eec139026a3f262a884e68097012c7e44fdb803e009c0168033099a13aa7ecc7230e753f5e68883fa9fab126c1fd4e258b9a3d9a5d9cbbf04b22eca70cc0db0196081a0b5c0cb1c31043e087818702d51ab66b0824882d31ab40b48003001e3892356c6d10d9e1be4356826d000a02627e9c34b19b13f46290816c9c4b0a647124dd9838637627e7c06303961aea7e6c4d1076e18fa7e5c2a104813aa62a284531d513f2607b807c858f022c108877504da1bd416386b49e4b0f7c02c85a88f5f0d1c79247a99f921ea409687ae9f9304ac09487de9f8f01b4125802b01bd3f161a3867a9f87191432e4fc1898e3efe32c863e9f7b1a2468d4fbb809a01fa7c4c6290c563e227dcc4cf0a6e0b642844fa78b223e9a7dbc65909fd14962ac85249f6b0d4405682909f670f1c1ec80349f630d541b84faf846e30ba41fc83f0bde1f327d6c6871a193eae2c883f50bc53ea6343866c9afb35f403b4fa78bfa168a7d2c093011e151c29d4fa3805609227d0c6871c413e7e04680290032023c09c81b49f3b154c2374ba18ab22e827cdc2ef0e0e1e2c3304f99811a02441484f9785ba04a41774f9585ba0bba7c6c34f011a023c7c64f938a923bca7c8cb03030a2a727c7c5f70cbd3e362a681fd03653e2e09682ef1f0a3e0e2878e29898a13723f0c4c70ca23bf42828e290cd51ec6049808f0a863e0a3d5c7ab025604a43f047ab8f5604b43d84f8989ba3e1e1778f858e0e1d3a745c08d005200640478e8b03593e0e264853c9f03006401582329eff0b5c14745bd8b7a18fa7bec291019e030c16b4eb388fe3aca7bdc5910c7d35266a487989edf1c1c7b74f79897e11ba7bbc5590a4d3dd6049808f07353dce01480cd02953dc633c839c9edf1e2c32f4f6d830e2b2a7b5c2b5043e092a7b4c2af1ecd089611282270c7d3d9e10b824a9d0b0e9c7424f658b6a0fb27b1c45908be151476a4f618116120439b4f5f84ca30ba7aec2a7039a36825e8cf5d0ad215bc5e84f5d995615b45e74f5b8c921a027acc10503a6037a7abc38b05a13d560828f5383aa037a7a8c2ad05a53d3e24684ba8f271e4c3bf4f4d87e200d27a1c06b1e853d167a2832e9e971a6c3c34f458ca2))) (q (q (ReplayFast.packedGroup 6 0x43e087814f00bd009e1fe80d701a601bc0358027002e141c40f83e11e161592087c05f02a2043a40fcf05203e207c2858511106916061b98575071f1d5c38d410f80d2288c02f83fd01a603140a68a39021e29fc1ff8a8b071e2e0c103438f824a3fac2c084ef0f51043e034805f029a28e45c283fd01a603140138017021e08041039015071e4002087c3fd00be2e14034814d1472043c5c3838f070e19ea5c3c3fd021e01a402f814d1472034c06281ff06962d4e5a9867a970b017c0348b85029e05445374b85944601ac0348a1d081e2dea511c05f1446053c037806b02ba2e22574c55115d12e0e2be8f428f5307f43d441a9835219ea5aec25517ed288e511805e81cb06240728098944701bc0348a8500d201bc035815114452d4e2bf8f42907b1544779481f903e145c412410f804e005c2a4883c808f011c0874b1d8c7213b257bc54f15d3131c2764acb80de01b432a85e2950f16442d14a339e96189a3dbc15315350e361c68e7a8dff01bc03586390c661422375c60706aa3d6a34ec34b02fd17c634e84da80bf017c2c1c5571e8515ee32f8d5d05dd1396206841914f512e625c8c9f084a328a25cc41b083a32e21f2c4050822103c65642d5881e102c2088cbc80bf0ff437584b90dfe160c2058405081e139402f83fd0816101420784e50af603540628023002e19ec1f2906305a913962728cab0aee329202fc6ff0dd612e42bd85f100be28cc2c6405f8dd612e437f85830be2103c202806b1466017c5e7815317091e8e108877880bf1bac25c86ff0b06103c2f88a33082201ac02f8be102a62e4a02fc6eb09721bfc2c1840f0be201b4035805f16ee2dbc12c87b707cb008c00b8af680bf1bac37f8583081e28cc02f81531779017e37586ff0b06103c5198bb10dfe160c1f2846700bd0f961fe87a280bf103c02f81531595017e14d825901da103c02f803901361aac37381530b422eac10683e5028208e22f8c57b0cf5160e37584b90dfe15ec037806b0b0617c42108157170d17c603783fd1962105c6048c9e8b071bac25c86ff0b0601bc035857d0be22e240a98bd48f4b0a846c647a381ae031425d45f18dfe109425c86eb0b0615f4037806b171a1bfc20d84b90dd6160c2be806f0be22f2c037806b02a62e0a2f8c4b90dd61bfc2c185770af6168433d85f10f461e941a887b68f4b1bac011801702691e8e1608259206d17c633d8023002e418c037806b1ffa055c5b945838af60ff40378cb7083610846508cb30be22d4c2c4457b81aa01bc34485830f461e942bd8e8718bd1e960378ffd18b6108462e47a38d120354205840f0f4615ec7fe8c608f47408c65d458387fa035c062806d00d6017c07687a308161014208840f0f4a09645438cab19762e4466085a10b0612ec6078bdf08ce00ec0de83e515d12a1e035857f0af62f640a98b8e8f4b310c2bd8c408f471e94037815702a61e8a3d2c06f00d62e245c584210af62e1a3d1ccb70afe2f5237fc4b90dd60ff4037806b00d23d0c37f87910f4a2a1458e8a8314462a1c2098a7b0b42290c1068c090d121a142bf8ffd146a297c079825316ba12843d14b5d80d201bc7fe8a5f0f96187c66847a580de01a43c88f4307fa302c5458a9107fe11e453f84e50b42291c5ae806d00d2295c106806b144e0354069805f0d121a142bf8ffd1472298c0de80f30536094c3d18a7906d20bcc11c86e71b421e9430f8d6e8f470a6c0de805f05ea0db411c87a31aed302e0348f4307fa01ac2038401144a29f4604857f02aa28da3c9c7931b6d30262728b5d8b1a2d4e33d8a338046005c0d2813489cb009c00b84e5107b152c1f046ff89723d0c2be901907fa035c06286ff09751fce543840115011bfe25c86eb1e861bfc3f943e585360834371809b07ca1aac373823a8fe71fcc2bd8577107a19ec0348a4700da295c06a8023002e28cc53182530f6e2bde1a88134907b15f4037806b00d220f45118155146928ce1c28e86907b01ac034840114420554519482f84a63fa23f9c023002e00943b78ce906a204ec3f1c4c702791f1e81583308dff1bac25c8f430046005c674834b07b604ea2f8c027002e119427283e0897312e437f901f106a418441785f10fc512e625c86ff203e20d41fe80d7018a01a440f85110f8e1fcc53f83ff20b91fce37f901f106a207c28880690f8e0ff403783bb1fd61e4441e86628f8f1bfc80f8835103e144425c83fd01ae031420584110fe6416406b80c500da168425f8c410f8e30323f9c40508160ff406b80c5097e329225cc6ff203e20d41fe80d7018a01bc03487f30972207c2888a85193e105c82f44b98fe601bc03484b9150a29ec20c87e289731fcc1fe80d7018a01bc57b8c9f082e32c425c8b518a9e3a2257bc4250fc51fce37f8b530fe60f6c24f901f106a01bc034881f0a222d4458e47f38dfe035c06283fd097e2bda3f1c6ff203e20d481387e30cb236dc3f987810e023e5257bc06f00da01a461c8af715052d4e1fe80d7018a009c00b84b907c22c7481386590caa40825a8ca8515ef27cc2d087c715ed2c76037806d187640d461c4af79816108460449f393e610842118cb893e732c42128cb4907b1e043a484e08dd71bac034806f140a01ac57b815716a51bae3758411081e2d7437586ff07fa20f47f5840508162d444f985a11639) (ReplayFast.packedGroup 6 0x424e8498470a1b311c407e84bea1af0ab413d50d587521162869c2e90b2a18fa867d0cf1a8d2d665ac8526a1a317ec33850ab8cb232d2340d00b0d01422e2ca85911fad41762d190ab0b553b8e248860b20da12fa764c2eb0c7d351e2a88e88924b03640f08d4690c30874119483582ce14aa3a3cec9106a1134490891710c2246c49385590a4a2a1c3a3908b1249218648b8861025e3b8a764cd8d106a3b2448789210696154c33d891720ba1a1c493505d8d162a1c226891b20ba2492865c9d12196276a764c8351242245c764891a97b300d41748bd8a19f0f6c4874835906a433c4874f158a863c52867c543099243361ed84e6a1971564807483596a21174019801f076e0ea441a4b5187b62d42864c1ef0ae5431e0f5818e8e0704a40f48702a18b01d40b250c3971e0cf215bc343067e0adc13d50c18982198285fc2e31f8142f60928f94a17709dc14950b985c60d9419e50b78cae2f62776c5430992017402c84ec8d071a0c0b38eeca16b0b8c329863ea033406413d46998d32197a859c2e3068942a616090a8a033165480c4ec9889a3b22858c1e30b0d42be09690649dc7246c7718920a15b03e40574e6782fe399c1a04f879f0e1382773c5ab0b4a0f7477350ab8c7634c27bdc4cf1f6d332632c8f7a945328a466450a983c60dca853c2dd05d9333e2a3834b199d3c761a38f1ca14b0d1c171835d067d428e286812f20c9428602a80b0a0cb3e24832470386aa1c0a26fcb5909bd3cbe1718f2e9c470ebc24984588f3f388c3cf4e6782fe399a84fc33d03b205fa514c2dd145142762c8909b8caa18fa84cc3b50242344422f50978a9e118424584e70996132422f4cb39966141a84ac48b097d17962f286609adf25746b7895aa127117c2458472a123036c1b4508f869a3c7240ac02710291fee01387fa9ff70d547fd508da0ae16aa1c7c38f06e5422e3ce900ea11300c400f8138a10f1434331508586a60be2841c3d11d45420609682eea0ff1a1433d507d89a200d26e2cdc50cc11d36096874ca0f70edc22f50798caa179a113c22704321692764c6430a1a3b2429250778bd6403c7efcfdf0f3141d62868511136141ce2f58fc2a0e318e431984fea0df17d432e506d87a23e9a6b7c6070bd635ba835c31f20d3075c08d817ea0cf0d5449750658cc2418e3c08bcd8e021d245e65061820e12fa381c7031f293b8e29284c50a1a3b8a82fc5fb0b224142543c5fb150d41762ac85251b6a403e324900ea0b3194427f50518c9e17724ccc6071331412e5a6861f168d40de30389da8a130ed401886510a123f34171814a8bcb17943c04525898a1492793c12f1e4d40d601a82eb0edb134c31f42d585aa1db2781c4d3028e3c0a4f2c9e513cd3c9e0f78f951e4e0dca4f2c55913c517ce4f2897d13ce17cc47550279182256c49785f312b9408e1668294a04303641035019843216a2800c3d10b5112c625883d308e53fee6dc8cc89fd70f747f4c2310b513f7e3c18db69eb7181c7ad4fd187ba11ca7e5c50b0a1a26da7d7c6510c7d3db615682d6994f1954301480b804e202a5e8c11502752d6e5868b570ada2d6a5e6c4dd16b318bc177456b8ad615a42b78bd109b22c3a2b5cb59194e15ac5e64b5989b22d642b58b0a82d30a740b44f63892e3d8a511c48514453d9607f808097673fec5d945f38be63eba7aec0651eb938160778e049a2b072c68a4e55853239526d2c0ef1b493a6e0828e9a8973010404d43e587ca12e27acc1c71fa13d3e2438f649e9703a404c4f4582123d3a785c2b11eb13b5e151826c9a470a946914cdf8a8e337a650c2211941113e23b844e8fef076c3fb4ead83b62b02072c03f01c93a8e2a990509cf70acc6784e7786aa3552703c1e11c1536362a38ed69aef046c7514d5d820239da3c6c1010f191dee071877a96cf17045b34d3d8d0a3882298c1db0a6133a62da868c99bf05dc29d4ccf82ee14e431e834299770324065827b0066116265cc0870116130c264852b105132de10b8248996b0b8c18e4cb39f6e3872655c2af049d328e0178345067a35841a584cf02fd3286180824c98bf085c1264c5d801a0f9a11ece070479316e31e832098870dec7a24c0f87420faa606c4971c291a36703868c981707842b24b9984223f2a40fc81f1eda2e62604c6071369235632b85910bb91e462f585f711a90b5616a879093e70d0c13e8d308edb0b54546876d15210b5616a89f297d303dc7564be1899214e25ecc63f1c1a2f3e2cc80349797190c667867e889f0e8c2274b9386d20d1c1a14b918b8a3f525c7c21f1a792d765f4825916b92e360248415077d1fde24a87f69717046c6bc4b89803e0ea47ee460d8caa1772305c60b01ba18325c3c6070d021e64385876705f218b42dc4b678c6618e46b082af0495289602b80ae877b104c02180e908f20e847f187291b3a1a443a283bd0a1e129a3afc0870222070c3af4a23810e019c0e386951fc5160e1d084791d3a1aac087cd9d07cd017e2da8fde804f01ac1fe805f1446043c013840f08162e3c7f5806b021e288c02f8027081e102c5c78583172215f4510c15916cd009e0358069024a289c2038401144a28840138f4300d601a4513857d1427056c509422d845a1aaa5c2c4c509b520be106882e97071b9411c4ac18a6605fa41ac2330b51207e0c481831581)) (q (ReplayFast.packedGroup 6 0x2e045a7514d8cae450c31f4ff3874e3f5a660ccc114823fcc5f3514b83c2141a8a4c3030a09451e32c876ca2870b948a34e2780ae389a897c0db07f533068a1912e9937330c64d867d1981451e1738034a247009c3df49d9857a092a4d1c5150a36268a163c2a9058d26ce89190da935326cc4d489d8a28b05d429e514384be094c52751419a32141a89fca71227b315c12c8c2ea2773ecc89cc65909a60b9c31f51378aa2133401a813109d144d60568f9ca2673edc898c6590c7a0c725c0cb81029e29e2897cc191fe62972896c05b027144ae3858798a253153483f5127822e046431f51258bf6193c2f15115a22a306412e8a5ca24707540d851218aa611c288fc5470a6d4476162900ca23718fc08e8504a23302840d9511789ae14e288ac25b04ca293a7efcfdf20a539861af8e60a227145428e89a6a22319542ef510f8a0a39e427f47d3804e1f4a886c0c9018e0da2885c6570bbd44261aa836ea1c3006409c90e0a20f1ce43a144ab896612ac06f51058aa213a2260c1e3098124361e7890ca207195431f8bcf8b2e2f3a87fc177067d1a0e3c0877f0ea6333434185268ed30b7432587689b7736ec25350fd8c761832861c71f0d4d32d617190c31969420616e9080a1f7059c0d850f78bfe343287ac50f0ae543c60a78b769e3f3c7c2b94d4f9cee353c85350e58a3215c286bc2370b7138b60378e2ca19f140c28284990ac941d60d881b300a604e2356c2bd0d5941762d1805d046526a628c89a89277144c49d501f820e081c06d84bc91fb0b1447e43b989a20fc41dc4ee38c023eb26f1c49508b536d6268863e9b1b122c22d4999803a00bc09c40b38eaa1d2c5c240a9815212a405949258eae1dda254c6871fa6243a1bec057036902ce05490cf06962664254854702ee363487f8925203e0df46da8f170c7a0bac29e849508b2007c1d490f7016536d60bb834b0152151c86790ff05c643ec85a4d6b9f66168a2f3cd6b07c112a64cc8921015212a42f3890f0152193c7f785910696154c6b7906d06fa16942d18f7902de0f2c8728de3042e382c2ef45e78152193c7f78591219e0d2c17190b521ea179c878817320e925fe5c785f1860a0cf22f3c34b05c643d47f785911ade16942d183cb21ca378c10b83651dc512a6254890f219e35bc2f88167122e246c2ac85e71b6a25fa2f8c34b20ba0df41e590d68953243c1a582e30be2059c6b790f5219e245c48d85e7203e1d54254874b0b460eec2878b849e2f0d0c78b833e9333266448750fb856e135c87d499981520b443008921219e3f4c3348917120a242c45b850b058a31524bfc97f0c9639dc4cc867e92ff403c4bf50fb803a43f287bcf3b0b4d43c617185f0a1af034c06a836921e10df62a9834b20ba0f441ee8f7906f9432e48082c5116542be32885fb0cd541d62fd8591150e169477a8fb307ea085c2f15027899e18fa7e8c49508b134de2c88d369f0704b47c14f778c1a3b2615e82489d7f0fd42244e418432435a6b9c515215d35062c885a69a6f0fd43064cd383e20dca405cd370cc102ce0d881b501f202ca3cbc35d215517ce00e803307c117c687f8d310b4902a6054890e8bcf13147bb44a98b2a164c872437d869643fc2d185a5079634cc87240a986960df487f855309520f442d48e41015201640da44a9a2020df46a0834b21fe154c7e990cf0952133c754853d097e11542b58e4121e216a41c18f0f036515ae2a980a91fa112a6493855306960df487f8f791ade39042d483cb0b4a180c32a856b098617a41dd85f106960df487f8d6f1c8216a488083cb0b4a12a4301456b9d92179a254cfd31ade43c41c1836106be0d4c32a85531ef20d2c87f90cf10163afc87183f906862e3c669437da20205dc6b784a9011e15ac2d183cb21ee1ebc2d28fd30696378c6b9835f06fa3b8c8138927220205dc6b7856b0952023c2d183cb21ee1ebc2d2834b1bc635cc1af8ee31fa60df41e883bb0f2e190c2f9850d0cc21e043a48b8512351e5e2d2822b02ee433c3cb8ee38caa178c2ef83f90c211e5e32189d721961e5c3cc87010f060bb433082dd21f535be2a9801f01520f7484944a9895215ac6b78ee29367143c28989b29dc70d2c2d48de39b8e08cc174833c970f192c5c344a9895235be1e5808f07a2180c32a856b02e6179c2f4874709860eec49385f1a0ea17c43314747a19e245a37fc2dd0c8e0be2254c4a90ad705cc0b78177011e16542c98d110dfe4392254d10106ba0d7c0b78177011e154c2d482331ae6009401990930146067c06f8de309520fe483c44a98c0612a42a9846b0fee3f4c8808383219e35bc3a389510ad625626b7c3531ade1d1e3fb81770e8d378e7718de308d544063458fd2a1ff18ec2ca82b6a1e30d2c19f834121f20ba487850fd827243ba87dc51712c5249606689249ef3023404980c301a23de287cc08f004243aa87bc22721e12f66871833c84f30094114827901bd179e8698bd91a2201b403780d50c22179a878d0f121c943d6047802b056d43ce2518936994f329c31f46ff8aca1bfa878c0d504f543be1a590db067e074c0d850ed8bea24fa875c33f0682024487150e9811e02441a050e7818603341038e8aa1cb0d2c871803502e60ada871c2e905d600d2870c08f011a06d286fc5950451437610381b2a1b706c40da80f9040d) (ReplayFast.packedGroup 6 0x48166ce83e8a4071cc48f051ff8122023c8ff52018122023c1a48340a3ff0d1c1a04dd5951216c45294b1d85b23a3423744538a9e0f6c58e8ef082e30d44056817502e200d42298dd51f6947f61a491fd04ee2f628fec03502fa43aa229c2cb231e114c29b8e0908dd3fa61ef8fe8a3f70a4c8f3c0fb016146262ca822f1de1425e1ed8ea3212e445a093c2e1024e0bba8bccd2d073945760c08db89edf191c7b790a6a1af07f42c44eb5853608ea6dcc0e91d6a466a4eac6471b71226628d89d490db2264096886ca19b195c1924e978c9a435a61ec3511d2d30e613b8d20983f479c7794c1b81fe08025fec54f21992fb68bc803495a712748c44a5983b64572524cad314b22922569cad304b209545fe4ad397da097c60f4271987230f460d827115a547e616f82eea3ef0b1445741f38ada07ca8fac0330056009400e834b17b147ce2a1867aa0a7156482951f18a8215340bf51ef8cf20a428d7c551235d3f661d184511fb20efa8f6c4c71de6139c8f5c05b1a4947a67c9854923cf016c27351e58aa213b28c5c0910572462a55ec18903062af2674c48719d1478e0718076a3c306fc07986bca01340246028c5704a630ba804d00904c2095c60c500997e6096c5f34cafa0123ec261fc585020e162261bccaf186e16bc61f4caf8b6616c465751dda3ba2a7a8efc01f00f92bfe5588aff030a2c328eecafd030a2c128edcaa9153e2aac243820d074210048c9422d808208b425c4fa39f46037a80ec25916dd2dee5bd901c9437286c0af815316ed286e50d815514c52dee0af815316f50c36127824b061a35828ecc21f0b8e092a8ebc51f02fd475602d8134a3a7170431f51d1874a11fc1f451cf818e036c25d50d5891643528ccc7af065945c68cc917113f92b8623e848715c11c8639086b090fb22840f8887ca39b03fc0e88206910f22242ac8886a397040c21f84bf009612dc2458470a3931a142c6487390e6214411b88a09b6716446d951c7843e0ad412451c5996e013c0648cfca34f469c127811f01b2052a86dc1011b3106c686d81d10361470e0268d24a383013409c51bf81fe081a8decec507d2003600680130ef146ee2638502a0173d6c162900aa3730acc6f58cee96cf2d9c7b485a89cbb101c72e453d876e14f429c85a707523f428dbc2bd049d39861a385390a7a12541d48e6121d546d63428d0ca367165c1fb85e2876f18e429c853d076e3f42491c63d0c6e140a48cc9190a1e248a8d8c51b0a2a244a8d7c4cd09cd1e6e39a879a8def134c282421384261bdc13651ad80ba2be28d5c6850cd544f60389115227946a603590eb023600d26a4c5b50b6231ea68cc64b1a92355239ecd19091a13fa0d4c1ab035109c614f848304e2001c002845104da1be439e4271853e03d404d86a70de609c26efc0611bbd469e6b0824ca34b173474251a3890a3f8a8d0c4791fc5467e07f858ca33b024415a80dea33711fc1d283e69d5b046c756437787060ddc33d41438396050a8ccc15902a62bc25f0c54317c143fe0768076a1831c8c1df50158ca220126b1c34b067d2096243820d232520260978f948fdb42f427544c18c6a13044128d630982009c3f68808904b009c3f683db10111fb606b80d31e8615943efc3d51e2913063288641106201ac0348023002e3d0c2ab84c10fda1f7c2868139144e078c28690c0898320c44128f430aae190403580690046005c28d81390cc21304513482581ae034c7a185650cb2194431b8831018a01ac0348825202e04b42878a271692405462190ff0401465e036806b0c7618cc19051258b2201bc0369124a32b2c742d451218bb2276288bc0ad224112e607384b89e8b10cc7a2501b8a82406a817c547222d2e261da8b8899470ba46514397869e0e5a1e0c255205d0116022840d074213641e051938b6a366c02f5191809e355a8c7c2cd0596037a8c6c05b07c1462e0838daa9b7336e432f4f9b82523e6a8c4c2b31ea9408e5a48a6f029e2dea050c0a12045461e028807ea1bb023c04690dca30b02340498470a307023c049853ca23f0f9453f911f152146060a38a64a2ff051c8bec5051932140a8bdc147064145e68a19146a2ef18f478050f98c6e433a191c3230d9939961a5808f012203340678e6521f145d62c983cd0b4505a60738168a2e716ac2d2859307c145c60ac814d1435203e28d851d101d45be31d8633063d458e2a39162a2db175c31f4eaf869e07f4757516b8cae178a5c0c551170200d28b4c595045e16928b3c119036940860649020a2cb06dc0d981151e75458e7ba8d11006936d601a817321d5149632c8db4816702cc29249bb8a3626ea80dc55d1da92c265848a31203627fa265c3cd099613b23b6c6550ed9458604780910685457e33b81b6a1bb030c06690dc95f3024c57c515d83c20cfa8adc331063945668a18fbea22f05d488b4fbf899e3efa39fc73f0a75455e02e85a29e97010c7a551558c76086c82e4ec1805e3b0257cc3a90069289e5108b0d1416054c57c4a21a2a628845135153829a053c51c5151a04a3d0a8a7c2bb0495326624c83fa98c711542354bdf97be32641b68c62a23f100c5424d118a8e3442635cc6b1913322433e8c8c9a23135c0ba8d111fa214f2688c547223e14e422c81751a2143be0b885389fdf18dc7f790e2970304c40b990ee969f)))) (q (q (q (ReplayFast.packedGroup 6 0x18146218a97195e31fc5514caf9d4a2aa42438ab11fc61cbc6bd8d2d153a32bc1578c36995f2a7c15485b5041a090455282f5071639bc5534c7f81fe020421f8c4d8c3e2aba621c0ff18862abc624c43f0101310e55b80ff19e607441f18ae1154634b467f8ab1153a00645fb80dd186f36f45fcc38b15492fde0348df91bfe2a7c8ed8a4d15412fd63128aa297e703bc03b44418bd203fc1f1849f17e611040404bf380a233fa5f8c40715612f961858aa497670c1455247a381121e8a37dc6fb1743187455a4b9d84b6094c12c8ab5153a27ac30f86fb155d2e6e2da84871b3a1b9c1f4801300bd2e5607a82a904b22e462058ce8961f118486a481f8b622c3c40f4b8b952e13e45594b6597162a92587c001001635f257fcacd15492bae6ce83ec959f07740a5801b1562101c207840d155e27ac67d8ab4959b2b3c54d81af02362b3454c8aa3038e07145598aa706f6310c7038f4115c3187c55b4acf837635dc54c4acd9aee2a640dd81c515362a9c0828c42949b293455a8a8984ae34b454e4a4d8f560ff47528aa9086e10fc5558ae10b6a0e846cd8ea51552040404482a900ca16d4691848707420bcc6b48a9b154a3574553808107fa10fc1f49203155d170e2da83a1090e0fba2dec5c30b7929262fe9056948310bc5c849a9935229fc2058ca493530ffc2028a8a934726a428e89a2947f13c427b8d60947b2f14518815716c928660ab815d02be2baa4fdc9fb02a2286248cd1b1123123ce8a18f00919b0524434c6590a05212e425885b025a215a425c129025623ca41fc54721dd20de00f83fa905b014c09d48278e861ce4228481f85520974359481d9ed63da4149481986623c02008c01107cd201e4038c05185e09545384807900e097412b8a40900f2f9c1318a4e8ff32ebc5b68153149d1fbe44a812d10d11f3688a913e8f8b2ecc7ff8a3a8f87095c12e8a4a8f831f040f881eb10951f0646681e910a11ef67fa87bd141e096459b47bd8f9a096c4fc47b594921ef440c87b514921ef440c8a3e8f7b2924130826304ae29323dac25b14790e3e0f8838f0ae51eae08080808f33131c84d4523885a168a138c4bd08950086010852304e11b4640f8afe8a47148c01086d10f3200640148139011a023c0d687ab20ca208a368c0210bee1b4428a87c48da3008401480190da204d477985491dfe203a3ccc81d0ed3153c1ed91848da3148c1a58e8a8a47148c01085f70bea1f0406680c315120f4425790032309148e01085f70f8509ce2a48efa84e317dc3de4215995e39da010c0cd018600a4138883f106e008441687b104e608541008547069e438210ac7b1104e143c046808f0a4606b410a81eb0f69148e3d88029003204e2139c8370f62209c28780cd018600a400c8807040e07c409c8215811a023c0d68b0d02561ed2010c83f04e203340618acd0f6a0084103920f0fb5008641f8acd0f6a0d3c010851f04e220dc06880cd011e3a2c8ff837b0aca2e82010c83f04e22b343da851f106e03440668021012600b400c8091011e0d2c3f78c1522c243ac8738e8b0ff20b6c1a9837b0aca15646aa8d1918fe31243cc8f390a461da436882150df209ca566c51f107e09c441b80d1019a030c04680290032023c0c081eb040215942ac8acd1736061c09a8b0e9513024c04683d108d91cfe06880cd0126023c39f49ed898e359a41fc0cf019a17a40148d0d0d0e482c048867704e2399c34388178cea19dc86e47d5811a024433b82928f9b09741328b248f7717a47d642718bd246d41384695868e4582138c83f04e20fd440b85f90f9909c613880cf01861f544f68b950d2a0b5c7cc46958f762a244f680c3019e0b3c131826500c2024c046808300320244015808f04662f945f98bf9173a2fdc5678bf104960c2c182847f074a104407185ad16d22fd41f481c305461a525cac677186d2bee7c88afa95872b0c5ca8187160530de2f48d0c8f772a2469087ba951327b41948a8897cb033c061801900560b3c11988189513033406789ed0bd20da48208021005a0064047867721d527b601080cd01a2030c06785e920863e8c00c80910056023c8ff8b930c6e3ea41bc920704661f2440cc25d04ca098c5f247d584e21f34131826504ba033c0618019012200ac04787d5103242cc69082cf04662f941828bf2903309c43e6825d04c61f5406880cf019a008406185e91f460cac16b913c8fab1fbc04790a523fe1fe41a982dd0c96380a3d3cd9d233509c64f6920d1baa17a441f8653235617a4904904301a2033c307802b04960334061808d005200640488271182e47bc2a9854f040a04ec3d387d484e300ac067824b01a2030c25e881904e22a2452d4c179ef20f448c24c1585c64582138c091182a024c61b808d0b6216bc1384c15982e16c42d78c14982f31342d98c16951316cc544520d93da48346ea520f86a23a2a690c091011e0b8c6904ac5830e2b12906c0cf018617a416b9043107d27b66ea85e911aa034406786108f4f023404789ed0b661e9c50249ed811a023c4fc87a793da1e9a903c08d012248326eac8452412483c41d80cf01a218540158251240e3752907c0d1019e184482f52078b66481a906c3490521482e06880cd0126023c32891ab0cd619d439f52098186006467e5207819e034430980cf0056094452d85af1075) (ReplayFast.packedGroup 6 0x367e03380ef0d7a1cc46f24d9b81de019c0058ea515362aa40e083ff1b3d34ae152826c981f16b46078a9f055e0b5c169834d1039303e2d685b51e422ada606c10301012e360078297053e3bec5514a8984ae096c54e8cf51545003e86e89eb001e0ff48d8400f95622a24557800f08f62acc0ef8a9703aa06b60aa8a9a801f003c54d81ad154e07740dccd9b152d06b65448aaf01de06e45c68a9703be06b45594b8da2422a7c5448aaf01de0a9c00443eda1b62a72007d121001e4382077c0ef01e645020dcc5ad07da2aac5448aaf22422a7c86e89eb00162a6c607843708622ad45548ab10b6215bc55b8c0d15122abc8908a9f00ca06e45c68d2b0e6e38aa695c3ed15560ebc8908a9f054e2a9c0ec81e11ec52e365448aaf22422a7c03281b901b22ab41d184a70e8a1d043918737171a0a8414d8a9d15422a8c10c827d04f5303e1f68aab01b6031c8ef83fa981b02240458aa1181a2ab21f6d121153e303c54b81dd154e0a9c0dc81d71532021c5448aaf03a22a6c07980651a5627ac20584791b42367406d80d907d934ae69591b09cb70ffc72d4d2b95122abc23c8c0f152e075c54c80870372448454f806503a22a6c07981dd154e0a9c6d08d9d01b603641fe83ed87da3d3c2d68613156d06b60d69115156d33866f08aa0981f2ac45448aaf08f2448454f81551536003c0e781d313d62a6455380ef1a552a268908a9f21ba27ac8ec8ab5230a2a8c54490dd13d6002c54d8ab1181e055454b4c0fa30a2a8c86e89eb181e476455a9121153e031c0ee8d2d154e2a7467e82a7041a007c670823a981f1bb439891ef23b22ad486e89eb22422a7c1fe843508762aac55485b3181d46168ec8ab521ba27ac0058a9b22422a7c0dc825b053603c48f783fd086a10ec5558aa90b660e848de8e43230933862d685b319c22aaa8f7d0dd236227aa8ecd0dd13d610fc8d8c0c70101175613e85d4a3430974154881e88c3118425d5185817e448454f85b3090a08fc55981df03c22a5c17a8aa69cd739ac22f514b81e203b48a0ca9b001627aa5d9cbb3154d44fe2e6824aa27b054c54b5121a2422a5c06380d921ba27ac67e801d17ca0922890cdef21c343744f5485385a62a8a0f3c1dd229506b655880c701b243744f5800b153633f40aa801d152e2a940d68a9f061609220d6cab121ba27ac0058a9b02aa2a5c0eb8a99010e06b40638cfd009e2a7402881b9054e08348708ab504ae44843bc81e71a82214a890d0dd13d6031c558800b1536055454b81d715320a9c8708ab50102036c2d685b3155610d4557862519de2a8a88ac1df15660774877c67d154d43860af89eb19e62aa40408437087e2aac55780f3144543765588f4902be074454d50db8b422aa286ac27d05a53f8e037802101be0ac46214e6781de377a11ec41104ba16cc11e4de58b5a3792722c495156537be0058a9b1b3705545584cff855e3da41278e6715391d7e5f98263153a2a941858d708883041435c440d88ee0e8c2284247886e2ad2005c40d1556003c0058ab5004201a42208aaf154a33fc00e801b0eba1d7c123824b13b20abc6218ab6848f091c8a0475f99fe00740058ab5081a2aac2208aaf00f6383c0078d4104991036206875e98ff10d48ef8ce08ebf1d7c55b800b156a366c007875f18fe2ada3afc00f0ebe44826cdc48d19f3186c5574c7f80162ad401080ff1bf2310e30e8aa2881b003c07f80d90ebe092c1fa808080c71bb43988c0e801f2a7c0058ab501fe003c55b8063154634b40408cfd153a014412b8ab10c36476c21a8aae80c7002c5d0400f953e002c55a80ff001e2a8c0318aab010210d407ac625155d018e0058ab504b62ac42208aaf00f62aa41d0840d0b660a6c7078a9d041a3912007c2b301fe2fe416b400b80c62aac6218ab700162ac4007848508f22acc557843f19f1003e07f8cf3155231fc54f8c43156e366c7f180f50e5e2a5c6bd8d6905e6383c0078a9c80c710dc7b2400f841a08e4129800b954a39ec55140098392018c17a80091b42363c373800f04810026004800b1bdd0b1e24182c6a16701f44f5509b9e9227aa82bc28f04be22aa820c1bd037e400e54b8315154d3ffe5fa8aae9feb083c150825504753eb60a98fa982962a5a755c1cb038e070454b8a991d562a6a7c8caaf1e82040c54d8f7993d6057c5584f39809e2a7412987ab15453cc621b80809e5710dc2e68f1307f53c0600c8093018600845568ab500fa10fc55784370f4e2aaa77dc0690202037a745c40f156139de04482a31b41380614d82a1154638045504e6784aa2a941858a9e9c0f38347984e0383922a941858a969bab189455a47a79afa03cc23b8ab11cba1e9c3a24d9b852e0a6414d829f15422a7c8ec8ab69afb0ffc554805107fa01fa6b3c3e90b662ad268cc61f1545088610f8217051e34641a682211abb0de45524221843e088419e4d19843e085c86d828e8ebf085c54e875f003a01f421b82231a311d7e111821f0456032c07f810302022a8c147875f086e346621885a68ebf2ac45578a9b0ade00cc1fd8a3f0b9a161c55a8261116503d663f8a9f053603fc0338cf315622aa41d08e0f19fe020454e8037087e08341298aaf08f203d48d0875f0e521cbc54c86f51af608e417a8aa71e5632be19c8aa098ff310c55b82bd0b8e092c00e8cfe9887)) (q (ReplayFast.packedGroup 6 0x2a7c0868aab0b82051c126410d81da2a7c8a5810d13d600bc08e811f048e2a9408d8a99023a047c00a802f06160ccc126424784ca2ad4552830b049a172c8e9410d8176032473a40ed973a452c05b80bb01ba046c54c8087006203b45598489021a27ac2208aab0b7a16b42d8824707f516f62208aab229603244178a9d0c3a091c7094441a29616d44178a9d0c3e1bec557410d816e019408d8a99010e00546d08d9d0d7635ec0868aab0b6a3fc402f410d816e046c54c8087002a02ec06e811f023a00c407883fd1a262ad42128ab081e31acc6ef91a10b5a00f455a8e85155103b6366914b003603b44f5861d0c3e2ad467d8aae81db02dc032811b1532021c00a8da109f22aac7458b9a816f02ec06e80c902362a6400a8023005202dc0e381bb038a2acc54d8aa71a16002c78582bb156e27ac5518a9f04b213e45558e8b19d102ee0148023001e03b406f80bb15363d042de8ab70882346205dc5bd156e1b3408d8a99037603c455680290046003c07680df01c202ec54f8065010e005408680311c221b3c73545c38a3e117a078c5bd156e120c0148023001e03b406f80e101762a7c032811b1532021c08e8015021a03c45558d2f1566071c3658f5881e316f455b80bb153e16d407845bd81da1842078c0f10052008c00780ed01be03842e18aa701762a7c08d8a99002a11fc2de81bb1536002c7a08bf10d1a27aa2dec0871b2246f41798ace81e300a4011800f01da037c2e18aa701762a7c0788ab7173a2a8c552830706f24432078c02901762a7c0768d67156a047c08e85bd0c2503b62e785c3154e02ec54f811b1532047c0778bb3155e2adc246848f09162aac559853f155a16d429089f301e227ac07680eb15462a6c558840f0d6e26ac2568e9a81e32a640778aaf09162ab42478ab30a42123455b800b153603c455188e71b3e1782473ca9f01de2abc2468aab0b6a239a4f9cb9d15461ba67498aa48b9f170c55385cf154a0c1c56645cf88ea032c2e18aa701762a7c032811b1532021c00a801b1c221aec6d086cf1af636742e78ab713e6124c2458aab155e16d4374801300be2e745518d5d05ad1ba623a80cb07d21df437449f382362a64043801508ea02ec54f80651c221b3c2e78ab71b423674065810d00362ab47ac8ab30932123c5558aaf0b6a0e946f383e90dd327ac1fe807c8b9f04344f945c382362a6408685c30dd21b3c2e789f3893a125c5598f591559173e37486cf0b862ecc08d8a9906a602ec54f811f023a00a40178d150b5a173c2de8aab156a359c4f981c5002a043401887a302da11fc28f845f1559359e007825b04ba2a8c77d89ea9a2b184c2e146e98b862ecc08d8a99038a02ec54f8065010e00540118029001e384423a80df1a2a2acc374847909f22aaa374c11d0b86046c54c81c5010e005405d8a9f00ca2ecc70880290046003c23a80df1a2a2acc3748353005e2abc7048103154627ac12c86130b5a1e944f94d1588f63e425d9c0230052003c07080ef01be124455745c3804600a40078ab70b86038407780df155e123c36949f38bb62a822e1cab702362a640e280bb153e019404380150d9a36846ce86e1155616d42e18f4f07de2aa41fe80130ef2461c03a89ea8dc313e4369c67d15651b3608e811b0912121c5598d2f1555176e364827a81772f9405d45c18ba6176c31f433381722adc24385ad010e195431f85c1156a104457f8692817700bc1244015802a0a5c0178249002a02ec55b82ab176502fe68a8a96817700a414b8023002a00c400d802f21c6134c12580b98ba245b200ac297153e0aa455b8611153e0aa455b8497155a126c55583a5093a2acc0118dcd155e0a84550829b15460a9c55380bf017602e40868031003600a4871833906662a642908f590d9a1b4c6ce86e1089e2aa44f98a9d041a005401d89eb1d4a35f46b34dcd85522adc00784911c01349e5588f4902be2a9454d83071c612d960e68acd060e2a9a51fc1cb038e073454b8a9916ca2a9a413c0610ad211ec07787370e82365227eca3f15662ac42b48ab7006600746fd83fb234a0ff421b8aa913d6209c69384cf1ac213f47a4482788fa2ab46e683a3104d37ee55b80cb07e642cc2108c089b3711f41558da083372a9c0e48a97038a2a640df8a9b159a37ec181819b067932be0af8a9a8bab0ab42ea4a2384b243fa304c607155611e4077861b156a2ac4304867d1b36288c5538089195e2a626f2caa915560e8423c806701260ff4077800f092a379455b8e33153639bc03481011df637e46ff82b1153e2a8455385b5037e481473b4e6f893e110a719c49f0016110a6f2c495093e003c1598efb088530de61b8a9a9b9b03bc5568477094d370624d800f05663bec00c80210f1a2ad26d5c1011b99367e21f8109010133fe1598daa8eeb057c54d8775153e1adc5ce8aa28eeb0e8424384010b5a0fa46ce80670eea2a8c076825f153a3d246c5830b154e471c5668e7715411dd60af8dc115351ade00589eb0212003c54f86b704aa2a9454e8f5707161d761428e328d6f2a7c2d68aa519e20ab43ba8aa0802300440e681c1154e2a6c6ae8e6e82871d745524011881603bc2438067054a022470887370d7a1b0434f87311b3e1adc2da8a9f1ed232ac54e82f3007601dc67f8a970022050a35bc089054a121c03380ef0d6d) (ReplayFast.packedGroup 6 0x98c54f8f691539000e0078021048e2abc00589eb092e2ab424d8aab1bce1cc4352872f1af63674045849d156611d421180ef056603d454f85d700061d7c54b8aa519e21eda001c00b13d60054001803d00762aa454e8d71042e381c1798313017d03d600589eb002a003c7ae823d154e0bcc7d6836900c70dfc54d400b80c616b413780f500162a8a07ac26f00c616b407a8aab047e2adc0dc8ab5004201a40078221155e124403d80df15520af415c840307422a7c550825b1c861e92110c1b91ba9018e0dc8ab5048203d455581b9156a088454f85b3047e2adc0108069001e002c551862504b62abc248807b01be2aa415c84031542018c3d2400b81ea2aac11f8ab703722ad4010800b153601a400782470566342c55780df155a03bc23c8409093a0e9455983e90ada36743a284a6854b014467e4221847e2adc0dc8ab5004201a400782bd13b209bc06f8491155e0884312885284df06e455a82418202040c7ff40f583722ad411f8ab71b822a8c120810301e9090611f8ab71b822a8c24d81b9156a00840058a9b00d2003c06f8297057a0ae415f8a9f15422a9c12d8211048216b411d86e70dfa0b22120c23f156e370455181b9156a090407a423f83722ad411f85ad0b5e2aac1208cf884af01f478988368483040c63f423f83722ad4120826f155e01ec55882a5153e08fc54e825723b508fe1378aaf04822aac24381b9156a01ec554840307420fa43978d7b054a2a7c154823f02061bec55186bd15421e945268aa5152e0bd455382b11b5508fe08181b9156a08fc5cc825b04ae2a843c6caa3153a1af615690d4854b1e3441c82411556121c0dc8ab504de2abc03d8aa908060e841f487310206019c0058a9b1ed62a8415287a720821af48a58aa3055e092c8b482d28f4f3dac0dc8ab51956317c551828f153a098445a478d848206e455a8605004201a400a85e10f1a013c10b80350b2e18323c6c1b904de2abc03d8d408c133914556424184821234557826f83722eca120c1b9156a0084034801504de0904551825b04c22a7c54e804f042e00d41d383b30b45090613781b9156a00845c6800b153601a400781011bfe3bec6fc8aa105622a7c0448211149a2a9c0328a89152e06fc21a82f5155e090407786e71b3509be0dc8ab50042003c1378a9f0c122a8c0808df88c1306e45d0426f83722ad462181b9156a00845c68069001e04046ff826f15410d6e108826c8373002c54d81b906b62abc2b7c43f18190d6e0058a9b001e0d6c5518ea502023c043048d0b0ade2adc559849509f22ac46f28bf719ea2a72304c00b15362ab43d38cff155515be2ab835b15463a94554800b15363c042b7849f001e342c55b8609086e1e341d78ab10b0e3cac20988d31e722a7a304c35b15463a943048aa89a17125c1598efa99ff0d6c55181011e610d6e00a800f06b62aac55284370102052c03f80cb09ea0c0c00f8d1286b70d6c554870f80a2394a2b7c00b153615bc558435b87420ffc23c8aa500162a6c00a800f029635e41798aa707ce1cb4387835a948311e41ff8e34800b2aac54f829b00ce03bc23a861f156e125c24e8aad1566022c1d28bf11b0a005400781c103962a6c54b800b13d6466c39787311af61a94520800499f72adc24b8aad093a2acc5f883a50116019c0778475043e2a8414c8d8518933aac0e581cd20052e6e5cd849b156e13f45d9c61b156913f627e913e97372e6c0078fc6973b003c6fc8b9b9956041454d8acf954a0c2c89e4acd807603840af80771536097c0828aa295330a6c00a800f0d461b9c0398f4914830bcc0a549f389f23d22417cab1053e452c207882f153e2e74674482f98be0c2c7a446d3881e106c5558aa9091a3a122e2c03b053e452c6748077153e1a7c03686f30b891b2e55081bf1ced1716007829f1e5a33a4550919d153d0fb65588ab50b8a040c4f586cb07da2a8a2e2cab1156a1b2c5518c4913d60fb66578491001e002c08389eb07da096454f82bd0b8e3f1a1f6cab12296124436983ed15421a7c4178a9f057a37421f6c00b13d612442e28077007a00ec1f648e78b422a722e2c41b081e2aa455585c51d0920be00a8d870f4a35d42d682f3035e2a5c17a86e19c762a9a369c00b13d6041c248809105721ae47a446cf874e2902365c6cb15691b361c68e868d97367c4f58ab1154a39ec65746b78976152c25f46b5862a43ba359cbf91535173e4f5914b15460acc15782ad156e2a7c55085b104ba1e9437687310b9e2aac2088f4e8b9f27ac8a58aa305662adc2e5c2b1154e16f63708f4887df003c07080ef155e00848a58aa319fe2adc3c280df1556122c1f783a515591106393919a87df1044794433383823d82123c10919fd06b600a802b003200b40498021155a2ad423f8aab0b8a10cc7eb411f8b6a2e74006cec5001a0fba076cde7155902ee2468aae816f2a9c79a8aa080bf2a5c6f7909a802b005454b8ab100be002c0d64005800a01da039c25914460016002823880bf27ac7a480158176005455b82b902360afc08e8344802b047c37280bb01da2a8c1578a9f00ca046c54c82ad1542084405b8087002a1b3435a82471556017c526807313d5091e05d80ed1546046c1588aa7023a34bc369411f817603b455182ad15420abc54f8211002a043637a826c81db047c08e802f01da))) (q (q (ReplayFast.packedGroup 6 0xfb454e8aa5156e3d9c6c58cb706160a7c2d68aa7152e072482740eb80222abc036800f091a037c0168021156a17342198e8c81770044557806d001e02ec559848f0f92037a05dc00b13d63a2c23f808b00222abc03680032296002c4f580bb07da2adc14f8c490d26377c2d6803b1ece2a7205dc003001627ac007802101be124455b85af053e28fc6eb401180060b040088bf51569004600180110b8e2b82008c0111556000c160800f1a32092c67d8fc68023173427e85cd001e126c7e34003801627ac5518003156a00440758aaf01762a7c15785cd173502ee0758aaf15460044037800f01ea02ec23e8477156e2ab4159809301bd03be17a8fa8817702ec55082a101d62abc077800b13d601840a180890d761be41ad414381762a945518e63033503d605d8aa104220a8400589eb154a03ac55780ef1546004403084750932126c5598ab701ea2d940e58a9681eb022435d86f91a5502ee00589eb017609543c640bb81d62abc0778aa3002201bc05d800f154a050c6ff80f508ea1264249849b153a2acc5568ab7041a022c7f082a91af606e43bc4143954a03ac55780ef1546004403780bb001627ac030800f1542022415087a50dce35ec0a187c901be11d424c86bb156606e65b28fcf152d050e550808901de002c4f5806105660ac455b8aa70336366a07ac6bd154503ae551800f00062ad4008848d01ea2a7c075806f1bfe2a841088433097e1adc05d82d705622a9c0a186e50dea3b5a0a1c2d1001627ac7fa8b99153a0bcc1428aa520fe0caa07ac2af0b9a3f1a075c003156a004424684330d6e050a008c0f50021018e35b8fbd097d004611f8003156a018c0088aab001627ac0de8aad04422aa42028aab00062ad40088063037a2ab41108aa907420fb455b84870176002c4f5806107d206e46ce86e9037e0b5c5538a9b055a03ac3654221887211820dfc063001627ac007825505a21d7454e41bd9556000c03183ed156e121c05d83a501da0fa439486f505ae0ab455082111a5506e62439193104a084454e85d5154103b60058e8b13d5018e0088aab0176003c55780ed155a06e455080911bfe37e454f81bf00d62a5c00589eb00c63694153824680c706f40e4806283732aac05d800b13d62abc0768aad1bce1cbc6bd822104822a7c1508b990372369412dc2f315fe2a5a120c22104d60044007806d055e1ebc7d1422181da2ab45558aaf044208fe6cc8a9e844302ec00589eb1bce1ca437a82110e5634ac55b40ed95562abc23c800b13d6102c07780110176018407681bf15420b5c55282b1154e066c5758e76837f003c7fe8dfe81db004400780931bf22a7c55580bb01da2adc15980df00d62a5c67081b988f2002c4f580ef00c209ac5528379154e066c17a8e770dce2e62076c479001627ac0778061002a003c154823f04aa2a74552838b06f22a6c55381bf0d7a2a8473b86e71a460bcc7d64011955603740dc82d71be611d405d8003001627ac1108a9f17f22a6c0758241155e004455b849d092e03b45598aad1b3a022c7ae82479aba2a9a008c00b13d60aa411f8255153a2a9413e83791542066c0088da50c11090600589eb17f22a6c075847501ba035c0688061001e0fb4704848b1b9a2adc5598aad0382022c6cb423f801627ac0778b9081db002c4f583ed092e03b455742219be619e406e823f044230da11fd1c71ae20a4a110c00b159e27aa0dcc0dd05ae050e1c68aa4817f102c5f9406380c62a9a05dc0bb153e16b40018ab501ea1cac55b85b5155602fc16c8143155e3d14672848d0d6e11c20a1c003156a03d43958ab701762a7c2da8aab0b5a02fc16c8aad001627ac0a18aa91d0a037416b4143890600f420b8fd8817f02ec54f8003156a03d43958ab70552003c0378433155e050c6ff81b915422acc04480be8373002c4f989ea828712642498ab3155a022c05f40f5801627ac558815f0d6502fe2178aa91562002c4f58a3f104d02ee2d682af1ed23dac05d8aaf1d0e0b4c1a68292817716b47b58aa1001e182c55b82af1f8e02ec555800b13d600446078ab28007002c4f58021000616b405f80f5153e2e747b48143153a00ec05d8aab0b5e104455b8077092e1a7c2208aac81770abc00589eb173602ea07ac0030042003c2d885b3156e2aac1598e2c8007000c00589eb00d63d22001c00b13d6000c12e8263153e2a7455282af1ae22b3c6788a9a8007000c55b80210bd2002c4f5800f0372088454f85e101ea172c06f42218372000c55b80210bd2002c4f58015001e37e41fc8aab21fa0884557848f156608fc0a58f48847f002c4f586b51e91088600589eb0822008400a80ef04422a746b882170cae381c5548a41007a1cc43528bf28373008400589eb001e06e454f8b9d055e3da454e814304422aac3c28b9b155d050e00589eb002a03ac7a48143153508f66b0824a8443002c4f58411007611d417e41b980062adc010800b13d6003c15480f501be173c1588aa704422aac24381b88443002c2de89ea81eb0aa4010800b13d6003c06e847501ea06e4555878519f106e6208868c81eb002c4f58015001e3d241f7872f1af6395c0a540038042002c4f5800f048e0acc55780df01de11d424d8497093a2aac5568ab31bce022c3978d9d1af6000c05f8eb300762a747b480f5153d02fe00589eb04ba) (ReplayFast.packedGroup 6 0x381a0d6cb8f2199066e34e833c828700c400f813482830504449812912950506095812d10cd047e28a8898821b024c24a8f5281eb12bc10440f18c2e188c3108c6881df073c60d40eda04603b4579815d143903b60ab815113fd03ae344834f1ddd025e14f8096817b26a420b8a84817717ac4ad400380da000a03bc10919ed01ce5bd8a3c80bf0b747cd403d8c663ba200ac67508d611c4008c0fd015d003e31d8633063900362609150801711ec0e6873680130d3c1cc40078cea457a002c0f31d05000e10b8e068003002c4f58f49000600040828a9b00163de2000cab1001627ac0008421000e2aba000c001155613e45598ab1001627ac5518005153e000c0708a990e8a001c557847b0ad2129a003cab1001627ac0018107195d00065518005153e0a6c00589eb04b2000434f87271b0e03b400380bb0476004c1f5400780021a7c39380ed1546001454f829b001627ac00182591b0e0054557810b08f20f9c009823905e606ba000c015001e052c00589eb1546001454f82590006038406280c3002a0bcc32c8001156613cc558840f159a01dc54e803d01ea08747038aa880030a6c00589eb04b2000c242800103822a6c7a08bf1017e01cc0038e950dd9000600180e1001627ac030800d01762abc2058000800b00540078be5029500067248001017d000e0018aa70016349c4f540038006001408f8aaa80070044550809100122abc0028aab00de000c007805f01be0ae4570405f800600145558009155e126c570401180122abc02f80051556000c0088a9f0536002c4f582592296018404487a31b4216b435180b715520e9c05e8fd515c102f600589eb0006004454f83fd153102de01e841717e5002602f8005155601bc0018011153e0a6c00589eb04b2452c030800f091a00241f6802101be0ae45508089016e36843d186a30b5a3ac46728aa8816f00240028aab00de123400783ed0042037c15f814080130014555848d00de002c4f5800300222a7c12c800f016e050479a8aa100121cec37380eb1ae9002605e80051556123407785ad07f60e7c0048aad00be1142077c00515561234007806f016e050479a8aa100222a7c10880030536002c4f582590f4a043437240b780122ab404580051556123402f806f0006004454f829b001627ac12c914b001e03c43d180ef016d03c60018011153e0a6c8a58009155a022c00589eb00be2adc0028aab091a09640788143156a16b43698ab081df017c0018011153e0a6c00589eb04b2452c00a800f1b220bcc0774143956e18740014141954e047e0e481cd171502f655b80051556000c2198ba080132adc02f80051556000c0088a9f0536002c4f58259229602f4553800905b20ff42198ab51e92207c27c81cd156500260028aab0b5a0fd400880051556000c55b80bd154e017c54f829b001627ac12c914b00122a5c27c8ab11566073408f8ab5084a207a08fc0bd154e0014555805f0006452c0088a9f0536002454b84f5075e123468980f5802a003c0a58303154902f60028aab091a01bc00589eb0006004454f8259001e3cd47f18aa1156a10cc16c85ad04421e945548d87007a1a7c511841b1561017e00589eb1e920014555806f001627ac0018011153e096400a800f02960bcc27a84f915622acc23d848909022abc55b8aad07da06b41d78d93084a0ae45508d751b0e1a7c5118eb1006e2aa48a190b719c9001600280bd00bd001600589eb0006004454f82590536001455780bb22963a2c34640eb85e6005400781411f5102ee2da80ea80bf017c03580f508fe02ec55640f5800a2abc0018011153e0a6c00589eb04b2452c006811f01d716cc1f68ab681770014557800b13d6003c6c98e8b000a2abc0018011153e0a6c00589eb04b2452c6748ab707da0ae42d98aa10f4a1bb46c387310d3e0fac0038a22800b0f8c0018011153e0a6c00589eb04b2452c0078b95000a102c23c8ab70d1a16b405d8aa101220ae406f806b152e03d43d080ea81eb072407a8aa68177004454f800b13d6000c12c829b08f2452c205868d0b5a2e5455b83e3000a02ec37040f58396396455940eb80c2392205dc011153e08440448479001627ac2058003053609648a580611c9211e400589eb0816000c0088a9f0536096405d82390dda361c34f8a23000e3a5205dc1c904b500460018011057a2adc6268011056a2a8415e8ab7052e000c8a5800b13d602ec1fe80eb153a03d41328ab5154a10cc21c8aab15622aa43ba882e81eb0ff415e8ab72296002c4f5861d156a10cc21c8aab1552121c1d0803d208a01da075c03b04be083c03b869f0de609b205dc011057a2adc0018ba100220ad400180bb1556173474683b301d6317c2928ca1154903ae160800b13d62a74147825f116d02ee00882bd156e02ec06e8003001627ac07585a1153a03b42e240eb801627ac12f88e68177002c4f58aa9080a02ec00882b500060b040758c5f20ae2a72075c00b13d62aa4202803d0176004415e8ab7090e0ad4550808905762a9c14b800301d6097c54e882f154903ae8a5800b13d6380c6ef40bb80220af415a8003156e0b0400589eb0176235c2028aa90b420a3c45b40bb801627ac12f8a9d154a168455487751561004603680032296002c4f58061001e00445578d93155a022c0758aab017611fc1d2826504be)) (q (ReplayFast.packedGroup 6 0x1ada0c6c0f102e202ec345894911ee153c7694171831a05c44a488f705f624fc30086b312b6182c46086070bde10a464842fb81e2256425182fb12b617b41d644298cd2330a1d6c60702e202ec49a83ad0b9e189a1d6c0f112b202ec49a87770eae3b7217dc0bb126a1f9c3f585fb0b222a1c8b48feb079600d4269914d05f506364a48fd311ee05c43f387eb031a0f6c5fe918915ee18e479284cc831b03c405d8203126a256443581ef12a204dc0958b0c82e303c44ac8519127e143c0c68950817705c44a880bb0d9a24fc0c6c3cf129105c62f080bb929210a44ae868d11ee10a44ae80bb031a21ac1a789490cc61e043a487530f121d5c1d68955099e20fc66f84550aa614e475487e70fd602b48c7817104620a521d6c6430aa603c44ac85590ae634e40f1893f0d3a0eb2214c18d10d62524120c6870aa634fa0c6c24112ba17540c642418482181c4ad80f112b21a1c3dd90f7031a24fc3b284a30e6610a2120c18d0ec61d8466685d512ba252412086490c96256c2e5892e84831b5c078895903d6090433f89550aae151476a8167031e04940958f0512a117563b287830baa198a0c6c0f112b207ac0c085730aea155c2ac849f0946255449f89490a8a0f3c4a881370256175c4ae86430ce21e0436b87490319175e34390f70bad1b36078851912b10bee49790670d9a192c07889590aae15644aa84cf0da61c5c389870b199a1bac4ad86550b2218fc16d82fb027e140a369c5cf06dd1b36460911d125d1ace83689488177155c32180ba8ce341bc839893f20da256a10ac6051fbd08460f78214817703c44ac821112ba02ec2f486b312b617f433846b381e21b344ac40bb8422257407889590d66256c05d86cd8c0e146c5e546b38422257432a86b30bbb16447f68df10bb91ace078895907ea19c669c893e842303c44ac86b312b6403c3ce87570422180449f84a321c90846078895912b6403c3ce87570ca21b4c335867104221a1c49a86e112a2131c36642118b26165431d865101e225643f387eb0cd6299433a8687126a1b844a891ed04222e02370c1f121e91b4e4ad900f0f3a1d5c32880f112b213c433586710cea1a1c49a81f10d9a164c64c89ed21ea2542366d0b506511ace32887eb0bf6164435983f709e236cc543863f00ba3fba359c5910bf63fb46f8905083cb07943714683848a08a22f0c0f10a1e25621d6c3cf12a103c61d6895d0d9a03c449f8601235503c6359868310d60eb44ae80f10aae23042f0892f00ea1b4c49a82c503d20dcc38b87130dde3334134822b1b66403c4ad46d3875a356c4ae45e1918217840788557223a24d2366c3ad0ca22572359c3ad12ba1acc1d6895d0bd246aa341c54d075a2574342867b06a223da075c6890a9a0d3c72f80ea875b17541d645318a9a352a1d6c0f10aae3f7c303895b0f260d4c6db85e1126a419c17183ad11ee332429886c8875b0b8c07885570fce1fac2a6834b067e0cf40bb817312aa1a0c26283ac8d3b13147148527024a43ea30bc5911de103c64a486cd0c42188c30b849f11ee1a74342895d0c861a2449a86770cea159c3f287e90fce1fac4608f8f19a23f7c3c5835320ce0d5c23d871d06e60b8c07991e10d920cf43888277094e0ff4078859119923fac090803507560ed423540f18c2e182c7b5860301e21eac13e82208d9b1a74342895d0c861a2449a86cd20da256c05d860711820b145198f8e8d9b1a74342895d0c8624fc87686d30d9a2542369c68512ba43b447b86430d1224d43f387eb231223041628f8f0f0e1e2c34d871d0c4e4424303892f12b60b8c2c88cc91fd61332366c51120de1e1c3c5869b0e3a1a74342895d0c861a2449a86770cea230416291091b8a189c1b7892f03c618141a9867d0b0e32241718bdf067a0ab436646cb80ea10aa35ed165052910a6302860712b6230403a842907c6417a35dc3f50caa131c27f45e191ee17847de46b78baa257235ac54d21ad1ace32788c10bde256a34ec8f712921a4e2a58ed28d1b43b483680ba8c1318641b745e18a9625222ebc95b09bb182c3038b5e831b04ac26e8e2909c2130c4aa83bb0a7211cc0b38095031917562fb88c08b9f0b1446043ad875a254205ec0bd1961172e2fd90428b8b04bc27045bd825e063a228c93d126224a422888ba8b73181c4f4415397922dfc0a98a728b6b151422a83cb08e1165e24884be8a031b9435484b889fb195428244c18d7e052a24dc4c90f623e4c2ae901b1d3e47a408a8f4307522c3c28085871c3a32cc17190b705b10eb632c84c7217e47a42738225075912260828206890f1414089910e890b181c7ad879b0b711186162910888af0c7c19082bb047911461aa900a8883143c28c89070c02159c48c4439825204b443c44038b8e46da1f7c3d10b550fb64348fb7028e3d321f5c0c91ce50fa601780331dce17ca1adc7ef025604a44a742fd88e6151422f846c85931a247e242bf8916115a154c4811e790a1608c907c84df385471d833c84db04540bf426b822a073c0bf425b81f2091e02980b08483156478f423f847e090451782551759090612f8253145908fe5d38a2b04b22e9211dc04f00fd08861108c471822095454a42218f86296c1318bee84230f7c6a341cba14a1ebc1ae811b1ed60c920dfc67508e506f62cb83f70bb906e61808245228e) (ReplayFast.packedGroup 6 0x10410780990d5e3b5a011c1051ed9005e122910a801b034c013800d002e44944084017804a3b8c069400d802e034c00680251a7a1a1c2d68f1b0f8d005e00b802501a6008c8158139001a01ac034806d20521ea451047c7804e009406983270fe115ee16e81250af51efe344834f1b451eb652a8a4504a62982167c2370bde2e1a069c00d01a60b3c3df87ad004a1f162a6834f0d1219ea3dfc7bf065a034e01280230fae034c7de91f121491efe0c0801700d601a4011813501d91ed659289fd04aa2c5a167c2cf05e60cb2167c025002e01ac03480ed00460b3c039406d80da40a459942cf83fa04d210ac5431e1103568788b3e818b285c1298a1480df05740ab8af0804b01bc01288d30c020cc2037c06f004e034c062806b00d203541039007042a28e45138bb10f8e09545d542159062203428d8651102903567fe87d301a6031406a81ff0a9a0d445a940d580de01a406a821500d60b1450d8a2e81ab1f4c03788d300460b3c3da814f0f7e035459f8dd311e60cc23dfc06f004e40ca3dac06d00d640745bb42cf8fa601bc10a82c502ae057c469806b16c61efc19840d580de01b406a815717f6095460e40d580da01ac5b4825516d5009601280170f8a01bc0368069018a035416782330f691f1e46980230f8e3cea3e2c06d00d201bc06a80c505ae234c10a806b058a0cc43df87c50ff645c23dfc0d3018a081c47981fe81af15747dc406f920e009c03787bf0c021f2a037c9070f96448c0378069088e0f4422480c501ae46d425e490791a6196c198478385ba1e0a47bc351015a0a52479c3512251239e2a489ec91a701ac03488d300e6034c06281ff00d601a40768197034a01bc4738f170c7a18dc28248e7a32e42fa469c06b00d2405c07648058c9e19ba3fdd02b202d08563fd806f00d63d0c5328557204a085480a480184be295a3fdc7fb00de01ac7a18a650aae085440286012369085610a907710010856037806d159641e42f482148d5b07e488c437d80b60df22f1c63b0c6e18f42f186ad21f9230630083d50cd619d478c48bb8c0216aa44cd0d32069222689384e3063121e62ca82170b4921de43b8afa8c37186c3128c6690ef2b0c0c48183157521b656d8189178d1626344858890d70d2414a45338ba608ea0cdc5330335214e042808b157d066e171819a866715b4199483f86920cf2417c6590a0a299431e882489db133427648258a4a2fb23f4c63f09ab135c26a80348c1b323430f8c548ba7013c67e80c91ece18342e985c70ba2168a2e9c7e904ae174a3f4d1c5009e33f406487e91ecd174e0278cfd01923d9c30685d30b45183621e860d009e030c67e460d8c1a0af465b821700d23ecc4ec85d12271183610b80690c1a209412580cf0b3e44ea306cc5f0862167c306482787520f4422c4825886223523dbce8701ba1eda393c5410d0a133c328855d0e4e140a40fc58d03aa16123f7c4691d711fae3008d1c8337066c1a247e98bfa23523f3c4d70245095e21b8f2b0b9a00cc12b80c904950cce23b80f3066638aa3f2c34706791cae3958d068f93133c281461d997e187463047c3a1c63c5a3ddc089053236823dbc109097d110622089128f3f1e7c7ad47a788de289423547a597fa18e477847a3a07a23a23d0c1e920711e767c28e288f371e6c49d894c8f37146428789388f1b0e9c8a447858a3243123c1c6470af51de61d38c988eef01ec8e5477583de40e23b2c5fd151d1be607486f8831f07a40c747618ac223323afca0102ae2bd23aec15513e11cee33c8677091a3592399c02902691cc62fd91b48e5f04dc2ea81348e57326453247278b12074437946fda2d235aa291c4330a451bee06791430df5030604385210902030237dc6591b1223ca241c4831b1d1be623b86e28deb063c36c86d51a861d445ac46f3987e07fc2c445bf8b7e3a12376c4c719ce04f2375c16500ea23a2374c3710e2a1c5c38087831db51b9e436812b0252254a372cb1113ea099458346e18dc22eec30e8bdc8dc3189430d8bc08da718ec22b46cd8c760b9c6b546b78a2a26ea35ac5a9085e1692359c2a70546304a078c0f1132a07a4451469d90ee07c444441cb85ce072a346c1d51cfd15c6017857081430d3c0504169838a05a233fc2591ebd19c623f904c8bdb1a2435a45e188f2396a0dec6550379175e01c91e2896319548d9425b805a12c20d1c1a304b509ae0cb826a8bab131c8f445cf80d2464213cc2e904f1160e1ff85828a130d2c6da43af875e14222c0c21f194515c600d8d10858f0194163450d82a2454a258c0191cc911562a28c628853164c84543b18a6a426204fc09f09610e061a390ea86eb03e475c431980b2355a128c03100660c640a580d907ee094218cc31306320ec21b7c375070219ea15cc2b91d990bee31a8c5a817b02f44d4840f080e100453e40bd817a0bec20d841315050bee64e842114f502f605e8c9e831b412463b41718576093a078c1eb03e221fa05dc42905f605c44ae80f112b206344a8850d017624d422a87870f121e2c34d87570e3a15c446082c50c4e19f41b7445585f605c44ae80f112b206348438950885303c44ac842912b6128c4a4906d127d10a60788959017624d40f880f112b202ec49a817112ba06344a8850d05f63f0c3c487570aea19143118dc4875b07bc2c042fb82e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7444488de88ab0f2c22a4af98922191c32e87810e0202ec8408f95214e2634092822b08a6262a558c12905e2097c0b2490183d6240237fc5910f311a662d08ea286e7191c853869904a61bfa011c8f700460ed2160c5fd156106c68538f95045604942a88351232a06c41ea91871612078c1b982c11982471c1464af788a63bc457ac13302622542579cea3125244d2578d081122d2bae2028a7095c304ac096886495a70fac3eb4acf899a09dc7f3473d9f2e02ea356c0dd0e7913f62c884fc804f3e9401343e9869a1ab2151c02b07d103ce07982a283e703cc0f9483191aa20c2554c5fd1a6d17762fe8aa88a631a2429844e389c6177200bc599002d01b62a3806c807b180401e468d820e1a322b8c0310ae123562c988d490a7021c4294935a30624d2566c03117111cf6068873c84f300ac13c405f8c8e017a002c1c100090a8e23c8e5c83e707040f942138546084a565d0e9235125569008954927f43a449f4ac598ea31ec1ff8c84958707a47d84abf8c7e3834271918c955700c41fb8aaa957b1a2c8f94abb87ea195426384871df9187670791788c37186c30e46af87761aba55bcaa91d9234da55ac677051908a613b822889232ad42fb8490956b2ad483685f48f2b34dc55482bd0f292ad62fb88de956707ac2ba4ab187ea45a42c88f7715510f5e1eb805909dd2abe8ee8abd158a2e5a556c031155713448874aa98caa3eaa553c351154d2a16542828c954f23dc14a80a722e52a962a48fbc8b4f16442d34aa381fa42822fac5f50bee235a54fc0571d5d2a6e2988e271d5d177e4dd85de94430f3448948d58796168a3c8c0fb048d0abe7b582ae8a4b00d44a885248d9b134c54b45a787b6168a0dec4d50a6d06e674f8e23145503b60dc80ed0a9200844f684c70baa06f409e8591079a254a076c5f701da1242291cf3b225a169a17dc2e50d9903b607685230b22195c01085e905f61bf41fa85eb89a6051c28242fb9f4e017454d40ed8a4616442f485a300ba03b477a8f2f07c103b632d80ed066206e4122c54b059103b62c885e90b46148c11d85910cae17a412283a7211238347f6831301d90916010805d120e17a44a982fb048a209217dca2f05f5177608c912c837317dc0dc45978066165a2e9c59f104906e60dc84908b2f00c400f8a9e855f092c157828c892317ac47643f98192037425e41bd8bea1e420dcc4910372164432b80210bd20fd47f68245037a20542ee8f02837b174c2d341b9837217a42c885a5046200840de84c722ea254a0dec1b90bd216442d282310b4645a40108a21037906e629185910cae17a40dc8fed048a41720dcc3f90a4635b42c88657004217a446a859700ba06e48aa8953222213d46d3832491ab148c6b68ec10b22195c01085e911aa01748aa8953000613d417d48d58b22165e2f485a28a4716442f485a4892316442f484910b2e2a8c8368523097a3a9c46a4aa38bd216442d282310b4645a401084b714430f2c51045978bd212442cb906d097a3a9c1fa88d48923123424888d48b2f17a454785910b46017411980171d4e165a550ca970269138677084e10f012a767448543153a140a270c84b09c12a7e01085e9102a25442d144e18e9213844df4a9d83c2433a54dc657046621e47d54a99886214cc7f64a978cb245fa544c1e910f92a1685082909507241c7e04a7b8ab226aa522c63b148929565378b4902b22f12526c23b230e16aa522d1550b4913f62c9872a89630abc18641bd8cae0f8477a84b1037a0fdc27e84fe878b0f144894a418a8219ea51fd177047928f62638e891de6339465941ad85c60d7405490a50f5e41a40d64a33899a254a2e9c5d3088917661b2836701bd17461a4829289fb17642e884fd02920c4c7df8da89017190c2ac880a945f18e427a916a945b0b8c1ae906b214920be0a3882e945715747bd47e782ea1f9a511c0ab08e528864838824943b13444d44a1ba17a3e4a50bc54b0b1903ae19680ea942b02b42a981b283fb1a240fe800881d707f47c680eb0bd91abe2a986ae93e741a419249eb8196036c0ff4889a14e3e5411581251e4642a447b43b586a20ed23b8c771051906c66bb81b0801b003444444ed801a13b2417c00d105d1fa600687e889ab003426a4825801a209244cc00d11310c660068318870300341c046fb801a1bea3e1c00d0f851bf600686fc8d9b003436640eb801a03aa086c00d02190fa600683e8837300340dc4285801a0a124ddc00d179d26a6006910287db00341f6495d801a364a4adc00d1c0d256600691ac92ab00348fe4953801a45324a8c00d1d41253e0069034929b00348d74949801a462a49fc00d17b124ee006918e926b0034730473d801a1cf2498c00d15a524be00691628a1300342844929801a2be248cc00d22b1244e0069136895700342554907801a450a469c00d21c520d600690ea906300347734815801a3eca408c00d1bfd20360068f548ff7003479a47f1801a3c2a3ebc00d1d851f4e0068ed08f97003470440df801a037a3e3c00d19a900d60068034899b003426647a983d20dca357c351015a445c0da844d10690ed60568292841f04746bc40d38c061692036c34b1e0d01ae2cd863e80d335642ba404184ee154c056804107560ed42384041801a0d2c28480350672459a013c00d199e3bac13b84d4804b) (q (ReplayFast.packedGroup 6 0xc2431980d285ff0b8c1ae90a50be227cc2a184c71de6307c17f439d9f26175426382ff82862a8213dc65b04f60bfc3018aa685ff0bfc054827a86eb180c846805722e509ee038865b0cb20d1c13d829506131ebc13b81cb068e30541ae82e3055e2c243f48057211909ee32c90a50f5e0d741718b8f064a41a426790d304f60324040814f1159035e0a3854101ad0bfe17f84e90b550bfe0388d3506ea1efc0fe82ff061244b454f8e9086eb1a24038839d069a0dd452082e3068e17c41db44e187561e321cec3bb09c10dd61a6829506ea0e721dbc2e306ba42948348de881d70d3c2a880ea80e301c44b8436f87b20f1c28440eb987a1f5423083cd07be244c13b828d06de24fa050cfe9144101c603880a101d60edc4878c3d0faa11841ea8516876f01c405080bb05ba191c248865b0cba1dfc384890f187a1f541db84618aa216a457a9194876f30f43ea83d5079a0f7c4698461076e166c65343b78faa45a448940eb80e206c432d80ea86bf128c40540a1937e14544df84910c8e19743c080bb05ba0d7c2d4858f0c62028426289c286bf0eec0508491137e191c32e87810e9207865c289c28143243c038865b06be06c42a380a106a23fdc3ea817703c242342f9837d09aa24d21afc0710a8e3ef40d841e18a8e15c439f8177076e16a41ec83c7102a009c4aa88d304ee07841af8b92885704bc7c490630cb901c64b88071137e1244323865f0f021c0405d8809112101c658d842b00e2146c4b740718c8e01c41ea84910cbe1e0438080bb0b5218e43f6442b8922198c3c08701162d109e2fe8d40850b040414a407180e22c6c28b407192e2243c0d8834d0cb642341ef8a7d238e2c6c14288df0d96267c24886630f021c0485387870e4a196c84683bb096e128c213842b07c601c412a8abc8d972c6c4e4428592562c6c49b84910c8e197c3c387251636237c32d908d0776251443282850d9525164a284910c8e197c3c4875721e62aca4a2cb1b12892c966018a6f04be315258dc54903621a2468d890e8a2f267c28b89c8926f251428b8936962f02ec4488f9712e12c3e32a894e8ee33dac1218770961327cc36445f19ed617c2520c68914812c1e2a0853894032ca4500825516352a8e04f80de8447088c4a880cf04951fa64a887e894bf024404680c3019e3dfa1fccaa307f20a42529cd811a5a0a421fcc3f91d0d272e5ae8a5304a6297a4e0c3cb2119078e4e5850f138103f60f180fc932f0b146e242bf895e0afa492c9250c4d22962558d08911f3f3423842858946223a05fc035050a044c281403b807602fa42fc1f103d2217a034c1f100d122064cb888103e2229257fc34303b209b2440c99711012bee06c827b03b12be6766833d06d2076619e81d906852bc640f81ff0b192abe21f8472952342542384a8d81ba4242540c4d11f5d29f68fd828c943b33144d0499783d607a44cb49ef8d0a19ba46ecd771c5e0cfa2afc55f0b0d21de64c83fb0aeb237428143f787ee178a25dc109091e12ea272c1db0a0d109643b89ee88330e9c68b4415950210542128419083e29f21f2d11f07ca13942ba476d8eda287401a49f793ee094c4fc4a81882a2a0420d841315192a0654084211951237606d8d7e9003128c46e41539812054a20ac801155e105420b8a90955f2a2c20e8cbc90ef21dc12a8aae94ff29fc5274acf9856055c5b64a5194a610045284ac39cce377c0718ad88b5f16bc2d885b318f916be61285af186129fe612840b185120066568ca5084629fa0a7c14f2062291c12c8bfa829f30744008bea81ab053c12c80d4829f2ccc0a78b6e956f2adc52b4abd94ae30ec2058c40956f30d42028c3a950709f472047f39bb608022bac3e50fe50ffe2ba83ff0846105453443ff94e2105c63a418d831a0ffc82a8a6c8c37186c6618c650c3e32f21ffd04707fe29a250dc1070979275663e8c310b6632424afd14f064115d66428a6d083a31c2276d05b0ae9132e4a88a8281fb114c3b483db0a9e132c849805509da462405780cb01fa117c69d48fb903e3942473c8f71f6a3a8c89a8219012201741d48508919712bc8414889812202347be47a988a60f6c8c4823109d91abe7148b85024a1aba3c9c091011a0a4a24dc49b0fc51cf62fe8ab68af70d2455e44e98cb6180a10ac60322d1078e1ed8214836306c40f1851d0a2a146c4b5897711ce25f20f1c1b1092214540f184e9131a225c0f4835513a913a60f181b10a361474323849109d2197c3c5871d0af6239c561888c8af7191c248865f0f021c0439e88a289d3261c473899483c706c428d85150a3a1244274898d134e275c1aa87930aae27540f18587095e26fa274c6470922131c2a884e90af602ea230c4cd0c7a2b3c13b8235210a20fa0d8c1b111f612440d888cb12be198c3c5871d0f121b1c3c0870108c221d40f487a9156202ea230c1b1017611846b9897688c306c484b897086e7202405d41b18362118424886470cba1dfc38487810e0202ec7cb885506aa0dca230c1b10922191c32e87810e021cf443f41b183621244323865d0f021c0405d8af10922191c32e87810e0202ec0d88a1b015106c605d8af90922191c32e878b0e3a1e0438090810362118447141b18cb61244323865d15f21e04380878b0e3a0cbc4448a1b0361222624886470cba2be43c087010f16) (ReplayFast.packedGroup 6 0x2a160b5808094bf13fc28384d3035d0e8e6208c6104b22a2a154c3a30552430c04c41238c7218ec09149c1803a39f237ac1eb0ab21bd21fbc65b1382003a016c02d07ee1db2524c64f21a1192e13a82771ade12ac57942f98c960be48958d548ee3143c3b84877898e19446a39105079a21dc24345e3846208bc01a45c78652194c19840eb8c6618ec075916e8a03234c1a242bd81f2428205cc2bd061a02e42e383010bc5083610682530a020a6c11c4a43841a14041298eb4947f141428384cf1a3d21f6343800886df21f41b781eb132510f621e8fa6947b19dc1688d8310220a4a20ac08d012611ba1f2c4151d1a0f92519c68919ad28662c48a188c8f191c85387070f16289e248865e9433146c28a89d68b1315742a0858888ef13dc278821c889f11dc883844e942713f42d4475da24e3cea23bc4771b290f060ae83c102ae2bba286ca2714321d742868a128ebb28643ae89f491ff0b1447f4a2d945a2dcc5ba8ab9077a2dc2516c15517762b1c5db83bd177128ae1628858943f03746f5475f969e1d7c0ae8151143d2886040856f01fe47224f9c48901b236f2147d1c719560a3a4f7c2b1107d0a166c082850101272e0408103233d260e57d817f056d25be33485aa8d3b1a740f581e913052536030806714d525168258b3c926f19dc33a8007036a073c8df492b87b616aa489cc5919221894643478f8f1e219633a8f7090c303b4668481d8c0e0d6a407c57d04011b863708bdb17c6187c5df43b78c660eda184c27706110f1e1ec83c70df6205235ec3510d79202e7b5824b16ce032454248099ed6453c19e47ed8c72164c0db47d5a2d200d41188830836f196448381b700691bee0a386450df6092a3e9c23107be42323e3c595045e16a2266c6391fd213323dfc1431fb51e562ac8d531c5117b610e85ec8f1b151484747719e1a354471446458cb21912242c64909090fb66f183ec8e4b194c4f744c989921c923b0c3db21191c967768860884f166c21346d38b46169402e88248d9b0f2c1ee89068d9735140ca46bb915204bc4ee4683a2ee14121bac35d06ea195c51640b39d4644d41dd844d0165198e052810a8cbb2a4425b431b8ca628fc18d464585ce45ea1bec55102660df48f246318a2640fa2f6c22514f911ce08184728b3309dc8fa43d381560f4c07a43c5878a25322afc0ad06a2154c79181b3022a44b229dd089225a424a175cd7702960bac6b14517a14e02ea26dce9f05b228aa261c0310d990c262cc8308807b00f446044b1898e2a72230c5fd0f2903060e380c0887b10f454c43e78d7628f21b7c36b15110c763448a9a80830244020414183020502075c4b1064901c690183e680af023c049853a801f01c402b800f121e03ac2c88fe90b520f3452f89070dfd06f61a88ff681d7003c2c885a90eca01c424882e31992130c88983bb0cc61e043a484db137d034e49481bc801f034c02b800f01d6243c1a8863107aa439c23041e18cb2051c26990ce836f051c22b40eb801e034c02b865b0d1603ac61e890e81d7196c00780570922034c345890f06a23fdc28b86630f021d2407583bb211903ae0f089be801f01c4069800f00ae1f8c7c985d5079a04c412d84ca801f034c48780eb00ae196c038854d1da60d447cf8659036e16a431c82290662157c007814706ca254418e80a70afe0a4c19c9074836f1534769835107b206dc017817309a644e48c0836f07da0fcc2ec857f22310c763b087c70b0e3edc1f987d284531dc415741b785c60f6440a89510ee208a2075c90f00e2196432d908d00ae034c2a6834b00e20b8c7068e91231a029c1498295036e09d46de40d380e2196406985ed0cba015c32d8491121e27341a486450cbe1dfc666851707aa16a431d8595055e0cc4075831c8cbb17b402b865b04060cc40788bc48bdb034c2a489ed01a60e74038455f86620eda075c35301d5034e0698491137e02ec21588908a6340dc2888c08897727ac2af42ff96ba272c521405780ae18c41ea8d4705fd109e31c8af523c90f862c985a885ff01c41ae82fe876f18e436942ff80ae18c41ea842700e20bfc1ea842705c60d1c85285f11e2a41a419286330b510dd63d790a51ed60dd217fc7af1ed642aa075cf5b1399034e28a89be80af015c32d80d305fe0edc1f080eb13450f8606982ff01520ede29884bb0bd90bfe069805700e2196c17f834d059a423475c829301220edc4d1865d07550ede17f8aa5076d0eae26383cd152e07f61ef83cd0995034e1db80d30aa2015c03881fd101e3a2477983df079a04c426540d3876e01c432d82ff069a0a340698a8f012216441f08a4885ff0edc038865905c60d1c1d586ff05fd0ede889805780ae0edc318427b879a3f2202bc05700e209ec2c8890f059a16a475c86310cbb0d3414980910b2216a41f0cfe907c118c64df85639ae602ea13dc05700e2196c13d890f069a0b3484686031d720f7c2d282930c6602440e5895087570b8c1a3835d196a18cc7e04375a0d20c6a13dc05700e2124432d890f069a0b341ba8603052620742d2863b0c660d7485283251612075c40885630c16326a02bc07104f61644487834d051a0a542d48f9900ae0eac1f0c3cd04ee28ca1d5c3e107563cba184c2e50d0509ee13d8309076f03ac48741fd86ba07f2184c0710cb6243c069c34d052a))) (q (q (ReplayFast.packedGroup 6 0xa6461083351825026e06380c901961f5c56880ff149e00e4082841f01c233042eb86a10d52026a072c071000a18f428f80e5021e2e7c29c86790a8a04545688185030e2ebc59380ff020a060c02c8cc1052a22b20c1c0050a3e03940878b9f022a2b440c38b27022e01c45f08e3e822b01c4002851f021e2f845cf80e5030203e45d78183164e045c416410f800a031c171810f15a203dc07c8382821f0014072818106760cdc61086b300e230b40e6810f149e03fc5d78189164e0134694410f882a30a40388c2d08f6038403080390dc5039620a8c2900e230b413780e5175e04545688071021e30b2072c005018e0704610828301c907ce6dd8f4a838301c4616867d1d4e30c208ac415185201c4616847b000a031c07d80f918322ebc2b681c1022a0a0c610836d03e61b7c3ad855a85070474188814a822b03e407b87f881e70a0c567407181e603fc5d78071184a13e4072cc2b02aa2db2038c071184603dc5688043082a30a42f087290e721aa407240f380e2308c20a8c29149e04546128c2b077a03cc568411589f22b3a038c415185201c423e84791862309436784f9185e045414fcacf149d045620a848b185101c66158071000a0454527815f159e05745d783111c3a2c9a08ac0050c6e18f40618051022a14141d388d2822b001431b863d0622047427c910e80e3001406580c9018630840798ad100e22ebc07f880d18320a7408a81c503922e7c5b6828385c635da08aca4f00723064042841f01c20ec46ef407198420ed4527805118560ed4527810118320a740798ad1010a001420f84151852031c061815b02aa2c9c5b684f91afe30944838067073e01c2079c0f701f212fa002cc2b01e6293c0028ad101f2057c5d7400581e6293c6158005082a30a408a8c23159e0ef422f41158186032c00280c9022a2ebc40680f3149e30ac20a8c29159e0574593811309f613e42798e0d00770c6401d8c24822b124c079c0f3184a30ac07f8baf000a055427c8b6c81e71054614847901fe2ebc6158005083e03cc3a287431b3a1ce43548e4701cb03dc56880ff175e039459380e1018e026408a8181030a147c140c26d173d00ee60c8be70076370c25c411581c2031c07280990ce20452002c415185230b4002826f8ad230aa05bc625185d00166168489184a02dc5688005175e043e07f8a4f082a30a423d841f01c2129c3a186a90ef500160428067082a30a423d841f01c2043c0028e2a821f1054614847b076a293c0808c19053a0a646108c13021e1d0c35480e10672135c04e410f883e105461480e1094d02de2448c25185a02dc6168c27074a03e45d781c101f630640338415185211ec20f80e104de304c08787ba84df309c07d80f7082a30a4064826f00760a04766403b949e330401d8be684df0e9420a8c2908f6107c82240b7882a30a423d841f01c202dc3528711094d02de20a8c2908f6107c07084a701f22ebc0338415185211ec20f87450e82367405b8c5d000902de07d8c1901ee293c20a8c2901960a7c14c8c31182602dc22c8cbb073e0a0c3be85ad04dd02de07d8c190532304c14f8c3101ee293c20a8c29014a118c15c8c23198202da244c48909a9135e0c28b9e89ab30640828101097f2ebc249c3b5149d122620a8c290c3e18946188489185d107e20a8c29185610842098407083e293c6118c25185e04043678c190c3e30c208acb27022a309a245c1010c4a3062244c0cb0192393222fc4f9184904560c08185173e045456044158206293c0838baf076b057c61543b18cfe16846604383975e293c3fc81591afe2c9a1bbc4d5228a00d216ac7c722d218042f941f9845e08c43f440a7814e0a520fbc653150e1644366902682eb2b8444281291271010642681291179009e48386be804733740118f2306a2285408a8027076a425c79d4027804e008c7918351142a045404780410bc60f2c88b833b1f9901060118f2306a2285408a808f008235bc4a885a90796037e13b803480830d4401181771429009e0118f2306a2285408a808f0c6a18dc3198feb004e20c42d4866507a226a4301402780463c8c1a88a15022a023c2f188d50cca02b42da802701be05bc325868a804f18cc7f5863700463c8c1a88a15022a037c1da8fb5045e2bcc4f78e8680470d440ba8023006600c400f8ceb15e5008e0ba835119d602b47ce81750ad6154c20a80270926125c06e88cb03f601f475181f701be008c2d0859f143e3ed447388f306d20104198895305aa3024489402381be008a013c3511d6e3fdc2bf802682eb037c88080df1c3207e41bb88d502e907e689a8107097d05d62a98c1703f2037c70c817508bd0dde06f860120c21a6401141f981be178c011417581be02b42a9835102ea135c81781b50d1a075408b86511d46122431f859f11ed037e54883770706168488b8ea309160ec40fc81f51276037c13a8fb487630e0c1bb85a1222e08bc11883511e46285408a83b11fb90e0e548855311ee2bdc7478f2306a2285408a80ad0aa605dc29d43779522154c1a8916911aa1f541bb801b15ee16ac33d85090706157a548c093018603447c684be86ef23541a887d506ee3c8c08a8a1486ef235411891690aa60dda25fd135222e0f4425f437786ee14223d4c54f0f511dc60f587708d9704a47cb81eb0d952a262a6868919b5) (ReplayFast.packedGroup 6 0xec01f8a590ac900fe101853d17a2143201dc42f1a1a1a1c68e84f709e213e421684311d7e0e9c24c8817007e0f441ea804d00761ad40228035065218ec0f08c0b064a0364186404d8b3e1d72022c03b125d00fe2178d0d0d0e205c33b867509ee13c427c83a71366076c3fb90cf06ee087401dc5950d69009624684331a25002e2468db0800b00140388baf001630a401f8a4f18562b3c0ae81d1164e387432c80250076081c6ad89a3098e1ab4830403b80e22ebc0058c29007e293c5678c2b02ba2c9c089872f034a33aa012c071175e00fc5278acf185605745938e1d001630a4002804d095a0114012808f0bb100960128c1900e22ebc01f8a4f159e07440058c29009a12b400280450ff6304c14c857d185a159c615815d164e00ec56880e300c22e7c80d80c1184e2b3415f4045801630a40388baf009a15f461684af0ace009460c803f149e2b3c615815d164e387408981d100762b440718061184213048989133053a0112026c00500e22ebc0058c2900762b4401f8a4f159e0744615815d164e009460c8e1d0cb2044c10082070302065c1b58b9f009a308489881690d5a304c50d8949079e30c479d8be71982025a026c071175e00fc5278c2b02ba2c9c0028acf03a208040cb8b9f034e06041038e1d022600ec568803901c6002c614836312ba0e6c6138ce3185a0f9c154912d184500960388baf007e293c56781d1001630a40028025095e12b44088e71001630a40388baf0afa30b42b3803f149e2b3c615815d164e387408981d100762b4407180611842130489891330d6601160798b0719da2e7c0608c26804b01c45d7803f149e2b3c615815d164e387432c811303a200ec56880e3001630a400282011d36060461091310d5a204450d8c13079e009479d8be6807f002c6148071175e00fc2be8c2d185601ec6118079087e10d46178c2523461ca43488dbf1c1e2c9c0228be6807f01c45d7803f1b7e2c9a023c137026a0464273403f9856002c614807b00e22ebc092815116da340c574803f0cea154c61586b71c42078a01fc12500e22ebc615815116da340c00281d12026473401d81b50f2e35da01dc071175e360401d400b801636040058071175e00ee5278115164e2b3c0298dca8017002c01d829e8017002c6118005054900ee01f803b00e22ebc0e88d77029600c400d8005008e0bac1c081fe808f07440a5802906fe2a343f8403f807601c45d78e71013230bc0108ad10016308c01d8047009a0604593803f0c8a01c45d781d109820b9404d83a7004e30ac028815d149d026e6178021000a30942048db9184e24a44ac8051100e293c70285af0566125c35c40998016308c0238b27000a33cc08a404d80e22ebc0e880050f2e07fa023c64500e22ebc01d800b18462b44002805b009a33cc04c80470122024c6098c271c7a293c01c80e9093e3cfc79b86ab186236743678c2514fe466a04cca4f0072016c24f83a9074e309c6128a7f22ba3492026c00b1846016c322803b00e22ebc617802101da011c01983a7184a349489684091a3a0f141e489a0808f016c73880268077002c6118ad1000a30641528a4f0072011c0c08c2b08420574593804d007602da026cacd074e309c6dc8c24807701c45d78047000a002c61182a5149e30ac0ae8b27159e387432c81a5022610840c08ad1007201342178c251b72309c2718093007501362d08cc1052a22aa023c00b184600141528a4f18562b3c0ae91eb164d002e002800b07fa105c0408a4e80172b440388baf009a026400580cf1ce247fc6de400b80e22ebc04d8a4f00c239c40058e9d0d621c446ca856713e6011c6fe81d1159d011e0388baf07120e4474e86a71842026c0fa893b01ca0aac618867b072e24c424b819d164e30b46138047173d039661080e9010a1cdc0e481c516da2e7c08d8d7705c61302005c071175e39c4610809b149e01840748085000a03940c08f4b0d4e1c7c1698ddd052e0ab439b800b03920714616840d16da2e7c613811b033635da072c071175e39c4610809b149e01840748085000a03943a187410e720b4c14b8737001607240e28c2d081a2db45cf8ead184d03966ca85670fe502660268a4f15a20264355877a8133293c1dd8d9d0d46175c660810f164e016404c85e1184a2b3c27a8fdc81332c9c0898ace809b2b4402180990032013c0268be7164e03940778c19201212e411686ab00264302077c04300e22ebc04d80ef0e460f0c26c8c2a81df03a40388baf0d561d147a584a70302061c2b380ef173d03960028081086e30ac1de8c24813b1b0c0b2409b88fa11ec6188931185901c600283b5149e01c45b6814d1bee2c9a04cc00519f901c60388b2702b630aa03cc005010101c61da8a4f00f20016002807115a203dc04d80c705c60e0a038c071185a026c5d78415185215b423d841f01c2129c3a186a9013a0264593809b175e03940638181030a0a0204cc415185201c4616809b175e15b423d841f01c200fc0c48dbb0131026e04d8b2701fe0456527810f82ba30aa04dc0c70192032c3eb8ad101fe293c01c810501ca01c461680050c6e18f420f84151852030c08b826b173e071c04d8319073e043c3e685a118463a7439083be821f001406380c901961f5c568808501fe293c01c8105183210546148071185a11ec20f8ac3053a)) (q (ReplayFast.packedGroup 6 0x3a01dc6010075047e19880128237274c28989ac8233179c08bd1570b4904561718b0881ef3a3467280f6821f192434040f7876616a2079cc59180e097c53940cf819e034430a40ef86c23fe2072c65922b5037e18b823c81570d2414a8ab50156037a071c12b025224b2061c535199503061968237000902de5908b3504aa283204bc4c50d5d008607680208123152c83f403f84760a1201cc5910da5009e1188524804321846db878b0e3a1822009c0210026030c002803b0bba03b44f485b30b6200fc3e6825d14d629cc1f98cee8043030c32280b70042004c2cb85e301da00ec45c40138072030c00282f3007e0ff4538802700262b6c0608c4a807300fc06180b70042191432c805512a21bf46b68233120e087419084f50892389c2234013804e00fc53880c30bba02dc010800505e60ff410c8dc9078e2b6c63a80390bae2a0c34f86a118ae361c348829b0472004c1df40278122030c01f87cd0042196405b8097003a00cc8b4821d004e37d427a82b11d02042422440978042030c32285dd016e025c11887ed0df9025e06185dd00420f1c63a803f0f9a02dc1198df500b233bc77f8b4b192240dc26c8c8a8123030c010865905f60c82010c0c3000a0bcc01f808f0122020c046809300422b6c5388c4b19022e8c07182a1012e03945be8c910386044424140c19c72175a04bc03f0186177441d80050122008462582a114e2023456d80e3011e2e8c0498c8100ca00ec0728097108a13e46458c8f0a360302072c0d1019e030c2ee8612818702dc01f83fd042e030c2d683f50e7a0bcc4a680e5011e0244046809300422b6c5388c4b190231ec5d180e323a211fc3968d9d0d8237645be831518da071473b40e58186164405b82170e7a00fc89c83f5102a118422240c3816e085c01f803b18be3d9c06780e501de0c4c0a3852500b208c406180ed117103be05b8c5f1ece033c10b83c7076e168a072c0b718be3d9c0678217078e168c05b8c5f007e3d9c067821700761fb402c80c301da17bc4f440c394e22d2c0ae8c8a816f0fbc007803b139d026e58c8b3d04be27fa026c04d01362a5412f8c10813709941308a4a809b31a4533826317fd00fe01d803f07de003c0268091011a17443ed404d813602dc1ec8431007e00ec196809f009902de01f85aa813700fc2d5809b007e0f642d28a8f10f21fb4126409b807e0fbc007803b01360a942d5409b82024024470403f807e013c67e80c312a2168c01f804f19fa030c4a886fd0206032c0638e0f1a5a14cc2ee803b08620f5440a8219225a026c0b5882701ca27a424880b701e60d6c0778b5481e70c7405440ef82fe0d6c5b08b3b16822c4459b8b0103760b1a072ccfd02d6466404c409b8076013c67e80c3007e0cc41ea912d102a086410584311c1e34b46c085330bba05ac04c89e901ca03b45e38b4b15b6312c72a8c56807f14cc2ee804f007600fc218809f013603bc67e832f02d60262077c04f0862027c072c1b113d1026e027803f0862027c1ea843b0a66177401d8cfd1a5a383c0b5809b13d20cb443282c9023e186a05bca190c35026e2cf809a813f00a4017882e8137013c67e816b0a6644e41968099800a025e6a489d480f3181c476403f8a6600fc32280310bba013c01d8d8119fa34b470780c90196040c760834905fa01c4432860f13da459402380790b721b9c5a640798922357c5a54071836201864f4800511c208dc4b9403f806200a4299804f007600fc32c8147120e0c94022c35d066100fe196803b9a1a34743288687007600fc37b8147065100fe01d86511a3a46d401f887900c214cc2238045102a141c1858f7280c316ac6d985a507b2088a01fc03b236a194401f806114ca28fc15285a280c346d432888c11a1a00fc8e085dd0d0e47346c08007009a013c6968cfd02d6040c07886e0809b16ac2d283d9054a030c4a8403f8076343432888c10d0e46d4223844907a2011483885a5203e3cec01d8449236a111c1e886511a1a011482c84cf07b21a1c33b9071007e3c442d2863d0a0e001c8348d30808b111c1ec83d10892123c25e80c3147e20544a884f3043a169201dcd0d0cea194401d80450f923b546bb803b1a1a19d402284cf0a6e19443e48ed503ae046c90583f107e646d446086871a3a0c2c1818fbf0b2a254440a845912de1f5404f83190b9e01541688207000e018445b40459a1a00ec1f886770ca234748da804505c6305402684f5028e052418390d3067e20540bf805112dd01366868677182a0b8c683804d003a1b4a028c5e30151013668686770d0e19448da85031246341c26985a5007e34c46e380a9213d011668686870652347201fc8890df900ee01d84f109f20fc43288d1d1a1a19dc343803f008a0164027844b0d1a1432022cd1d0ca23434343867707e213c401d803f07e619d446091b500a201140238f3b004615c468f8df704e1011668686871a3a00ec02883290ca219dc1f884f1007e168c31d847709f20fd48da88c10cea0134867918303f2048c3f387f70406011423584350a1901866af87bc80a300ec23b8232809b03340ed81230069011631d8137046601140488f6b006a0c9419c8122808b294c1fc844a807f0f642cf863f22aa0ca44448906807713c427c83f31a1a19dc33a865111821a1c8da85ab0d6a0fbc21883d90c76) (ReplayFast.packedGroup 6 0xe2c0468d5b0ca20a3c343801b09a61bdc8f380af09fe051416587cb05123c8405e8c09162628440af8b5e802b356c7d08651051e016c05a819906f20e2c1c28015059a0b2c1498077221e050c26784c701b6018c05b842520d2139205bc50d03be02dc2c3888710e604ac5ad4077805e1bdc08e8d770bb500566ad8fa10ca20a3c02d80b503320e141c586870cd637d46ee81430036134c37b80e709fe35dc2cd8425071a005429685891d7601dc0f54015a0f6159400a857703d702f444141999ab63e841c2837921d20e2c328828f155a1a1c335859d01ce178c6ee814382961432073c4d3223502d66ad8651051e016c343866b04be02d40a181990a0e13fc31e80e6833319446ad828f03323b0473c850c83331a1c328866b0b3a16846ad8aad06923e643e38231129d050e3288fa11ab6297c077c3870af1039e32886870cd6356c72784d3029606bc07740b5851e097c06380b50296134c0fa40b584be00042d0806f04e209645018a0514160ef4504405b8f56461c025808100fe08ec60680c701fe006c0a5826304a62c0c58f815515d9004632880091ab6010c0f580108087050c09b83fb1932131c2ba40118012016c0ee86511ab63bf402184f509f202d41a480111ab63e84343866b016a019407b8d7705b214fc073802f0062047431f859d04be0de456540e78d0e356c0a581af01b6018c33d846d0b0e155205ac687016a052c0d78198816b00c476083fb1bea097a032c0c70196385c0a540119ab63e8407b84f500b60b6434386510cd6039c03280af016a004407d8ebd040103de00d801f225e052a032cd5b1f42039c16c84f509f2016c77e80650d0e1944335834904020de414380b7140203dc153860b0b0e084c12a807518122c8a109ca0b140e27d4504812b0665080612f83991af207d608e8e4e81cf0e2c0e881af01f2097c100801b1d82386c05840438012016c77e81dd00ca1a1c7d08d5b06d614341bd838b0ebe097c037829d04b2282c4f882f50392010c02a90ad057a3724145878d13f6152c109812b0f36259c4b18f8b12c9010e16c8a0714060004073804303ea35b4746846d1412104c4b041f58dc61be423a8a09020e018a02dc6870ca219ac7d08d5b1d0a0e9c06880db0932016c0fa814b0b42097c141c38b0a1907d62698503023a01aa02dc9c100b602fa0eec6510012077414183a703ea0a148ea41f59f42461c343865103ea19aa141cfa1230e1a1c328866b1ab60a3c0fac9f91666057c582838b0b42097a0eec6510012356c0ee81f5051e27e4599828302be055c5828aef03a2297c083880e851f099409b42838ca23e846ad8b2b13f22ccc5988b2d02be0ef45828001070e297c07c857883eb012c7dd8c0d051d07760ee81eb810201fc065883683bb0b640ee8e8d07f6326406d81eb026e35fc8dd41eb965627e45998b31165e2cd40ab856915de113c6bb852115f90776018814313f22ccc0af8157160a06bc57741ab83d61e120cec12b135e143c4d24009814e0022062c0c5029d06666ee80ee801300247718d5b0d0e21dc12081ab033a12dc4e381dd033206f40544199937a04b40cc41dd894626720ccc50f033201d43ca89aa83571a1c1a780a719b2251a053c687215d002677184a900123e841bc838b1ab616b443b802305aa09341a7803f11e612dc30580a700ea04ac5458a57046e128c4be40a78b5a1a1c6ad896b181208dc1418c44801316b40118d5b10ee0b541a78f990012134426985e3014e00d2004c5ad0d0e19443358cdb1ab621dc01182d5049a0d3c01f80090a0606ac0fa81dd10f906ae6bf814b023a18fc2ce8295029e097c0d5829782b608fa004c34f0b5a1a1c328866b037a008c01f88f3096e356c43b82d5049a002406d8499093a433c8878487023a34d431f80bd0b3a25ac604814f04be08dc0ae8a5a801306f4605856503aa0022147cb3100022cb42c18b2a850b044c3959126850700245da828302b636b459c4283976a057c52d4281956e294420d840f186503560b88cab072901be037902d14c501be03780d484e315bc083850c818b097c1e0827102a2031212fc7b513ee097c12c8b1484e30f04816426f91fa235a132c4c7090d098e5168bbd16ee053459f426190be240442c425d85ba353c1aa900d04a60be211cc70f1f763bf20ccca8b1f762d5a0b5c16b033227aa119c5a32272196436984e10069088e34286010cd6171c33940fd87b603f43d28059008e13ba095c5190a26275a020c041025604b4423420b9de619d471041f9807a351c0e2887683e708ac0928453001d078e3d2800e839f1e747ca416b839e05aa04fc01b013d0786095877083b710f43b241d798be0a3a0e6c5910445071e3b487a8838b0f541d540d38fc612c202bc05701a5070618085f083773a244d141b58252431a016c59122d2045c587876d05c600b20d3c5fb1a8106961a59128833b0d3c894419b9de619d468640ed81da36da04bc7490ea6025a0c4caa5069247cc734819b07aa0f7c30184b7143a29f42d28f6b0c6606242dc860b065a321a0cdc34923e62a943c987c70b52423426682af0c7618cc0c4832d030f061c77f418986ba04520c3c79711ba140c52c90ce802b005466b418591aa1f520c1c04b0102461c239417f8662257a074c0e903e505ae0cc8ad282d310e443141239de2)))) (q (q (q (ReplayFast.packedGroup 6 0x9d413b833b010603342848133143e1af2066c0850116020c00f8a8113760ecc41c860b15be092c56a40c580da023e22d80db092a0312036c0ad06a2151c0bb81b31c32023c011808300da05dc42990891fa2151c1a88177036601b481785391e7618f414a87f10d9102b6056881a818b0ebc22e40a18012210a046c1f11e19006600c873280d71f8c7c9804500c2004c263808d0142161c70e806a814302340098b5100c23e4c8e78d7f0dd902361a4801316a21f8c030849b079a17547c98045098e1584136808d193213dc2c885ed224e222401a408d869202340508834811b02343e1406b93d601aa050c349151a44340f387fb1e660a42035c5070832140a022c4c7220a131c7e48131069201141be8551002602841f48935018a20d40358e2f06c23e3487c9160818b131c13d40a18692096c03583a7221e18dc6b181e71e2d023e6a385511de6004c2638651090e0e9c09880091da61a1440b83191b6607e2022c013098e023c6bb883d026604c40cf80a10ca2351c28283a7006a0c6402240a18142023c41e8133026226ec0098799011e04cc32a8aab11a5028641e80611f76028406280b7107a065c0098d7700c2034c06740c58fc602dc41e8197033e15440308349096e03347da8e6906720312069c0610142180c05b83fe819f182c0a940cd82121972050c0131aee023c03084fd042a028205bc013065902665bc8a6d00e3055c641406187aa0182014c02b005202da030c0610132004c55d8c5f1d1219d47a3832f079e01c2030c009019a351c77e80991c3e08ac0928e890cea004c55d84c7079e0d2419680d510ca18743c78107089617a42ce863f0c8202d4383878b0cbe0182066cefd0132351c70f8f15069209f457f40b585e202ea04cce890cea004c0668f4700262aec1e78efd1a8e02d43c885d1198e03340078098819b351c1e7800f1d1219d40098abb0012062205ac3491d12351c1e78efd0cea004c14a8be9048e068c0638d7f00e602d4004832d00e502d67a3832e81330cac030406b806a234c61c4045844a1742009c04500260d243c98099028e07f4035409985c63f0402284fc80d7038c846401385c63f040098593098e4274071833100d634842f1406b8cb2072a022c2e31f82131c84e80e30cb20d2477f83d5027a27b43ef8d470cea01146f690cf01a621a406681d501d60e64035404587aa351c3ef801305c63f042ca84c7213a038c32c8349055e011408a401385c63f042ca84c7213a038c32c834901320f3c77f83d5027a1f7c6a384570026470c2ce880b030e02d204cc65905c6131c84e8457028e3f042ca859301c6180c3e981b7039a10a441d80cf0131038e07182e30692131c7e0909d0b3e1e4c0e240af815e04d2071c2e30cb2131c7448d471dfa3c5433a8e210cd63f044e0859d0f7e19641a4909d11760abc3958dcf022903161c9868a816f00d48738134816b003c1018331110200145d48a3104aa2382058c14705ce00bc32c817f103102be05783d5026d02be0a382e70cb204dc1ed84fd157d029e36685d280ef35cc48b406b8b22165411883310fd901962cc80a880c7273c011892680ab1954555404d844232ac0264043a38e32ac14640118a32018a004c0090d0e356c328866b0176004446f80431e0a010430088d700aa21344628f950e0a1d5c03289d70256018a032c54b1e39018e2518ab280ab1a1c328866b0c02235c46f8d5b00863c14020851300aa3c742a585450a26018c46388e51f2a128c38287571565018e0e781e11191015642481cf109e151478e404396a204da00ac043051d0046004824111bd00260538ee300121a1c328866b0022049400a85a11dfa357a00ac12500aa005407d8d5f1de61fbc77e401580aa049434386510cd6356c03280151de63bf43f780c702960474035401580ca005402a8d81029e018c6ad835b02ea01dc28980e310dd01de09f86870ca219ac7d08d81069217a46ad82370c9a01dc1cc83531af20bdc269811d0e1a18fc39a858f0b76166c1f1828080ef0d2407c81af1a02006c04880b080cb01546c0801500ed018e02a8d81002a04946ad8063029e031414b90ad003606ba031cd5b01f602bc512801b142637740a54055824a3e8402a838b0f5614340318fa100aa0de41c286511ab635dc1a0833f0c7a047488780651ea1018e7d0805506f20e143288d5b0ba2018c6bb8277067e18f431d811d221e16a407b8ff280c73e8409287ab050501564358015024a018c0628f65068e018c02a80150d0e3fe419c833500ee01fc00e82b680ef049406240638d0e3e846ad8063035e35e47fc40639ab60d1c6bb802f023a0ada02acfa11ab601546bb806280d7134c0358efc80c70d1c1a1820f06810156092865100aa212a02dc4cf199501562638efd0a0a1de42814015824a3e843438d5b198e32841268c5f049e32ac00e802f0066032406c80dd002a052c0eb87e1109500467d08d5b0022331c65081710fc9005605783490519004634386510cd600246ad81dd00220a3c02d801500c6015488781f50a09015602a82871ab63e84328828f09a601dc1c3834d015e031c0a140779ab63e843438077035e35e41cc40779ab63e84328828f0a0e143407c80ee80c700546ad8651051e016c12f8063221e18e412f8fa1070a1a1c07d867b0fde16a2031c0fb1f42) (ReplayFast.packedGroup 6 0x3f9448840ef815e0eec04b814101120ff400889910236274c0f48f8700ce171416e82e10d861d3c0b186dd031e070c075c32302d902be04b814101120ff400880af1322046c4e981e900ce1b0c37540af8a3a025c0a086430112179411583fd2119025e0448867113e147404b80c520ca224a04bc0390112227c321851d0cc21e0438088671f261f8c2ea8125015e3e544384089807234f404480971136004443d80eb07fa0ca4427839d058a04dc06288930a26181c59f91b916bd025e3988038811300e407785490d0a040c04b8088820700e47c980ef80721a1407788b10d26236a077c13701d604a401c868507fa01d4077851313721a4c48840ef9416012c03f80811eca272c368801b018e47c2075c039002234f41948039117e01d4008893310ce07a481c87170d8a250c2a580eb1f26025e04b8e8881d7252c0a0851302c900e644e8039002202ec381898e807300e44bc40cf892203ba01cc89d002200e44c740878026263201cc9df010e246c01c835313c60b8c41f82770d9241a469083490ca6045418f81c11b663324543812112b500e669081ef05c61e7c4f189e1019a17ec01c4087923602ec00980868173086476089828023246c00886890d26250c05c80110012278c07687810e02003c11582f1154a0504448401193be02ec2b3800913c6033c0018087017200244f180ed0f121d5c009801110b9033e05c80cf00262432067c009010e278a062c129025a224a05cc00913c602ec05c80c50bee236a05cc0cf0172386c04340cf8172124406287690a9e0f6c8c484cd09cd0316007822b12863dbc4b640b9817223d46b989108173124405d80ef11f1011e2a4827307aa078c1eb8046812301d445f406f93ae04b405d406d8826000a02bc50f00ad000e08180030e6203aa001c103000603ac2fd85a7133d015e2ac806c8007015c067809101d6000c4d7893d134a26ac0ce8f830e921d8c6ad808d1309000e06780eb1b6601bc05c8ec101d636cc2e586530b2217ec54388d7018a0b447c0915500061f3205cc0eb1b66033c2c885cb00de201433b85fb045e222417186d280df03ac85786770cea033c46b8db304762a1c02e85910bf6172c32991391e7602e484e8e91182e000c0c28a2f04de0b4403740b985ca2914444823280af04ac02b811d01d6033c2a3873f150e36cc2fd859103ee046202bc11d019e03ac02b812b06a23fdc33480eb150e164401181171c963bd482f80b922d504ae08e80eb019e015c46b8327026e080c0ba869d150e17ec8c38b110dca18843db8b0a823b03ac067805711ae0c9c04889af127a26944c2819d03e2019c81d405781d6033c0818a871b6617ec2c8880500ba19d439f81f70be6392c69a905f22d637c402b4103812226d2067c0eb0012261c4b580cf11ae0d540758daf0e2a1c046d9822b0a2d033e0488103023a03ac3438091130a24244ce802311ae0b14067410381d600240488103023b2d444ce4103812225a44c289af1212235c1628451019e09740de8a7a812303ac00488d70206047448580eb017622344c38349133e02444d888d720161dd41a987151fca1b5c0b381b4823b242c011899e820725ac1678355130d03de0d280a881d726dc075890b133e386c0d880ed0f161c744c38023111a1e8446b40ef9ede07cc3c140eb921626dc4d880ef12d6267c011888d01ca03aa077c0bb09223dbc3c1899f045604940118453111a03944d340eb8026269a074cf97200a0042072d0a30175038e1a980e481c3200446b40d5826e01044a240d39c1a223a059c0cd0b220b8c69080b31049033e4b4888b127a26944d78f27130903361178308818b08ec8c385a8816708c47f5800e815b3bb426540019706000434740a18002363a04bc5d5015d023e63a8aeb18f5010e62f80428117288433c803e811338840048328810f277c44e90a313a1019e0968bcc803f019c04080ff178e040462b80cb0192012c56d807f04763eec00e801f180a2d2c1fd85ad148600140a6824916fa0c4c27a85c080cf020407f8bc70202315c0818c8501c2012c56d8c7b00ce11e403f8fbb230e00dc5a58c75158a21b446b80e905860792042d0010c05020e0f889d680db025c05987631db10006000806d144e190c000406d8fb202ec3c086d7010e021403687b31d9e064c0928821038e206a036c02310350006050806d0fa201b43e7800100da021c04281e90252062c36d871b20721ee2036c08900da210c05080870116000404787ff105202b44eb80830db21b5438587510a5214ac65c85570c5218bc32880130a061fd409f8ef68107022404780010142020c3ff40ad9052021c04580851d8e1d6436e8ecf0175023e42186850692335c40d400180021eca044c0010f6601b4043808b01123b2c36a87511dca20aa044c06d0142021c04587dd0ffa3b943ac86dd036901b6036881a8107021c04281e9032101b605088030a8a210c000834920fe1ecc4198ecb0dba1dac01d80111025000642180a1034a02a4011806d011e02b404280830002022c0448e19018a2b22044c0ad010a022c429808915ae0ce456e816f00da0332062c08b010a2b8a041c06d015a022c0428089018a2b5c429833902de2b7404180cd810a022c0448ad71bc21594573867d15c9020e05688530342022c042806d04d6022456b833902e6)) (q (ReplayFast.packedGroup 6 0x116005804d002200c454489e7008a277402b89ce80c7002c0118125038e1aea026c00b00c622a400580bb00620d3452089e7139e0134030c00b130202ec07486cb0006025416081d713d20304477404d801600c41a68a4113ce0b8c3d790a504ea09dc0b3817d02f623bc094800b0a8a21140da86d90d8a06ac0018ea91546149201cc00b11dd00c60058926804f002c031401f87960f8200cc2e30c7d003e16289028017002c0078039004e0062007c00f003e0064005865b015202dc043401f8032003c009800f003e078c00787b100323b046b680ac803f006400780130032003c01c82e30f5e0d1c852835d06ea25fc83483250c6602e40914019801e00640308077001f003c018804d003e08ac24886430176197c3c087011ede0bc44bb8971025e008c43a401f8eca007a018c563122e00c4042c023137d00c63059037001e196c09b832d1abe2d32007c00b0072003c013c2e30b2202cc7df81ac801f00e43d782e30d2a0d748528347004e033c32d8f6b026e357c3cb8085001e00c4319859303960c944a8883120d20f7430185451dbe0e34055825f0d2e2aba042cd5f01da1e04380822b016900c632d8085001d009e005803901520b8c3d790a50d2a008c13b8173004e003a00dc02f003600c437d408780720d3c00580a905c603ac4048796807300e400580bb011e06c4046887f132a428c043408f8072002c0d880ed0f161c74067903901e2023632d868b036203b43bf8ccd037a008c00889c90ab2414c32190771a7218144e68aa9000500e602689050016248448781b101da1e243ab865b0a9e0f3c1ed80fd03760234008402187ca000a005c00b121e002c5a8804c8017002c2488db70f021c040108e1b001e08ac552808e8043002c0d882e3069202cc01c80e501d6202432d8563131a038c010408f937e02d405d812f112100e6007822b092236dc3c0870101760bc409488908017033c04780d70016000c54480390a2201144df4039801e08ac24880bb131636dc3c5871d0f0e1bc432182c5207200e42f2400b81ae2a240d8808f001e196c05884b506a22a2444486590372047c6c685a1001616741dc85eb0bc502c606b8a890362023c007865b01ea0d445448889046208bc077811f0b42167405885e3077213441f640f58bfa195c0ed8ebe81af243c047c1810046023c5a880110c8602ec3a68916811f023c12281b0811f023c25783d101ea15042ae901b0b0e3be40b5408f8a82196c04783f7211a0f7406b859b1eea246206bc5410b4a2a3c31c86332306035c418408f8a82196c0c181030f8a0cc4760822b092236dc3c08701099e196474f821d12b2023c2ce8fbf05b60bb405d4103899e08ac2488db70f021c0426d8cc905b60bb442b40fd81ca0f3c00c86590992078a072c3cf01c9033e06780fd11c60f3c46f40fd916e033c47180e580260062067c8df019e039445b802310a9021604285a4819f033c07e801316a222b207ec56311c503be01181b8819f03f4067818101dd033e07e81b1020602ec4648851019e275c09784910f05040e70d800f017608ac32388c281fb06c44598347146622b2077c1b110aa2a2447540eb86920b8c117827721be1ebc11440d58e4e004205ec0bd0886000a062ccc101a902be47d858c814b19648a4863e811f000c2d183ff011e164c2c88e8c812f187c5394019803e08ec00c8077814a243a00cc65b065a06c40528077003e000c55284b7012e1684301818d00321bfc31e84ea803308bc00c8e1f099a172204bc4b70922000c5388c850842025a052c0770a9e03f204bc01f045602ec514897080ef011448781b10f8a008c054401f801e007c03b812312561da42134077801e007c011804d80ee02ea00fc00f003e185c274892a803f000c1fb865b001e42341dd83dd003e16440d8800f0176013441189171c3614744eb835f002219542678898809b1244321865f0f021d24318401f8922196c30186430b4a163c05d865f0f0e1dfc39a8709003e0134215887510aa229c74b8d4d0cfa41da026c97711c6276c81b8e96803f196c301860b00061444298801f009a238a048c5450021007e2fa865b065a007a044c6530cd9017e3058a92807f0d4401f40478a32000a01cc15904d1004648d80110046270a016c5fd0059004601c805f000600440238011011202446b989b88123227404480c5020600e4008805f000607a46b9870312ea0f4407680f50f02025436b81948113040c008864310ce252c0f4851501dd004602f80030072022400882228113247401c805f0022264444f81e9138a000c83689e90f3e0d4c25783d10412255c381897b05c60d241e987c7014a20fc474833119fa20246e4827f1981017e04b80890022017c4c881e9012204a4057822b0f460bc2057c08900be02bc4e283fd0ec1017e04b80910252190c28e810303d217943748dc50cc2017c7cd87810f120b7c17086d70e021b1c5588163045a0724075818a820700444c74091815e02440928f93007103be4cb88be812302244ab86430a3a004449986610f121b1c04b81e901220592057c097011200440a080af1266255c0f486430a3a19843c087891ff61b5c363818f02c6070c08880ea815f025c0a08011015e0eec077851d1dc21e043a485c5131a07a4770878b0e3a0dc41a9805f12ea1e0436b818f02ce) (ReplayFast.packedGroup 6 0x248dc414da39200020a3c009221905160048e188287388400041418012382a09ec66b000104d6334800082671a1400041318cce0002095c665000104a63298000824f194400041258c9e0002091c00913250486004898c823f00244c4411d8012262a08dc00910b104660048204822f002416b411580120da2088c009040d043e00481fe8207002410140fd8012234207ac00905a103c600488ce81df19bc00040eb801223c2074c00912050396300800081ab3434000403b800200ec0068b5700d602ce004800101aa275c4c680e3010a22bc8fb803b00ea02ca071c01f112d037e004832881af007c42640d5801203544c681f11dba1dac38e903911c50356050804681a7002474c40b3800200240598a6111e60b4205bd1b5000102ce000854d0d0a272a057c0090452010a04cc5fb000102261fd800d211101c62e18f9c800b0004002800d1a7a320c00ac06b008e275a002c08914da00140388bc2800b0024000808914da0054179809903a2003469e8d1d028e386481089f3190617fc3eb8c5302ba2b645a389991e76092c0028c0081330264044c0891786320c0aa815b16f22d1c089800d2381022605780cd001200047b28dbf1b02080c81091bf239a24dc0e980890bfe0c6a057cdbf1ad22d1c5bc8151190500560388015178501c60af8c82802b01c45bc8e1d002a2d1a050c03b0001012603a8a0a803f002400080d300760354179898d058a012407185fb01be039469e80e9016602dc07590390e2a1c5c38086c50dde035c03a826704d208d4153822b003e25041ac8127025202840b0401f8012000424f86850bf6285c2a5801f07d633c40578b1d14c603b605a82fe81d700240f4898c81d300244c681e90002002401d898d058a012407185fb20721c6434d90370c4d0396004898d058a275c03180470759038e0008009236a275c02a820300c62efc3db8bda81bf00244c6900b13b5035e0048001007626341628137230e020402587ab0476069c753886b206e212c5a140d592ee02ec00487031319034e000804101a61a144578693137d034e0048001007604dc4c681e913ae080c0238b0c819f000406a800980120002066cd3d000103064ff80ad168902e609b80750092283a058d0d9096d02961a4834b04c1027681c88ea811f04b4033809c81073414000405ba24e44b202ac083131900f602d8f16807300040d28fd3096d00c65378c73016231e2014ca39146e02d451a401582ba320a006c00d0001004e01782e91a6608640ec91d6801b003401e86510026131c014801504ca3f2471b83cd01b635fc8be40298012004c194820a801b19440048013215e17ec2c880550cee1a140cd8f250b461694014800c802700c401e808f0bf6130c0098b51098e08e405287e31a8e3a243df8efd096e19d401c8135017a38847928c9907f618ec27e88cd01ba0c1c8eb901906890296018808f007a17ec2618009098e0f7c1e6859b099600ac7eb80a50e4a388410586770051023e01880090cb2004c26391b50cd6066c33a8677148a45d47448c1f005233240e24031802600c2046c9070c7d000e0018bd317b6023451b4003811e02b40018a3a811f28d40478bd68033196400c40038812000a05bc4a1000502d620380028167129400140b1880a000a056c40b0005029e2078002812b105c001408f8846000a046c4110005021e20d800280eb01d40014077883a000a035c5130005018e251800280c3100400140578842000a026c50b000501262fc8002802314d400840458a5e004201cc543002100de2678010805b0334075402782e20aec06f4005841a0012005c9c903e2262a000c00b00620004022806b0af5002e0188001008a01ac0188001008a023c03b80b1004e02b41088013010d0006018802d00220114000804d0d1615147694001804e013401680110a8200dc03082e300020d4c7f2883f02f609d4255845512aa0f745114001815a00dc179808d008a023c02b80951a861d2c3b380bb016a049c26f82ef05e247e41dd862d0c5608ac02485ab202217a400580b3090a16dc805810f05360e84000403780c60232016c51f006e02c403b808d008a023c0308031004e02b401c81ef20721c4c38d8ccd0eae403c864800b005a3f2a01bc031011a00dc031c087008a023c1aa8027012a02b46a18372806f023402680270176152c28f8045011e01840318037014e3f941b28367095602546a1874b05e2137c11583bb003e4044235800b1a1e42c43cf4095808a025404740a7815a152c262851f008a023c0b390690172149c2ab80c1012b1c5c05b403780c602b41a4854b0d260b8c262851f008a023c02b806106a60d641ab883f067e09d413b816720d2196405c8ec70a4e1134240855701821b642de8ecf03da0254371847108de22940698037014e3a1c0bc80aa8183350c3a582f109be08ac1dd8d070b5102e628f87550eb2350c3a586dd05e2137c767822b0776025400f9092816f36bc01c400b801627a205ac00b0d7502ce00585b88163002c4f240ad801622a2047c00b1335023600589dc810f002c4c040778016279a030c00b1089015e0058840808b002c4e78045004600c2022c00b0062013470d89e7115201141798060809b002c4e74045801602ec0268011006226048528167008a22a402b89e71c36273a02bc1290de9))) (q (q (ReplayFast.packedGroup 6 0x842e68e251d0a0edc2d440218026004409381e70d05004e06c800302d6093a008c003024e05240b591a68007055c0a18675019a004c00180190022001200bc0cd003200140a18675002305ac01480110061000e001804b0026005c11d886a802f03340a181730cea1ddc02581bf121d004e8c38173019a000c2d08cc1002600b4002846710d622da009c173093e004c01580570042005c3678096805731e4367860c800703340ab8167000a050c015817502d6000a015c175005500be05a8061014e0014627807b14b900a66728028805b038425b80048057040467a804b02f100a624682d90161006600c806d00ae29a200ccc73012a29ba009c0b5015a29ba008c01114d6021c637401180c2029c5344003800629bc04a80ad18e638dc63c400380da015c05a8a691c6e29aa000c033003a00ac4698003000200cc00883fb01ba326406d8115024e002400e807d0b2a00bc31f84f50026019409d81190a19004e06d81330e7616142a6803c8023000c00e8595005e00ac092809902f619dc43c85a5044e177c10d833d0cee07640a040038012007403e8595006600bc0158129120e000c09e8523026621e431f8013145e0c94069850c80070074019802b120e04a4000800900fa1654017809907f6326406d80030c7e13d400840138002007401983fb1932000c06d8129001200bc86984f500fa004609c81110a19000e09985850a9a0602000c009003a01f405e85f3000604cc50b854b103e000408740038026006400180108033049404c8fec800700640098009003a01f405e85f3025200a4151813d0cea000c05487a68053004c00c80f5003a002403e80bd0b42014c45b4019a2d2026401680108027002400e807d017a17cc0158879042e087c04c80110486045c00981350032285c2a5881f0b0a056c08681a91149006643c8099003a0044017800900fa085c10f8243022e004c09c830b0a0e14340ea81108027182c0948165000a03bc02c8ab501e62c9481b8017009a0612008c01d001201f400c801302e2004433b813302ba00cc00e802b11a600bc4a8812703ce434c13c805100790046004801d002201f400c80130be600bc7e9813b02fa037c50b806e80330d4c02d8009003a01f4019802f0cee04cc49f8065044e04ec09a806e802f001402b8a5c8027005c0098057016a29d200bca771926029c64b401394f202b464a40118012007403e80bc8013002400e807e80130034017802b003a254400485a9002e006400480cb00660fec05e8029003a00bc0228039027600440098033003a00ac10c802f018e14048eb80ce8027051c0b28d790a19004600b80cb001200cc1fd80bd003200a401c84b7002602c40938010802719e400980908023032c01985c3005e007400b801900120fec05e8029007204ec10c80450056434c07780110a02051c183850c80531f1c00e802b005e254406580c70cea19dc099812b0b5202c469990d30152030a004c01d005600bc00c8071002e011406580c9006617cc2d08009096600a409a80ab0c2602a409d805501e6207404d405581ae01ac52a40298be6002425984651da600a402a8920805300bc0638045005204a407783050b0101560228071003216842f9800908ca3b4c25988b7047e053c02680548053052c06f8072801300642f98071019600cc00b83fb008a00bc085866300ba20b4234814d00de04d433d8009109600ea004c009005101be00280c100c601ba038c019019600cc00b83fb021203ec05e85a101ea0d2485d402180ae02d45354019802e00cc0108019001a17ca00cc0d5005e00748b4802b12a2032407b88310066234c33b801302da00dc00c405d8046028c07a810a802f026400b40298052015c0568bd480b7037c0a140178196032402d8611002d016e06f8082808b032c2c58033019601141fd80990066032c0228d1707f600bc015801d10f2177a022c0ff020e03e40228127027a003433a80bd054617cc43c800308dd016603c860d00ae29ca022c0450196041c07f80bd001a0074015802f12a217cc07c8033024e28fc02c89070c7e040c038803680b300bc0d740458132032c064810701fe02f400686130b420074015802f12a217cc07c8105018e00cc09981fb1a12152c0aa85c3006600ac00e804500b204a40464059849e037c062405380a603b40a74007803e2252001c0bd0752017404985a10b3e003409380b701ce3c3c09e89290bc6087407a80370b8644b40a28003000e054c05d8055025a1ef2029c3a305fe029c3d6403b807601dc0bd403b814200ec02d80051f7602f400681770112422409b899901a212640ba80bf00b2014c2b5886b121d016e002817700ee04f401d800d0b36016a052c075002a2a2a03bc005026204d401d80a11f760034059806b151632f403b8ca5225a044c27e91268013002405240558012015201ec009007905a600481688017002400541858012432a007c009001d060e0048a2a8303002425d4001834a000207bc0f7000105fe004836e82fb0024736408b811600020bdd0af000105e60048a3c82ef00242e341758012287a0b9cd1d000105be00488fe82db002457c416b949200020b3c0090f6d0596392800082c30c6c000415f801224120aec0091519056e0048af082b323cc00041578fd600020aac0090de5054e00487c082a3) (ReplayFast.packedGroup 5 0x5fc01180e8802f02ec00082c500c6011c00585e9071e01a433e8018801b00344eb4015801a26f2003c00d000d00460068136801f003448a4003801a003c00180170046028400a803f02b200940084017802e003405d8015024204bc05085ad026e1374006806b0241005e006800f0142005409085ad02d204dc03a806b0c0e282c5428b5e802b003400b8003014200540ac800d014201ac0714017801e028403a85ad0c0e0b1400d4011896e0292001c0bb0002003400180bb003e004408d812f0c0e005a008c0a1000600840c1800d003e03d409b8029002100860068003003e02ec050801d804201d4013401380262cfa001c0bb00021d1c30385ad0142000c035801c800702842d68003004201d402f4017801a03d405085ad005608ac03580750036000c00b8a93029e26644ec402b801a03d405085ad00d601d400d8003002e291c4cc876e803b01d400dc01b02a21eac549401b98ce2a145314019858a018c4928edc8007000c00580e51f75000e00580e5001a0064007800b000601fc040801d00d60324162802b00362c7a015c25300362ccc04c824a801f02ec000c8b711be0034050800b0132008c06b8041026e01ac00084dd01e1000600680a10046035c035800b0002019c38a800f0d2623aa005c02b001602ec096800d010a357a015c00d001602ec096891680530034425400b81760034014800b01fa04740508023149a02e2014c00b02bd004e7dd8012804f07a4047401380ea298a005c00d016e009c00680b70026275c0338715013a07a449088a30046002a009c00d03e2004c014802b2072003c45780d700462362015c1f10e2e1c6c362875702c63c342b9813f006e155c4344029801a02dc013c0a10029003e033800e804b018c08f4021814201aa000c1350001007e00f885a803704b40754019a3ee048200bc075141627f4035816e8027037c000401180d62cfa007c76319a6188c76e4009801a0482002c00f1169000e7098f811ada3b040278009006900060a1867700060014000816b008500060018005028619d40b980cd001a03d40ab8011002601340008185005e3142000c5cd049a00a4000401381ea000c62a8173000a100c30c8c8c8023003406680f502e6048422091f718a900160ab816b002e001404f80110006050c33b80cd001a182c1258009000233dc009801518d5005e0a1867700060ad485c4005800605cc09385cd04ae005c18984f504a2009411e863f000a03742df81570031005e0b980030b9a006c12b8011028619dc009816101ba3a14072801680273dac013830f0ee600dc057834301ee475a008c00302e6036406d80110026)) (q (ReplayFast.packedGroup 2 0x42000c0bb0002002c04c8003058a0044007800b0132000c00380230029004605d8001025a01ac00680f50025003603580bb025a00340058001011601240ac8010801b002c04c80bb0002000c00b8123001a0074450891f0046271a00bc0470016026405d80010006018c00b8009025a01d401d84ed096e) (ReplayFast.packedGroup 0 0x284005809900060004004800d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27324 : (runProg 6 (evenMask 217) (s27324,get4 s27324 0) p27324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h63 h64 h76 h84 h90 h93 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s27324 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4450,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z806 u76 76),Z6739,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1820,(R Z7526 u28 28),Z1820,Z1820⟩,(R u114 Z2706 114)⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4989,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1108,Z6861,Z1108,Z1108⟩,⟨(R u7 Z1992 7),(R Z7757 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z366 71),(R Z5240 u22 22),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1369,Z7066,Z1369,Z1369⟩,(R (R u107 Z2237 107) u108 108),Z3564⟩,⟨⟨Z652,(R (R Z5504 u53 53) u117 117),Z652,Z652⟩,⟨Z1641,(R Z7261 u108 108),Z1641,Z1641⟩,Z2495,Z3859⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4575 u53 53) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z851 65),Z6756,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1836,(R Z7588 u28 28),Z1836,Z1836⟩,(R u56 (R u54 Z2890 54) 56)⟩,⟨⟨Z287,Z5037,Z287,Z287⟩,⟨(R u7 Z1141 7),Z6889,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2036 56),Z7800,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3352⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,Z7092,Z1391,Z1391⟩,Z2310,Z3633⟩,⟨⟨Z685,(R Z5661 u38 38),Z685,Z685⟩,⟨(R u1 Z1663 1),(R Z7359 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u114 Z2602 114),(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4713 u53 53) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,(R Z6796 u28 28),Z943,Z943⟩,⟨(R Z1865 u108 108),(R Z7623 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z3018⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z5084 u53 53) u84 84) u90 90) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R Z6928 u108 108),Z1182,Z1182⟩,⟨(R Z2082 u120 120),(R Z7849 u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3427⟩,⟨⟨(R u12 Z499 12),(R (R Z5363 u38 38) u90 90),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R u93 Z1497 93) u125 125),Z7126,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,(R u126 Z2377 126),Z3689⟩,⟨⟨(R u7 Z714 7),(R Z5715 u38 38),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1736 u50 50),Z7443,(R Z1736 u50 50),(R Z1736 u50 50)⟩,Z2643,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4933 u22 22) u53 53) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z983,Z6834,Z983,Z983⟩,⟨Z1951,(R Z7723 u108 108),Z1951,Z1951⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z334,(R (R Z5146 u38 38) u84 84),Z334,Z334⟩,⟨(R u57 Z1245 57),Z7017,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2162 u46 46) u58 58),Z3491⟩,⟨⟨(R (R u12 Z567 12) u28 28),(R Z5443 u38 38),(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,⟨(R u93 Z1582 93),Z7172,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u107 Z2434 107),Z3758⟩,⟨⟨(R u71 Z751 71),(R (R Z5828 u53 53) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1760,(R Z7484 u108 108),Z1760,Z1760⟩,Z2662,(R Z4276 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4470 u38 38),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z810 u76 76),Z6743,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1824,Z7547,Z1824,Z1824⟩,(R u63 (R u56 Z2834 56) 63)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4995,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1116,Z6868,Z1116,Z1116⟩,⟨(R u7 Z1997 7),(R (R Z7763 u28 28) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z370 71),(R Z5253 u22 22),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1374,(R Z7072 u28 28),Z1374,Z1374⟩,(R u107 Z2241 107),Z3572⟩,⟨⟨Z663,(R Z5601 u38 38),Z663,Z663⟩,⟨Z1646,(R Z7274 u108 108),Z1646,Z1646⟩,(R Z2503 u108 108),Z3863⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4623,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z859,Z6764,Z859,Z859⟩,⟨Z1843,(R Z7592 u28 28),Z1843,Z1843⟩,(R u57 Z2940 57)⟩,⟨⟨Z291,(R (R Z5052 u53 53) u117 117),Z291,Z291⟩,⟨(R u7 Z1148 7),Z6893,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2057,Z7810,Z2057,Z2057⟩,Z3373⟩,⟨⟨(R u12 Z452 12),(R Z5315 u90 90),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z7098,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R (R Z2319 u46 46) u61 61),Z3644⟩,⟨⟨Z692,Z5670,Z692,Z692⟩,⟨(R u65 Z1692 65),(R Z7401 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R u114 Z2611 114) u118 118) u122 122),(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4906 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z964 u84 84),Z6804,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1869 u108 108),(R Z7649 u28 28),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z321 71),(R Z5095 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1203 u22 22),Z6940,(R Z1203 u22 22),(R Z1203 u22 22)⟩,(R u121 Z2115 121),Z3441⟩,⟨⟨(R u107 Z538 107),(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z7133 u28 28) u108 108),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u126 Z2386 126),Z3708⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5734 u38 38) u53 53) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,(R Z7452 u28 28),Z1743,Z1743⟩,Z2647,(R (R (R Z4176 u53 53) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4947 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z996 u28 28),(R Z6840 u28 28),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1968,Z7732,Z1968,Z1968⟩,Z3115⟩,⟨⟨(R u7 Z338 7),(R Z5170 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z7031 u108 108),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R (R Z2185 u108 108) u122 122),Z3503⟩,⟨⟨(R Z620 u29 29),Z5449,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1604 u127 127),Z7204,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2459,Z3763⟩,⟨⟨(R u12 Z770 12),(R (R Z5864 u53 53) u117 117),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1788,Z7494,Z1788,Z1788⟩,Z2666,(R (R (R Z4299 u53 53) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4494,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),Z6747,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1828,Z7566,Z1828,Z1828⟩,(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5008 u38 38) u53 53) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u118 118),(R Z6879 u108 108),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2013 71),(R Z7768 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3321⟩,⟨⟨(R u1 Z398 1),(R Z5269 u22 22),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,Z7080,Z1379,Z1379⟩,Z2256,Z3613⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5630,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1652,(R Z7287 u108 108),Z1652,Z1652⟩,(R u121 (R u114 Z2535 114) 121),Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4658 u53 53) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z909 114),(R Z6783 u28 28),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1848,(R Z7596 u28 28),Z1848,Z1848⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z295,(R (R Z5065 u22 22) u84 84),Z295,Z295⟩,⟨(R u71 Z1163 71),(R Z6897 u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2069,(R Z7823 u108 108),Z2069,Z2069⟩,Z3380⟩,⟨⟨Z473,(R Z5340 u90 90),Z473,Z473⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z7102,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2334,Z3651⟩,⟨⟨Z701,(R (R Z5689 u53 53) u117 117),Z701,Z701⟩,⟨(R u65 Z1700 65),(R Z7419 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2620,Z4084⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4914 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,Z6810,Z969,Z969⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z7690 u28 28),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5123 u53 53) u84 84) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6961 u28 28),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u121 (R u107 Z2123 107) 121),Z3447⟩,⟨⟨(R u12 Z550 12),(R (R (R Z5378 u53 53) u90 90) u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u126 Z1546 126),Z7147,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 Z2393 126),Z3733⟩,⟨⟨(R u71 Z736 71),(R (R Z5764 u53 53) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u114 Z1750 114),Z7465,(R u114 Z1750 114),(R u114 Z1750 114)⟩,Z2652,(R Z4203 u22 22)⟩⟩,⟨⟨⟨Z141,Z4958,Z141,Z141⟩,⟨(R (R (R Z1047 u22 22) u29 29) u53 53),(R Z6846 u28 28),(R (R (R Z1047 u22 22) u29 29) u53 53),(R (R (R Z1047 u22 22) u29 29) u53 53)⟩,⟨(R Z1975 u118 118),(R Z7743 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R Z3121 u108 108) u122 122)⟩,⟨⟨(R u7 Z342 7),(R (R Z5195 u22 22) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z7042,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u107 Z2226 107),Z3512⟩,⟨⟨Z629,(R (R (R Z5460 u38 38) u53 53) u117 117),Z629,Z629⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7240,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R Z2475 u46 46) u64 64),Z3823⟩,⟨⟨(R u12 Z777 12),Z6731,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u107 Z1793 107),Z7501,(R u107 Z1793 107),(R u107 Z1793 107)⟩,Z2674,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4536 u38 38),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),Z6752,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1832,(R Z7578 u28 28),Z1832,Z1832⟩,(R u56 (R u54 Z2882 54) 56)⟩,⟨⟨(R Z269 u38 38),Z5019,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1132 7),Z6885,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),(R Z7791 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3333⟩,⟨⟨(R u65 Z422 65),(R Z5275 u22 22),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1387,(R Z7085 u28 28),Z1387,Z1387⟩,(R u12 Z2260 12),Z3617⟩,⟨⟨Z680,(R (R Z5643 u53 53) u117 117),Z680,Z680⟩,⟨Z1656,(R Z7303 u108 108),Z1656,Z1656⟩,(R u121 Z2548 121),Z3883⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4695 u53 53) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z938,(R Z6789 u108 108),Z938,Z938⟩,⟨Z1856,Z7613,Z1856,Z1856⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z309 7),(R (R Z5071 u22 22) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),Z6906,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2078,(R Z7828 u108 108),Z2078,Z2078⟩,Z3386⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5353 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u93 Z1487 93),Z7106,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2344 u125 125),Z3663⟩,⟨⟨Z705,(R Z5709 u38 38),Z705,Z705⟩,⟨Z1706,Z7437,Z1706,Z1706⟩,Z2635,(R (R Z4123 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4924 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z976,Z6816,Z976,Z976⟩,⟨(R Z1920 u117 117),(R Z7696 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u71 Z330 71),(R (R Z5138 u38 38) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6996 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2151,Z3454⟩,⟨⟨(R u12 Z557 12),(R (R (R Z5399 u53 53) u90 90) u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u63 Z1563 63),Z7164,(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u63 Z2404 63),Z3741⟩,⟨⟨(R u71 Z745 71),Z5772,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u114 Z1754 114),(R Z7479 u108 108),(R u114 Z1754 114),(R u114 Z1754 114)⟩,Z2658,(R (R (R Z4239 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4981,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u93 Z1060 93),(R Z6852 u108 108),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1984 7),(R (R Z7750 u28 28) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z362 71),(R Z5214 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1363 u28 28),(R Z7049 u108 108),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u107 Z2233 107),Z3524⟩,⟨⟨(R u93 Z637 93),(R (R Z5484 u53 53) u117 117),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1637,(R Z7252 u28 28),Z1637,Z1637⟩,Z2484,Z3835⟩,⟨⟨Z798,Z6735,Z798,Z798⟩,⟨(R u107 Z1808 107),Z7516,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u56 Z2685 56),Z4364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4455 u53 53) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z807 u76 76),Z6740,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1821,(R (R Z7527 u28 28) u108 108),Z1821,Z1821⟩,(R (R Z2717 u84 84) u120 120)⟩,⟨⟨Z194,(R Z4991 u38 38),Z194,Z194⟩,⟨Z1110,Z6864,Z1110,Z1110⟩,⟨(R u7 Z1993 7),(R (R Z7759 u28 28) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z367 71),(R Z5242 u22 22),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1370,Z7068,Z1370,Z1370⟩,(R (R u107 Z2238 107) u108 108),Z3566⟩,⟨⟨Z653,Z5591,Z653,Z653⟩,⟨Z1642,Z7265,Z1642,Z1642⟩,Z2500,Z3860⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4576 u53 53) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),Z6757,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1837,(R Z7589 u28 28),Z1837,Z1837⟩,(R u56 (R u54 Z2894 54) 56)⟩,⟨⟨Z288,(R (R Z5038 u53 53) u117 117),Z288,Z288⟩,⟨(R u7 Z1143 7),Z6890,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2047 56),Z7801,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3353⟩,⟨⟨Z436,(R Z5296 u22 22),Z436,Z436⟩,⟨Z1392,Z7094,Z1392,Z1392⟩,Z2313,Z3635⟩,⟨⟨Z689,Z5665,Z689,Z689⟩,⟨(R u1 Z1666 1),(R Z7360 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R u114 Z2607 114) u118 118) u122 122),Z3923⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4715 u53 53) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z954,Z6799,Z954,Z954⟩,⟨(R Z1866 u108 108),(R Z7627 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z318 71),(R (R Z5091 u38 38) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 Z1189 56),Z6932,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2083,(R Z7851 u108 108),Z2083,Z2083⟩,Z3433⟩,⟨⟨(R Z519 u43 43),(R (R Z5365 u38 38) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R u93 Z1498 93) u125 125),Z7127,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R u126 Z2380 126),Z3690⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5728 u38 38) u53 53) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1738 u38 38) u50 50),(R Z7448 u28 28),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,Z2644,(R (R Z4148 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4939 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z986,(R Z6835 u108 108),Z986,Z986⟩,⟨Z1957,(R Z7727 u108 108),Z1957,Z1957⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5153 u53 53) u84 84) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z7023 u108 108),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2171,Z3498⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5444,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1584,Z7191,Z1584,Z1584⟩,(R u107 Z2438 107),Z3759⟩,⟨⟨Z758,(R (R Z5833 u53 53) u117 117),Z758,Z758⟩,⟨Z1765,Z7488,Z1765,Z1765⟩,Z2663,(R Z4286 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4474,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z811,(R Z6744 u108 108),Z811,Z811⟩,⟨Z1825,(R Z7548 u108 108),Z1825,Z1825⟩,(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4997,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R Z6874 u108 108),Z1119,Z1119⟩,⟨(R u71 Z2007 71),(R (R Z7764 u28 28) u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z386,(R (R (R Z5254 u22 22) u53 53) u117 117),Z386,Z386⟩,⟨Z1375,Z7077,Z1375,Z1375⟩,Z2253,Z3575⟩,⟨⟨(R Z673 u30 30),(R (R (R Z5604 u38 38) u53 53) u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1649,Z7275,Z1649,Z1649⟩,(R Z2505 u108 108),Z3864⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4635 u53 53) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,Z6779,Z864,Z864⟩,⟨Z1844,(R (R Z7593 u28 28) u108 108),Z1844,Z1844⟩,(R u57 Z2941 57)⟩,⟨⟨Z292,(R (R Z5061 u22 22) u84 84),Z292,Z292⟩,⟨(R u7 Z1149 7),Z6894,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,(R Z7812 u108 108),Z2058,Z2058⟩,Z3375⟩,⟨⟨(R u12 Z453 12),(R (R Z5316 u38 38) u90 90),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1442 u84 84) u90 90),Z7099,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R Z2320 u46 46) u61 61),Z3645⟩,⟨⟨Z693,Z5682,Z693,Z693⟩,⟨(R u65 Z1694 65),(R Z7407 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4908 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z966 u84 84),Z6805,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1870 u108 108),(R Z7650 u28 28),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5098 u53 53) u84 84) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1210,(R Z6942 u108 108),Z1210,Z1210⟩,(R u121 Z2117 121),Z3443⟩,⟨⟨(R Z540 u76 76),(R Z5374 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z7135 u28 28),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u126 Z2388 126),Z3710⟩,⟨⟨(R u7 Z723 7),(R Z5736 u38 38),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u114 Z1744 114),Z7461,(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z2648,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4948 u53 53) u90 90) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R Z6841 u28 28),Z1023,Z1023⟩,⟨(R Z1971 u118 118),(R (R Z7737 u28 28) u108 108),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R (R Z3118 u108 108) u122 122)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5174 u53 53) u84 84) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z7038,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R (R Z2186 u108 108) u122 122),Z3505⟩,⟨⟨Z621,(R (R Z5450 u53 53) u117 117),Z621,Z621⟩,⟨Z1606,Z7216,Z1606,Z1606⟩,Z2461,Z3764⟩,⟨⟨(R u12 Z771 12),Z6713,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1789 u43 43),(R Z7497 u108 108),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u56 Z2671 56),(R (R (R Z4300 u53 53) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4499 u53 53) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z828 1),Z6749,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1829,(R Z7568 u28 28),Z1829,Z1829⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5013,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u118 118),(R Z6880 u108 108),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2016 71),Z7777,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3322⟩,⟨⟨(R u65 Z415 65),(R Z5270 u22 22),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1381,Z7081,Z1381,Z1381⟩,(R u12 Z2257 12),Z3614⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5633,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1653,(R Z7288 u108 108),Z1653,Z1653⟩,(R u121 (R u114 Z2541 114) 121),Z3880⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4659 u53 53) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z6785,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1850,Z7605,Z1850,Z1850⟩,(R u121 Z2955 121)⟩,⟨⟨Z296,(R (R Z5066 u22 22) u84 84),Z296,Z296⟩,⟨(R u71 Z1165 71),Z6898,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,Z7824,Z2071,Z2071⟩,Z3382⟩,⟨⟨Z484,(R Z5344 u90 90),Z484,Z484⟩,⟨(R u93 Z1475 93),(R Z7103 u108 108),(R u93 Z1475 93),(R u93 Z1475 93)⟩,Z2336,Z3654⟩,⟨⟨Z702,Z5691,Z702,Z702⟩,⟨(R u65 Z1701 65),Z7421,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2623,(R (R Z4107 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4916 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z971,Z6811,Z971,Z971⟩,⟨Z1899,(R Z7692 u28 28),Z1899,Z1899⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z327 71),(R Z5131 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6964,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u121 (R u107 Z2125 107) 121),Z3449⟩,⟨⟨(R u12 Z551 12),(R Z5380 u90 90),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1553,(R Z7154 u108 108),Z1553,Z1553⟩,(R u126 Z2394 126),Z3735⟩,⟨⟨(R u71 Z739 71),Z5766,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1751,Z7469,Z1751,Z1751⟩,Z2655,(R Z4206 u22 22)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4959,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R (R Z1048 u22 22) u29 29) u53 53),(R Z6847 u28 28),(R (R (R Z1048 u22 22) u29 29) u53 53),(R (R (R Z1048 u22 22) u29 29) u53 53)⟩,⟨(R Z1976 u118 118),(R (R Z7744 u28 28) u108 108),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R (R Z3123 u108 108) u122 122)⟩,⟨⟨(R u7 Z343 7),(R (R Z5198 u22 22) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,(R Z7043 u28 28),Z1341,Z1341⟩,(R u107 Z2228 107),Z3517⟩,⟨⟨(R u93 Z631 93),(R Z5462 u38 38),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7241,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R Z2477 u46 46) u64 64),Z3829⟩,⟨⟨Z782,Z6732,Z782,Z782⟩,⟨(R u107 Z1796 107),(R Z7512 u28 28),(R u107 Z1796 107),(R u107 Z1796 107)⟩,Z2675,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4539 u38 38) u53 53) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),Z6753,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,Z7581,Z1833,Z1833⟩,(R u56 Z2884 56)⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z5031,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u7 Z1135 7),Z6886,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),(R Z7792 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3335⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,Z7086,Z1388,Z1388⟩,(R u12 Z2261 12),Z3618⟩,⟨⟨Z681,(R (R Z5648 u53 53) u117 117),Z681,Z681⟩,⟨Z1657,Z7304,Z1657,Z1657⟩,(R u114 Z2589 114),Z3884⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4696 u53 53) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z940,Z6791,Z940,Z940⟩,⟨Z1857,(R Z7614 u108 108),Z1857,Z1857⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z312 7),(R (R Z5076 u84 84) u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1172 71),Z6918,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2079 u120 120),(R Z7843 u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3388⟩,⟨⟨(R Z491 u90 90),(R Z5356 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u93 Z1490 93),Z7116,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2345 u125 125),Z3665⟩,⟨⟨(R u7 Z707 7),(R Z5710 u38 38),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,Z7439,Z1712,Z1712⟩,Z2637,(R (R Z4124 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4927 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z977,Z6817,Z977,Z977⟩,⟨(R Z1921 u117 117),Z7713,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3071⟩,⟨⟨(R u71 Z331 71),(R (R Z5140 u38 38) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R Z6999 u28 28),Z1235,Z1235⟩,(R (R Z2157 u46 46) u58 58),Z3456⟩,⟨⟨(R u12 Z559 12),(R (R (R Z5408 u53 53) u90 90) u117 117),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1574 u29 29),(R Z7167 u108 108),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R Z2423 u43 43),Z3750⟩,⟨⟨(R u71 Z746 71),(R (R Z5779 u53 53) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u114 Z1755 114),Z7481,(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2659,(R Z4248 u22 22)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4983,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1072 u117 117),Z6856,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1986 7),(R Z7752 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5218 u22 22) u53 53) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),Z7054,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u107 Z2234 107),Z3546⟩,⟨⟨(R u93 Z641 93),Z5486,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1638,(R (R Z7253 u28 28) u108 108),Z1638,Z1638⟩,Z2488,Z3837⟩,⟨⟨Z799,Z6736,Z799,Z799⟩,⟨Z1814,(R Z7518 u108 108),Z1814,Z1814⟩,(R u114 Z2694 114),Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4462,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z808,Z6741,Z808,Z808⟩,⟨Z1822,(R Z7529 u28 28),Z1822,Z1822⟩,Z2825⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4992,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1113,(R Z6865 u108 108),Z1113,Z1113⟩,⟨(R u7 Z1995 7),(R Z7761 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1372,Z7069,Z1372,Z1372⟩,(R (R u107 Z2239 107) u108 108),Z3569⟩,⟨⟨Z654,Z5593,Z654,Z654⟩,⟨Z1643,(R Z7268 u108 108),Z1643,Z1643⟩,(R Z2501 u108 108),Z3861⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4582,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),Z6759,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1838,(R Z7590 u28 28),Z1838,Z1838⟩,(R u56 Z2897 56)⟩,⟨⟨Z289,Z5040,Z289,Z289⟩,⟨(R u7 Z1145 7),(R Z6891 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2049 56),(R Z7808 u108 108),(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3359⟩,⟨⟨Z440,(R (R (R Z5303 u22 22) u53 53) u117 117),Z440,Z440⟩,⟨Z1393,Z7096,Z1393,Z1393⟩,(R (R Z2316 u46 46) u61 61),Z3641⟩,⟨⟨Z690,Z5667,Z690,Z690⟩,⟨(R u1 Z1672 1),Z7398,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R u114 Z2608 114) u118 118) u122 122),Z3967⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4716 u53 53) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z958,Z6801,Z958,Z958⟩,⟨Z1867,(R Z7629 u108 108),Z1867,Z1867⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z319 71),(R Z5092 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u56 Z1200 56),Z6933,(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R u57 Z2089 57),Z3434⟩,⟨⟨(R u107 Z532 107),(R (R Z5366 u38 38) u90 90),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z7130 u28 28),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u126 Z2382 126),Z3691⟩,⟨⟨(R u7 Z719 7),(R Z5730 u38 38),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1740,(R (R Z7449 u28 28) u108 108),Z1740,Z1740⟩,Z2645,(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4940 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z989,Z6837,Z989,Z989⟩,⟨Z1961,(R Z7728 u108 108),Z1961,Z1961⟩,Z3102⟩,⟨⟨(R u7 Z336 7),(R Z5165 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),Z7024,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2180,Z3500⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5446,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u93 Z1590 93),(R Z7192 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2451 u127 127),Z3760⟩,⟨⟨(R u12 Z765 12),(R (R Z5843 u53 53) u117 117),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1771,Z7490,Z1771,Z1771⟩,Z2664,(R (R (R Z4297 u53 53) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4486,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),Z6745,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1826,(R Z7557 u108 108),Z1826,Z1826⟩,(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4998 u53 53) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u118 118),Z6876,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2010 71),(R (R Z7765 u28 28) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3318⟩,⟨⟨Z387,(R (R Z5260 u22 22) u38 38),Z387,Z387⟩,⟨Z1376,(R Z7078 u108 108),Z1376,Z1376⟩,Z2254,Z3577⟩,⟨⟨(R Z674 u46 46),(R (R Z5613 u53 53) u117 117),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1650,Z7276,Z1650,Z1650⟩,(R Z2506 u108 108),Z3866⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4644,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z887 u22 22) u50 50),Z6780,(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨Z1845,(R Z7594 u28 28),Z1845,Z1845⟩,(R u57 Z2946 57)⟩,⟨⟨Z293,(R (R (R Z5062 u22 22) u38 38) u84 84),Z293,Z293⟩,⟨(R u71 Z1158 71),Z6895,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2061,(R Z7813 u108 108),Z2061,Z2061⟩,Z3376⟩,⟨⟨(R u12 Z456 12),(R Z5317 u90 90),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z7100,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2323,Z3647⟩,⟨⟨Z699,Z5685,Z699,Z699⟩,⟨(R u65 Z1695 65),Z7412,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2613,Z4062⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4911 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z967 u84 84),Z6807,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,Z7672,Z1871,Z1871⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z324 71),(R Z5120 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1222,Z6943,Z1222,Z1222⟩,(R u121 Z2119 121),Z3445⟩,⟨⟨(R u12 Z547 12),(R Z5375 u90 90),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u126 Z1541 126),(R Z7136 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u126 Z2390 126),Z3713⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5743 u38 38) u53 53) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u114 Z1746 114),Z7463,(R u114 Z1746 114),(R u114 Z1746 114)⟩,Z2649,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4950 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z6843 u28 28),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R Z1973 u118 118),(R Z7739 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R Z3119 u122 122)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5183 u53 53) u84 84) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z7039,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R Z2187 u122 122),Z3506⟩,⟨⟨(R Z625 u29 29),(R Z5456 u38 38),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1614,(R Z7217 u28 28),Z1614,Z1614⟩,Z2463,Z3787⟩,⟨⟨Z772,Z6715,Z772,Z772⟩,⟨(R Z1790 u43 43),Z7499,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u56 Z2672 56),(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4506,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z830 1),Z6750,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1830,Z7571,Z1830,Z1830⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨Z247,Z5016,Z247,Z247⟩,⟨(R Z1128 u118 118),Z6883,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2018 71),(R Z7778 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3326⟩,⟨⟨(R u65 Z418 65),(R Z5272 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,Z7082,Z1384,Z1384⟩,(R u12 Z2258 12),Z3615⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5634 u53 53) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1654,Z7293,Z1654,Z1654⟩,(R u121 (R u114 Z2542 114) 121),Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4666,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,Z6786,Z917,Z917⟩,⟨Z1851,(R Z7608 u108 108),Z1851,Z1851⟩,(R u121 Z2956 121)⟩,⟨⟨Z298,(R (R Z5068 u22 22) u84 84),Z298,Z298⟩,⟨(R u71 Z1167 71),Z6899,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2074,Z7825,Z2074,Z2074⟩,Z3384⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5348 u53 53) u90 90) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u93 Z1484 93),Z7104,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2339,Z3656⟩,⟨⟨Z703,(R (R Z5698 u53 53) u117 117),Z703,Z703⟩,⟨(R u65 Z1703 65),Z7422,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2632,Z4116⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4917 u53 53) u84 84) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z973,Z6813,Z973,Z973⟩,⟨Z1902,(R (R Z7693 u28 28) u108 108),Z1902,Z1902⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u71 Z328 71),(R Z5133 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1232 u120 120),Z6965,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u121 Z2126 121),Z3451⟩,⟨⟨(R u12 Z553 12),(R (R (R Z5393 u53 53) u90 90) u117 117),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u63 Z1560 63),Z7161,(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2396,Z3737⟩,⟨⟨(R u71 Z740 71),Z5769,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u114 Z1752 114),(R Z7470 u108 108),(R u114 Z1752 114),(R u114 Z1752 114)⟩,Z2656,(R Z4236 u22 22)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4962 u53 53) u117 117),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1051 93),Z6849,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1977,(R Z7746 u28 28),Z1977,Z1977⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z344 7),(R (R Z5200 u22 22) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,Z7044,Z1358,Z1358⟩,(R u107 Z2230 107),Z3519⟩,⟨⟨Z632,Z5465,Z632,Z632⟩,⟨Z1634,Z7243,Z1634,Z1634⟩,(R (R Z2480 u46 46) u64 64),Z3830⟩,⟨⟨Z787,Z6733,Z787,Z787⟩,⟨(R u107 Z1799 107),Z7513,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u56 Z2683 56),Z4343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4540 u38 38) u53 53) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R Z6754 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1834,(R Z7584 u108 108),Z1834,Z1834⟩,(R u56 Z2885 56)⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5032 u53 53) u117 117),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u7 Z1137 7),Z6887,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),Z7798,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3337⟩,⟨⟨(R u65 Z427 65),(R Z5290 u22 22),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,Z7090,Z1389,Z1389⟩,(R u12 Z2262 12),Z3619⟩,⟨⟨Z682,(R Z5658 u38 38),Z682,Z682⟩,⟨Z1658,Z7309,Z1658,Z1658⟩,(R u114 Z2590 114),Z3885⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4702,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,Z6793,Z941,Z941⟩,⟨Z1860,Z7617,Z1860,Z1860⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z315 7),(R (R Z5078 u84 84) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),Z6919,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2080 u120 120),(R Z7844 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3390⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5358 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z7118 u28 28),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,(R Z2346 u125 125),Z3668⟩,⟨⟨(R u7 Z710 7),(R Z5712 u38 38),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1734 u38 38),(R Z7440 u108 108),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2640,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4929 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z980,(R Z6829 u28 28),Z980,Z980⟩,⟨(R Z1922 u117 117),(R Z7714 u108 108),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z332 71),(R (R Z5141 u38 38) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),Z7003,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2159 u46 46) u58 58),Z3458⟩,⟨⟨(R u12 Z561 12),(R (R (R Z5413 u53 53) u90 90) u117 117),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u93 Z1580 93),(R Z7168 u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u107 Z2428 107),Z3754⟩,⟨⟨(R u71 Z748 71),(R (R Z5784 u53 53) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u114 Z1757 114),Z7482,(R u114 Z1757 114),(R u114 Z1757 114)⟩,Z2660,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4986,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1103,Z6858,Z1103,Z1103⟩,⟨(R u7 Z1987 7),(R Z7753 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z364 71),(R Z5235 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1366 u28 28),Z7055,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u107 Z2235 107),Z3547⟩,⟨⟨(R u93 Z644 93),(R (R Z5490 u53 53) u117 117),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1639,(R Z7255 u28 28),Z1639,Z1639⟩,Z2489,Z3854⟩,⟨⟨Z800,Z6737,Z800,Z800⟩,⟨Z1818,Z7520,Z1818,Z1818⟩,(R u114 Z2695 114),Z4439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4464,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z809 u76 76),Z6742,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1823,(R Z7530 u28 28),Z1823,Z1823⟩,(R u63 (R u56 Z2830 56) 63)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4994,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,Z6867,Z1114,Z1114⟩,⟨(R u7 Z1996 7),(R Z7762 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z369 71),(R Z5248 u22 22),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1373,Z7071,Z1373,Z1373⟩,(R (R u107 Z2240 107) u108 108),Z3570⟩,⟨⟨Z657,(R (R Z5594 u53 53) u117 117),Z657,Z657⟩,⟨Z1644,Z7273,Z1644,Z1644⟩,(R Z2502 u108 108),Z3862⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4584,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R Z6760 u108 108),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1839,(R Z7591 u28 28),Z1839,Z1839⟩,(R (R u56 Z2903 56) u64 64)⟩,⟨⟨Z290,(R (R Z5047 u53 53) u117 117),Z290,Z290⟩,⟨(R u7 Z1146 7),Z6892,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2052 u38 38),Z7809,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3372⟩,⟨⟨Z446,(R (R (R Z5308 u22 22) u53 53) u117 117),Z446,Z446⟩,⟨Z1427,(R Z7097 u28 28),Z1427,Z1427⟩,(R (R Z2318 u46 46) u61 61),Z3642⟩,⟨⟨Z691,(R (R Z5668 u53 53) u117 117),Z691,Z691⟩,⟨(R u65 Z1689 65),Z7400,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R u114 Z2610 114) u122 122),(R Z4056 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4905 u84 84) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z961,(R Z6802 u108 108),Z961,Z961⟩,⟨(R Z1868 u108 108),Z7632,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z320 71),(R Z5094 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 Z1201 56),Z6935,(R u56 Z1201 56),(R u56 Z1201 56)⟩,(R u121 (R u107 Z2112 107) 121),Z3437⟩,⟨⟨(R u107 Z535 107),(R (R Z5368 u38 38) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z7132 u28 28),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u126 Z2384 126),Z3696⟩,⟨⟨(R u7 Z720 7),(R Z5733 u38 38),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u114 Z1741 114),(R Z7451 u28 28),(R u114 Z1741 114),(R u114 Z1741 114)⟩,Z2646,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4944 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z995 u28 28),Z6838,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1963,(R Z7729 u108 108),Z1963,Z1963⟩,Z3104⟩,⟨⟨(R u7 Z337 7),(R Z5167 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),Z7026,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2183 u108 108) u122 122),Z3501⟩,⟨⟨Z599,Z5447,Z599,Z599⟩,⟨(R u93 Z1591 93),(R Z7198 u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2454,Z3762⟩,⟨⟨(R u12 Z769 12),(R (R Z5848 u53 53) u117 117),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R Z1787 u43 43),(R Z7491 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2665,(R (R (R Z4298 u53 53) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4488,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),Z6746,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1827,(R Z7561 u108 108),Z1827,Z1827⟩,(R (R Z2874 u117 117) u120 120)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5005 u38 38),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1125 u118 118),Z6877,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2012 71),(R Z7766 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3319⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1378,Z7079,Z1378,Z1378⟩,(R u12 Z2255 12),Z3610⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5628 u53 53) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1651,(R Z7283 u108 108),Z1651,Z1651⟩,Z2507,Z3868⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4654,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z897 114),Z6782,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1847,(R Z7595 u28 28),Z1847,Z1847⟩,(R u57 Z2947 57)⟩,⟨⟨Z294,(R (R Z5063 u22 22) u84 84),Z294,Z294⟩,⟨(R u71 Z1161 71),Z6896,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2067,Z7822,Z2067,Z2067⟩,Z3378⟩,⟨⟨Z459,(R (R (R Z5323 u53 53) u90 90) u117 117),Z459,Z459⟩,⟨(R (R Z1445 u76 76) u84 84),Z7101,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2332,Z3649⟩,⟨⟨Z700,Z5688,Z700,Z700⟩,⟨(R u65 Z1698 65),(R Z7413 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2619,Z4082⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4913 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z968 u84 84),(R Z6808 u28 28),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1893 u38 38),(R Z7689 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z325 71),(R Z5122 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),Z6948,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u121 (R u107 Z2121 107) 121),Z3446⟩,⟨⟨(R u12 Z548 12),(R Z5377 u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1542 126),(R Z7141 u108 108),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u126 Z2391 126),Z3715⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1749,(R Z7464 u108 108),Z1749,Z1749⟩,Z2651,(R (R Z4191 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4956,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z6844 u28 28) u108 108),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R Z1974 u118 118),(R Z7741 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5188 u53 53) u84 84) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z7040,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R (R Z2188 u108 108) u122 122),Z3510⟩,⟨⟨(R u93 Z628 93),(R Z5457 u38 38),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7223 u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2472,Z3789⟩,⟨⟨Z774,Z6716,Z774,Z774⟩,⟨(R Z1791 u43 43),Z7500,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u56 Z2673 56),(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4508,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),Z6751,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,Z7577,Z1831,Z1831⟩,(R u56 (R u54 Z2881 54) 56)⟩,⟨⟨(R Z268 u22 22),(R (R Z5017 u53 53) u117 117),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1129,Z6884,Z1129,Z1129⟩,⟨(R u71 Z2019 71),(R Z7787 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3328⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1385,Z7084,Z1385,Z1385⟩,Z2259,Z3616⟩,⟨⟨Z679,Z5636,Z679,Z679⟩,⟨Z1655,Z7294,Z1655,Z1655⟩,(R u121 Z2547 121),Z3882⟩⟩,⟨⟨⟨Z35,Z4668,Z35,Z35⟩,⟨Z926,Z6788,Z926,Z926⟩,⟨Z1854,Z7612,Z1854,Z1854⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z304 7),(R (R (R (R Z5069 u22 22) u53 53) u84 84) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),Z6900,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2077 u120 120),(R Z7827 u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3385⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5352 u38 38) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u93 Z1485 93),Z7105,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2342 u125 125),Z3661⟩,⟨⟨Z704,(R (R Z5703 u53 53) u117 117),Z704,Z704⟩,⟨(R u65 Z1704 65),Z7436,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2634,(R (R Z4122 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4921 u22 22) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z974,(R Z6814 u108 108),Z974,Z974⟩,⟨Z1919,(R Z7695 u28 28),Z1919,Z1919⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5134 u53 53) u84 84) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6976,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u121 Z2128 121),Z3452⟩,⟨⟨(R u12 Z555 12),(R Z5395 u90 90),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u63 Z1562 63),(R Z7163 u108 108),(R u63 Z1562 63),(R u63 Z1562 63)⟩,Z2401,Z3739⟩,⟨⟨(R u71 Z742 71),(R (R Z5770 u53 53) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1753,Z7472,Z1753,Z1753⟩,Z2657,(R (R (R Z4238 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨Z164,Z4979,Z164,Z164⟩,⟨(R u93 Z1054 93),Z6851,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1981 7),(R Z7749 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1362 u28 28),Z7046,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u107 Z2232 107),Z3522⟩,⟨⟨(R u93 Z635 93),(R (R Z5469 u53 53) u117 117),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1635,(R Z7244 u108 108),Z1635,Z1635⟩,Z2482,Z3831⟩,⟨⟨Z788,Z6734,Z788,Z788⟩,⟨(R u107 Z1805 107),Z7515,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u56 Z2684 56),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4562,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z6755,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1835,Z7586,Z1835,Z1835⟩,(R u56 Z2888 56)⟩,⟨⟨Z286,Z5034,Z286,Z286⟩,⟨(R u7 Z1139 7),Z6888,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,(R Z7799 u108 108),Z2030,Z2030⟩,Z3351⟩,⟨⟨(R u65 Z428 65),(R Z5293 u22 22),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,(R Z7091 u108 108),Z1390,Z1390⟩,Z2295,Z3620⟩,⟨⟨Z683,(R (R (R Z5659 u38 38) u53 53) u117 117),Z683,Z683⟩,⟨Z1659,(R Z7322 u28 28),Z1659,Z1659⟩,(R u114 Z2596 114),Z3886⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4704,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z942,Z6795,Z942,Z942⟩,⟨Z1863,Z7622,Z1863,Z1863⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z316 7),(R (R Z5080 u84 84) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),Z6926,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2081 u120 120),(R Z7845 u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3425⟩,⟨⟨Z493,(R (R (R Z5359 u53 53) u90 90) u117 117),Z493,Z493⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z7124 u108 108),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,(R Z2347 u125 125),Z3670⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5713 u38 38) u53 53) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1735 u38 38) u50 50),Z7442,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,Z2642,(R Z4142 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4930 u22 22),Z88,Z88⟩,⟨Z982,Z6832,Z982,Z982⟩,⟨(R Z1923 u117 117),Z7715,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z333 71),(R (R (R (R Z5144 u38 38) u53 53) u84 84) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1244 57),Z7016,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R Z2161 u46 46) u58 58),Z3469⟩,⟨⟨(R u12 Z564 12),(R (R Z5439 u53 53) u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u93 Z1581 93),(R Z7169 u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u107 Z2432 107),Z3756⟩,⟨⟨(R u71 Z749 71),(R (R Z5819 u53 53) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u114 Z1758 114),(R Z7483 u108 108),(R u114 Z1758 114),(R u114 Z1758 114)⟩,Z2661,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4987 u53 53) u117 117),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1105,(R Z6859 u108 108),Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R Z7756 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z365 71),(R Z5237 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1368,(R Z7064 u108 108),Z1368,Z1368⟩,(R (R u107 Z2236 107) u108 108),Z3563⟩,⟨⟨Z647,(R (R Z5499 u53 53) u117 117),Z647,Z647⟩,⟨Z1640,(R Z7256 u28 28),Z1640,Z1640⟩,Z2490,Z3858⟩,⟨⟨(R Z805 u76 76),(R Z6738 u28 28),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1819,Z7521,Z1819,Z1819⟩,Z2700,Z4443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27324 ok27324)
